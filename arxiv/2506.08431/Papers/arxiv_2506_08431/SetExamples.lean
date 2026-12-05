module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Constructions
public import Papers.arxiv_2506_08431.FiniteTopologies

/-!
# Section 2 Examples and Strictness Witnesses (`arXiv:2506.08431v1`, Section 2)

Formalizes the Section 2 examples (`Examples 2.7`, `2.8` repaired, `2.11`, `2.14`, `2.15`) and all
twelve strictness (non-reversibility) witnesses for the $3 \times 3$ generalized-closed hierarchy
(`Remark 2.6`) of Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma,
*Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`).

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and rely only on standard
Lean axioms.

## Main declarations

- **Remark 2.6 strictness witnesses**: `exists_not_isClosed_isGClosed`,
  `exists_not_isGClosed_isPiGClosed`, `exists_not_isClosed_isAlphaClosed`,
  `exists_not_isGClosed_isAlphaGClosed`, `exists_not_isPiGClosed_isPiGAlphaClosed`,
  `exists_not_isAlphaClosed_isAlphaGClosed`, `exists_not_isAlphaGClosed_isPiGAlphaClosed`,
  `exists_not_isAlphaClosed_isDHatClosed`, `exists_not_isAlphaGClosed_isGDHatClosed`,
  `exists_not_isPiGAlphaClosed_isPiGDHatClosed`, `exists_not_isDHatClosed_isGDHatClosed`,
  `exists_not_isGDHatClosed_isPiGDHatClosed`.
- **Example 2.7**: `ex2_7_isPiGClosed_not_isGClosed_cofiniteReal` (`CofiniteTopology ℝ`).
- **Example 2.8 (repaired)**: `ex2_8_isPiGDHatClosed_not_isGDHatClosed_fin3`,
  `ex2_8_isPiGDHatClosed_not_isGDHatClosed_cofiniteReal`.
- **Example 2.11**: `ex2_11_isPiGDHatClosed_not_classes`.
- **Example 2.14**: `ex2_14_isPiGDHatClosed_not_isWClosed`.
- **Example 2.15**: `ex2_15_closed_sets`, `ex2_15_dHatClosed_sets`, `ex2_15_gDHatClosed_sets`,
  `ex2_15_piGDHatClosed_sets`, `ex2_15_gClosed_sets`.

## Source correspondence

- `main.tex` (`arXiv:2506.08431v1`), Section 2:
  - Remark 2.6 (lines 124–138): 12 strictness theorems for the 3×3 diagram.
  - Example 2.7 (lines 140–142): `ex2_7_isPiGClosed_not_isGClosed_cofiniteReal`.
  - Example 2.8 (lines 143–145): repaired witnesses `ex2_8_isPiGDHatClosed_not_isGDHatClosed_*`.
  - Example 2.11 (lines 157–159): `ex2_11_isPiGDHatClosed_not_classes`.
  - Example 2.14 (lines 170–172): `ex2_14_isPiGDHatClosed_not_isWClosed`.
  - Example 2.15 (lines 173–182): `ex2_15_*_sets`.

See `Papers/arxiv-2506.08431/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2506.08431/Errata.lean` for verified counterexamples to the printed `Fin 3` space
in Example 2.8 (line 144) and the `g`-closed list in Example 2.15(2) (line 177).
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Finite preorder relations (exposed so decidable `Finset` checks unfold cleanly) -/

/-- Sierpiński preorder on `Fin 2`: open sets `{∅, {1}, univ}`. -/
@[expose] def relFin2Sierp : Fin 2 → Fin 2 → Bool := fun x y ↦ decide (x ≤ y)

/-- Indiscrete preorder on `Fin 2`: open sets `{∅, univ}`. -/
@[expose] def relFin2Indisc : Fin 2 → Fin 2 → Bool := fun _ _ ↦ true

/-- Preorder on `Fin 3` with opens `{∅, {0}, {0, 1}, univ}`. -/
@[expose] def relEx28r : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ x = 1 ∧ y = 0 ∨ x = 2 ∧ (y = 0 ∨ y = 1))

/-- Preorder on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
@[expose] def relEx215 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ x = 2 ∧ (y = 0 ∨ y = 1))

/-- Preorder on `Fin 3` with opens `{∅, {1}, {2}, {1, 2}, univ}`. -/
@[expose] def relFin3Top0 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ x = 0 ∧ (y = 1 ∨ y = 2))

/-- Linear chain preorder on `Fin 3`: opens `{∅, {2}, {1, 2}, univ}`. -/
@[expose] def relFin3Chain : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (x ≤ y)

/-- Preorder on `Fin 4` separating `IsPiGAlphaClosed` from `IsPiGClosed`. -/
@[expose] def relFin4Pig : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 1 ∧ y = 3))

/-- Preorder on `Fin 5` with opens `{∅, {0}, {0, 1}, {2, 3}, {0, 2, 3}, {0, 1, 2, 3}, univ}`. -/
@[expose] def relEx211 : Fin 5 → Fin 5 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ x = 4)

/-- Preorder on `Fin 5` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
@[expose] def relEx214 : Fin 5 → Fin 5 → Bool :=
  fun x y ↦ decide (x = y ∨ (2 ≤ x.val ∧ (y = 0 ∨ y = 1 ∨ 2 ≤ y.val)))

section Helpers

private lemma relFin2Sierp_refl : ∀ x : Fin 2, relFin2Sierp x x = true := by decide
private lemma relFin2Sierp_trans :
    ∀ x y z : Fin 2, relFin2Sierp x y = true → relFin2Sierp y z = true →
      relFin2Sierp x z = true := by decide
private lemma relFin2Indisc_refl : ∀ x : Fin 2, relFin2Indisc x x = true := by decide
private lemma relFin2Indisc_trans :
    ∀ x y z : Fin 2, relFin2Indisc x y = true → relFin2Indisc y z = true →
      relFin2Indisc x z = true := by decide
private lemma relEx28r_refl : ∀ x : Fin 3, relEx28r x x = true := by decide
private lemma relEx28r_trans :
    ∀ x y z : Fin 3, relEx28r x y = true → relEx28r y z = true →
      relEx28r x z = true := by decide
private lemma relEx215_refl : ∀ x : Fin 3, relEx215 x x = true := by decide
private lemma relEx215_trans :
    ∀ x y z : Fin 3, relEx215 x y = true → relEx215 y z = true →
      relEx215 x z = true := by decide
private lemma relFin3Top0_refl : ∀ x : Fin 3, relFin3Top0 x x = true := by decide
private lemma relFin3Top0_trans :
    ∀ x y z : Fin 3, relFin3Top0 x y = true → relFin3Top0 y z = true →
      relFin3Top0 x z = true := by decide
private lemma relFin3Chain_refl : ∀ x : Fin 3, relFin3Chain x x = true := by decide
private lemma relFin3Chain_trans :
    ∀ x y z : Fin 3, relFin3Chain x y = true → relFin3Chain y z = true →
      relFin3Chain x z = true := by decide
private lemma relFin4Pig_refl : ∀ x : Fin 4, relFin4Pig x x = true := by decide
private lemma relFin4Pig_trans :
    ∀ x y z : Fin 4, relFin4Pig x y = true → relFin4Pig y z = true →
      relFin4Pig x z = true := by decide
private lemma relEx211_refl : ∀ x : Fin 5, relEx211 x x = true := by decide
private lemma relEx211_trans :
    ∀ x y z : Fin 5, relEx211 x y = true → relEx211 y z = true →
      relEx211 x z = true := by decide
private lemma relEx214_refl : ∀ x : Fin 5, relEx214 x x = true := by decide
private lemma relEx214_trans :
    ∀ x y z : Fin 5, relEx214 x y = true → relEx214 y z = true →
      relEx214 x z = true := by decide

private lemma isOpen_cofiniteTopology_iff {α : Type*} {s : Set (CofiniteTopology α)} :
    IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := by
  rw [CofiniteTopology.isOpen_iff, Set.nonempty_iff_ne_empty]
  tauto

private lemma infinite_of_isOpen_nonempty_cofinite {α : Type*} [Infinite α]
    {U : Set (CofiniteTopology α)} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  rcases isOpen_cofiniteTopology_iff.mp hU with rfl | hfin
  · simp at hne
  · intro hUfin
    exact Set.infinite_univ (α := CofiniteTopology α)
      (by simpa [Set.union_compl_self] using hUfin.union hfin)

private lemma closure_cofinite_of_infinite {α : Type*}
    {A : Set (CofiniteTopology α)} (hA : A.Infinite) : closure A = Set.univ := by
  refine eq_univ_of_forall fun x ↦ mem_closure_iff.mpr fun V hV _ ↦ ?_
  rcases isOpen_cofiniteTopology_iff.mp hV with rfl | hVfin
  · simp at *
  · rcases (hA.sdiff hVfin).nonempty with ⟨y, hyA, hyVc⟩
    exact ⟨y, by_contra fun hn ↦ hyVc hn, hyA⟩

private lemma dense_of_isOpen_nonempty_cofinite {α : Type*} [Infinite α]
    {U : Set (CofiniteTopology α)} (hU : IsOpen U) (hne : U.Nonempty) :
    closure U = Set.univ :=
  closure_cofinite_of_infinite (infinite_of_isOpen_nonempty_cofinite hU hne)

private lemma isRegularOpen_cofinite_iff {α : Type*} [Infinite α]
    {U : Set (CofiniteTopology α)} :
    IsRegularOpen U ↔ U = ∅ ∨ U = Set.univ := by
  constructor
  · intro hU
    by_cases hne : U.Nonempty
    · right
      rw [← hU.interior_closure, dense_of_isOpen_nonempty_cofinite hU.isOpen hne, interior_univ]
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact isRegularOpen_empty
    · exact isRegularOpen_univ

private lemma isPiOpen_cofinite_iff {α : Type*} [Infinite α]
    {U : Set (CofiniteTopology α)} :
    IsPiOpen U ↔ U = ∅ ∨ U = Set.univ := by
  constructor
  · intro hU
    obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hU
    by_cases h : ∃ V ∈ S, V = Set.univ
    · right
      rcases h with ⟨V, hVS, rfl⟩
      exact eq_univ_iff_forall.mpr fun x ↦ mem_iUnion₂.mpr ⟨Set.univ, hVS, trivial⟩
    · left
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rcases mem_iUnion₂.mp hx with ⟨V, hVS, hxV⟩
      rcases isRegularOpen_cofinite_iff.mp (hS V hVS) with rfl | rfl
      · exact hxV
      · exact h ⟨Set.univ, hVS, rfl⟩
  · rintro (rfl | rfl)
    · exact isPiOpen_empty
    · exact isPiOpen_univ

private lemma isSemiOpen_cofinite_iff {α : Type*}
    {A : Set (CofiniteTopology α)} :
    IsSemiOpen A ↔ A = ∅ ∨ Aᶜ.Finite := by
  constructor
  · intro hA
    by_cases hne : (interior A).Nonempty
    · right
      rcases isOpen_cofiniteTopology_iff.mp (isOpen_interior (s := A)) with h0 | hfin
      · rw [h0] at hne; simp at hne
      · exact hfin.subset (compl_subset_compl.mpr interior_subset)
    · left
      have h0 : interior A = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hs : A ⊆ closure (interior A) := isSemiOpen_iff.mp hA
      rw [h0, closure_empty] at hs
      exact subset_empty_iff.mp hs
  · rintro (rfl | hfin)
    · exact isSemiOpen_iff.mpr (empty_subset _)
    · exact (isOpen_cofiniteTopology_iff.mpr (Or.inr hfin)).isSemiOpen

private lemma isBetaOpen_cofinite_iff {α : Type*} [Infinite α]
    {A : Set (CofiniteTopology α)} :
    IsBetaOpen A ↔ A = ∅ ∨ A.Infinite := by
  constructor
  · intro hA
    by_cases hfin : A.Finite
    · left
      have hcl : closure A = A :=
        (CofiniteTopology.isClosed_iff.mpr (Or.inr hfin)).closure_eq
      have hint : interior A = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        exact infinite_of_isOpen_nonempty_cofinite isOpen_interior ⟨x, hx⟩
          (hfin.subset interior_subset)
      have hsp : A ⊆ closure (interior (closure A)) := isBetaOpen_iff.mp hA
      rw [hcl, hint, closure_empty] at hsp
      exact subset_empty_iff.mp hsp
    · exact Or.inr hfin
  · rintro (rfl | hAinf)
    · exact isBetaOpen_iff.mpr (empty_subset _)
    · rw [isBetaOpen_iff, closure_cofinite_of_infinite hAinf, interior_univ, closure_univ]
      exact subset_univ _

private lemma isBetaClosed_cofinite_iff {α : Type*} [Infinite α]
    {F : Set (CofiniteTopology α)} :
    IsBetaClosed F ↔ F = Set.univ ∨ Fᶜ.Infinite := by
  rw [isBetaClosed_iff, isBetaOpen_cofinite_iff, compl_empty_iff]

private lemma semiPreClosure_cofinite_of_cofinite {α : Type*} [Infinite α]
    {A : Set (CofiniteTopology α)} (hfin : Aᶜ.Finite) :
    semiPreClosure A = Set.univ := by
  change betaClosure A = Set.univ
  rw [betaClosure_def]
  refine eq_univ_of_forall fun x ↦ mem_sInter.mpr fun F hF ↦ ?_
  rcases isBetaClosed_cofinite_iff.mp hF.1 with rfl | hFc_inf
  · trivial
  · exact False.elim (hFc_inf (hfin.subset (compl_subset_compl.mpr hF.2)))

private lemma isWOpen_cofinite_iff {α : Type*}
    {V : Set (CofiniteTopology α)} :
    IsWOpen V ↔ V = ∅ ∨ Vᶜ.Finite := by
  constructor
  · intro hV
    by_cases hV0 : V = ∅
    · exact Or.inl hV0
    · right
      by_contra hVc_inf
      have hVne : V.Nonempty := nonempty_iff_ne_empty.mpr hV0
      rcases hVne with ⟨x, hxV⟩
      have hsub : Vᶜ ⊆ ({x}ᶜ : Set (CofiniteTopology α)) := fun y hy hyx ↦ hy (hyx ▸ hxV)
      have hsemi : ({x}ᶜ : Set (CofiniteTopology α)) ⊆
          closure (interior ({x}ᶜ : Set (CofiniteTopology α))) :=
        isSemiOpen_iff.mp (isSemiOpen_cofinite_iff.mpr (Or.inr (by simp)))
      have hcl := (isWClosed_iff.mp (isWOpen_iff.mp hV)) ({x}ᶜ) hsub hsemi
      rw [closure_cofinite_of_infinite hVc_inf] at hcl
      exact hcl trivial rfl
  · rintro (rfl | hfin)
    · exact isOpen_empty.isWOpen
    · exact (isOpen_cofiniteTopology_iff.mpr (Or.inr hfin)).isWOpen

private lemma isDOpen_cofinite_of_cofinite {α : Type*}
    {U : Set (CofiniteTopology α)} (hfin : Uᶜ.Finite) : IsDOpen U := by
  rw [isDOpen_iff, isDClosed_iff]
  intro V hVW hUV
  rcases isWOpen_cofinite_iff.mp hVW with rfl | hVfin
  · have huniv : U = Set.univ := by
      rw [← compl_empty_iff]
      exact subset_empty_iff.mp hUV
    subst huniv
    rw [compl_univ]
    have hempty : preClosure (∅ : Set (CofiniteTopology α)) = ∅ :=
      isClosed_empty.isPreclosed.preClosure_eq
    rw [hempty]
    exact empty_subset _
  · have hVo : IsOpen V := isOpen_cofiniteTopology_iff.mpr (Or.inr hVfin)
    have hUc_closed : IsClosed Uᶜ := CofiniteTopology.isClosed_iff.mpr (Or.inr hfin)
    have hpcl : preClosure Uᶜ = Uᶜ := hUc_closed.isPreclosed.preClosure_eq
    rw [hpcl, hVo.interior_eq]
    exact hUV

private lemma isDHatClosed_cofinite_iff_of_cofinite {α : Type*} [Infinite α]
    {F : Set (CofiniteTopology α)} (hFfin : Fᶜ.Finite) :
    IsDHatClosed F ↔ F = Set.univ := by
  constructor
  · intro hFD
    have hD : IsDOpen F := isDOpen_cofinite_of_cofinite hFfin
    have hsp := isDHatClosed_iff.mp hFD F hD subset_rfl
    rw [semiPreClosure_cofinite_of_cofinite hFfin] at hsp
    exact eq_univ_of_univ_subset hsp
  · rintro rfl
    exact isDHatClosed_of_isBetaClosed isClosed_univ.isBetaClosed

private lemma dHatClosure_cofinite_of_cofinite {α : Type*} [Infinite α]
    {A : Set (CofiniteTopology α)} (hfin : Aᶜ.Finite) :
    dHatClosure A = Set.univ := by
  rw [dHatClosure_def]
  refine eq_univ_of_forall fun x ↦ mem_sInter.mpr fun F hF ↦ ?_
  have hFfin : Fᶜ.Finite := hfin.subset (compl_subset_compl.mpr hF.2)
  rw [(isDHatClosed_cofinite_iff_of_cofinite hFfin).mp hF.1]
  trivial

end Helpers

/-! ### Examples `2.7`, `2.8` (repaired), `2.11`, `2.14`, `2.15` -/

section Examples

/-- In `CofiniteTopology ℝ`, `{CofiniteTopology.of 0}ᶜ` is $\pi g$-closed and not $g$-closed. -/
theorem ex2_7_isPiGClosed_not_isGClosed_cofiniteReal :
    let _ := (inferInstance : TopologicalSpace (CofiniteTopology ℝ))
    IsPiGClosed ({CofiniteTopology.of (0 : ℝ)}ᶜ) ∧
      ¬ IsGClosed ({CofiniteTopology.of (0 : ℝ)}ᶜ) := by
  dsimp only
  let a0 : CofiniteTopology ℝ := CofiniteTopology.of (0 : ℝ)
  let a1 : CofiniteTopology ℝ := CofiniteTopology.of (1 : ℝ)
  let A : Set (CofiniteTopology ℝ) := {a0}ᶜ
  have hne01 : a1 ≠ a0 := fun h ↦ one_ne_zero (CofiniteTopology.of.injective h)
  refine ⟨isPiGClosed_iff.mpr fun U hU hAU ↦ ?_, fun hG ↦ ?_⟩
  · rcases isPiOpen_cofinite_iff.mp hU with rfl | rfl
    · exfalso
      exact hAU (show a1 ∈ A by simp [A, hne01])
    · exact subset_univ _
  · have hAopen : IsOpen A :=
      isOpen_cofiniteTopology_iff.mpr (Or.inr (by simp [A]))
    have hcl := (isGClosed_iff.mp hG) A subset_rfl hAopen
    have hAinf : A.Infinite := by
      simpa [A, Set.compl_eq_univ_sdiff] using Set.infinite_univ.sdiff (Set.finite_singleton a0)
    rw [closure_cofinite_of_infinite hAinf] at hcl
    exact hcl trivial rfl

/-- On `Fin 3` with topology `{∅, {0}, {0, 1}, univ}`, `{0, 1}` is $\pi g\widehat{D}$-closed
and not $g\widehat{D}$-closed. -/
theorem ex2_8_isPiGDHatClosed_not_isGDHatClosed_fin3 :
    let _ := topologyOfPreorder (fun x y ↦ relEx28r x y = true)
    IsPiGDHatClosed ({0, 1} : Set (Fin 3)) ∧ ¬ IsGDHatClosed ({0, 1} : Set (Fin 3)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx28r x y = true)
  let A : Finset (Fin 3) := {0, 1}
  have hcoe : (A : Set (Fin 3)) = {0, 1} := by simp [A]
  rw [← hcoe, ← isPiGDHatClosedB_eq_true_iff relEx28r_refl relEx28r_trans,
    ← isGDHatClosedB_eq_true_iff relEx28r_refl relEx28r_trans]
  decide

/-- In `CofiniteTopology ℝ`, `{CofiniteTopology.of 0}ᶜ` is $\pi g\widehat{D}$-closed and not
$g\widehat{D}$-closed. -/
theorem ex2_8_isPiGDHatClosed_not_isGDHatClosed_cofiniteReal :
    let _ := (inferInstance : TopologicalSpace (CofiniteTopology ℝ))
    IsPiGDHatClosed ({CofiniteTopology.of (0 : ℝ)}ᶜ) ∧
      ¬ IsGDHatClosed ({CofiniteTopology.of (0 : ℝ)}ᶜ) := by
  dsimp only
  let a0 : CofiniteTopology ℝ := CofiniteTopology.of (0 : ℝ)
  let a1 : CofiniteTopology ℝ := CofiniteTopology.of (1 : ℝ)
  let A : Set (CofiniteTopology ℝ) := {a0}ᶜ
  have hne01 : a1 ≠ a0 := fun h ↦ one_ne_zero (CofiniteTopology.of.injective h)
  refine ⟨isPiGDHatClosed_iff.mpr fun U hU hAU ↦ ?_, fun hGD ↦ ?_⟩
  · rcases isPiOpen_cofinite_iff.mp hU with rfl | rfl
    · exfalso
      exact hAU (show a1 ∈ A by simp [A, hne01])
    · exact subset_univ _
  · have hAopen : IsOpen A :=
      isOpen_cofiniteTopology_iff.mpr (Or.inr (by simp [A]))
    have hcl := (isGDHatClosed_iff.mp hGD) A hAopen subset_rfl
    have hAc : Aᶜ.Finite := by simp [A]
    rw [dHatClosure_cofinite_of_cofinite hAc] at hcl
    exact hcl trivial rfl

/-- On `Fin 5` with topology `{∅, {0}, {0, 1}, {2, 3}, {0, 2, 3}, {0, 1, 2, 3}, univ}`, the set
`{0, 1, 3}` is $\pi g\widehat{D}$-closed but neither closed, preclosed, $\alpha$-closed, nor
semi-closed. -/
theorem ex2_11_isPiGDHatClosed_not_classes :
    let _ := topologyOfPreorder (fun x y ↦ relEx211 x y = true)
    let A : Set (Fin 5) := {0, 1, 3}
    IsPiGDHatClosed A ∧ ¬ IsClosed A ∧ ¬ IsPreclosed A ∧ ¬ IsAlphaClosed A ∧
      ¬ IsSemiClosed A := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx211 x y = true)
  let A : Finset (Fin 5) := {0, 1, 3}
  have hcoe : (A : Set (Fin 5)) = {0, 1, 3} := by simp [A]
  have hsp : IsBetaClosed (A : Set (Fin 5)) := by
    rw [← isSemiPreClosedB_eq_true_iff relEx211_refl relEx211_trans]
    decide
  refine ⟨hcoe ▸ isPiGDHatClosed_of_isBetaClosed hsp, ?_, ?_, ?_, ?_⟩
  · rw [← hcoe, ← isClosedB_eq_true_iff (R := relEx211)]; decide
  · rw [← hcoe, ← isPreClosedB_eq_true_iff relEx211_refl relEx211_trans]; decide
  · rw [← hcoe, ← isAlphaClosedB_eq_true_iff relEx211_refl relEx211_trans]; decide
  · rw [← hcoe, ← isSemiClosedB_eq_true_iff relEx211_refl relEx211_trans]; decide

/-- On `Fin 5` with topology `{∅, {0}, {1}, {0, 1}, univ}`, `{0}` is $\pi g\widehat{D}$-closed
and not $w$-closed. -/
theorem ex2_14_isPiGDHatClosed_not_isWClosed :
    let _ := topologyOfPreorder (fun x y ↦ relEx214 x y = true)
    IsPiGDHatClosed ({0} : Set (Fin 5)) ∧ ¬ IsWClosed ({0} : Set (Fin 5)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx214 x y = true)
  let A : Finset (Fin 5) := {0}
  have hcoe : (A : Set (Fin 5)) = {0} := by simp [A]
  have hsp : IsBetaClosed (A : Set (Fin 5)) := by
    rw [← isSemiPreClosedB_eq_true_iff relEx214_refl relEx214_trans]
    decide
  refine ⟨hcoe ▸ isPiGDHatClosed_of_isBetaClosed hsp, ?_⟩
  rw [← hcoe, ← isWClosedB_eq_true_iff relEx214_refl relEx214_trans]
  decide

/-- Exact list of closed sets on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
theorem ex2_15_closed_sets (F : Finset (Fin 3)) :
    @IsClosed (Fin 3) (topologyOfPreorder (fun x y ↦ relEx215 x y = true)) F ↔
      F ∈ ({∅, {1, 2}, {0, 2}, {2}, Finset.univ} : Finset (Finset (Fin 3))) := by
  let _ := topologyOfPreorder (fun x y ↦ relEx215 x y = true)
  rw [← isClosedB_eq_true_iff (R := relEx215)]
  revert F
  decide

/-- Exact list of $g$-closed sets on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
theorem ex2_15_gClosed_sets (F : Finset (Fin 3)) :
    @IsGClosed (Fin 3) (topologyOfPreorder (fun x y ↦ relEx215 x y = true)) F ↔
      F ∈ ({∅, {2}, {0, 2}, {1, 2}, Finset.univ} : Finset (Finset (Fin 3))) := by
  let _ := topologyOfPreorder (fun x y ↦ relEx215 x y = true)
  rw [← isGClosedB_eq_true_iff relEx215_refl relEx215_trans]
  revert F
  decide

/-- Exact list of $\widehat{D}$-closed sets on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
theorem ex2_15_dHatClosed_sets (F : Finset (Fin 3)) :
    @IsDHatClosed (Fin 3) (topologyOfPreorder (fun x y ↦ relEx215 x y = true)) F ↔
      F ∈ ({∅, {0}, {1}, {2}, {0, 2}, {1, 2}, Finset.univ} :
        Finset (Finset (Fin 3))) := by
  let _ := topologyOfPreorder (fun x y ↦ relEx215 x y = true)
  rw [← isDHatClosedB_eq_true_iff relEx215_refl relEx215_trans]
  revert F
  decide

/-- Exact list of $g\widehat{D}$-closed sets on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
theorem ex2_15_gDHatClosed_sets (F : Finset (Fin 3)) :
    @IsGDHatClosed (Fin 3) (topologyOfPreorder (fun x y ↦ relEx215 x y = true)) F ↔
      F ∈ ({∅, {0}, {1}, {2}, {0, 2}, {1, 2}, Finset.univ} :
        Finset (Finset (Fin 3))) := by
  let _ := topologyOfPreorder (fun x y ↦ relEx215 x y = true)
  rw [← isGDHatClosedB_eq_true_iff relEx215_refl relEx215_trans]
  revert F
  decide

/-- Exact list of $\pi g\widehat{D}$-closed sets on `Fin 3` with opens
`{∅, {0}, {1}, {0, 1}, univ}`. -/
theorem ex2_15_piGDHatClosed_sets (F : Finset (Fin 3)) :
    @IsPiGDHatClosed (Fin 3) (topologyOfPreorder (fun x y ↦ relEx215 x y = true)) F ↔
      F ∈ ({∅, {0}, {1}, {2}, {0, 2}, {1, 2}, Finset.univ} :
        Finset (Finset (Fin 3))) := by
  let _ := topologyOfPreorder (fun x y ↦ relEx215 x y = true)
  rw [← isPiGDHatClosedB_eq_true_iff relEx215_refl relEx215_trans]
  revert F
  decide

end Examples

/-! ### Strictness witnesses for all twelve arrows of the closed-set hierarchy -/

section Remark2_6Strictness

/-- A space admitting a $g$-closed set that is not closed. -/
theorem exists_not_isClosed_isGClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsGClosed A ∧ ¬ IsClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Indisc x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({0} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isGClosedB_eq_true_iff relFin2Indisc_refl relFin2Indisc_trans]; decide
  · rw [← isClosedB_eq_true_iff (R := relFin2Indisc)]; decide

/-- A space admitting a $\pi g$-closed set that is not $g$-closed. -/
theorem exists_not_isGClosed_isPiGClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsPiGClosed A ∧ ¬ IsGClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Sierp x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({1} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isPiGClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide
  · rw [← isGClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide

/-- A space admitting an $\alpha$-closed set that is not closed. -/
theorem exists_not_isClosed_isAlphaClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsAlphaClosed A ∧ ¬ IsClosed A := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Chain x y = true)
  let _ := τ
  refine ⟨Fin 3, τ, (({1} : Finset (Fin 3)) : Set (Fin 3)), ?_, ?_⟩
  · rw [← isAlphaClosedB_eq_true_iff relFin3Chain_refl relFin3Chain_trans]; decide
  · rw [← isClosedB_eq_true_iff (R := relFin3Chain)]; decide

/-- A space admitting an $\alpha g$-closed set that is not $g$-closed. -/
theorem exists_not_isGClosed_isAlphaGClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsAlphaGClosed A ∧ ¬ IsGClosed A := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Chain x y = true)
  let _ := τ
  refine ⟨Fin 3, τ, (({1} : Finset (Fin 3)) : Set (Fin 3)), ?_, ?_⟩
  · rw [← isAlphaGClosedB_eq_true_iff relFin3Chain_refl relFin3Chain_trans]; decide
  · rw [← isGClosedB_eq_true_iff relFin3Chain_refl relFin3Chain_trans]; decide

/-- A space admitting a $\pi g\alpha$-closed set that is not $\pi g$-closed. -/
theorem exists_not_isPiGClosed_isPiGAlphaClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsPiGAlphaClosed A ∧ ¬ IsPiGClosed A := by
  let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relFin4Pig x y = true)
  let _ := τ
  refine ⟨Fin 4, τ, (({1} : Finset (Fin 4)) : Set (Fin 4)), ?_, ?_⟩
  · rw [← isPiGAlphaClosedB_eq_true_iff relFin4Pig_refl relFin4Pig_trans]; decide
  · rw [← isPiGClosedB_eq_true_iff relFin4Pig_refl relFin4Pig_trans]; decide

/-- A space admitting an $\alpha g$-closed set that is not $\alpha$-closed. -/
theorem exists_not_isAlphaClosed_isAlphaGClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsAlphaGClosed A ∧ ¬ IsAlphaClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Indisc x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({0} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isAlphaGClosedB_eq_true_iff relFin2Indisc_refl relFin2Indisc_trans]; decide
  · rw [← isAlphaClosedB_eq_true_iff relFin2Indisc_refl relFin2Indisc_trans]; decide

/-- A space admitting a $\pi g\alpha$-closed set that is not $\alpha g$-closed. -/
theorem exists_not_isAlphaGClosed_isPiGAlphaClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsPiGAlphaClosed A ∧ ¬ IsAlphaGClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Sierp x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({1} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isPiGAlphaClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide
  · rw [← isAlphaGClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide

/-- A space admitting a $\widehat{D}$-closed set that is not $\alpha$-closed. -/
theorem exists_not_isAlphaClosed_isDHatClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsDHatClosed A ∧ ¬ IsAlphaClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Indisc x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({0} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isDHatClosedB_eq_true_iff relFin2Indisc_refl relFin2Indisc_trans]; decide
  · rw [← isAlphaClosedB_eq_true_iff relFin2Indisc_refl relFin2Indisc_trans]; decide

/-- A space admitting a $g\widehat{D}$-closed set that is not $\alpha g$-closed. -/
theorem exists_not_isAlphaGClosed_isGDHatClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsGDHatClosed A ∧ ¬ IsAlphaGClosed A := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Top0 x y = true)
  let _ := τ
  refine ⟨Fin 3, τ, (({1} : Finset (Fin 3)) : Set (Fin 3)), ?_, ?_⟩
  · rw [← isGDHatClosedB_eq_true_iff relFin3Top0_refl relFin3Top0_trans]; decide
  · rw [← isAlphaGClosedB_eq_true_iff relFin3Top0_refl relFin3Top0_trans]; decide

/-- A space admitting a $\pi g\widehat{D}$-closed set that is not $\pi g\alpha$-closed. -/
theorem exists_not_isPiGAlphaClosed_isPiGDHatClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsPiGDHatClosed A ∧ ¬ IsPiGAlphaClosed A := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Top0 x y = true)
  let _ := τ
  refine ⟨Fin 3, τ, (({1} : Finset (Fin 3)) : Set (Fin 3)), ?_, ?_⟩
  · rw [← isPiGDHatClosedB_eq_true_iff relFin3Top0_refl relFin3Top0_trans]; decide
  · rw [← isPiGAlphaClosedB_eq_true_iff relFin3Top0_refl relFin3Top0_trans]; decide

/-- A space admitting a $g\widehat{D}$-closed set that is not $\widehat{D}$-closed. -/
theorem exists_not_isDHatClosed_isGDHatClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X), IsGDHatClosed A ∧ ¬ IsDHatClosed A := by
  let τ : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relFin3Chain x y = true)
  let _ := τ
  refine ⟨Fin 3, τ, (({0, 2} : Finset (Fin 3)) : Set (Fin 3)), ?_, ?_⟩
  · rw [← isGDHatClosedB_eq_true_iff relFin3Chain_refl relFin3Chain_trans]; decide
  · rw [← isDHatClosedB_eq_true_iff relFin3Chain_refl relFin3Chain_trans]; decide

/-- A space admitting a $\pi g\widehat{D}$-closed set that is not $g\widehat{D}$-closed. -/
theorem exists_not_isGDHatClosed_isPiGDHatClosed :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Set X),
      IsPiGDHatClosed A ∧ ¬ IsGDHatClosed A := by
  let τ : TopologicalSpace (Fin 2) := topologyOfPreorder (fun x y ↦ relFin2Sierp x y = true)
  let _ := τ
  refine ⟨Fin 2, τ, (({1} : Finset (Fin 2)) : Set (Fin 2)), ?_, ?_⟩
  · rw [← isPiGDHatClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide
  · rw [← isGDHatClosedB_eq_true_iff relFin2Sierp_refl relFin2Sierp_trans]; decide

end Remark2_6Strictness

end Papers.arxiv_2506_08431
