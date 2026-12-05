module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seomgeun Shim, "Impartial Avoidance Games
   on Convex Geometries", arXiv:2512.06267, https://arxiv.org/abs/2512.06267v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06267.StructureTheory

/-!
# Avoidance Games Whose Winning Sets Consist of Extreme Points

Formalizes Section 4 of Seomgeun Shim, *"Impartial Avoidance Games on Convex Geometries"*
(`arXiv:2512.06267v1`), characterizing the Nim-numbers and spectrum of avoidance games whose
target sets lie inside the extreme points of the ground set.

## Main declarations

- `prop18_avoidanceNim_hullExt_and_convexityHull`: Nim-number invariance under replacing `W` by
  `Set.hullExt C W` or `Set.convexityHull C W` in a finite accessible convex geometry.
- `prop20_maxNonGenSets_of_subset_hullExt`: Characterization of `maxNonGenSets C W` when
  `W ⊆ Set.hullExt C Set.univ`.
- `cor21_intersectionSubsets_of_subset_hullExt` and `cor21_counterexample_empty_subset`:
  Characterization of `intersectionSubsets C W` as `{Set.univ \ V | V ⊆ W ∧ V.Nonempty}`, with
  a counterexample on `Fin 1` showing why `V.Nonempty` is essential.
- `deficiency`, `classType_of_mem_intersectionSubsets_subset_hullExt`, and
  `prop23_avoidanceNim_of_subset_hullExt`: Deficiency, exact structure-class types, and Nim-number
  evaluation `if pty Set.univ = 0 then 1 else 0` when `W.Nonempty` and `W ⊆ Set.hullExt C univ`.
- `prop19_avoidanceNim_eq_hullExt_univ`: Special case `W = Set.hullExt C Set.univ`.
- `cor24_avoidanceNim_spectrum`, `prop25_cartSum_spectrum`, and `prop25_iterCartSum_spectrum`:
  Determination of the Nim-number spectrum `{0, 1}` for single games, two-game `cartSum` sums,
  and arbitrary nonempty finite iterated `cartSum` sums.

## Source correspondence

Corresponds to Section 4 (Propositions 18, 19, 20, 23, 25, Corollaries 21, 24, Definition 22)
of `main.tex` (`arXiv:2512.06267v1`).

## Formalization Notes

- Corollary 21 in `arXiv:2512.06267v1` omits the nonemptiness condition `V.Nonempty` in
  `{S \ V | V ⊆ W}`: since `S = S \ ∅` is generating (`W ⊆ τ(S) = S`) whereas every element of
  `ℐ` is non-generating, `S \ ∅ ∉ ℐ` (witnessed by `cor21_counterexample_empty_subset` on
  `Fin 1`, `C = {∅, Set.univ}`, `W = Set.univ`).
- In the prose proof of Proposition 23 in `arXiv:2512.06267v1`, the displayed `type(X_I)`
  formulas swap parity/Nimber entries inconsistently with the preceding figures and Lemma 17;
  `classType_of_mem_intersectionSubsets_subset_hullExt` proves the corrected `type(X_I)` values.
-/

public section

namespace Papers.arxiv_2512_06267

open Set

section ExtremeInvariance

variable {α : Type*}

/-- Replacing the target set `W` by `Set.hullExt C W` or `Set.convexityHull C W` preserves
`Set.avoidanceNim` in any finite accessible convex geometry. -/
theorem prop18_avoidanceNim_hullExt_and_convexityHull [Finite α] {C : Set (Set α)}
    (hC : IsAccessibleConvexGeometry C) (W : Set α) :
    avoidanceNim C W = avoidanceNim C (hullExt C W) ∧
      avoidanceNim C W = avoidanceNim C (convexityHull C W) := by
  have hiff : ∀ {W₁ W₂ : Set α}, convexityHull C W₁ = convexityHull C W₂ →
      avoidanceNim C W₁ = avoidanceNim C W₂ := fun hW ↦
    avoidanceNim_eq_of_hull_subset_iff fun P ↦
      ⟨fun h1 ↦ (subset_convexityHull C _).trans
        (hW ▸ convexityHull_min h1 (hC.convexityHull_mem P)),
       fun h2 ↦ (subset_convexityHull C _).trans
         (hW.symm ▸ convexityHull_min h2 (hC.convexityHull_mem P))⟩
  exact ⟨hiff (hC.convexityHull_hullExt W).symm, hiff (hC.convexityHull_idem W).symm⟩

end ExtremeInvariance

section ExtremeStructure

variable {α : Type*}

-- Proposition 20 (`main.tex:415-423`)
/-- When `W ⊆ Set.hullExt C Set.univ`, the maximally non-generating subsets for `(C, W)` are
precisely the complements `Set.univ \ {v}` for `v ∈ W`. -/
theorem prop20_maxNonGenSets_of_subset_hullExt {C : Set (Set α)} {W : Set α}
    (hW : W ⊆ hullExt C Set.univ) :
    maxNonGenSets C W = {Set.univ \ {v} | v ∈ W} := by
  ext M
  simp only [mem_maxNonGenSets_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hMng, hMmax⟩ ↦ ?_, ?_⟩
  · have hv : ∃ v ∈ W, v ∉ M := by
      rw [isNonGenerating_iff] at hMng
      by_contra hnone
      push Not at hnone
      exact hMng (Subset.trans hnone (subset_convexityHull C M))
    rcases hv with ⟨v, hvW, hvM⟩
    refine ⟨v, hvW, ?_⟩
    have hsub : M ⊆ Set.univ \ {v} := fun x hx ↦ ⟨mem_univ x, fun hxv ↦ hvM (hxv ▸ hx)⟩
    by_contra hne
    have hgen := hMmax (Set.univ \ {v}) (ssubset_of_subset_of_ne hsub fun h ↦ hne h.symm)
    rw [isGenerating_iff] at hgen
    exact (mem_hullExt_iff.mp (hW hvW)).2 (hgen hvW)
  · rintro ⟨v, hvW, rfl⟩
    refine ⟨?_, fun N hMN ↦ ?_⟩
    · rw [isNonGenerating_iff]
      intro hsub
      exact (mem_hullExt_iff.mp (hW hvW)).2 (hsub hvW)
    · obtain ⟨x, hxN, hxM⟩ := exists_of_ssubset hMN
      have hxv : x = v := by
        by_contra hne
        exact hxM ⟨mem_univ x, hne⟩
      have hNuniv : N = Set.univ := by
        ext y
        simp only [mem_univ, iff_true]
        by_cases hy : y = v
        · exact hy ▸ hxv ▸ hxN
        · exact hMN.subset ⟨mem_univ y, hy⟩
      rw [isGenerating_iff, hNuniv, convexityHull_univ]
      exact subset_univ W

-- Corollary 21 (`main.tex:425-427`, erratum repaired)
/-- When `W ⊆ Set.hullExt C Set.univ`, the intersection subsets `intersectionSubsets C W` are
precisely the complements `Set.univ \ V` for nonempty `V ⊆ W`. -/
theorem cor21_intersectionSubsets_of_subset_hullExt {C : Set (Set α)} {W : Set α}
    (hW : W ⊆ hullExt C Set.univ) :
    intersectionSubsets C W = {Set.univ \ V | (V : Set α) (_ : V ⊆ W) (_ : V.Nonempty)} := by
  ext I
  rw [mem_intersectionSubsets_iff, prop20_maxNonGenSets_of_subset_hullExt hW]
  simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒩, ⟨M₀, hM₀⟩, h𝒩, rfl⟩
    obtain ⟨v₀, hv₀W, rfl⟩ := h𝒩 hM₀
    refine ⟨{v ∈ W | Set.univ \ {v} ∈ 𝒩}, fun _ hv ↦ hv.1, ⟨v₀, hv₀W, hM₀⟩, ?_⟩
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, not_and, mem_sInter]
    refine ⟨fun hx M hM ↦ ?_, fun hx hvW hv𝒩 ↦ ?_⟩
    · obtain ⟨v, hvW, rfl⟩ := h𝒩 hM
      exact ⟨mem_univ x, fun hxv ↦ hx (hxv ▸ hvW) (hxv ▸ hM)⟩
    · have hmem := hx _ hv𝒩
      rw [mem_sdiff] at hmem
      exact hmem.2 rfl
  · rintro ⟨V, hVW, ⟨v₀, hv₀V⟩, rfl⟩
    refine ⟨{Set.univ \ {v} | v ∈ V}, ⟨Set.univ \ {v₀}, v₀, hv₀V, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨v, hvV, rfl⟩
      exact ⟨v, hVW hvV, rfl⟩
    · ext x
      simp only [mem_sdiff, mem_univ, true_and, mem_sInter, mem_ofPred_eq]
      refine ⟨fun hx M hM ↦ ?_, fun hx hxV ↦ ?_⟩
      · rcases hM with ⟨v, hvV, rfl⟩
        exact ⟨mem_univ x, fun hxv ↦ hx (hxv ▸ hvV)⟩
      · exact (hx _ ⟨x, hxV, rfl⟩).2 rfl

/-- Counterexample showing that `V.Nonempty` cannot be omitted in
`cor21_intersectionSubsets_of_subset_hullExt`: on `Fin 1` with `C = {∅, Set.univ}` and
`W = Set.univ`, the accessible convex geometry satisfies `W ⊆ Set.hullExt C Set.univ`, yet
`Set.univ \ ∅ ∉ intersectionSubsets C W`. -/
theorem cor21_counterexample_empty_subset :
    let C : Set (Set (Fin 1)) := {∅, Set.univ}
    let W : Set (Fin 1) := Set.univ
    IsAccessibleConvexGeometry C ∧ W.Nonempty ∧ W ⊆ hullExt C Set.univ ∧
      Set.univ \ (∅ : Set (Fin 1)) ∈ {Set.univ \ V | V ⊆ W} ∧
      Set.univ \ (∅ : Set (Fin 1)) ∉ intersectionSubsets C W ∧
      intersectionSubsets C W ≠ {Set.univ \ V | V ⊆ W} := by
  intro C W
  have hC : IsAccessibleConvexGeometry C := by
    refine isAccessibleConvexGeometry_of_finite (Or.inr rfl) (fun S T hS hT ↦ ?_)
      (fun K hK hKne ↦ ?_)
    · rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> simp [C]
    · rcases hK with rfl | rfl
      · refine ⟨0, by simp, Or.inr ?_⟩
        ext i
        fin_cases i
        simp
      · exact absurd rfl hKne
  have hWne : W.Nonempty := ⟨0, mem_univ 0⟩
  have hWsub : W ⊆ hullExt C Set.univ := fun x _ ↦ by
    have hdiff : Set.univ \ ({x} : Set (Fin 1)) = ∅ := by
      ext i
      fin_cases i
      fin_cases x
      simp
    refine mem_hullExt_iff.mpr ⟨mem_univ x, ?_⟩
    rw [hdiff, convexityHull_eq_self (Or.inl rfl : (∅ : Set (Fin 1)) ∈ C)]
    simp
  have hmem : Set.univ \ (∅ : Set (Fin 1)) ∈ {Set.univ \ V | V ⊆ W} :=
    ⟨∅, empty_subset W, rfl⟩
  have hnot : Set.univ \ (∅ : Set (Fin 1)) ∉ intersectionSubsets C W := by
    intro hI
    have hng := IsNonGenerating.of_mem_intersectionSubsets hI
    rw [isNonGenerating_iff, sdiff_empty, convexityHull_univ] at hng
    exact hng (subset_univ W)
  exact ⟨hC, hWne, hWsub, hmem, hnot, fun hEq ↦ hnot (hEq ▸ hmem)⟩

end ExtremeStructure

section DeficiencyAndTypeCalculus

variable {α : Type*}

-- Definition 22 (`main.tex:431-433`)
/-- Deficiency `|Set.univ \ I|` of a subset `I : Set α`. -/
noncomputable def deficiency (I : Set α) : ℕ := (Set.univ \ I).ncard

/-- Definitional equality for `deficiency`. -/
theorem deficiency_def (I : Set α) : deficiency I = (Set.univ \ I).ncard := by rfl

/-- The deficiency of `Set.univ \ V` equals `V.ncard`. -/
theorem deficiency_univ_sdiff (V : Set α) : deficiency (Set.univ \ V) = V.ncard := by
  rw [deficiency_def]
  have h : Set.univ \ (Set.univ \ V) = V := by
    ext x
    simp
  rw [h]

private lemma pty_eq_of_deficiency [Finite α] (I : Set α) :
    pty I =
      if pty (Set.univ : Set α) = 0 then
        if deficiency I % 2 = 0 then 0 else 1
      else
        if deficiency I % 2 = 0 then 1 else 0 := by
  have hsum : (Set.univ \ I).ncard + I.ncard = (Set.univ : Set α).ncard := by
    rw [← Set.ncard_union_eq
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_sdiff] at h1; exact h1.2 h2)
      (Set.toFinite _) (Set.toFinite _)]
    congr 1
    ext x
    simp
  rw [← deficiency_def] at hsum
  rw [pty_def, pty_def]
  split_ifs <;> omega

private lemma deficiency_pos_of_mem_intersectionSubsets {C : Set (Set α)} {W I : Set α}
    [Finite α] (hW : W ⊆ hullExt C Set.univ) (hI : I ∈ intersectionSubsets C W) :
    1 ≤ deficiency I := by
  rw [cor21_intersectionSubsets_of_subset_hullExt hW] at hI
  rcases hI with ⟨V, _, hVne, rfl⟩
  rw [deficiency_univ_sdiff]
  exact Set.ncard_pos (Set.toFinite V) |>.mpr hVne

private lemma classOptions_eq_empty_of_deficiency_eq_one {C : Set (Set α)}
    {W I : Set α} (hW : W ⊆ hullExt C Set.univ) (hI : I ∈ intersectionSubsets C W)
    (h1 : deficiency I = 1) : classOptions C W I = ∅ := by
  rw [cor21_intersectionSubsets_of_subset_hullExt hW] at hI
  rcases hI with ⟨V, hVW, _, rfl⟩
  rw [deficiency_univ_sdiff, Set.ncard_eq_one] at h1
  rcases h1 with ⟨v, rfl⟩
  have hM : Set.univ \ {v} ∈ maxNonGenSets C W := by
    rw [prop20_maxNonGenSets_of_subset_hullExt hW]
    exact ⟨v, hVW (mem_singleton v), rfl⟩
  exact classOptions_eq_empty_of_mem_maxNonGenSets hM

private lemma insert_sdiff_univ_eq {V : Set α} {x : α} (hx : x ∈ V) :
    insert x (Set.univ \ V) = Set.univ \ (V \ {x}) := by
  ext y
  simp only [mem_insert_iff, mem_sdiff, mem_univ, true_and, mem_singleton_iff]
  by_cases hy : y = x
  · subst hy
    simp [hx]
  · simp [hy]

private lemma classOptions_mem_of_deficiency_ge_two [Finite α] {C : Set (Set α)} {W I : Set α}
    (hW : W ⊆ hullExt C Set.univ) (hI : I ∈ intersectionSubsets C W) (h2 : 2 ≤ deficiency I) :
    (classOptions C W I).Nonempty ∧
      ∀ J ∈ classOptions C W I,
        J ∈ intersectionSubsets C W ∧ deficiency J = deficiency I - 1 := by
  have hI' := hI
  rw [cor21_intersectionSubsets_of_subset_hullExt hW] at hI'
  rcases hI' with ⟨V, hVW, hVne, rfl⟩
  rw [deficiency_univ_sdiff] at h2
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxV⟩ := hVne
    have hVdiff_ne : (V \ {x}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hxV]
      omega
    have hJ : Set.univ \ (V \ {x}) ∈ intersectionSubsets C W := by
      rw [cor21_intersectionSubsets_of_subset_hullExt hW]
      exact ⟨V \ {x}, sdiff_subset.trans hVW, hVdiff_ne, rfl⟩
    refine ⟨Set.univ \ (V \ {x}), mem_classOptions_iff.mpr
      ⟨hJ, fun hEq ↦ ?_, x, fun hxI ↦ hxI.2 hxV, ?_, ?_⟩⟩
    · have hx : x ∈ Set.univ \ (V \ {x}) := ⟨mem_univ x, fun h ↦ h.2 rfl⟩
      rw [hEq] at hx
      exact hx.2 hxV
    · rw [insert_sdiff_univ_eq hxV]
      exact IsNonGenerating.of_mem_intersectionSubsets hJ
    · rw [insert_sdiff_univ_eq hxV, ceiling_idem_of_mem hJ]
  · intro J hJ
    rcases mem_classOptions_iff.mp hJ with ⟨hJi, _, x, hxI, hxng, rfl⟩
    have hxV : x ∈ V := by
      by_contra hxV
      exact hxI ⟨mem_univ x, hxV⟩
    have hVdiff_ne : (V \ {x}).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      have huniv : insert x (Set.univ \ V) = Set.univ := by
        rw [insert_sdiff_univ_eq hxV, hE, sdiff_empty]
      rw [isNonGenerating_iff, huniv, convexityHull_univ] at hxng
      exact hxng (subset_univ W)
    have hins : insert x (Set.univ \ V) ∈ intersectionSubsets C W := by
      rw [insert_sdiff_univ_eq hxV, cor21_intersectionSubsets_of_subset_hullExt hW]
      exact ⟨V \ {x}, sdiff_subset.trans hVW, hVdiff_ne, rfl⟩
    refine ⟨hJi, ?_⟩
    rw [ceiling_idem_of_mem hins, insert_sdiff_univ_eq hxV, deficiency_univ_sdiff,
      deficiency_univ_sdiff, Set.ncard_sdiff_singleton_of_mem hxV]

/-- Values of `classNimZero` and `classNimOne` on every `I ∈ intersectionSubsets C W` when
`W ⊆ Set.hullExt C Set.univ`. -/
theorem classNim_of_mem_intersectionSubsets_subset_hullExt [Finite α] {C : Set (Set α)}
    {W I : Set α} (hW : W ⊆ hullExt C Set.univ) (hI : I ∈ intersectionSubsets C W) :
    classNimZero C W I = (if pty (Set.univ : Set α) = 0 then 1 else 0) ∧
      classNimOne C W I = (if pty (Set.univ : Set α) = 0 then 0 else 1) := by
  suffices h : ∀ n : ℕ, ∀ I ∈ intersectionSubsets C W, deficiency I = n →
      classNimZero C W I = (if pty (Set.univ : Set α) = 0 then 1 else 0) ∧
        classNimOne C W I = (if pty (Set.univ : Set α) = 0 then 0 else 1) from
    h (deficiency I) I hI rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hI hn
    have hpos : 1 ≤ deficiency I := deficiency_pos_of_mem_intersectionSubsets hW hI
    rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
    · have hterm := lem17_terminal_classType
        (classOptions_eq_empty_of_deficiency_eq_one hW hI h1.symm)
      have hpty := pty_eq_of_deficiency I
      have hmod : (1 : ℕ) % 2 = 1 := by decide
      rw [← h1, hmod] at hpty
      rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu
      · have hp : pty I = 1 := by simpa only [hu, ↓reduceIte, one_ne_zero] using hpty
        simp only [hp, one_ne_zero, ↓reduceIte, classType_def, Prod.mk.injEq] at hterm
        simp only [hu, ↓reduceIte]
        exact hterm.2
      · have hp : pty I = 0 := by simpa only [hu, one_ne_zero, ↓reduceIte] using hpty
        simp only [hp, ↓reduceIte, classType_def, Prod.mk.injEq] at hterm
        simp only [hu, one_ne_zero, ↓reduceIte]
        exact hterm.2
    · obtain ⟨⟨J₀, hJ₀⟩, hopt_mem⟩ := classOptions_mem_of_deficiency_ge_two hW hI hgt1
      have hOpt : ∀ J ∈ classOptions C W I,
          classNimZero C W J = (if pty (Set.univ : Set α) = 0 then 1 else 0) ∧
            classNimOne C W J = (if pty (Set.univ : Set α) = 0 then 0 else 1) := by
        intro J hJ
        obtain ⟨hJi, hJdef⟩ := hopt_mem J hJ
        exact ih (deficiency J) (by omega) J hJi rfl
      have him0 : classNimZero C W '' classOptions C W I =
          {if pty (Set.univ : Set α) = 0 then 1 else 0} := by
        ext m
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨J, hJ, hJm⟩ ↦ hJm ▸ (hOpt J hJ).1, fun hm ↦ ⟨J₀, hJ₀, hm ▸ (hOpt J₀ hJ₀).1⟩⟩
      have him1 : classNimOne C W '' classOptions C W I =
          {if pty (Set.univ : Set α) = 0 then 0 else 1} := by
        ext m
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨J, hJ, hJm⟩ ↦ hJm ▸ (hOpt J hJ).2, fun hm ↦ ⟨J₀, hJ₀, hm ▸ (hOpt J₀ hJ₀).2⟩⟩
      rcases pty_eq_zero_or_one I with hp | hp
      · obtain ⟨hz, ho⟩ := (thm15_type_recursion C W I).1 hp
        have hz' : classNimZero C W I = if pty (Set.univ : Set α) = 0 then 1 else 0 := by
          rw [hz]
          rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu <;>
            simp only [him1, hu, ↓reduceIte, one_ne_zero]
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
        have ho' : classNimOne C W I = if pty (Set.univ : Set α) = 0 then 0 else 1 := by
          rw [ho, hz']
          rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu <;>
            simp only [him0, hu, ↓reduceIte, one_ne_zero, union_self]
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
        exact ⟨hz', ho'⟩
      · obtain ⟨ho, hz⟩ := (thm15_type_recursion C W I).2 hp
        have ho' : classNimOne C W I = if pty (Set.univ : Set α) = 0 then 0 else 1 := by
          rw [ho]
          rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu <;>
            simp only [him0, hu, ↓reduceIte, one_ne_zero]
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
        have hz' : classNimZero C W I = if pty (Set.univ : Set α) = 0 then 1 else 0 := by
          rw [hz, ho']
          rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu <;>
            simp only [him1, hu, ↓reduceIte, one_ne_zero, union_self]
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]⟩
          · exact Nat.mex_eq_iff.mpr ⟨by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
        exact ⟨hz', ho'⟩

/-- Exact structure-class type `(pty I, classNimZero C W I, classNimOne C W I)` for
`I ∈ intersectionSubsets C W` when `W ⊆ Set.hullExt C Set.univ`. -/
theorem classType_of_mem_intersectionSubsets_subset_hullExt [Finite α] {C : Set (Set α)}
    {W I : Set α} (hW : W ⊆ hullExt C Set.univ) (hI : I ∈ intersectionSubsets C W) :
    classType C W I =
      if pty (Set.univ : Set α) = 0 then
        if deficiency I % 2 = 0 then (0, 1, 0) else (1, 1, 0)
      else
        if deficiency I % 2 = 0 then (1, 0, 1) else (0, 0, 1) := by
  obtain ⟨hz, ho⟩ := classNim_of_mem_intersectionSubsets_subset_hullExt hW hI
  have hpty := pty_eq_of_deficiency I
  rw [classType_def, hz, ho, hpty]
  rcases pty_eq_zero_or_one (Set.univ : Set α) with hu | hu <;> simp [hu] <;>
    split_ifs <;> rfl

-- Proposition 23 (`main.tex:435-514`)
/-- When `W` is nonempty and `W ⊆ Set.hullExt C Set.univ`, `Set.avoidanceNim C W` equals `1` if
`pty Set.univ = 0` and `0` otherwise. -/
theorem prop23_avoidanceNim_of_subset_hullExt [Finite α] {C : Set (Set α)} {W : Set α}
    (hWne : W.Nonempty) (hW : W ⊆ hullExt C Set.univ) :
    avoidanceNim C W = if pty (Set.univ : Set α) = 0 then 1 else 0 := by
  obtain ⟨v, hvW⟩ := hWne
  have h0 : IsNonGenerating C W ∅ := by
    rw [isNonGenerating_iff]
    intro hsub
    have hvext := (mem_hullExt_iff.mp (hW hvW)).2
    exact hvext (convexityHull_mono (empty_subset _) (hsub hvW))
  have hMne : (maxNonGenSets C W).Nonempty := by
    refine ⟨Set.univ \ {v}, ?_⟩
    rw [prop20_maxNonGenSets_of_subset_hullExt hW]
    exact ⟨v, hvW, rfl⟩
  have hΦ : frattiniSubset C W ∈ intersectionSubsets C W :=
    frattiniSubset_mem_intersectionSubsets hMne
  rw [avoidanceNim_eq_classNimZero_frattini h0]
  exact (classNim_of_mem_intersectionSubsets_subset_hullExt hW hΦ).1

-- Proposition 19 (`main.tex:368-411`)
/-- When `W = Set.hullExt C Set.univ` and `W` is nonempty, `Set.avoidanceNim C W` equals `1` if
`pty Set.univ = 0` and `0` otherwise. -/
theorem prop19_avoidanceNim_eq_hullExt_univ [Finite α] {C : Set (Set α)} {W : Set α}
    (hW : W = hullExt C Set.univ) (hWne : W.Nonempty) :
    avoidanceNim C W = if pty (Set.univ : Set α) = 0 then 1 else 0 :=
  prop23_avoidanceNim_of_subset_hullExt hWne hW.subset

end DeficiencyAndTypeCalculus

section SpectrumAndDisjunctiveSums

universe u v

/-- Any finite avoidance game with `W.Nonempty` and `convexityHull C W ⊆ hullExt C Set.univ`
has Nim-number in `{0, 1}`. -/
theorem avoidanceNim_mem_zero_one_of_convexityHull_subset_hullExt {α : Type*} [Finite α]
    {C : Set (Set α)} {W : Set α} (hWne : W.Nonempty)
    (hW : convexityHull C W ⊆ hullExt C Set.univ) :
    avoidanceNim C W ∈ ({0, 1} : Set ℕ) := by
  rw [prop23_avoidanceNim_of_subset_hullExt hWne ((subset_convexityHull C W).trans hW)]
  split_ifs <;> simp

private lemma isAccessibleConvexGeometry_univ (α : Type*) :
    IsAccessibleConvexGeometry (Set.univ : Set (Set α)) := by
  rw [isAccessibleConvexGeometry_iff]
  refine ⟨mem_univ _, fun _ _ _ ↦ mem_univ _, fun K _ hKne ↦ ?_⟩
  obtain ⟨a, _, haK⟩ := Set.sdiff_nonempty.mpr fun h ↦ hKne (Subset.antisymm (subset_univ _) h)
  exact ⟨a, haK, mem_univ _⟩

private lemma exists_extreme_avoidanceNim_of_parity (m : ℕ) :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsAccessibleConvexGeometry C ∧ W.Nonempty ∧
        convexityHull C W ⊆ hullExt C Set.univ ∧
        avoidanceNim C W = if (m + 1) % 2 = 0 then 1 else 0 := by
  have hW : (Set.univ : Set (ULift.{u} (Fin (m + 1)))) ⊆
      hullExt (Set.univ : Set (Set (ULift.{u} (Fin (m + 1))))) Set.univ := by
    intro x _
    refine mem_hullExt_iff.mpr ⟨mem_univ x, ?_⟩
    rw [convexityHull_eq_self (mem_univ _)]
    exact fun h ↦ h.2 rfl
  refine ⟨ULift.{u} (Fin (m + 1)), inferInstance, Set.univ, Set.univ,
    isAccessibleConvexGeometry_univ _, ⟨ULift.up 0, mem_univ _⟩, ?_, ?_⟩
  · rw [convexityHull_eq_self (mem_univ _)]
    exact hW
  · rw [prop23_avoidanceNim_of_subset_hullExt ⟨ULift.up 0, mem_univ _⟩ hW, pty_def,
      Set.ncard_univ, Nat.card_ulift, Nat.card_fin]

-- Corollary 24 (`main.tex:515-517`)
/-- The spectrum of Nim-numbers of finite accessible convex geometry avoidance games with
`W.Nonempty` and `Set.convexityHull C W ⊆ Set.hullExt C Set.univ` is `{0, 1}`. -/
theorem cor24_avoidanceNim_spectrum :
    {k : ℕ | ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsAccessibleConvexGeometry C ∧ W.Nonempty ∧
        convexityHull C W ⊆ hullExt C Set.univ ∧ avoidanceNim C W = k} = {0, 1} := by
  ext k
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, _, C, W, _, hWne, hW, rfl⟩
    exact avoidanceNim_mem_zero_one_of_convexityHull_subset_hullExt hWne hW
  · rintro (rfl | rfl)
    · obtain ⟨α, hfin, C, W, hC, hWne, hW, heq⟩ := exists_extreme_avoidanceNim_of_parity.{u} 0
      exact ⟨α, hfin, C, W, hC, hWne, hW, by simpa using heq⟩
    · obtain ⟨α, hfin, C, W, hC, hWne, hW, heq⟩ := exists_extreme_avoidanceNim_of_parity.{u} 1
      exact ⟨α, hfin, C, W, hC, hWne, hW, by simpa using heq⟩

private lemma xor_mem_zero_one {a b : ℕ} (ha : a ∈ ({0, 1} : Set ℕ)) (hb : b ∈ ({0, 1} : Set ℕ)) :
    a ^^^ b ∈ ({0, 1} : Set ℕ) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

-- Proposition 25 (`main.tex:519-524`), two-game `cartSum`
/-- The disjunctive sum (`Digraph.cartSum`) of two finite avoidance games satisfying
`Wᵢ.Nonempty` and `Set.convexityHull Cᵢ Wᵢ ⊆ Set.hullExt Cᵢ Set.univ` has Nim-number in
`{0, 1}`. -/
theorem prop25_cartSum_mem_zero_one {α : Type u} {β : Type v} [Finite α] [Finite β]
    {C₁ : Set (Set α)} {W₁ : Set α} {C₂ : Set (Set β)} {W₂ : Set β}
    (hW₁ne : W₁.Nonempty) (hW₁ : convexityHull C₁ W₁ ⊆ hullExt C₁ Set.univ)
    (hW₂ne : W₂.Nonempty) (hW₂ : convexityHull C₂ W₂ ⊆ hullExt C₂ Set.univ) :
    ((avoidanceDigraph C₁ W₁).cartSum (avoidanceDigraph C₂ W₂)).grundy
        (Digraph.cartSum_wellFounded_flip (wellFounded_flip_avoidanceDigraph C₁ W₁)
          (wellFounded_flip_avoidanceDigraph C₂ W₂))
        ((isOutLocallyFinite_avoidanceDigraph C₁ W₁).cartSum
          (isOutLocallyFinite_avoidanceDigraph C₂ W₂)) (∅, ∅) ∈ ({0, 1} : Set ℕ) := by
  rw [avoidance_bouton_xor]
  exact xor_mem_zero_one (avoidanceNim_mem_zero_one_of_convexityHull_subset_hullExt hW₁ne hW₁)
    (avoidanceNim_mem_zero_one_of_convexityHull_subset_hullExt hW₂ne hW₂)

/-- The spectrum of Nim-numbers of two-game disjunctive sums (`Digraph.cartSum`) of finite
accessible convex geometry avoidance games with `Wᵢ.Nonempty` and
`Set.convexityHull Cᵢ Wᵢ ⊆ Set.hullExt Cᵢ Set.univ` is `{0, 1}`. -/
theorem prop25_cartSum_spectrum :
    {k : ℕ | ∃ (α : Type u) (β : Type v) (_ : Finite α) (_ : Finite β)
      (C₁ : Set (Set α)) (W₁ : Set α) (C₂ : Set (Set β)) (W₂ : Set β),
      IsAccessibleConvexGeometry C₁ ∧ W₁.Nonempty ∧
        convexityHull C₁ W₁ ⊆ hullExt C₁ Set.univ ∧
      IsAccessibleConvexGeometry C₂ ∧ W₂.Nonempty ∧
        convexityHull C₂ W₂ ⊆ hullExt C₂ Set.univ ∧
      ((avoidanceDigraph C₁ W₁).cartSum (avoidanceDigraph C₂ W₂)).grundy
          (Digraph.cartSum_wellFounded_flip (wellFounded_flip_avoidanceDigraph C₁ W₁)
            (wellFounded_flip_avoidanceDigraph C₂ W₂))
          ((isOutLocallyFinite_avoidanceDigraph C₁ W₁).cartSum
            (isOutLocallyFinite_avoidanceDigraph C₂ W₂)) (∅, ∅) = k} = {0, 1} := by
  ext k
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, β, _, _, C₁, W₁, C₂, W₂, _, hW₁ne, hW₁, _, hW₂ne, hW₂, rfl⟩
    exact prop25_cartSum_mem_zero_one hW₁ne hW₁ hW₂ne hW₂
  · obtain ⟨α₀, hfin₀, C₀, W₀, hC₀, hW₀ne, hW₀, heq₀⟩ :=
      exists_extreme_avoidanceNim_of_parity.{u} 0
    obtain ⟨β₀, hfin₁₀, D₀, U₀, hD₀, hU₀ne, hU₀, heq₁₀⟩ :=
      exists_extreme_avoidanceNim_of_parity.{v} 0
    obtain ⟨β₁, hfin₁₁, D₁, U₁, hD₁, hU₁ne, hU₁, heq₁₁⟩ :=
      exists_extreme_avoidanceNim_of_parity.{v} 1
    rintro (rfl | rfl)
    · refine ⟨α₀, β₀, hfin₀, hfin₁₀, C₀, W₀, D₀, U₀, hC₀, hW₀ne, hW₀, hD₀, hU₀ne, hU₀, ?_⟩
      rw [avoidance_bouton_xor]
      simp at heq₀ heq₁₀
      simp [heq₀, heq₁₀]
    · refine ⟨α₀, β₁, hfin₀, hfin₁₁, C₀, W₀, D₁, U₁, hC₀, hW₀ne, hW₀, hD₁, hU₁ne, hU₁, ?_⟩
      rw [avoidance_bouton_xor]
      simp at heq₀ heq₁₁
      simp [heq₀, heq₁₁]

-- Proposition 25 (`main.tex:519-524`), arbitrary nonempty finite iterated `cartSum`
/-- Vertex type of the iterated `Digraph.cartSum` of `n + 1` avoidance games. -/
def iterCartSumVertex : ∀ {n : ℕ}, (Fin (n + 1) → Type u) → Type u
  | 0, α => Set (α 0)
  | _ + 1, α => Set (α 0) × iterCartSumVertex (fun i ↦ α i.succ)

/-- Iterated `Digraph.cartSum` digraph of `n + 1` avoidance games. -/
def iterCartSumDigraph : ∀ {n : ℕ} {α : Fin (n + 1) → Type u},
    (∀ i, Set (Set (α i))) → (∀ i, Set (α i)) → Digraph (iterCartSumVertex α)
  | 0, _, C, W => avoidanceDigraph (C 0) (W 0)
  | _ + 1, _, C, W =>
    (avoidanceDigraph (C 0) (W 0)).cartSum
      (iterCartSumDigraph (fun i ↦ C i.succ) (fun i ↦ W i.succ))

/-- Initial all-empty state in `iterCartSumVertex α`. -/
def iterCartSumEmpty : ∀ {n : ℕ} (α : Fin (n + 1) → Type u), iterCartSumVertex α
  | 0, _ => (∅ : Set _)
  | _ + 1, α => ((∅ : Set (α 0)), iterCartSumEmpty (fun i ↦ α i.succ))

/-- Well-foundedness of reverse adjacency on `iterCartSumDigraph`. -/
theorem wellFounded_flip_iterCartSumDigraph :
    ∀ {n : ℕ} {α : Fin (n + 1) → Type u} [∀ i, Finite (α i)]
      (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)),
      WellFounded (flip (iterCartSumDigraph C W).Adj)
  | 0, _, hfin, C, W => by
    have := hfin 0
    exact wellFounded_flip_avoidanceDigraph (C 0) (W 0)
  | n + 1, α, hfin, C, W => by
    have := hfin 0
    have : ∀ i : Fin (n + 1), Finite (α i.succ) := fun i ↦ hfin i.succ
    exact Digraph.cartSum_wellFounded_flip
      (wellFounded_flip_avoidanceDigraph (C 0) (W 0))
      (wellFounded_flip_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
        (fun i : Fin (n + 1) ↦ W i.succ))

/-- Out-local finiteness of `iterCartSumDigraph`. -/
theorem isOutLocallyFinite_iterCartSumDigraph :
    ∀ {n : ℕ} {α : Fin (n + 1) → Type u} [∀ i, Finite (α i)]
      (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)),
      (iterCartSumDigraph C W).IsOutLocallyFinite
  | 0, _, hfin, C, W => by
    have := hfin 0
    exact isOutLocallyFinite_avoidanceDigraph (C 0) (W 0)
  | n + 1, α, hfin, C, W => by
    have := hfin 0
    have : ∀ i : Fin (n + 1), Finite (α i.succ) := fun i ↦ hfin i.succ
    exact (isOutLocallyFinite_avoidanceDigraph (C 0) (W 0)).cartSum
      (isOutLocallyFinite_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
        (fun i : Fin (n + 1) ↦ W i.succ))

/-- Nim-number of the iterated disjunctive sum `iterCartSumDigraph C W` starting from
`iterCartSumEmpty α`. -/
noncomputable def iterCartSumNim {n : ℕ} {α : Fin (n + 1) → Type u} [∀ i, Finite (α i)]
    (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)) : ℕ :=
  (iterCartSumDigraph C W).grundy (wellFounded_flip_iterCartSumDigraph C W)
    (isOutLocallyFinite_iterCartSumDigraph C W) (iterCartSumEmpty α)

/-- Definitional equality for `iterCartSumNim`. -/
theorem iterCartSumNim_def {n : ℕ} {α : Fin (n + 1) → Type u} [∀ i, Finite (α i)]
    (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)) :
    iterCartSumNim C W =
      (iterCartSumDigraph C W).grundy (wellFounded_flip_iterCartSumDigraph C W)
        (isOutLocallyFinite_iterCartSumDigraph C W) (iterCartSumEmpty α) := by rfl

/-- Single-game (`n = 0`) case of `iterCartSumNim`. -/
theorem iterCartSumNim_zero {α : Fin 1 → Type u} [∀ i, Finite (α i)]
    (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)) :
    iterCartSumNim C W = @avoidanceNim (α 0) _ (C 0) (W 0) := by
  have := ‹∀ i, Finite (α i)› 0
  rw [iterCartSumNim_def, avoidanceNim_def]
  exact Digraph.grundy_congr _

/-- Recursive step (`n + 1`) of `iterCartSumNim`. -/
theorem iterCartSumNim_succ {n : ℕ} {α : Fin (n + 2) → Type u} [∀ i, Finite (α i)]
    (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)) :
    iterCartSumNim C W =
      @avoidanceNim (α 0) _ (C 0) (W 0) ^^^
        iterCartSumNim (fun i ↦ C i.succ) (fun i ↦ W i.succ) := by
  have h0 := ‹∀ i, Finite (α i)› 0
  have hsucc : ∀ i : Fin (n + 1), Finite (α i.succ) := fun i ↦ ‹∀ i, Finite (α i)› i.succ
  rw [iterCartSumNim_def, iterCartSumEmpty.eq_2]
  have hcongr : (iterCartSumDigraph C W).grundy (wellFounded_flip_iterCartSumDigraph C W)
      (isOutLocallyFinite_iterCartSumDigraph C W)
      ((∅ : Set (α 0)), iterCartSumEmpty (fun i : Fin (n + 1) ↦ α i.succ)) =
    ((avoidanceDigraph (C 0) (W 0)).cartSum
      (iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
        (fun i : Fin (n + 1) ↦ W i.succ))).grundy
      (Digraph.cartSum_wellFounded_flip (wellFounded_flip_avoidanceDigraph (C 0) (W 0))
        (wellFounded_flip_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
          (fun i : Fin (n + 1) ↦ W i.succ)))
      ((isOutLocallyFinite_avoidanceDigraph (C 0) (W 0)).cartSum
        (isOutLocallyFinite_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
          (fun i : Fin (n + 1) ↦ W i.succ)))
      ((∅ : Set (α 0)), iterCartSumEmpty (fun i : Fin (n + 1) ↦ α i.succ)) :=
    Digraph.grundy_congr _
  rw [hcongr, Digraph.grundy_cartSum (hwfG := wellFounded_flip_avoidanceDigraph (C 0) (W 0))
    (hfinG := isOutLocallyFinite_avoidanceDigraph (C 0) (W 0))
    (hwfH := wellFounded_flip_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
      (fun i : Fin (n + 1) ↦ W i.succ))
    (hfinH := isOutLocallyFinite_iterCartSumDigraph (fun i : Fin (n + 1) ↦ C i.succ)
      (fun i : Fin (n + 1) ↦ W i.succ)), ← avoidanceNim_def, ← iterCartSumNim_def]

/-- `iterCartSumNim` equals the bitwise XOR fold of the component Nim-numbers. -/
theorem iterCartSumNim_eq_foldr_xor :
    ∀ {n : ℕ} {α : Fin (n + 1) → Type u} [hfin : ∀ i, Finite (α i)]
      (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)),
      iterCartSumNim C W =
        (List.ofFn fun i ↦ @avoidanceNim (α i) (hfin i) (C i) (W i)).foldr (· ^^^ ·) 0
  | 0, α, hfin, C, W => by
    have := hfin 0
    rw [iterCartSumNim_zero, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
      Nat.xor_zero]
  | n + 1, α, hfin, C, W => by
    have h0 := hfin 0
    have hsucc : ∀ i : Fin (n + 1), Finite (α i.succ) := fun i ↦ hfin i.succ
    rw [iterCartSumNim_succ, List.ofFn_succ, List.foldr_cons,
      iterCartSumNim_eq_foldr_xor (fun i : Fin (n + 1) ↦ C i.succ)
        (fun i : Fin (n + 1) ↦ W i.succ)]

private lemma foldr_xor_mem_zero_one :
    ∀ (l : List ℕ), (∀ x ∈ l, x ∈ ({0, 1} : Set ℕ)) → l.foldr (· ^^^ ·) 0 ∈ ({0, 1} : Set ℕ)
  | [], _ => Or.inl rfl
  | x :: xs, hl => by
    simp only [List.foldr_cons]
    exact xor_mem_zero_one (hl x (List.mem_cons_self))
      (foldr_xor_mem_zero_one xs fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Any nonempty finite iterated disjunctive sum (`iterCartSumDigraph`) of avoidance games
satisfying `Wᵢ.Nonempty` and `Set.convexityHull Cᵢ Wᵢ ⊆ Set.hullExt Cᵢ Set.univ` has Nim-number
in `{0, 1}`. -/
theorem prop25_iterCartSum_mem_zero_one {n : ℕ} {α : Fin (n + 1) → Type u}
    [hfin : ∀ i, Finite (α i)] {C : ∀ i, Set (Set (α i))} {W : ∀ i, Set (α i)}
    (hWne : ∀ i, (W i).Nonempty)
    (hW : ∀ i, convexityHull (C i) (W i) ⊆ hullExt (C i) Set.univ) :
    iterCartSumNim C W ∈ ({0, 1} : Set ℕ) := by
  rw [iterCartSumNim_eq_foldr_xor]
  refine foldr_xor_mem_zero_one _ fun x hx ↦ ?_
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  have := hfin i
  exact avoidanceNim_mem_zero_one_of_convexityHull_subset_hullExt (hWne i) (hW i)

/-- The spectrum of Nim-numbers of arbitrary nonempty finite disjunctive sums
(`iterCartSumDigraph`) of finite accessible convex geometry avoidance games with `Wᵢ.Nonempty` and
`Set.convexityHull Cᵢ Wᵢ ⊆ Set.hullExt Cᵢ Set.univ` is `{0, 1}`. -/
theorem prop25_iterCartSum_spectrum :
    {k : ℕ | ∃ (n : ℕ) (α : Fin (n + 1) → Type u) (_ : ∀ i, Finite (α i))
      (C : ∀ i, Set (Set (α i))) (W : ∀ i, Set (α i)),
      (∀ i, IsAccessibleConvexGeometry (C i)) ∧
      (∀ i, (W i).Nonempty) ∧
      (∀ i, convexityHull (C i) (W i) ⊆ hullExt (C i) Set.univ) ∧
      iterCartSumNim C W = k} = {0, 1} := by
  ext k
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, α, _, C, W, _, hWne, hW, rfl⟩
    exact prop25_iterCartSum_mem_zero_one hWne hW
  · rintro (rfl | rfl)
    · obtain ⟨α, hfin, C, W, hC, hWne, hW, heq⟩ := exists_extreme_avoidanceNim_of_parity.{u} 0
      refine ⟨0, fun _ ↦ α, fun _ ↦ hfin, fun _ ↦ C, fun _ ↦ W, fun _ ↦ hC, fun _ ↦ hWne,
        fun _ ↦ hW, ?_⟩
      rw [iterCartSumNim_zero]
      simpa using heq
    · obtain ⟨α, hfin, C, W, hC, hWne, hW, heq⟩ := exists_extreme_avoidanceNim_of_parity.{u} 1
      refine ⟨0, fun _ ↦ α, fun _ ↦ hfin, fun _ ↦ C, fun _ ↦ W, fun _ ↦ hC, fun _ ↦ hWne,
        fun _ ↦ hW, ?_⟩
      rw [iterCartSumNim_zero]
      simpa using heq

end SpectrumAndDisjunctiveSums

end Papers.arxiv_2512_06267
