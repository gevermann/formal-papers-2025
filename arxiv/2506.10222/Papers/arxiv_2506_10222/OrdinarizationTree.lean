module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Cyrusian, Nathan Kaplan,
   "Ordinarization numbers of numerical semigroups", arXiv:2506.10222 (v2),
   https://arxiv.org/abs/2506.10222, DOI: https://doi.org/10.1080/00927872.2026.2615092.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.ZhaiAsymptotics

/-!
# Ordinarization Numbers and Vertex Degrees in the Ordinarization Tree

This module formalizes Sections 1 and 2 of Cyrusian and Kaplan's *Ordinarization Numbers of
Numerical Semigroups* (`arXiv:2506.10222v2`, excluding Proposition 2.1, proved in Section 3's
module). Via `PaperLib.NumberTheory.NumericalSemigroup.Ordinarization` and
`PaperLib.NumberTheory.NumericalSemigroup.ZhaiAsymptotics`, it re-exports Zhai's asymptotic
genus theorem, O'Dorney's effectivity distribution theorem and mean-effectivity limits, the
semigroup tree equivalence, Bras-Amorós's small-element formula and `⌊g / 2⌋` bound, and the open
Bras-Amorós Fibonacci, monotonicity, and ordinarization conjectures with their logical relations.

On top of those foundations, this module proves the source-errata disproofs for Proposition 1.6(2)
at `g ∈ {3, 5}`, the `𝒯_7` ordinarization dichotomy (`n_{7, 3} = 1`), persistence of minimal
generators in `S ∪ {F(S)}` away from `m(S) + F(S)`, strict growth `eg(S') ⊂ eg(S)` and
`h(S') < h(S)` along `𝒯_g`, unique swap representation `S' = (S \ {a}) ∪ {b}` with `a ∈ eg(S)` and
`⌈m(S) / 2⌉ ≤ b ≤ m(S) - 1`, the sharp `⌊m(S) / 2⌋` bound on `h = 0` children (attained at
`⟨7, 8, 10, 11, 12, 13⟩ ∈ 𝒮_7`), and infinitude of parents in `𝒯_g` with `h(S) = 4`.

## Main declarations

- `Papers.«arxiv-2506.10222».not_forall_unique_ordinarizationNumber_eq_half`,
  `Papers.«arxiv-2506.10222».exists_ne_closure_two_odd_genus_three`,
  `Papers.«arxiv-2506.10222».exists_ne_closure_two_odd_genus_five`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_dichotomy_genus_seven`,
  `Papers.«arxiv-2506.10222».ordinarizationCount_seven_three`: disproofs at `g ∈ {3, 5}` and `𝒯_7`
  dichotomy.
- `Papers.«arxiv-2506.10222».ordinarizationChildren`,
  `Papers.«arxiv-2506.10222».isMinimalGenerator_adjoinFrobenius`,
  `Papers.«arxiv-2506.10222».effectiveGenerators_subset_of_isOrdinarizationChild`,
  `Papers.«arxiv-2506.10222».exists_frobenius_mem_effectiveGenerators_sdiff`,
  `Papers.«arxiv-2506.10222».numericalEffectivity_lt_of_isOrdinarizationChild`,
  `Papers.«arxiv-2506.10222».ordinarizationChildren_eq_empty_of_numericalEffectivity_eq_zero`:
  ordinarization children, minimal-generator persistence, and strict effectivity growth.
- `Papers.«arxiv-2506.10222».existsUnique_sdiff_union_of_isOrdinarizationChild`,
  `Papers.«arxiv-2506.10222».add_one_div_two_le_of_isOrdinarizationChild`,
  `Papers.«arxiv-2506.10222».mem_effectiveGenerators_and_bounds_of_isOrdinarizationChild`,
  `Papers.«arxiv-2506.10222».ncard_ordinarizationChildren_numericalEffectivity_zero_le`,
  `Papers.«arxiv-2506.10222».closure_seven_eight_ten_eleven_twelve_thirteen_sharpness`,
  `Papers.«arxiv-2506.10222».infinite_numericalEffectivity_four_ordinarizationChildren_nonempty`:
  swap bounds, sharp `⌊m(S) / 2⌋` bound on `h = 0` children, and infinitely many `h = 4` parents.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex` (lines 112–302,
excluding `\label{Ord1}`).

- Section 1 (lines 112–177): `\label{thm:Zhai}` (`zhai_numericalSemigroupGenusCount_asymptotics`),
  Conjecture 1.2 (`BrasAmorosFibonacciConjecture`), `\label{Ng_inc}`
  (`BrasAmorosMonotoneConjecture`), `\label{fig_T7}` (`ordinarizationNumber_dichotomy_genus_seven`,
  `ordinarizationCount_seven_three`), `\label{Prop_count_small}` (`ordinarizationNumber_eq_ncard`),
  `\label{nrg_conj}` (`BrasAmorosOrdinarizationConjecture`,
  `brasAmorosMonotoneConjecture_of_ordinarization`), `\label{Prop_BA_m2}`
  (`ordinarizationNumber_le_half_genus`, `eq_closure_two_odd_of_ordinarizationNumber_eq_half`,
  `not_forall_unique_ordinarizationNumber_eq_half`, `exists_ne_closure_two_odd_genus_three`,
  `exists_ne_closure_two_odd_genus_five`).
- `\label{sec:ord_tree}` (lines 178–302, excluding `\label{Ord1}`): `ordinarizationChildren`,
  `ordinarizationChildren_def`, `mem_ordinarizationChildren_iff`,
  `ordinarizationChildren_subset_genus`, `finite_ordinarizationChildren`, `semigroupTreeEquiv`,
  `brasAmorosMonotoneConjecture_iff_sum_effectivity`,
  `odorney_numericalEffectivityCount_asymptotics`, `isLittleO_numericalEffectivity_l1_error`,
  `tendsto_numericalEffectivityCount_zero_div_genusCount`, `Real.tsum_mul_goldenRatio_zpow_neg`,
  `tendsto_sum_numericalEffectivity_div_genusCount`; `\label{strictly}`
  (`effectiveGenerators_subset_of_isOrdinarizationChild`,
  `exists_frobenius_mem_effectiveGenerators_sdiff`,
  `numericalEffectivity_lt_of_isOrdinarizationChild`); `\label{Lem:min_gens}`
  (`isMinimalGenerator_adjoinFrobenius`); Corollary 2.7
  (`not_isOrdinarizationChild_of_numericalEffectivity_eq_zero`,
  `ordinarizationChildren_eq_empty_of_numericalEffectivity_eq_zero`); `\label{Thm:children_h0}` &
  line 281 (`ncard_ordinarizationChildren_numericalEffectivity_zero_le`,
  `closure_seven_eight_ten_eleven_twelve_thirteen_sharpness`); `\label{ineffectiveGaps}`
  (`existsUnique_sdiff_union_of_isOrdinarizationChild`,
  `add_one_div_two_le_of_isOrdinarizationChild`,
  `mem_effectiveGenerators_and_bounds_of_isOrdinarizationChild`); `\label{prop:h4_parent}`
  (`infinite_numericalEffectivity_four_ordinarizationChildren_nonempty`).
-/

public section

namespace Papers.arxiv_2506_10222

open AddSubmonoid

section GenusSevenAndErrata

/-- At genus `g = 3 ≥ 1`, `⟨3, 4⟩ ∈ 𝒮_3` attains `r(⟨3, 4⟩) = 1 = ⌊3 / 2⌋` and `⟨3, 4⟩ ≠ ⟨2, 7⟩`. -/
theorem exists_ne_closure_two_odd_genus_three :
    1 ≤ (3 : ℕ) ∧ ∃ S ∈ numericalSemigroupsOfGenus 3,
      S.ordinarizationNumber = 3 / 2 ∧ S ≠ AddSubmonoid.closure ({2, 2 * 3 + 1} : Set ℕ) :=
  ⟨by omega, AddSubmonoid.closure ({3, 4} : Set ℕ),
    closure_three_four_mem_and_ordinarizationNumber.1,
    closure_three_four_mem_and_ordinarizationNumber.2.1,
    closure_three_four_mem_and_ordinarizationNumber.2.2⟩

/-- At genus `g = 5 ≥ 1`, `⟨4, 5, 11⟩ ∈ 𝒮_5` attains `r(⟨4, 5, 11⟩) = ⌊5 / 2⌋ = 2` while
`⟨4, 5, 11⟩ ≠ ⟨2, 11⟩`. -/
theorem exists_ne_closure_two_odd_genus_five :
    1 ≤ (5 : ℕ) ∧ ∃ S ∈ numericalSemigroupsOfGenus 5,
      S.ordinarizationNumber = 5 / 2 ∧ S ≠ AddSubmonoid.closure ({2, 2 * 5 + 1} : Set ℕ) :=
  ⟨by omega, AddSubmonoid.closure ({4, 5, 11} : Set ℕ),
    closure_four_five_eleven_mem_and_ordinarizationNumber.1,
    closure_four_five_eleven_mem_and_ordinarizationNumber.2.1,
    closure_four_five_eleven_mem_and_ordinarizationNumber.2.2⟩

/-- Disproof of the unguarded uniqueness statement that `⟨2, 2g + 1⟩` is the unique numerical
semigroup in `𝒮_g` with ordinarization number `⌊g / 2⌋` for all `g ≥ 1`. -/
theorem not_forall_unique_ordinarizationNumber_eq_half :
    ¬ (∀ g : ℕ, 1 ≤ g → ∀ S ∈ numericalSemigroupsOfGenus g,
      S.ordinarizationNumber = g / 2 →
        S = AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ)) := fun h ↦ by
  obtain ⟨hg, S, hS, hr, hne⟩ := exists_ne_closure_two_odd_genus_three
  exact hne (h 3 hg S hS hr)

/-- Every numerical semigroup `S` of genus `7` is either the ordinary semigroup `S_7`, the
hyperelliptic semigroup `⟨2, 15⟩` of ordinarization number `3`, or has `r(S) ∈ {1, 2}`. -/
theorem ordinarizationNumber_dichotomy_genus_seven {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus 7) :
    S = ordinaryNumericalSemigroup 7 ∨ S = AddSubmonoid.closure ({2, 15} : Set ℕ) ∨
      S.ordinarizationNumber ∈ ({1, 2} : Set ℕ) := by
  have hle : S.ordinarizationNumber ≤ 3 := by
    have h := ordinarizationNumber_le_half_genus hS.1; rw [hS.2] at h; omega
  rcases (by omega : S.ordinarizationNumber = 0 ∨ S.ordinarizationNumber = 1 ∨
      S.ordinarizationNumber = 2 ∨ S.ordinarizationNumber = 3) with hr0 | hr1 | hr2 | hr3
  · exact Or.inl (hS.2 ▸ (ordinarizationNumber_eq_zero_iff hS.1).mp hr0)
  · exact Or.inr (Or.inr (by simp [hr1]))
  · exact Or.inr (Or.inr (by simp [hr2]))
  · exact Or.inr (Or.inl (eq_closure_two_odd_of_ordinarizationNumber_eq_half (by omega)
      (by omega) (by omega) hS hr3))

/-- There is a unique numerical semigroup in `𝒮_7` of ordinarization number `3` (`n_{7, 3} = 1`). -/
theorem ordinarizationCount_seven_three : ordinarizationCount 7 3 = 1 := by
  rw [ordinarizationCount_def, show {S ∈ numericalSemigroupsOfGenus 7 |
      S.ordinarizationNumber = 3} =
      {AddSubmonoid.closure ({2, 2 * 7 + 1} : Set ℕ)} from by
    ext S; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hS, hr⟩ ↦ eq_closure_two_odd_of_ordinarizationNumber_eq_half (by omega)
      (by omega) (by omega) hS hr, fun hEq ↦ hEq ▸
        ⟨⟨isNumericalSemigroup_closure_two_odd 7, numericalGenus_closure_two_odd 7⟩,
          ordinarizationNumber_closure_two_odd 7⟩⟩, Set.ncard_singleton]

end GenusSevenAndErrata

section OrdinarizationChildrenAndEffectivity

/-- The set of children of `S` in the ordinarization tree `𝒯_{g(S)}`. -/
def ordinarizationChildren (S : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {S' | S.IsOrdinarizationChild S'}

/-- Definitional unfolding of `ordinarizationChildren`. -/
theorem ordinarizationChildren_def (S : AddSubmonoid ℕ) :
    ordinarizationChildren S = {S' | S.IsOrdinarizationChild S'} := by rw [ordinarizationChildren]

@[simp, grind =] theorem mem_ordinarizationChildren_iff {S S' : AddSubmonoid ℕ} :
    S' ∈ ordinarizationChildren S ↔ S.IsOrdinarizationChild S' := by
  rw [ordinarizationChildren]; rfl

/-- Every ordinarization child of `S` is a numerical semigroup of the same genus as `S`. -/
theorem ordinarizationChildren_subset_genus (S : AddSubmonoid ℕ) :
    ordinarizationChildren S ⊆ numericalSemigroupsOfGenus S.numericalGenus := fun _ hS' ↦ by
  rw [mem_ordinarizationChildren_iff, isOrdinarizationChild_def] at hS'; exact ⟨hS'.2.1, hS'.2.2.1⟩

/-- For every `S : AddSubmonoid ℕ`, `ordinarizationChildren S` is finite. -/
theorem finite_ordinarizationChildren (S : AddSubmonoid ℕ) : (ordinarizationChildren S).Finite :=
  (finite_numericalSemigroupsOfGenus S.numericalGenus).subset
    (ordinarizationChildren_subset_genus S)

private lemma isMinimalGenerator_of_le {A B : AddSubmonoid ℕ} (hAB : A ≤ B) {n : ℕ} (hnA : n ∈ A)
    (hmin : B.IsMinimalGenerator n) : A.IsMinimalGenerator n := by
  rw [isMinimalGenerator_iff] at hmin ⊢
  exact ⟨hnA, hmin.2.1, fun a ha b hb ↦ hmin.2.2 a (hAB ha) b (hAB hb)⟩

/-- If `S` is a non-ordinary numerical semigroup (`S ≠ S_{g(S)}`) and `s` is a minimal generator of
`S` satisfying `s ≠ m(S) + F(S)`, then `s` remains a minimal generator of `S ∪ {F(S)}`. -/
theorem isMinimalGenerator_adjoinFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ordinaryNumericalSemigroup S.numericalGenus) {s : ℕ} (hs : S.IsMinimalGenerator s)
    (hsum : (s : ℤ) ≠ (S.numericalMultiplicity : ℤ) + S.numericalFrobenius) :
    (adjoinFrobenius S).IsMinimalGenerator s := by
  obtain ⟨hne_top, hm_le_g, hg_lt_F⟩ :=
    ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS, rfl⟩ hne
  set m := S.numericalMultiplicity; set F := S.numericalFrobenius.toNat
  have hF_cast : (F : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne_top)
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hs_ne : s ≠ m + F := fun hEq ↦ hsum (by omega)
  obtain ⟨hs_mem, hs_pos, hs_min⟩ := (isMinimalGenerator_iff S s).mp hs
  refine (isMinimalGenerator_iff _ s).mpr
    ⟨mem_adjoinFrobenius_iff.mpr (Or.inl hs_mem), hs_pos, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
  have ha' : a ∈ S ∨ a = F := (mem_adjoinFrobenius_iff.mp ha).imp_right fun ⟨_, _, hEq⟩ ↦ hEq
  have hb' : b ∈ S ∨ b = F := (mem_adjoinFrobenius_iff.mp hb).imp_right fun ⟨_, _, hEq⟩ ↦ hEq
  rcases ha' with haS | rfl <;> rcases hb' with hbS | rfl
  · exact hs_min a haS b hbS ha0 hb0 hab
  · have := numericalMultiplicity_le haS ha0
    exact hs_min m hm_mem (a + F - m) (mem_of_numericalFrobenius_lt hS (by omega)) hm_pos (by omega)
      (by omega)
  · have := numericalMultiplicity_le hbS hb0
    exact hs_min m hm_mem (F + b - m) (mem_of_numericalFrobenius_lt hS (by omega)) hm_pos (by omega)
      (by omega)
  · exact hs_min m hm_mem (F + F - m) (mem_of_numericalFrobenius_lt hS (by omega)) hm_pos (by omega)
      (by omega)

private lemma child_frobenius_and_multiplicity_props {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') :
    ∃ a : ℕ, (a : ℤ) = S'.numericalFrobenius ∧ 0 < S'.numericalMultiplicity ∧
      S'.numericalMultiplicity < a ∧ a ∈ S ∧ a ∉ S' ∧ S'.numericalMultiplicity ∈ S' ∧
      S'.numericalMultiplicity ∉ S ∧
      (S : Set ℕ) = ((S' : Set ℕ) \ {S'.numericalMultiplicity}) ∪ {a} ∧
      (S' : Set ℕ) = ((S : Set ℕ) \ {a}) ∪ {S'.numericalMultiplicity} ∧
      S ≤ adjoinFrobenius S' ∧
      (adjoinFrobenius S' : Set ℕ) = (S : Set ℕ) ∪ {S'.numericalMultiplicity} ∧
      a ∈ (adjoinFrobenius S').effectiveGenerators := by
  obtain ⟨_, hS', hg_eq, hne, hstep⟩ := (isOrdinarizationChild_def S S').mp hchild
  have hne' : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := by rwa [hg_eq]
  obtain ⟨hne_top', hm'_le_g, hg_lt_F'⟩ :=
    ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary ⟨hS', rfl⟩ hne'
  set a := S'.numericalFrobenius.toNat; set b := S'.numericalMultiplicity
  have ha_cast : (a : ℤ) = S'.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS' hne_top')
  have hb_pos : 0 < b := numericalMultiplicity_pos hS'
  have hb_lt_a : b < a := by omega
  have ha_not_S' : a ∉ S' := numericalFrobenius_toNat_notMem hS' hne_top'
  have hb_mem_S' : b ∈ S' := numericalMultiplicity_mem hS'
  have hS_coe : (S : Set ℕ) = ((S' : Set ℕ) \ {b}) ∪ {a} :=
    hstep ▸ coe_ordinarizationStep_of_ne hS' hne'
  have ha_mem_S : a ∈ S := by change a ∈ (S : Set ℕ); rw [hS_coe]; exact Or.inr rfl
  have hb_not_S : b ∉ S := fun hbS ↦ by
    change b ∈ (S : Set ℕ) at hbS
    rw [hS_coe, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hbS
    exact hbS.elim (fun h ↦ h.2 rfl) hb_lt_a.ne
  have hS'_coe : (S' : Set ℕ) = ((S : Set ℕ) \ {a}) ∪ {b} := by
    rw [hS_coe]; ext n
    simp only [SetLike.mem_coe, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hn ↦ if hnb : n = b then Or.inr hnb
        else Or.inl ⟨Or.inl ⟨hn, hnb⟩, fun hna ↦ ha_not_S' (hna ▸ hn)⟩,
      fun h ↦ h.elim (fun ⟨h1, hna⟩ ↦ h1.elim And.left (fun h2 ↦ (hna h2).elim))
        (fun hnb ↦ hnb ▸ hb_mem_S')⟩
  have hT_coe : (adjoinFrobenius S' : Set ℕ) = (S : Set ℕ) ∪ {b} := by
    rw [coe_adjoinFrobenius_of_ne_top hS' hne_top', hS_coe]; ext n
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
    exact ⟨fun h ↦ h.elim (fun hn ↦ if hnb : n = b then Or.inr hnb else Or.inl (Or.inl ⟨hn, hnb⟩))
        (fun hna ↦ Or.inl (Or.inr hna)),
      fun h ↦ h.elim (fun h1 ↦ h1.elim (Or.inl ∘ And.left) Or.inr)
        (fun hnb ↦ Or.inl (hnb ▸ hb_mem_S'))⟩
  have hS_le_T : S ≤ adjoinFrobenius S' := fun n hn ↦ by
    change n ∈ (adjoinFrobenius S' : Set ℕ); rw [hT_coe]; exact Or.inl hn
  exact ⟨a, ha_cast, hb_pos, hb_lt_a, ha_mem_S, ha_not_S', hb_mem_S', hb_not_S, hS_coe, hS'_coe,
    hS_le_T, hT_coe, (adjoinFrobenius_mem_and_toNat_mem_effectiveGenerators
      (g := S'.numericalGenus - 1) ⟨hS', by omega⟩).2⟩

/-- If `S'` is a child of `S` in the ordinarization tree, then every effective generator of `S'` is
an effective generator of `S` (`eg(S') ⊆ eg(S)`). -/
theorem effectiveGenerators_subset_of_isOrdinarizationChild {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') : S'.effectiveGenerators ⊆ S.effectiveGenerators := by
  obtain ⟨_, hS', hg_eq, hne, hstep⟩ := (isOrdinarizationChild_def S S').mp hchild
  have hne' : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := by rwa [hg_eq]
  obtain ⟨a, ha_cast, _, hb_lt_a, _, _, _, hb_not_S, hS_coe, _, hS_le_T, _, _⟩ :=
    child_frobenius_and_multiplicity_props hchild
  have hF_lt : S.numericalFrobenius < S'.numericalFrobenius :=
    hstep ▸ numericalFrobenius_ordinarizationStep_lt hS' hne'
  intro n hn
  obtain ⟨hn_min, hn_gt⟩ := mem_effectiveGenerators_iff.mp hn
  rw [mem_minimalGenerators_iff] at hn_min
  obtain ⟨hn_S', hn_pos, hn_nd⟩ := (isMinimalGenerator_iff S' n).mp hn_min
  have hn_S : n ∈ S := by
    change n ∈ (S : Set ℕ); rw [hS_coe]
    exact Or.inl ⟨hn_S', fun hnb : n = S'.numericalMultiplicity ↦ by omega⟩
  rw [mem_effectiveGenerators_iff, mem_minimalGenerators_iff]
  refine ⟨?_, lt_trans hF_lt hn_gt⟩
  by_cases hsum : (n : ℤ) = (S'.numericalMultiplicity : ℤ) + S'.numericalFrobenius
  · refine (isMinimalGenerator_iff S n).mpr ⟨hn_S, hn_pos, fun x hxS y hyS hx0 hy0 hxy ↦ ?_⟩
    have hx_c : x ∈ S' ∨ x = a := by
      change x ∈ (S : Set ℕ) at hxS; rw [hS_coe] at hxS; exact hxS.imp_left And.left
    have hy_c : y ∈ S' ∨ y = a := by
      change y ∈ (S : Set ℕ) at hyS; rw [hS_coe] at hyS; exact hyS.imp_left And.left
    rcases hx_c with hxS' | hx_a <;> rcases hy_c with hyS' | hy_a
    · exact hn_nd x hxS' y hyS' hx0 hy0 hxy
    · exact hb_not_S ((show x = S'.numericalMultiplicity by omega) ▸ hxS)
    · exact hb_not_S ((show y = S'.numericalMultiplicity by omega) ▸ hyS)
    · omega
  · exact isMinimalGenerator_of_le hS_le_T hn_S
      (isMinimalGenerator_adjoinFrobenius hS' hne' hn_min hsum)

/-- If `S'` is a child of `S` in the ordinarization tree, then `S'.numericalFrobenius` is the
integer cast of a natural number `a ∈ eg(S) \ eg(S')`. -/
theorem exists_frobenius_mem_effectiveGenerators_sdiff {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') :
    ∃ a : ℕ,
      (a : ℤ) = S'.numericalFrobenius ∧ a ∈ S.effectiveGenerators \ S'.effectiveGenerators := by
  obtain ⟨_, hS', hg_eq, hne, hstep⟩ := (isOrdinarizationChild_def S S').mp hchild
  have hne' : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := by rwa [hg_eq]
  obtain ⟨a, ha_cast, _, _, ha_mem_S, ha_not_S', _, _, _, _, hS_le_T, _, ha_eff_T⟩ :=
    child_frobenius_and_multiplicity_props hchild
  have hF_lt : S.numericalFrobenius < (a : ℤ) := by
    rw [ha_cast, ← hstep]; exact numericalFrobenius_ordinarizationStep_lt hS' hne'
  have ha_min_T : (adjoinFrobenius S').IsMinimalGenerator a :=
    (mem_minimalGenerators_iff _).mp (mem_effectiveGenerators_iff.mp ha_eff_T).1
  exact ⟨a, ha_cast, mem_effectiveGenerators_iff.mpr
    ⟨(mem_minimalGenerators_iff _).mpr (isMinimalGenerator_of_le hS_le_T ha_mem_S ha_min_T), hF_lt⟩,
    fun ha_eff ↦ ha_not_S' (S'.minimalGenerators_subset
      (S'.effectiveGenerators_subset_minimalGenerators ha_eff))⟩

/-- Every child `S'` of `S` in the ordinarization tree has strictly smaller effectivity than `S`
(`h(S') < h(S)`). -/
theorem numericalEffectivity_lt_of_isOrdinarizationChild {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') : S'.numericalEffectivity < S.numericalEffectivity := by
  obtain ⟨a, _, ha_S, ha_not_S'⟩ := exists_frobenius_mem_effectiveGenerators_sdiff hchild
  rw [numericalEffectivity_def, numericalEffectivity_def]
  exact Set.ncard_lt_ncard
    ⟨effectiveGenerators_subset_of_isOrdinarizationChild hchild, fun hsub ↦ ha_not_S' (hsub ha_S)⟩
    S.finite_effectiveGenerators

/-- An additive submonoid `S ≤ ℕ` with `h(S) = 0` has no ordinarization children. -/
theorem not_isOrdinarizationChild_of_numericalEffectivity_eq_zero {S S' : AddSubmonoid ℕ}
    (h0 : S.numericalEffectivity = 0) : ¬ S.IsOrdinarizationChild S' := fun hchild ↦ by
  have := numericalEffectivity_lt_of_isOrdinarizationChild hchild; omega

/-- If `S.numericalEffectivity = 0`, then `ordinarizationChildren S = ∅`. -/
theorem ordinarizationChildren_eq_empty_of_numericalEffectivity_eq_zero {S : AddSubmonoid ℕ}
    (h0 : S.numericalEffectivity = 0) : ordinarizationChildren S = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ↦
    not_isOrdinarizationChild_of_numericalEffectivity_eq_zero h0

end OrdinarizationChildrenAndEffectivity

section LeafChildrenBound

private lemma pair_eq_of_sdiff_union_eq {S S' : AddSubmonoid ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∉ S) (hEq₁ : (S' : Set ℕ) = ((S : Set ℕ) \ {a₁}) ∪ {b₁})
    (hEq₂ : (S' : Set ℕ) = ((S : Set ℕ) \ {a₂}) ∪ {b₂}) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨by_contra fun hne ↦ ?_, ?_⟩
  · have hmem : a₁ ∈ (S' : Set ℕ) := hEq₂ ▸ Or.inl ⟨ha₁, hne⟩
    rw [hEq₁, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    exact hmem.elim (fun h ↦ h.2 rfl) (fun hab ↦ hb₁ (hab ▸ ha₁))
  · have hmem : b₁ ∈ (S' : Set ℕ) := hEq₁ ▸ Or.inr rfl
    rw [hEq₂, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    exact hmem.elim (fun h ↦ (hb₁ h.1).elim) id

/-- Every ordinarization child `S'` of `S` admits a unique pair `(a, b) : ℕ × ℕ` with `a ∈ S`,
`b ∉ S`, and `(S' : Set ℕ) = (S \ {a}) ∪ {b}` (namely `a = F(S')` and `b = m(S')`). -/
theorem existsUnique_sdiff_union_of_isOrdinarizationChild {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') :
    ∃! p : ℕ × ℕ, p.1 ∈ S ∧ p.2 ∉ S ∧ (S' : Set ℕ) = ((S : Set ℕ) \ {p.1}) ∪ {p.2} := by
  obtain ⟨a₀, _, _, _, ha_S, _, _, hb_not_S, _, hS'_coe, _, _, _⟩ :=
    child_frobenius_and_multiplicity_props hchild
  refine ⟨(a₀, S'.numericalMultiplicity), ⟨ha_S, hb_not_S, hS'_coe⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hEq⟩
  obtain ⟨ha_eq, hb_eq⟩ := pair_eq_of_sdiff_union_eq ha hb hEq hS'_coe
  exact Prod.ext ha_eq hb_eq

/-- If `S'` is a child of `S` in the ordinarization tree written as `S' = (S \ {a}) ∪ {b}` with
`a ∈ S` and `b ∉ S`, then `(S.numericalMultiplicity + 1) / 2 ≤ b`. -/
theorem add_one_div_two_le_of_isOrdinarizationChild {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S)
    (hEq : (S' : Set ℕ) = ((S : Set ℕ) \ {a}) ∪ {b}) :
    (S.numericalMultiplicity + 1) / 2 ≤ b := by
  obtain ⟨_, _, hb₀_pos, _, _, _, hb₀_S', _, _, hS'_coe, _, _, _⟩ :=
    child_frobenius_and_multiplicity_props hchild
  obtain ⟨_, rfl⟩ := pair_eq_of_sdiff_union_eq ha hb hEq hS'_coe
  have h2b_S' : S'.numericalMultiplicity + S'.numericalMultiplicity ∈ (S' : Set ℕ) :=
    S'.add_mem hb₀_S' hb₀_S'
  rw [hEq, Set.mem_union, Set.mem_sdiff] at h2b_S'
  have h2b_S : S'.numericalMultiplicity + S'.numericalMultiplicity ∈ S :=
    h2b_S'.elim And.left fun hEq_b ↦ by
      have h1 := Set.mem_singleton_iff.mp hEq_b; omega
  have hle := numericalMultiplicity_le h2b_S (Nat.add_pos_left hb₀_pos _)
  omega

/-- If `S'` is a child of `S` in the ordinarization tree written as `S' = (S \ {a}) ∪ {b}` with
`a ∈ S` and `b ∉ S`, then `a ∈ eg(S)` and `⌈m(S) / 2⌉ ≤ b ≤ m(S) - 1`. -/
theorem mem_effectiveGenerators_and_bounds_of_isOrdinarizationChild {S S' : AddSubmonoid ℕ}
    (hchild : S.IsOrdinarizationChild S') {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S)
    (hEq : (S' : Set ℕ) = ((S : Set ℕ) \ {a}) ∪ {b}) :
    a ∈ S.effectiveGenerators ∧
      ⌈(S.numericalMultiplicity : ℚ) / 2⌉₊ ≤ b ∧ b ≤ S.numericalMultiplicity - 1 := by
  obtain ⟨_, hS', hg_eq, hne, hstep⟩ := (isOrdinarizationChild_def S S').mp hchild
  have hne' : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := by rwa [hg_eq]
  obtain ⟨a₀, ha₀_cast, _, _, _, _, _, _, _, hS'_coe, _, _, _⟩ :=
    child_frobenius_and_multiplicity_props hchild
  obtain ⟨rfl, rfl⟩ := pair_eq_of_sdiff_union_eq ha hb hEq hS'_coe
  obtain ⟨a', ha'_cast, ha'_eff, _⟩ := exists_frobenius_mem_effectiveGenerators_sdiff hchild
  have ha'_eq : a = a' := Nat.cast_injective (ha₀_cast.trans ha'_cast.symm)
  have hm_lt : S'.numericalMultiplicity < S.numericalMultiplicity :=
    hstep ▸ numericalMultiplicity_lt_ordinarizationStep hS' hne'
  have hhalf := add_one_div_two_le_of_isOrdinarizationChild hchild ha hb hEq
  have hceil : ⌈(S.numericalMultiplicity : ℚ) / 2⌉₊ ≤ S'.numericalMultiplicity := by
    rw [Nat.ceil_le]
    have h2q : (S.numericalMultiplicity : ℚ) ≤ 2 * (S'.numericalMultiplicity : ℚ) := by
      exact_mod_cast (show S.numericalMultiplicity ≤ 2 * S'.numericalMultiplicity by omega)
    linarith
  exact ⟨ha'_eq ▸ ha'_eff, hceil, by omega⟩

/-- For every numerical semigroup `S`, at most `⌊m(S) / 2⌋` children of `S` in the ordinarization
tree have zero effective generators (`h(S') = 0`). -/
theorem ncard_ordinarizationChildren_numericalEffectivity_zero_le {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    {S' ∈ ordinarizationChildren S | S'.numericalEffectivity = 0}.ncard ≤
      S.numericalMultiplicity / 2 := by
  set C₀ := {S' ∈ ordinarizationChildren S | S'.numericalEffectivity = 0}
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hmaps : Set.MapsTo numericalMultiplicity C₀
      (Set.Icc ((S.numericalMultiplicity + 1) / 2) (S.numericalMultiplicity - 1)) := by
    rintro S' ⟨hmem, _⟩
    have hchild := mem_ordinarizationChildren_iff.mp hmem
    obtain ⟨a₀, _, _, _, ha_S, _, _, hb_not_S, _, hS'_coe, _, _, _⟩ :=
      child_frobenius_and_multiplicity_props hchild
    exact ⟨add_one_div_two_le_of_isOrdinarizationChild hchild ha_S hb_not_S hS'_coe,
      (mem_effectiveGenerators_and_bounds_of_isOrdinarizationChild hchild ha_S hb_not_S
        hS'_coe).2.2⟩
  have hinj : Set.InjOn numericalMultiplicity C₀ := by
    suffices haux : ∀ {S₁ S₂ : AddSubmonoid ℕ}, S₁ ∈ C₀ → S₂ ∈ C₀ →
        S₁.numericalMultiplicity = S₂.numericalMultiplicity →
        S₁.numericalFrobenius ≤ S₂.numericalFrobenius → S₁ = S₂ from fun S₁ hS₁ S₂ hS₂ hmult ↦
      (le_total S₁.numericalFrobenius S₂.numericalFrobenius).elim (haux hS₁ hS₂ hmult)
        fun hle ↦ (haux hS₂ hS₁ hmult.symm hle).symm
    intro S₁ S₂ hS₁ hS₂ hmult hle
    obtain ⟨n₁, hn₁_cast, _, _, _, _, _, _, _, hS₁_coe, _, hT₁_coe, _⟩ :=
      child_frobenius_and_multiplicity_props (mem_ordinarizationChildren_iff.mp hS₁.1)
    obtain ⟨n₂, hn₂_cast, _, hb₂_lt_n₂, ha₂_S, _, _, _, _, hS₂_coe, _, hT₂_coe, ha₂_eff_T₂⟩ :=
      child_frobenius_and_multiplicity_props (mem_ordinarizationChildren_iff.mp hS₂.1)
    rcases eq_or_lt_of_le (show n₁ ≤ n₂ by omega) with hEq_a | hlt_a
    · exact SetLike.ext' (by rw [hS₁_coe, hS₂_coe, hEq_a, hmult])
    · exfalso
      have hT_eq : adjoinFrobenius S₁ = adjoinFrobenius S₂ :=
        SetLike.ext' (by rw [hT₁_coe, hT₂_coe, hmult])
      have hS₁_le_T₂ : S₁ ≤ adjoinFrobenius S₂ := fun x hx ↦
        hT_eq ▸ mem_adjoinFrobenius_iff.mpr (Or.inl hx)
      have hn₂_S₁ : n₂ ∈ S₁ := by
        change n₂ ∈ (S₁ : Set ℕ); rw [hS₁_coe]
        exact Or.inl ⟨ha₂_S, fun hEq : n₂ = n₁ ↦ by omega⟩
      have hn₂_min_T₂ : (adjoinFrobenius S₂).IsMinimalGenerator n₂ :=
        (mem_minimalGenerators_iff _).mp (mem_effectiveGenerators_iff.mp ha₂_eff_T₂).1
      have hn₂_eff_S₁ : n₂ ∈ S₁.effectiveGenerators := mem_effectiveGenerators_iff.mpr
        ⟨(mem_minimalGenerators_iff _).mpr (isMinimalGenerator_of_le hS₁_le_T₂ hn₂_S₁ hn₂_min_T₂),
          by omega⟩
      have hpos_eff : 1 ≤ S₁.numericalEffectivity :=
        numericalEffectivity_def S₁ ▸
          (Set.ncard_pos S₁.finite_effectiveGenerators).mpr ⟨n₂, hn₂_eff_S₁⟩
      have hzero : S₁.numericalEffectivity = 0 := hS₁.2
      omega
  have hcard_le := Set.ncard_le_ncard_of_injOn numericalMultiplicity hmaps hinj (Set.finite_Icc _ _)
  have hIcc : (Set.Icc ((S.numericalMultiplicity + 1) / 2)
      (S.numericalMultiplicity - 1)).ncard = S.numericalMultiplicity / 2 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  omega

private lemma mem_closure_seven_witness {n : ℕ} :
    n ∈ AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ) ↔
      n = 0 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n := by
  set G : Set ℕ := {7, 8, 10, 11, 12, 13}
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl) (fun _ _ _ _ hx hy ↦ ?_) hn
    · simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx; omega
    · rcases hx with rfl | rfl | rfl | hx <;> rcases hy with rfl | rfl | rfl | hy <;> omega
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h7 : (7 : ℕ) ∈ AddSubmonoid.closure G := subset_closure (by simp [G])
      have h8 : (8 : ℕ) ∈ AddSubmonoid.closure G := subset_closure (by simp [G])
      rintro (rfl | rfl | rfl | hn)
      · exact zero_mem _
      · exact h7
      · exact h8
      · rcases (by omega : n ≤ 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ 17 ≤ n) with
          hle13 | rfl | rfl | rfl | h17
        · rcases (by omega : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13) with rfl | rfl | rfl | rfl <;>
            exact subset_closure (by simp [G])
        · exact add_mem h7 h7
        · exact add_mem h7 h8
        · exact add_mem h8 h8
        · exact (show n = 7 + (n - 7) by omega) ▸
            add_mem h7 (ih (n - 7) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))

private def WitnessPosPred (b a x : ℕ) : Prop :=
  x = b ∨ x = 7 ∨ x = 8 ∨ (10 ≤ x ∧ x ≠ a)

private def witnessChild (b a : ℕ)
    (hadd : ∀ x y : ℕ, (x = 0 ∨ WitnessPosPred b a x) → (y = 0 ∨ WitnessPosPred b a y) →
      x + y = 0 ∨ WitnessPosPred b a (x + y)) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ WitnessPosPred b a n}
  zero_mem' := Or.inl rfl
  add_mem' hx hy := hadd _ _ hx hy

private lemma mem_witnessChild_iff {b a : ℕ}
    {hadd : ∀ x y : ℕ, (x = 0 ∨ WitnessPosPred b a x) → (y = 0 ∨ WitnessPosPred b a y) →
      x + y = 0 ∨ WitnessPosPred b a (x + y)} {n : ℕ} :
    n ∈ witnessChild b a hadd ↔ n = 0 ∨ WitnessPosPred b a n := Iff.rfl

private lemma witnessChild_mem_leaf_children {b a : ℕ}
    (hb : b ∈ ({4, 5, 6} : Set ℕ)) (ha : a ∈ ({11, 13} : Set ℕ))
    (hadd : ∀ x y : ℕ, (x = 0 ∨ WitnessPosPred b a x) → (y = 0 ∨ WitnessPosPred b a y) →
      x + y = 0 ∨ WitnessPosPred b a (x + y))
    (hred : ∀ n : ℕ, a < n → (n < 10 + b ∨ n = a + b) →
      ∃ x y : ℕ, WitnessPosPred b a x ∧ WitnessPosPred b a y ∧ n = x + y)
    (hS : AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ) ∈ numericalSemigroupsOfGenus 7) :
    witnessChild b a hadd ∈
      {S' ∈ ordinarizationChildren (AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ)) |
        S'.numericalEffectivity = 0} ∧
      (witnessChild b a hadd).numericalMultiplicity = b := by
  set S := AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ); set S' := witnessChild b a hadd
  have hb_vals : b = 4 ∨ b = 5 ∨ b = 6 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb
  have ha_vals : a = 11 ∨ a = 13 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha
  have hS'_num : S'.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound S').mpr
    ⟨a + 1, fun n hn ↦ mem_witnessChild_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,
      by omega⟩))))⟩
  have hF : S'.numericalFrobenius = (a : ℤ) := (numericalFrobenius_eq_natCast_iff S' a).mpr
    ⟨fun ha_mem ↦ by rw [mem_witnessChild_iff, WitnessPosPred] at ha_mem; omega, fun k hk ↦
      mem_witnessChild_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩
  have hm : S'.numericalMultiplicity = b := by
    refine le_antisymm
      (numericalMultiplicity_le (mem_witnessChild_iff.mpr (Or.inr (Or.inl rfl))) (by omega)) ?_
    obtain ⟨m', hm'_eq⟩ : ∃ m', S'.numericalMultiplicity = m' := ⟨_, rfl⟩
    have hm_mem := mem_witnessChild_iff.mp (hm'_eq ▸ numericalMultiplicity_mem hS'_num)
    have hm_pos : 0 < m' := hm'_eq ▸ numericalMultiplicity_pos hS'_num
    rw [WitnessPosPred] at hm_mem; omega
  have hne_ord : S' ≠ ordinaryNumericalSemigroup S'.numericalGenus := fun hEq ↦ by
    have hb_ord : b ∈ ordinaryNumericalSemigroup S'.numericalGenus :=
      hEq ▸ mem_witnessChild_iff.mpr (Or.inr (Or.inl rfl))
    have ha_not_ord : a ∉ ordinaryNumericalSemigroup S'.numericalGenus := by
      rw [← hEq, mem_witnessChild_iff, WitnessPosPred]; omega
    rw [mem_ordinaryNumericalSemigroup_iff] at hb_ord ha_not_ord; omega
  have hstep : S'.ordinarizationStep = S := SetLike.ext' (by
    rw [coe_ordinarizationStep_of_ne hS'_num hne_ord, hm, hF, Int.toNat_natCast]
    ext n; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe, S', S,
      mem_witnessChild_iff, WitnessPosPred, mem_closure_seven_witness]; omega)
  have hg_S' : S'.numericalGenus = S.numericalGenus := by
    rw [← hstep, numericalGenus_ordinarizationStep]
  refine ⟨⟨mem_ordinarizationChildren_iff.mpr ((isOrdinarizationChild_def S S').mpr
    ⟨hS.1, hS'_num, hg_S', hg_S' ▸ hne_ord, hstep⟩), ?_⟩, hm⟩
  rw [numericalEffectivity_def, show S'.effectiveGenerators = ∅ from by
    ext n; simp only [mem_effectiveGenerators_iff, mem_minimalGenerators_iff,
      isMinimalGenerator_iff, hF, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨_, _, hnd⟩ hlt
    obtain ⟨x, y, hx, hy, rfl⟩ : ∃ x y, WitnessPosPred b a x ∧ WitnessPosPred b a y ∧ n = x + y :=
      if hsmall : n < 10 + b ∨ n = a + b then hred n (by omega) hsmall
      else ⟨b, n - b, Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by omega⟩
    have hx0 : 0 < x := by rw [WitnessPosPred] at hx; omega
    have hy0 : 0 < y := by rw [WitnessPosPred] at hy; omega
    exact hnd x (mem_witnessChild_iff.mpr (Or.inr hx)) y (mem_witnessChild_iff.mpr (Or.inr hy))
      hx0 hy0 rfl, Set.ncard_empty]

/-- **Sharpness of the `⌊m(S) / 2⌋` leaf-child bound**: `S = ⟨7, 8, 10, 11, 12, 13⟩` belongs to
`𝒮_7`, has multiplicity `m(S) = 7`, and has exactly `3 = ⌊7 / 2⌋` children in `𝒯_7` with zero
effective generators (`(S \ {13}) ∪ {4}`, `(S \ {11}) ∪ {5}`, and `(S \ {11}) ∪ {6}`). -/
theorem closure_seven_eight_ten_eleven_twelve_thirteen_sharpness :
    AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ) ∈ numericalSemigroupsOfGenus 7 ∧
      (AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ)).numericalMultiplicity = 7 ∧
      {S' ∈ ordinarizationChildren (AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ)) |
        S'.numericalEffectivity = 0}.ncard = 3 := by
  set S := AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ)
  have hnum : S.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨10, fun _ hn ↦ mem_closure_seven_witness.mpr (Or.inr (Or.inr (Or.inr hn)))⟩
  have hgaps : S.numericalGaps = {1, 2, 3, 4, 5, 6, 9} := by
    ext n; simp only [S, mem_numericalGaps, mem_closure_seven_witness, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  have hS : S ∈ numericalSemigroupsOfGenus 7 := ⟨hnum, by rw [numericalGenus_def, hgaps]; norm_num⟩
  have hmult : S.numericalMultiplicity = 7 := by
    refine le_antisymm
      (numericalMultiplicity_le (mem_closure_seven_witness.mpr (Or.inr (Or.inl rfl))) (by omega)) ?_
    obtain ⟨m, hm_eq⟩ : ∃ m, S.numericalMultiplicity = m := ⟨_, rfl⟩
    have hm_mem := mem_closure_seven_witness.mp (hm_eq ▸ numericalMultiplicity_mem hnum)
    have hm_pos : 0 < m := hm_eq ▸ numericalMultiplicity_pos hnum
    omega
  refine ⟨hS, hmult, le_antisymm
    (by simpa only [hmult] using ncard_ordinarizationChildren_numericalEffectivity_zero_le hnum) ?_⟩
  let S₄ := witnessChild 4 13 (by simp only [WitnessPosPred]; omega)
  let S₅ := witnessChild 5 11 (by simp only [WitnessPosPred]; omega)
  let S₆ := witnessChild 6 11 (by simp only [WitnessPosPred]; omega)
  have h4 := witnessChild_mem_leaf_children (b := 4) (a := 13) (by simp) (by simp)
    (by simp only [WitnessPosPred]; omega) (fun n hn hsmall ↦ by
      have : n = 17 := by omega
      subst this; exact ⟨7, 10, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩) hS
  have h5 := witnessChild_mem_leaf_children (b := 5) (a := 11) (by simp) (by simp)
    (by simp only [WitnessPosPred]; omega) (fun n hn hsmall ↦ by
      rcases (by omega : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 16) with rfl | rfl | rfl | rfl
      · exact ⟨5, 7, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨5, 8, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨7, 7, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨8, 8, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩) hS
  have h6 := witnessChild_mem_leaf_children (b := 6) (a := 11) (by simp) (by simp)
    (by simp only [WitnessPosPred]; omega) (fun n hn hsmall ↦ by
      rcases (by omega : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 17) with
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, 6, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨6, 7, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨7, 7, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨7, 8, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩
      · exact ⟨7, 10, by simp [WitnessPosPred], by simp [WitnessPosPred], rfl⟩) hS
  have hsub : ({S₄, S₅, S₆} : Set (AddSubmonoid ℕ)) ⊆
      {S' ∈ ordinarizationChildren S | S'.numericalEffectivity = 0} := by
    rintro T (rfl | rfl | rfl); exacts [h4.1, h5.1, h6.1]
  have hne45 : S₄ ≠ S₅ := fun h ↦ by linarith [congr_arg numericalMultiplicity h, h4.2, h5.2]
  have hne46 : S₄ ≠ S₆ := fun h ↦ by linarith [congr_arg numericalMultiplicity h, h4.2, h6.2]
  have hne56 : S₅ ≠ S₆ := fun h ↦ by linarith [congr_arg numericalMultiplicity h, h5.2, h6.2]
  have hcard3 : ({S₄, S₅, S₆} : Set (AddSubmonoid ℕ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne45, hne46]) ((Set.finite_singleton _).insert _),
      Set.ncard_pair hne56]
  exact hcard3 ▸ Set.ncard_le_ncard hsub
    ((finite_ordinarizationChildren S).subset (Set.sep_subset _ _))

end LeafChildrenBound

section EffectivityFourFamily

private lemma div_mod_decomp {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ q r : ℕ, r < m ∧ n % m = r ∧ n / m = q ∧ n = m * q + r :=
  ⟨n / m, n % m, Nat.mod_lt n hm, rfl, rfl, (Nat.div_add_mod n m).symm⟩

private lemma mod_div_of_eq (n m q r : ℕ) (hr : r < m) (h : n = m * q + r) :
    n % m = r ∧ n / m = q := by
  have hm : 0 < m := by omega
  subst h
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]
  exact ⟨rfl, rfl⟩

private lemma add_div_mod_cases {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    ∃ q₁ r₁ q₂ r₂ : ℕ, r₁ < m ∧ r₂ < m ∧
      a % m = r₁ ∧ a / m = q₁ ∧ b % m = r₂ ∧ b / m = q₂ ∧
      a = m * q₁ + r₁ ∧ b = m * q₂ + r₂ ∧
      ((r₁ + r₂ < m ∧ (a + b) % m = r₁ + r₂ ∧ (a + b) / m = q₁ + q₂) ∨
        (m ≤ r₁ + r₂ ∧ (a + b) % m = r₁ + r₂ - m ∧ (a + b) / m = q₁ + q₂ + 1)) := by
  obtain ⟨q₁, r₁, hr₁, hmod₁, hdiv₁, ha_eq⟩ := div_mod_decomp hm a
  obtain ⟨q₂, r₂, hr₂, hmod₂, hdiv₂, hb_eq⟩ := div_mod_decomp hm b
  refine ⟨q₁, r₁, q₂, r₂, hr₁, hr₂, hmod₁, hdiv₁, hmod₂, hdiv₂, ha_eq, hb_eq, ?_⟩
  by_cases hlt : r₁ + r₂ < m
  · obtain ⟨hm_ab, hd_ab⟩ := mod_div_of_eq (a + b) m (q₁ + q₂) (r₁ + r₂) hlt (by linarith)
    exact Or.inl ⟨hlt, hm_ab, hd_ab⟩
  · have hring : m * (q₁ + q₂ + 1) = m * q₁ + m * q₂ + m := by ring
    obtain ⟨hm_ab, hd_ab⟩ := mod_div_of_eq (a + b) m (q₁ + q₂ + 1) (r₁ + r₂ - m) (by omega)
      (by omega)
    exact Or.inr ⟨by omega, hm_ab, hd_ab⟩

private def mkKunzModSemigroup (j : ℕ) (P : ℕ → ℕ → Prop) (h0 : P 0 0)
    (hadd : ∀ q₁ r₁ q₂ r₂, r₁ < 2 * j + 5 → r₂ < 2 * j + 5 → P q₁ r₁ → P q₂ r₂ →
      (r₁ + r₂ < 2 * j + 5 → P (q₁ + q₂) (r₁ + r₂)) ∧
      (2 * j + 5 ≤ r₁ + r₂ → P (q₁ + q₂ + 1) (r₁ + r₂ - (2 * j + 5)))) : AddSubmonoid ℕ where
  carrier := {n : ℕ | P (n / (2 * j + 5)) (n % (2 * j + 5))}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, Nat.zero_div, Nat.zero_mod] using h0
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    obtain ⟨q₁, r₁, q₂, r₂, hr₁, hr₂, hm₁, hd₁, hm₂, hd₂, _, _, hcases⟩ :=
      add_div_mod_cases (by omega : 0 < 2 * j + 5) a b
    have hstep := hadd q₁ r₁ q₂ r₂ hr₁ hr₂ (hd₁ ▸ hm₁ ▸ ha) (hd₂ ▸ hm₂ ▸ hb)
    rcases hcases with ⟨hlt, hm_ab, hd_ab⟩ | ⟨hge, hm_ab, hd_ab⟩
    · rw [hd_ab, hm_ab]; exact hstep.1 hlt
    · rw [hd_ab, hm_ab]; exact hstep.2 hge

private def kunzParentPred (j n : ℕ) : Prop :=
  n % (2 * j + 5) = 0 ∨ j + 3 ≤ n / (2 * j + 5) + (n % (2 * j + 5) + 1) / 2

private def kunzParentSemigroup (j : ℕ) : AddSubmonoid ℕ :=
  mkKunzModSemigroup j (fun q r ↦ r = 0 ∨ j + 3 ≤ q + (r + 1) / 2) (Or.inl rfl)
    (fun _ _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)

private def kunzChildPred (j n : ℕ) : Prop :=
  n % (2 * j + 5) = 0 ∨ n % (2 * j + 5) = 2 * j + 4 ∨
    (n % (2 * j + 5) = 1 ∧ j + 3 ≤ n / (2 * j + 5)) ∨
    (2 ≤ n % (2 * j + 5) ∧ j + 3 ≤ n / (2 * j + 5) + (n % (2 * j + 5) + 1) / 2)

private def kunzChildSemigroup (j : ℕ) : AddSubmonoid ℕ :=
  mkKunzModSemigroup j
    (fun q r ↦ r = 0 ∨ r = 2 * j + 4 ∨ (r = 1 ∧ j + 3 ≤ q) ∨ (2 ≤ r ∧ j + 3 ≤ q + (r + 1) / 2))
    (Or.inl rfl) (fun _ _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)

private lemma mem_kunzParentSemigroup_iff {j n : ℕ} :
    n ∈ kunzParentSemigroup j ↔ kunzParentPred j n := Iff.rfl
private lemma mem_kunzChildSemigroup_iff {j n : ℕ} :
    n ∈ kunzChildSemigroup j ↔ kunzChildPred j n := Iff.rfl

private lemma kunzParentSemigroup_effectivity (j : ℕ) :
    (kunzParentSemigroup j).IsNumericalSemigroup ∧
      (kunzParentSemigroup j).numericalMultiplicity = 2 * j + 5 ∧
      (kunzParentSemigroup j).numericalEffectivity = 4 := by
  have hm_pos : 0 < 2 * j + 5 := by omega
  set T := kunzParentSemigroup j
  have hT_num : T.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound T).mpr
    ⟨(2 * j + 5) * (j + 3), fun n hn ↦ by
      rw [mem_kunzParentSemigroup_iff, kunzParentPred]
      obtain ⟨q, r, hr, hmod, hdiv, hn_eq⟩ := div_mod_decomp hm_pos n
      rw [hmod, hdiv]; have : j + 3 ≤ q := by nlinarith
      omega⟩
  have hT_mult : T.numericalMultiplicity = 2 * j + 5 := by
    refine le_antisymm
      (numericalMultiplicity_le (mem_kunzParentSemigroup_iff.mpr (Or.inl (Nat.mod_self _))) hm_pos)
      (by_contra fun hlt ↦ ?_)
    obtain ⟨u, hu_eq⟩ : ∃ u, T.numericalMultiplicity = u := ⟨_, rfl⟩
    have hmem := mem_kunzParentSemigroup_iff.mp (hu_eq ▸ numericalMultiplicity_mem hT_num)
    have hpos : 0 < u := hu_eq ▸ numericalMultiplicity_pos hT_num
    have hlt' : u < 2 * j + 5 := by omega
    rw [kunzParentPred, Nat.mod_eq_of_lt hlt', Nat.div_eq_of_lt hlt'] at hmem; omega
  have hT_frob : T.numericalFrobenius = (((j + 1) * (2 * j + 5) + 2 : ℕ) : ℤ) :=
    (numericalFrobenius_eq_natCast_iff T _).mpr ⟨by
      rw [mem_kunzParentSemigroup_iff, kunzParentPred]
      obtain ⟨hm_f, hd_f⟩ := mod_div_of_eq ((j + 1) * (2 * j + 5) + 2) (2 * j + 5) (j + 1) 2
        (by omega) (by ring)
      rw [hm_f, hd_f]; omega, fun n hn ↦ by
      rw [mem_kunzParentSemigroup_iff, kunzParentPred]
      obtain ⟨q, r, hr, hmod, hdiv, hn_eq⟩ := div_mod_decomp hm_pos n; rw [hmod, hdiv]
      if hqj : j + 2 ≤ q then omega else
        have : q = j + 1 ∧ 3 ≤ r := ⟨by nlinarith, by nlinarith⟩; omega⟩
  have hT_eff : T.effectiveGenerators = {(j + 2) * (2 * j + 5) + 1, (j + 2) * (2 * j + 5) + 2,
      (j + 1) * (2 * j + 5) + 3, (j + 1) * (2 * j + 5) + 4} := by
    ext s; rw [mem_effectiveGenerators_iff, mem_minimalGenerators_iff, isMinimalGenerator_iff,
      hT_frob]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hs_four ↦ ?_⟩
    · rintro ⟨⟨hs_mem, _, hs_nd⟩, hs_gt⟩
      have hs_gt' : (j + 1) * (2 * j + 5) + 2 < s := by omega
      rw [mem_kunzParentSemigroup_iff, kunzParentPred] at hs_mem
      obtain ⟨q, r, hr, hmod, hdiv, hs_eq⟩ := div_mod_decomp hm_pos s; rw [hmod, hdiv] at hs_mem
      have hgt_m : 2 * j + 5 < s := by nlinarith
      have hq_pos : 1 ≤ q := by nlinarith
      if hsm_pred : r = 0 ∨ j + 4 ≤ q + (r + 1) / 2 then
        exfalso
        have hm_mem : 2 * j + 5 ∈ T := hT_mult ▸ numericalMultiplicity_mem hT_num
        have hsm_mem : s - (2 * j + 5) ∈ T := by
          rw [mem_kunzParentSemigroup_iff, kunzParentPred]
          have hsub_q : (2 * j + 5) * (q - 1) + (2 * j + 5) = (2 * j + 5) * q := by
            calc (2 * j + 5) * (q - 1) + (2 * j + 5) = (2 * j + 5) * (q - 1 + 1) := by ring
              _ = (2 * j + 5) * q := by rw [Nat.sub_add_cancel hq_pos]
          obtain ⟨hm_s, hd_s⟩ := mod_div_of_eq (s - (2 * j + 5)) (2 * j + 5) (q - 1) r hr (by omega)
          rw [hm_s, hd_s]; omega
        exact hs_nd (2 * j + 5) hm_mem (s - (2 * j + 5)) hsm_mem hm_pos (by omega) (by omega)
      else
        rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r) with rfl | rfl | rfl | rfl | hr5
        · exact Or.inl ((show q = j + 2 by omega) ▸ hs_eq.trans (by ring))
        · exact Or.inr (Or.inl ((show q = j + 2 by omega) ▸ hs_eq.trans (by ring)))
        · exact Or.inr (Or.inr (Or.inl ((show q = j + 1 by omega) ▸ hs_eq.trans (by ring))))
        · exact Or.inr (Or.inr (Or.inr ((show q = j + 1 by omega) ▸ hs_eq.trans (by ring))))
        · exfalso; have hq : q ≤ j := by omega
          nlinarith
    · obtain ⟨q₀, r₀, hr₀_lo, hr₀_hi, hq₀_eq, rfl⟩ : ∃ q₀ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ ≤ 4 ∧
          q₀ + (r₀ + 1) / 2 = j + 3 ∧ s = (2 * j + 5) * q₀ + r₀ := by
        rcases hs_four with rfl | rfl | rfl | rfl
        · exact ⟨j + 2, 1, by omega, by omega, by omega, by ring⟩
        · exact ⟨j + 2, 2, by omega, by omega, by omega, by ring⟩
        · exact ⟨j + 1, 3, by omega, by omega, by omega, by ring⟩
        · exact ⟨j + 1, 4, by omega, by omega, by omega, by ring⟩
      obtain ⟨hs_mod, hs_div⟩ := mod_div_of_eq ((2 * j + 5) * q₀ + r₀) (2 * j + 5) q₀ r₀
        (by omega) rfl
      refine ⟨⟨by rw [mem_kunzParentSemigroup_iff, kunzParentPred, hs_mod, hs_div]; omega,
        by omega, fun a ha b hb ha0 hb0 hab ↦ ?_⟩, ?_⟩
      · rw [mem_kunzParentSemigroup_iff, kunzParentPred] at ha hb
        obtain ⟨q₁, r₁, q₂, r₂, hr₁, hr₂, hm₁, hd₁, hm₂, hd₂, ha_eq, hb_eq, hcases⟩ :=
          add_div_mod_cases hm_pos a b
        rw [hm₁, hd₁] at ha; rw [hm₂, hd₂] at hb
        have ha_pos : r₁ = 0 → 1 ≤ q₁ := fun _ ↦ by nlinarith
        have hb_pos : r₂ = 0 → 1 ≤ q₂ := fun _ ↦ by nlinarith
        rcases hcases with ⟨_, hm_ab, hd_ab⟩ | ⟨_, hm_ab, hd_ab⟩ <;>
          (rw [← hab, hs_mod] at hm_ab; rw [← hab, hs_div] at hd_ab; omega)
      · exact_mod_cast (show (j + 1) * (2 * j + 5) + 2 < (2 * j + 5) * q₀ + r₀ by
          rcases eq_or_lt_of_le (show j + 1 ≤ q₀ by omega) with rfl | hq_gt
          · have : 3 ≤ r₀ := by omega
            nlinarith
          · nlinarith)
  refine ⟨hT_num, hT_mult, ?_⟩
  rw [numericalEffectivity_def, hT_eff]
  have hnot1 : (j + 2) * (2 * j + 5) + 1 ∉ ({(j + 2) * (2 * j + 5) + 2, (j + 1) * (2 * j + 5) + 3,
      (j + 1) * (2 * j + 5) + 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rintro (h | h | h) <;> nlinarith
  have hnot2 : (j + 2) * (2 * j + 5) + 2 ∉
      ({(j + 1) * (2 * j + 5) + 3, (j + 1) * (2 * j + 5) + 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rintro (h | h) <;> nlinarith
  rw [Set.ncard_insert_of_notMem hnot1 (((Set.finite_singleton _).insert _).insert _),
    Set.ncard_insert_of_notMem hnot2 ((Set.finite_singleton _).insert _), Set.ncard_pair (by omega)]

private lemma kunzChildSemigroup_isOrdinarizationChild (j : ℕ)
    (hT_num : (kunzParentSemigroup j).IsNumericalSemigroup) :
    (kunzParentSemigroup j).IsOrdinarizationChild (kunzChildSemigroup j) := by
  have hm_pos : 0 < 2 * j + 5 := by omega
  set T := kunzParentSemigroup j; set T' := kunzChildSemigroup j
  have hT'_num : T'.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound T').mpr
    ⟨(2 * j + 5) * (j + 3), fun n hn ↦ by
      rw [mem_kunzChildSemigroup_iff, kunzChildPred]
      obtain ⟨q, r, hr, hmod, hdiv, hn_eq⟩ := div_mod_decomp hm_pos n
      rw [hmod, hdiv]; have : j + 3 ≤ q := by nlinarith
      omega⟩
  have hT'_mult : T'.numericalMultiplicity = 2 * j + 4 := by
    have h2k_mem : 2 * j + 4 ∈ T' := by
      rw [mem_kunzChildSemigroup_iff, kunzChildPred,
        Nat.mod_eq_of_lt (by omega : 2 * j + 4 < 2 * j + 5)]; exact Or.inr (Or.inl rfl)
    refine le_antisymm (numericalMultiplicity_le h2k_mem (by omega)) (by_contra fun hlt ↦ ?_)
    obtain ⟨u, hu_eq⟩ : ∃ u, T'.numericalMultiplicity = u := ⟨_, rfl⟩
    have hmem := mem_kunzChildSemigroup_iff.mp (hu_eq ▸ numericalMultiplicity_mem hT'_num)
    have hpos : 0 < u := hu_eq ▸ numericalMultiplicity_pos hT'_num
    have hlt_m : u < 2 * j + 5 := by omega
    rw [kunzChildPred, Nat.mod_eq_of_lt hlt_m, Nat.div_eq_of_lt hlt_m] at hmem; omega
  have hT'_frob : T'.numericalFrobenius = (((j + 2) * (2 * j + 5) + 1 : ℕ) : ℤ) :=
    (numericalFrobenius_eq_natCast_iff T' _).mpr ⟨by
      rw [mem_kunzChildSemigroup_iff, kunzChildPred]
      obtain ⟨hm_f, hd_f⟩ := mod_div_of_eq ((j + 2) * (2 * j + 5) + 1) (2 * j + 5) (j + 2) 1
        (by omega) (by ring)
      rw [hm_f, hd_f]; omega, fun n hn ↦ by
      rw [mem_kunzChildSemigroup_iff, kunzChildPred]
      obtain ⟨q, r, hr, hmod, hdiv, hn_eq⟩ := div_mod_decomp hm_pos n; rw [hmod, hdiv]
      if hqj : j + 3 ≤ q then omega else
        have : q = j + 2 ∧ 2 ≤ r := ⟨by nlinarith, by nlinarith⟩; omega⟩
  have hT'_ne_ord : T' ≠ ordinaryNumericalSemigroup T'.numericalGenus := fun hEq ↦ by
    have h2k_ord : 2 * j + 4 ∈ ordinaryNumericalSemigroup T'.numericalGenus := by
      rw [← hEq, mem_kunzChildSemigroup_iff, kunzChildPred,
        Nat.mod_eq_of_lt (by omega : 2 * j + 4 < 2 * j + 5)]; exact Or.inr (Or.inl rfl)
    have ha_not_ord : (j + 2) * (2 * j + 5) + 1 ∉
        ordinaryNumericalSemigroup T'.numericalGenus :=
      hEq ▸ ((numericalFrobenius_eq_natCast_iff T' ((j + 2) * (2 * j + 5) + 1)).mp hT'_frob).1
    rw [mem_ordinaryNumericalSemigroup_iff] at h2k_ord ha_not_ord
    have : 2 * j + 4 < (j + 2) * (2 * j + 5) + 1 := by nlinarith
    omega
  have hstep : T'.ordinarizationStep = T := SetLike.ext' (by
    rw [coe_ordinarizationStep_of_ne hT'_num hT'_ne_ord, hT'_mult, hT'_frob, Int.toNat_natCast]
    ext n; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe, T', T,
      mem_kunzChildSemigroup_iff, mem_kunzParentSemigroup_iff, kunzChildPred, kunzParentPred]
    obtain ⟨q, r, hr, hmod, hdiv, hn_eq⟩ := div_mod_decomp hm_pos n; rw [hmod, hdiv]
    have hn_2k : n = 2 * j + 4 ↔ q = 0 ∧ r = 2 * j + 4 :=
      ⟨fun hEq ↦ by
        obtain ⟨hm1, hd1⟩ := mod_div_of_eq n (2 * j + 5) 0 (2 * j + 4) (by omega) (by omega)
        omega, fun ⟨hq0, hr2k⟩ ↦ by subst hq0 hr2k; omega⟩
    have hn_km1 : n = (j + 2) * (2 * j + 5) + 1 ↔ q = j + 2 ∧ r = 1 :=
      ⟨fun hEq ↦ by
        obtain ⟨hm1, hd1⟩ := mod_div_of_eq n (2 * j + 5) (j + 2) 1 (by omega) (by linarith)
        omega, fun ⟨hqk, hr1⟩ ↦ by rw [hn_eq, hqk, hr1]; ring⟩
    rw [hn_2k, hn_km1]; omega)
  have hg_eq : T'.numericalGenus = T.numericalGenus := by
    rw [← hstep, numericalGenus_ordinarizationStep]
  exact (isOrdinarizationChild_def T T').mpr ⟨hT_num, hT'_num, hg_eq, hg_eq ▸ hT'_ne_ord, hstep⟩

/-- There exist infinitely many numerical semigroups `S` with effectivity `h(S) = 4` that have at
least one child in the ordinarization tree. -/
theorem infinite_numericalEffectivity_four_ordinarizationChildren_nonempty :
    {S : AddSubmonoid ℕ |
      S.IsNumericalSemigroup ∧ S.numericalEffectivity = 4 ∧
        (ordinarizationChildren S).Nonempty}.Infinite := by
  have hinj : Function.Injective kunzParentSemigroup := fun i j hij ↦ by
    have hi := (kunzParentSemigroup_effectivity i).2.1
    have hj := (kunzParentSemigroup_effectivity j).2.1
    have hmult := congr_arg numericalMultiplicity hij; omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨hnum, _, heff⟩ := kunzParentSemigroup_effectivity j
  exact ⟨hnum, heff, ⟨kunzChildSemigroup j,
    mem_ordinarizationChildren_iff.mpr (kunzChildSemigroup_isOrdinarizationChild j hnum)⟩⟩

end EffectivityFourFamily

end Papers.arxiv_2506_10222
