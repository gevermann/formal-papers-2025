module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.RecursiveCharacterization

/-!
# Counterexamples and Non-Vacuity Witnesses for Slice Characterizations

Compiling counterexamples for the domain, index-`0` slice disjointness, cardinality-bound, and
standardization conditions in `\label{thm: pinCharacter}` and `\label{cor:pinCharacter}`, together
with positive and negative admissibility witnesses, proved under standard Lean axioms.

## Main declarations

- `source_erratum_pinCharacter_empty_d_gt`,
  `source_erratum_pinCharacter_index_zero_collision`,
  `source_erratum_pinCharacter_standardize_needed`,
  `source_erratum_pinCharacter_m_one`.
- `source_erratum_corPinCharacter_empty_d_gt`,
  `source_erratum_corPinCharacter_index_zero_collision`,
  `source_erratum_corPinCharacter_standardize_needed`,
  `source_erratum_corPinCharacter_missing_card_bound`.
- `example_pinCharacter_positive_two_five`, `example_pinCharacter_negative_two_five`.

## Source correspondence

Corresponds to Section 2.1 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 656–725; `\label{thm: pinCharacter}`, `\label{cor:pinCharacter}`).
Provides the compiling Lean 4 counterexamples documented in Items 3 and 4 of
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section ErrataAndCharacterizationWitnesses

private lemma standardizeFinset_eq_empty_of_subset {m n : ℕ} (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (A : Finset (WreathElem m n)) (hA : ∀ z ∈ A, z.coordOf ∈ S) :
    standardizeFinset m n S k hk A = ∅ := by
  ext y; rw [mem_standardizeFinset_iff hk]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro z hz hzA _; exact hz (hA z hzA)

private lemma empty_mem_image_apsFinset_one {m n d : ℕ} (hm : 1 ≤ m) :
    (∅ : Finset (WreathElem m n)) ∈ (apsFinset 1 n d).image (psiFinsetLe hm) :=
  Finset.mem_image.mpr ⟨∅, empty_mem_apsFinset Nat.one_pos, psiFinsetLe_empty _⟩

private lemma singleton_mk_two_four_not_mem :
    ({WreathElem.mk (0 : Fin 1) (2 : Fin 4)} : Finset (WreathElem 1 4)) ∉ apsFinset 1 4 1 := by
  rw [← apsOrderFinset_wreathElem_one, mem_apsOrderFinset_iff_ballot]; rintro ⟨_, hballot⟩
  have hb := hballot (WreathElem.mk 0 2) (Finset.mem_singleton_self _)
  have hf1 : ({WreathElem.mk (0 : Fin 1) (2 : Fin 4)} : Finset (WreathElem 1 4)).filter
      (· ≤ WreathElem.mk 0 2) = {WreathElem.mk 0 2} := by simp
  rw [hf1, Finset.card_singleton] at hb
  have hsub : Finset.univ.filter (· < WreathElem.mk (0 : Fin 1) (2 : Fin 4)) ⊆
      {WreathElem.mk (0 : Fin 1) (3 : Fin 4)} := fun z hz ↦ by
    have hlt := (Finset.mem_filter.mp hz).2
    conv_lhs at hlt => rw [← WreathElem.mk_expOf_coordOf Nat.one_pos z]
    rw [WreathElem.mk_lt_mk_iff Nat.one_pos] at hlt
    rcases hlt with h | ⟨_, hc⟩
    · exact absurd (Fin.lt_def.mp h) (by omega)
    · have h3 : z.coordOf = 3 := by
        have hlt3 : 2 < z.coordOf.val := hc; have hlt4 := z.coordOf.isLt; exact Fin.ext (by omega)
      rw [Finset.mem_singleton, ← WreathElem.mk_expOf_coordOf Nat.one_pos z, h3]; congr 1
  have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega

private lemma singleton_mk_zero_one_two_five_mem :
    ({WreathElem.mk (0 : Fin 2) (0 : Fin 5), WreathElem.mk 1 2} : Finset (WreathElem 2 5)) ∈
      apsFinset 2 5 2 := by
  have hm : 0 < 2 := by decide
  let exp : Fin 5 → Fin 2 := fun k ↦ if k.val = 1 then 0 else 1
  let crd : Fin 5 → Fin 5 := fun k ↦ match k.val with
    | 4 => 4 | 3 => 2 | 2 => 3 | 1 => 0 | _ => 1
  let inv : Fin 5 → Fin 5 := fun c ↦ match c.val with
    | 4 => 4 | 2 => 3 | 3 => 2 | 0 => 1 | _ => 0
  have hf : Function.Injective fun j ↦ (WreathElem.mk (exp j) (crd j)).coordOf := fun k₁ k₂ h ↦ by
    simp only [WreathElem.coordOf_mk hm] at h
    have hi : ∀ k : Fin 5, inv (crd k) = k := by decide
    rw [← hi k₁, ← hi k₂, h]
  refine mem_apsFinset_iff.mpr ⟨hm, Finset.card_le_two,
    EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf, ?_⟩
  rw [EquivariantWreathPerm.pin_ofBaseFn_pair hm exp crd hf 1 3 fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_ofBaseFn_mk_iff hm exp crd hf]; fin_cases k <;> decide]; rfl

private lemma pair_coll_slices :
    let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
    piSlice ⟨0, by decide⟩ P = {WreathElem.mk 0 1} ∧
    piSlice ⟨1, by decide⟩ P = {WreathElem.mk 1 1} ∧
    P \ piSlice ⟨1, by decide⟩ P = {WreathElem.mk 0 1} ∧ P ∉ apsFinset 2 5 2 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
  have hpi0 : piSlice ⟨0, by decide⟩ P = {WreathElem.mk 0 1} := by
    ext z; simp only [mem_piSlice_iff, P, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · rw [WreathElem.expOf_mk hm] at h; exact absurd h (by decide)
    · rintro rfl; exact ⟨Or.inl rfl, WreathElem.expOf_mk hm _ _⟩
  have hpi1 : piSlice ⟨1, by decide⟩ P = {WreathElem.mk 1 1} := by
    ext z; simp only [mem_piSlice_iff, P, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [WreathElem.expOf_mk hm] at h; exact absurd h (by decide)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, WreathElem.expOf_mk hm _ _⟩
  have hdiff : P \ piSlice ⟨1, by decide⟩ P = {WreathElem.mk 0 1} := by
    rw [hpi1]; ext z; simp only [Finset.mem_sdiff, P, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, fun h' ↦
      absurd (WreathElem.mk_eq_mk_iff.mp (h.symm.trans h')).1 (by decide)⟩⟩
  refine ⟨hpi0, hpi1, hdiff, fun hmem ↦ ?_⟩
  have hdisj := disjoint_wNormSet_piSlice_of_mem_apsAllFinset
    (apsFinset_subset_apsAllFinset 2 5 2 hmem) (by decide : (0 : Fin 2) ≠ 1)
  have hx : ∀ a : Fin 2, (1 : Fin 5) ∈ wNormSet (piSlice a P) := fun a ↦
    mem_wNormSet_iff.mpr ⟨WreathElem.mk a 1, mem_piSlice_iff.mpr
      ⟨by fin_cases a <;> simp [P], WreathElem.expOf_mk hm _ _⟩, WreathElem.coordOf_mk hm _ _⟩
  exact Finset.disjoint_left.mp hdisj (hx 0) (hx 1)

/-- Case (a) for `\label{thm: pinCharacter}` (`Arxiv.tex` line 660): placing `d ≤ ⌊(n-1)/2⌋`
inside the `iff` fails on `P = ∅ ∈ APS_3(2, 5)`. -/
theorem source_erratum_pinCharacter_empty_d_gt :
    (∅ : Finset (WreathElem 2 5)) ∈ apsFinset 2 5 3 ∧ ¬ (3 ≤ (5 - 1) / 2) :=
  ⟨empty_mem_apsFinset (by decide), by decide⟩

/-- Case (b) for `\label{thm: pinCharacter}` (`Arxiv.tex` line 661): restricting pairwise
disjointness to `j ≠ i ∈ [m - 1]` (excluding slice `0`) fails on
`P = {ξ^0(2), ξ^1(2)} ∉ APS_2(2, 5)`. -/
theorem source_erratum_pinCharacter_index_zero_collision :
    let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
    2 ≤ (5 - 1) / 2 ∧
    (∀ i j : Fin 2, 1 ≤ i.val → 1 ≤ j.val → i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
    standardizeFinset 2 5 (wNormSet (piSlice ⟨0, by decide⟩ P))
        (piSlice ⟨0, by decide⟩ P).card (card_wNormSet_piSlice _ P)
        (P \ piSlice ⟨0, by decide⟩ P) ∈
      (apsFinset (2 - 1) (5 - (piSlice ⟨0, by decide⟩ P).card)
        (2 - (piSlice ⟨0, by decide⟩ P).card)).image (psiFinsetLe (by decide : 2 - 1 ≤ 2)) ∧
    P ∉ apsFinset 2 5 2 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
  rcases pair_coll_slices with ⟨hpi0, _, _, hnot⟩
  have hstd_empty := standardizeFinset_eq_empty_of_subset (wNormSet (piSlice ⟨0, by decide⟩ P))
    (piSlice ⟨0, by decide⟩ P).card (card_wNormSet_piSlice _ P) (P \ piSlice ⟨0, by decide⟩ P)
    fun z hz ↦ by
      rw [Finset.mem_sdiff, hpi0] at hz
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hz.1.resolve_left hz.2, WreathElem.coordOf_mk hm, hpi0]
      exact mem_wNormSet_iff.mpr ⟨WreathElem.mk 0 1, Finset.mem_singleton_self _,
        WreathElem.coordOf_mk hm _ _⟩
  refine ⟨by decide, fun i j hi hj hij ↦ by omega, ?_, hnot⟩
  rw [hstd_empty]; exact empty_mem_image_apsFinset_one (by decide : 1 ≤ 2)


/-- Case (c) for `\label{thm: pinCharacter}` (`Arxiv.tex` line 662): without order-preserving
standardization onto `[5] \ {1}`, `{ξ^0(1), ξ^1(3)} ∈ APS_2(2, 5)` would fail literal membership
in `Ψ_1(APS_1(1, 4))`. -/
theorem source_erratum_pinCharacter_standardize_needed :
    ({WreathElem.mk (0 : Fin 2) (0 : Fin 5), WreathElem.mk 1 2} : Finset (WreathElem 2 5)) ∈
      apsFinset 2 5 2 ∧
    ({WreathElem.mk (1 : Fin 2) (2 : Fin 4)} : Finset (WreathElem 2 4)) ∉
      (apsFinset 1 4 1).image (psiFinset 1 4 1) := by
  refine ⟨singleton_mk_zero_one_two_five_mem, fun hmem ↦ ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨R, hR, hReq⟩
  have hReq' : R = {WreathElem.mk (0 : Fin 1) (2 : Fin 4)} := by
    apply psiFinset_injective 1 4 1; rw [hReq, psiFinset_def, Finset.map_singleton]
    congr 1; simp only [RelEmbedding.coe_toEmbedding]; rw [WreathElem.psiEmb_mk]; rfl
  rw [hReq'] at hR; exact singleton_mk_two_four_not_mem hR

/-- Case (c) for `\label{thm: pinCharacter}` (`Arxiv.tex` line 657): `m = 1` fails because
`m - 1 = 0` makes `APS_*(0, *) = ∅`, whereas `∅ ∈ APS_1(1, 3)`. -/
theorem source_erratum_pinCharacter_m_one :
    (∅ : Finset (WreathElem 1 3)) ∈ apsFinset 1 3 1 ∧
    standardizeFinset 1 3 (wNormSet (piSlice ⟨0, Nat.one_pos⟩ (∅ : Finset (WreathElem 1 3))))
        (piSlice ⟨0, Nat.one_pos⟩ (∅ : Finset (WreathElem 1 3))).card
        (card_wNormSet_piSlice _ ∅)
        ((∅ : Finset (WreathElem 1 3)) \ piSlice ⟨0, Nat.one_pos⟩ ∅) ∉
      (apsFinset (1 - 1) (3 - (piSlice ⟨0, Nat.one_pos⟩ (∅ : Finset (WreathElem 1 3))).card)
        (1 - (piSlice ⟨0, Nat.one_pos⟩ (∅ : Finset (WreathElem 1 3))).card)).image
          (psiFinsetLe (by decide : 1 - 1 ≤ 1)) := by
  refine ⟨empty_mem_apsFinset Nat.one_pos, fun hmem ↦ ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨_, hR, _⟩
  exact absurd (mem_apsFinset_iff.mp hR).1 (by decide)

/-- Case (a) for `\label{cor:pinCharacter}` (`Arxiv.tex` line 698): placing `d ≤ ⌊(n-1)/2⌋`
inside the `iff` fails on `P = ∅ ∈ APS_3(2, 5)`. -/
theorem source_erratum_corPinCharacter_empty_d_gt :
    (∅ : Finset (WreathElem 2 5)) ∈ apsFinset 2 5 3 ∧ ¬ (3 ≤ (5 - 1) / 2) :=
  source_erratum_pinCharacter_empty_d_gt

/-- Case (b) for `\label{cor:pinCharacter}` (`Arxiv.tex` line 699): excluding index `0` from
slice disjointness allows `P = {ξ^0(2), ξ^1(2)} ∉ APS_2(2, 5)` to satisfy (1)–(3). -/
theorem source_erratum_corPinCharacter_index_zero_collision :
    let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
    2 ≤ (5 - 1) / 2 ∧
    (∀ i j : Fin 2, 1 ≤ i.val → 1 ≤ j.val → i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
    (∃ hk : (wNormSet (P \ piSlice ⟨1, by decide⟩ P)).card =
        ∑ j ∈ Finset.univ.erase ⟨1, by decide⟩, (piSlice j P).card,
      standardizeFinset 2 5 (wNormSet (P \ piSlice ⟨1, by decide⟩ P)) _ hk
          (piSlice ⟨1, by decide⟩ P) ∈
        (apsFinset 1 (5 - ∑ j ∈ Finset.univ.erase ⟨1, by decide⟩, (piSlice j P).card)
          (piSlice ⟨1, by decide⟩ P).card).image (psiFinsetLe (by decide : 1 ≤ 2))) ∧
    P ∉ apsFinset 2 5 2 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 1, WreathElem.mk 1 1}
  rcases pair_coll_slices with ⟨hpi0, hpi1, hdiff, hnot⟩
  have hk : (wNormSet (P \ piSlice ⟨1, by decide⟩ P)).card =
      ∑ j ∈ Finset.univ.erase ⟨1, by decide⟩, (piSlice j P).card := by
    have her : (Finset.univ.erase (⟨1, by decide⟩ : Fin 2)) = {⟨0, by decide⟩} := by decide
    rw [hdiff, her, Finset.sum_singleton, hpi0, wNormSet_def, Finset.image_singleton,
      Finset.card_singleton, Finset.card_singleton]
  have hstd_empty := standardizeFinset_eq_empty_of_subset _ _ hk (piSlice ⟨1, by decide⟩ P)
    fun z hz ↦ by
      rw [hpi1, Finset.mem_singleton] at hz; rw [hz, WreathElem.coordOf_mk hm, hdiff]
      exact mem_wNormSet_iff.mpr ⟨WreathElem.mk 0 1, Finset.mem_singleton_self _,
        WreathElem.coordOf_mk hm _ _⟩
  refine ⟨by decide, fun i j hi hj hij ↦ by omega, ⟨hk, ?_⟩, hnot⟩
  rw [hstd_empty]; exact empty_mem_image_apsFinset_one (by decide : 1 ≤ 2)

/-- Case (c) for `\label{cor:pinCharacter}` (`Arxiv.tex` line 700): without order-preserving
standardization onto `[5] \ {1}`, `{ξ^0(1), ξ^1(3)} ∈ APS_2(2, 5)` would fail literal
membership in `Ψ_1(APS_1(1, 4))`. -/
theorem source_erratum_corPinCharacter_standardize_needed :
    ({WreathElem.mk (0 : Fin 2) (0 : Fin 5), WreathElem.mk 1 2} : Finset (WreathElem 2 5)) ∈
      apsFinset 2 5 2 ∧
    ({WreathElem.mk (1 : Fin 2) (2 : Fin 4)} : Finset (WreathElem 2 4)) ∉
      (apsFinset 1 4 1).image (psiFinset 1 4 1) :=
  source_erratum_pinCharacter_standardize_needed

/-- Case (d) for `\label{cor:pinCharacter}` (`Arxiv.tex` lines 694–702): omitting `#P ≤ d`
allows `P = {ξ^0(1), ξ^0(2), ξ^0(3)} ∉ APS_2(2, 7)` to satisfy conditions (1)–(3). -/
theorem source_erratum_corPinCharacter_missing_card_bound :
    let P : Finset (WreathElem 2 7) := {WreathElem.mk 0 0, WreathElem.mk 0 1, WreathElem.mk 0 2}
    2 ≤ (7 - 1) / 2 ∧
    (∀ i j : Fin 2, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
    (∃ hk : (wNormSet (P \ piSlice ⟨1, by decide⟩ P)).card =
        ∑ j ∈ Finset.univ.erase ⟨1, by decide⟩, (piSlice j P).card,
      standardizeFinset 2 7 (wNormSet (P \ piSlice ⟨1, by decide⟩ P)) _ hk
          (piSlice ⟨1, by decide⟩ P) ∈
        (apsFinset 1 (7 - ∑ j ∈ Finset.univ.erase ⟨1, by decide⟩, (piSlice j P).card)
          (piSlice ⟨1, by decide⟩ P).card).image (psiFinsetLe (by decide : 1 ≤ 2))) ∧
    P ∉ apsFinset 2 7 2 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 7) := {WreathElem.mk 0 0, WreathElem.mk 0 1, WreathElem.mk 0 2}
  have hpi1 : piSlice ⟨1, by decide⟩ P = ∅ := by
    ext z; simp only [mem_piSlice_iff, P, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) <;> rw [WreathElem.expOf_mk hm] <;> decide
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint _ (wNormSet (piSlice ⟨1, by decide⟩ P)); rw [hpi1]; simp [wNormSet_def]
    · change Disjoint (wNormSet (piSlice ⟨1, by decide⟩ P)) _; rw [hpi1]; simp [wNormSet_def]
    · exact absurd rfl hij
  have hk := card_wNormSet_piSlice_rest_eq ⟨1, by decide⟩ hdisj
  have hstd := standardizeFinset_eq_empty_of_subset _ _ hk (piSlice ⟨1, by decide⟩ P)
    fun z hz ↦ by rw [hpi1] at hz; exact absurd hz (Finset.notMem_empty _)
  refine ⟨by decide, hdisj, ⟨hk, ?_⟩, fun hmem ↦ ?_⟩
  · rw [hstd]; exact empty_mem_image_apsFinset_one (by decide : 1 ≤ 2)
  · have hcard : P.card ≤ 2 := (mem_apsFinset_iff.mp hmem).2.1
    have h01 : WreathElem.mk (0 : Fin 2) (0 : Fin 7) ∉
        ({WreathElem.mk 0 1, WreathElem.mk 0 2} : Finset (WreathElem 2 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, WreathElem.mk_eq_mk_iff]; decide
    have h12 : WreathElem.mk (0 : Fin 2) (1 : Fin 7) ≠ WreathElem.mk 0 2 := by
      rw [ne_eq, WreathElem.mk_eq_mk_iff]; decide
    have hPc : P.card = 3 := by
      dsimp only [P]; rw [Finset.card_insert_of_notMem h01, Finset.card_pair h12]
    omega

/-- Positive non-vacuity witness for `mem_apsFinset_iff_zeroSlice`, `mem_apsFinset_iff_topSlice`,
and `apsFinsetZeroSliceEquiv`: `{ξ^0(1), ξ^1(3)} ∈ APS_2(2, 5)`. -/
theorem example_pinCharacter_positive_two_five :
    let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 0, WreathElem.mk 1 2}
    (P.card ≤ 2 ∧ P.card ≤ (5 - 1) / 2 ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
      standardizeFinset 2 5 (wNormSet (piSlice ⟨0, by decide⟩ P))
          (piSlice ⟨0, by decide⟩ P).card (card_wNormSet_piSlice _ P)
          (P \ piSlice ⟨0, by decide⟩ P) ∈
        (apsFinset (2 - 1) (5 - (piSlice ⟨0, by decide⟩ P).card)
          (2 - (piSlice ⟨0, by decide⟩ P).card)).image (psiFinsetLe (by decide : 2 - 1 ≤ 2))) ∧
    P ∈ apsFinset 2 5 2 ∧ wNormSet (piSlice ⟨0, by decide⟩ P) = {(0 : Fin 5)} := by
  let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 0, WreathElem.mk 1 2}
  have hP := singleton_mk_zero_one_two_five_mem; have hm : 0 < 2 := by decide
  have hw : wNormSet (piSlice ⟨0, by decide⟩ P) = {(0 : Fin 5)} := by
    ext x; simp only [mem_wNormSet_iff, mem_piSlice_iff, P, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨WreathElem.mk 0 0,
      ⟨Or.inl rfl, WreathElem.expOf_mk hm _ _⟩, WreathElem.coordOf_mk hm _ _⟩⟩
    rintro ⟨z, ⟨rfl | rfl, he⟩, rfl⟩
    · exact WreathElem.coordOf_mk hm _ _
    · rw [WreathElem.expOf_mk hm] at he; exact absurd he (by decide)
  exact ⟨(mem_apsFinset_iff_zeroSlice (by decide : 2 ≤ 2) P).mp hP, hP, hw⟩

/-- Negative sharpness witness for `mem_apsFinset_iff_zeroSlice`: `{ξ^0(1), ξ^1(4)} ∉ APS_2(2, 5)`
satisfies `#P ≤ 2`, `#P ≤ 2`, and slice disjointness, yet fails standardization. -/
theorem example_pinCharacter_negative_two_five :
    let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 0, WreathElem.mk 1 3}
    P.card ≤ 2 ∧ P.card ≤ (5 - 1) / 2 ∧
    (∀ i j : Fin 2, i ≠ j → Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P))) ∧
    P ∉ apsFinset 2 5 2 := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 5) := {WreathElem.mk 0 0, WreathElem.mk 1 3}
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      Disjoint (wNormSet (piSlice i P)) (wNormSet (piSlice j P)) := fun i j hij ↦ by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    rcases mem_wNormSet_iff.mp h1 with ⟨z₁, hz₁, rfl⟩
    rcases mem_wNormSet_iff.mp h2 with ⟨z₂, hz₂, heq⟩
    rcases mem_piSlice_iff.mp hz₁ with ⟨hz₁P, he₁⟩; rcases mem_piSlice_iff.mp hz₂ with ⟨hz₂P, he₂⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz₁P hz₂P
    rcases hz₁P with rfl | rfl <;> rcases hz₂P with rfl | rfl
    · exact hij (he₁.symm.trans he₂)
    · rw [WreathElem.coordOf_mk hm, WreathElem.coordOf_mk hm] at heq; exact absurd heq (by decide)
    · rw [WreathElem.coordOf_mk hm, WreathElem.coordOf_mk hm] at heq; exact absurd heq (by decide)
    · exact hij (he₁.symm.trans he₂)
  refine ⟨Finset.card_le_two, Finset.card_le_two, hdisj, fun hmem ↦ ?_⟩
  rcases (mem_apsFinset_iff.mp hmem).2.2 with ⟨w, hw⟩
  rcases (EquivariantWreathPerm.mem_pin_iff hm w (WreathElem.mk 1 3)).mp (by rw [hw]; simp) with
    ⟨k, hk, hwk⟩
  rcases (EquivariantWreathPerm.isPeakAt_iff hm w k).mp hk with ⟨_, hk1, hlt_l, hlt_r⟩
  have hne : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin 5) ≠
      ⟨k.val + 1, hk1⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hexp_c : ∀ u : WreathElem 2 5, u < WreathElem.mk 1 3 → u.coordOf = 4 := fun u hu ↦ by
    rw [← WreathElem.mk_expOf_coordOf hm u, WreathElem.mk_lt_mk_iff hm] at hu
    rcases hu with hexp | ⟨_, hcoord⟩
    · have : 1 < u.expOf.val := hexp; omega
    · exact Fin.ext (by have := u.coordOf.isLt; have hc : 3 < u.coordOf.val := hcoord; omega)
  exact hne (EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w
    ((hexp_c _ (by simpa [hwk] using hlt_l)).trans (hexp_c _ (by simpa [hwk] using hlt_r)).symm))

end ErrataAndCharacterizationWitnesses

end Papers.arxiv_2510_03580
