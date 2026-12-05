module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karianne Calta, Timothy E. Goldberg, Lauren
   L. Rose, "How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in
   AG(7,2)", arXiv:2501.11173, https://arxiv.org/abs/2501.11173v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11173.QuadsAndSmallCaps
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Classification of $7$-Dimensional Caps of Size $10$ in $\mathrm{AG}(n, 2)$

This module classifies $7$-dimensional $10$-caps in $\mathrm{AG}(n, 2)$ and $\mathrm{AG}(7, 2)$
into extended basis types, dependent-set templates, and affine equivalence classes, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11173.fitsTemplate_template10_754_of_hasBasisExtendedType`,
  `Papers.arxiv_2501_11173.fitsTemplate_template10_552_of_hasBasisExtendedType`,
  `Papers.arxiv_2501_11173.fitsTemplate_template10_553_of_hasBasisExtendedType`,
  `Papers.arxiv_2501_11173.fitsTemplate_template10_754_iff`,
  `Papers.arxiv_2501_11173.fitsTemplate_template10_552_iff`,
  `Papers.arxiv_2501_11173.fitsTemplate_template10_553_iff`: bidirectional bridges between
  extended basis types `7-5-(4)`, `5-5-(2)`, `5-5-(3)` and explicit dependent-set templates for
  $7$-dimensional $10$-element subsets.
* `Papers.arxiv_2501_11173.card_sdiff_and_basisSupport_mem_three_five_seven_of_dim7_card_ten`,
  `Papers.arxiv_2501_11173.hasBasisExtendedType_of_dim7_10cap`,
  `Papers.arxiv_2501_11173.fitsTemplate_of_dim7_10cap`: odd support sizes `{3, 5, 7}` for
  general $7$-dimensional $10$-element sets and the trichotomy `7-5-(4)`, `5-5-(2)`, `5-5-(3)` for
  set bases of $7$-dimensional $10$-caps.
* `Papers.arxiv_2501_11173.exists_basis_552_of_754`,
  `Papers.arxiv_2501_11173.exists_basis_552_of_basisType_75`,
  `Papers.arxiv_2501_11173.exists_basis_754_of_552`: bidirectional affine basis exchange between
  bases of extended type `7-5-(4)` and `5-5-(2)`.
* `Papers.arxiv_2501_11173.isCap_iff_exists_basis_552_or_553`: characterization of caps among
  $7$-dimensional $10$-element subsets of $\mathrm{AG}(n, 2)$.
* `Papers.arxiv_2501_11173.card_activeInDepRel_of_hasBasisExtendedType_552`,
  `Papers.arxiv_2501_11173.card_activeInDepRel_of_hasBasisExtendedType_553`,
  `Papers.arxiv_2501_11173.not_affinelyEquivalent_of_basis_552_of_basis_553`,
  `Papers.arxiv_2501_11173.basis_characterization_of_dim7_10cap_552`,
  `Papers.arxiv_2501_11173.basis_characterization_of_dim7_10cap_553`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim7_10caps`,
  `Papers.arxiv_2501_11173.natCard_quotient_10caps_ag2_7`,
  `Papers.arxiv_2501_11173.rep10_552`, `Papers.arxiv_2501_11173.rep10_553`: active-element
  invariants (`10` vs. `9`), non-equivalence of the two classes, full basis characterizations,
  explicit representatives in $\mathrm{AG}(7, 2)$, and equivalence-class counts.

## Source correspondence

* `arXiv:2501.11173v1`, Section 2: Example 2.6 (odd basis support sizes `3`, `5`, `7` for sets of
  size $10$ with basis of size $8$), Example 2.9, and Example 2.11.
* `arXiv:2501.11173v1`, Section 5: Table 1, Remark 5.2, Theorem 5.3, Theorem 5.4, and Corollary 5.5.

## Formalization Notes

None.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Template-matching bridges for $7$-dimensional $10$-element sets -/

private theorem unpack_hasBasisExtendedType_two_dim7 {n s₀ s₁ p₀₁ : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [s₀, s₁] [p₀₁]) :
    IsSetBasis B C ∧ B.card = 8 ∧ ∃ x : Fin 2 ≃ ↑(C \ B),
      (∀ j : Fin 2, basisSupport B (x j : AG2 n) ⊆ B) ∧
      (basisSupport B (x 0 : AG2 n)).card = s₀ ∧ (basisSupport B (x 1 : AG2 n)).card = s₁ ∧
      (basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card = p₀₁ := by
  obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  obtain ⟨_, _, hind, hspan⟩ := (isSetBasis_def B C).mp hB
  let x₂ : Fin 2 ≃ ↑(C \ B) := x
  have hFB : ∀ j : Fin 2, basisSupport B (x₂ j : AG2 n) ⊆ B := fun j ↦ basisSupport_subset hind
    (by rw [hspan]; exact mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp (x₂ j).2).1)
  have hs : [s₀, s₁] =
      [(basisSupport B (x₂ 0 : AG2 n)).card, (basisSupport B (x₂ 1 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₂] using hsizes
  have hp : [p₀₁] = [(basisSupport B (x₂ 0 : AG2 n) ∩ basisSupport B (x₂ 1 : AG2 n)).card] := by
    simpa [orderedPairInterCards_two, x₂] using hpairs
  simp only [List.cons.injEq, and_true] at hs hp
  exact ⟨hB, hB.card_eq_dim_add_one hdim, x₂, hFB, hs.1.symm, hs.2.symm, hp.symm⟩

/-- Every set basis `B` of a `7`-dimensional set `C` with extended type `7-5-(4)` fits
`template10_754`. -/
theorem fitsTemplate_template10_754_of_hasBasisExtendedType {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [7, 5] [4]) :
    FitsTemplate B C template10_754 := by
  obtain ⟨hB, hB8, x, hFB, h0, h1, h01⟩ := unpack_hasBasisExtendedType_two_dim7 hdim hext
  obtain ⟨a, ha⟩ := match_template10_754 hFB hB8 h0 h1 h01
  exact fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩

/-- Every set basis `B` of a `7`-dimensional set `C` with extended type `5-5-(2)` fits
`template10_552`. -/
theorem fitsTemplate_template10_552_of_hasBasisExtendedType {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5] [2]) :
    FitsTemplate B C template10_552 := by
  obtain ⟨hB, hB8, x, hFB, h0, h1, h01⟩ := unpack_hasBasisExtendedType_two_dim7 hdim hext
  obtain ⟨a, ha⟩ := match_template10_552 hFB hB8 h0 h1 h01
  exact fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩

/-- Every set basis `B` of a `7`-dimensional set `C` with extended type `5-5-(3)` fits
`template10_553`. -/
theorem fitsTemplate_template10_553_of_hasBasisExtendedType {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5] [3]) :
    FitsTemplate B C template10_553 := by
  obtain ⟨hB, hB8, x, hFB, h0, h1, h01⟩ := unpack_hasBasisExtendedType_two_dim7 hdim hext
  obtain ⟨a, ha⟩ := match_template10_553 hFB hB8 h0 h1 h01
  exact fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩

/-- Any set basis fitting `template10_754` has extended type `7-5-(4)`. -/
theorem hasBasisExtendedType_of_fitsTemplate_template10_754 {n : ℕ} {B C : Finset (AG2 n)}
    (hfit : FitsTemplate B C template10_754) : HasBasisExtendedType B C [7, 5] [4] :=
  hasBasisExtendedType_of_fitsTemplate2 hfit 7 5 4 (by decide) (by decide) (by decide)

/-- Any set basis fitting `template10_552` has extended type `5-5-(2)`. -/
theorem hasBasisExtendedType_of_fitsTemplate_template10_552 {n : ℕ} {B C : Finset (AG2 n)}
    (hfit : FitsTemplate B C template10_552) : HasBasisExtendedType B C [5, 5] [2] :=
  hasBasisExtendedType_of_fitsTemplate2 hfit 5 5 2 (by decide) (by decide) (by decide)

/-- Any set basis fitting `template10_553` has extended type `5-5-(3)`. -/
theorem hasBasisExtendedType_of_fitsTemplate_template10_553 {n : ℕ} {B C : Finset (AG2 n)}
    (hfit : FitsTemplate B C template10_553) : HasBasisExtendedType B C [5, 5] [3] :=
  hasBasisExtendedType_of_fitsTemplate2 hfit 5 5 3 (by decide) (by decide) (by decide)

/-- On a `7`-dimensional set `C`, fitting `template10_754` is equivalent to having extended type
`7-5-(4)`. -/
theorem fitsTemplate_template10_754_iff {n : ℕ} {B C : Finset (AG2 n)} (hdim : HasAffineDim C 7) :
    FitsTemplate B C template10_754 ↔ HasBasisExtendedType B C [7, 5] [4] :=
  ⟨hasBasisExtendedType_of_fitsTemplate_template10_754,
    fitsTemplate_template10_754_of_hasBasisExtendedType hdim⟩

/-- On a `7`-dimensional set `C`, fitting `template10_552` is equivalent to having extended type
`5-5-(2)`. -/
theorem fitsTemplate_template10_552_iff {n : ℕ} {B C : Finset (AG2 n)} (hdim : HasAffineDim C 7) :
    FitsTemplate B C template10_552 ↔ HasBasisExtendedType B C [5, 5] [2] :=
  ⟨hasBasisExtendedType_of_fitsTemplate_template10_552,
    fitsTemplate_template10_552_of_hasBasisExtendedType hdim⟩

/-- On a `7`-dimensional set `C`, fitting `template10_553` is equivalent to having extended type
`5-5-(3)`. -/
theorem fitsTemplate_template10_553_iff {n : ℕ} {B C : Finset (AG2 n)} (hdim : HasAffineDim C 7) :
    FitsTemplate B C template10_553 ↔ HasBasisExtendedType B C [5, 5] [3] :=
  ⟨hasBasisExtendedType_of_fitsTemplate_template10_553,
    fitsTemplate_template10_553_of_hasBasisExtendedType hdim⟩

/-! ### Support sizes and extended basis types of $7$-dimensional $10$-caps -/

/-- For any `7`-dimensional `10`-element subset `C` of `AG2 n` with set basis `B`, the basis `B`
has cardinality `8`, the dependent set `C \ B` has cardinality `2`, and every dependent point
`x ∈ C \ B` has unique odd basis support of cardinality `3`, `5`, or `7`. -/
theorem card_sdiff_and_basisSupport_mem_three_five_seven_of_dim7_card_ten
    {n : ℕ} {B C : Finset (AG2 n)} (hdim : HasAffineDim C 7) (hcard : C.card = 10)
    (hB : IsSetBasis B C) :
    B.card = 8 ∧ (C \ B).card = 2 ∧
      ∀ x ∈ C \ B, (basisSupport B x).card ∈ ({3, 5, 7} : Set ℕ) := by
  obtain ⟨hBC, _, hind, hspan⟩ := (isSetBasis_def B C).mp hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD2 : (C \ B).card = 2 := by have := Finset.card_sdiff_add_card_eq_card hBC; omega
  refine ⟨hB8, hD2, fun x hx ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxnotB⟩
  have hxsp : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := by
    rw [hspan]; exact mem_affineSpan (ZMod 2) hxC
  have hsub : basisSupport B x ⊆ B := basisSupport_subset hind hxsp
  have hle : (basisSupport B x).card ≤ 8 := hB8 ▸ Finset.card_le_card hsub
  have hne1 : (basisSupport B x).card ≠ 1 := fun hc1 ↦ by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
    have hsum := sum_basisSupport hind hxsp
    rw [hb, Finset.sum_singleton] at hsum
    exact hxnotB (hsum ▸ hsub (hb ▸ Finset.mem_singleton_self b))
  rcases odd_card_basisSupport hind hxsp with ⟨k, hk⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private theorem unpack_hasBasisType_two {n s₀ s₁ : ℕ} {B C : Finset (AG2 n)}
    (htype : HasBasisType B C [s₀, s₁]) :
    IsSetBasis B C ∧ ∃ x : Fin 2 ≃ ↑(C \ B),
      (basisSupport B (x 0 : AG2 n)).card = s₀ ∧ (basisSupport B (x 1 : AG2 n)).card = s₁ ∧
      HasBasisExtendedType B C [s₀, s₁]
        [(basisSupport B (x 0 : AG2 n) ∩ basisSupport B (x 1 : AG2 n)).card] := by
  obtain ⟨pairs, hext⟩ := hasBasisType_iff.mp htype
  obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
  obtain ⟨hB, hsizes, _, hpairs⟩ := hasOrderedExtendedType_iff.mp hot
  let x₂ : Fin 2 ≃ ↑(C \ B) := x
  have hs : [s₀, s₁] =
      [(basisSupport B (x₂ 0 : AG2 n)).card, (basisSupport B (x₂ 1 : AG2 n)).card] := by
    simpa [List.ofFn_succ, x₂] using hsizes
  have hp : pairs = [(basisSupport B (x₂ 0 : AG2 n) ∩ basisSupport B (x₂ 1 : AG2 n)).card] := by
    simpa [orderedPairInterCards_two, x₂] using hpairs
  simp only [List.cons.injEq, and_true] at hs
  exact ⟨hB, x₂, hs.1.symm, hs.2.symm, hp ▸ hext⟩

/-- Every set basis `B` of a `7`-dimensional `10`-cap `C` has cardinality `8`, dependent set of
cardinality `2`, and extended type `7-5-(4)`, `5-5-(2)`, or `5-5-(3)`. -/
theorem hasBasisExtendedType_of_dim7_10cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 10) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    B.card = 8 ∧ (C \ B).card = 2 ∧
      (HasBasisExtendedType B C [7, 5] [4] ∨ HasBasisExtendedType B C [5, 5] [2] ∨
        HasBasisExtendedType B C [5, 5] [3]) := by
  obtain ⟨hcap, hcard⟩ := isKCap_iff.mp hC
  obtain ⟨hB8, hD2, _⟩ :=
    card_sdiff_and_basisSupport_mem_three_five_seven_of_dim7_card_ten hdim hcard hB
  refine ⟨hB8, hD2, ?_⟩
  have htype := hasBasisType_all_five_or_seven_five_of_dim7_cap hcap hdim hB (by omega)
  rw [hD2] at htype
  rcases htype with h55 | h75
  · obtain ⟨_, x, h0, h1, hext⟩ := unpack_hasBasisType_two h55
    have hne : (x 0 : AG2 n) ≠ (x 1 : AG2 n) := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (x.injective (Subtype.ext h))
    rcases card_inter_basisSupport_eq_two_or_three hcap hdim hB (x 0).2 (x 1).2 hne h0 h1 with
      hi2 | hi3
    · rw [hi2] at hext; exact Or.inr (Or.inl hext)
    · rw [hi3] at hext; exact Or.inr (Or.inr hext)
  · obtain ⟨_, x, h0, h1, hext⟩ := unpack_hasBasisType_two h75
    rw [card_inter_basisSupport_eq_four_of_seven_five hcap hdim hB (x 0).2 (x 1).2 h0 h1] at hext
    exact Or.inl hext

/-- Every set basis `B` of a `7`-dimensional `10`-cap `C` fits `template10_754`, `template10_552`,
or `template10_553`. -/
theorem fitsTemplate_of_dim7_10cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 10) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    FitsTemplate B C template10_754 ∨ FitsTemplate B C template10_552 ∨
      FitsTemplate B C template10_553 := by
  rcases (hasBasisExtendedType_of_dim7_10cap hC hdim hB).2.2 with h754 | h552 | h553
  · exact Or.inl (fitsTemplate_template10_754_of_hasBasisExtendedType hdim h754)
  · exact Or.inr (Or.inl (fitsTemplate_template10_552_of_hasBasisExtendedType hdim h552))
  · exact Or.inr (Or.inr (fitsTemplate_template10_553_of_hasBasisExtendedType hdim h553))

/-! ### Affine basis exchange between `7-5-(4)` and `5-5-(2)` -/

private theorem eq_zero_or_one_of_equiv_fin_two {α : Type*} {s : Finset α} (x : Fin 2 ≃ ↑s)
    {z : α} (hz : z ∈ s) : z = (x 0 : α) ∨ z = (x 1 : α) := by
  have hj : (x (x.symm ⟨z, hz⟩) : α) = z := congr_arg Subtype.val (x.apply_symm_apply ⟨z, hz⟩)
  rcases (by have := (x.symm ⟨z, hz⟩).isLt; omega :
      (x.symm ⟨z, hz⟩).val = 0 ∨ (x.symm ⟨z, hz⟩).val = 1) with h0 | h1
  · exact Or.inl (hj.symm.trans (congr_arg (fun i ↦ (x i : α)) (Fin.ext h0)))
  · exact Or.inr (hj.symm.trans (congr_arg (fun i ↦ (x i : α)) (Fin.ext h1)))

private theorem exchange_template10_at_three {n s₀ s₁ p₀₁ : ℕ} {B C : Finset (AG2 n)}
    {T : Fin 2 → Finset (Fin 8)} (hfit : FitsTemplate B C T)
    (h3_0 : (3 : Fin 8) ∈ T 0) (h3_1 : (3 : Fin 8) ∈ T 1)
    (hs₀ : (T 0 ∆ T 1).card + 1 = s₀) (hs₁ : (T 1 \ {3}).card + 1 = s₁)
    (hpw : [s₀, s₁].Pairwise (· ≥ ·))
    (hp₀₁ : ((T 0 ∆ T 1) ∩ (T 1 \ {3})).card + 1 = p₀₁) :
    ∃ B', HasBasisExtendedType B' C [s₀, s₁] [p₀₁] := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  let emb : Fin 8 ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  let x₁ : AG2 n := x 0
  let x₂ : AG2 n := x 1
  let a₃ : AG2 n := a 3
  have hx₁_notB : x₁ ∉ B := (Finset.mem_sdiff.mp (x 0).2).2
  have hx₂_notB : x₂ ∉ B := (Finset.mem_sdiff.mp (x 1).2).2
  have hne : x₁ ≠ x₂ := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (x.injective (Subtype.ext h))
  have ha₁ : a₃ ∈ basisSupport B x₁ := by rw [hsup 0]; exact Finset.mem_map_of_mem emb h3_0
  have ha₂ : a₃ ∈ basisSupport B x₂ := by rw [hsup 1]; exact Finset.mem_map_of_mem emb h3_1
  have ha_other : ∀ y ∈ (C \ B) \ {x₁, x₂}, a₃ ∉ basisSupport B y := fun y hy ↦ by
    rcases Finset.mem_sdiff.mp hy with ⟨hyD, hynot⟩
    rcases eq_zero_or_one_of_equiv_fin_two x hyD with rfl | rfl
    · exact absurd (Finset.mem_insert_self x₁ {x₂}) hynot
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)) hynot
  obtain ⟨hB', hsdiff', hx₁', hsup_x₁', hsup_a₃', _⟩ :=
    affineBasisExchange hB (x 0).2 (x 1).2 hne ha₁ ha₂ ha_other
  set B' : Finset (AG2 n) := (B \ {a₃}) ∪ {x₂}
  have hsdiff_sub : (C \ B) \ {x₂} = {x₁} := by
    ext z; rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun ⟨hzD, hzne⟩ ↦ (eq_zero_or_one_of_equiv_fin_two x hzD).resolve_right hzne,
      fun h ↦ h.symm ▸ ⟨(x 0).2, hne⟩⟩
  have hsdiff_pair : C \ B' = {x₁, a₃} := by rw [hsdiff', hsdiff_sub, Finset.singleton_union]
  have ha₃' : a₃ ∈ C \ B' := hsdiff_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₃)
  have hx₁_ne_a₃ : x₁ ≠ a₃ := fun h ↦ hx₁_notB (by rw [h]; exact (a 3).2)
  let f : Fin 2 → ↑(C \ B') := fun j ↦ if j = 0 then ⟨x₁, hx₁'⟩ else ⟨a₃, ha₃'⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congr_arg Subtype.val hij) hx₁_ne_a₃
    · exact absurd (congr_arg Subtype.val hij).symm hx₁_ne_a₃
    · rfl
  let x' : Fin 2 ≃ ↑(C \ B') := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
      rw [Fintype.card_fin, Fintype.card_coe, hsdiff_pair, Finset.card_pair hx₁_ne_a₃]⟩)
  have hnot_map : ∀ U : Finset (Fin 8), Disjoint (U.map emb) {x₂} := fun U ↦
    Finset.disjoint_singleton_right.mpr fun hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨i, _, hi⟩; exact hx₂_notB (by rw [← hi]; exact (a i).2)
  have hmap_sym : (T 0).map emb ∆ (T 1).map emb = (T 0 ∆ T 1).map emb := by
    rw [← familySymmDiff_pair (by decide : (0 : Fin 2) ≠ 1) (fun j ↦ (T j).map emb),
      familySymmDiff_map, familySymmDiff_pair (by decide)]
  have hmap_sdiff : (T 1).map emb \ {a₃} = (T 1 \ {3}).map emb := by
    have hs3 : ({3} : Finset (Fin 8)).map emb = {a₃} := Finset.map_singleton emb 3
    rw [← hs3, Finset.map_sdiff]
  have hx'0_sup : basisSupport B' (x' 0 : AG2 n) = (T 0 ∆ T 1).map emb ∪ {x₂} := by
    change basisSupport B' x₁ = _; rw [hsup_x₁', hsup 0, hsup 1, hmap_sym]
  have hx'1_sup : basisSupport B' (x' 1 : AG2 n) = (T 1 \ {3}).map emb ∪ {x₂} := by
    change basisSupport B' a₃ = _; rw [hsup_a₃', hsup 1, hmap_sdiff]
  have hc0 : (basisSupport B' (x' 0 : AG2 n)).card = s₀ := by
    rw [hx'0_sup, Finset.card_union_of_disjoint (hnot_map _), Finset.card_map,
      Finset.card_singleton, hs₀]
  have hc1 : (basisSupport B' (x' 1 : AG2 n)).card = s₁ := by
    rw [hx'1_sup, Finset.card_union_of_disjoint (hnot_map _), Finset.card_map,
      Finset.card_singleton, hs₁]
  have hc01 : (basisSupport B' (x' 0 : AG2 n) ∩ basisSupport B' (x' 1 : AG2 n)).card = p₀₁ := by
    rw [hx'0_sup, hx'1_sup, ← Finset.inter_union_distrib_right, ← Finset.map_inter,
      Finset.card_union_of_disjoint (hnot_map _), Finset.card_map, Finset.card_singleton, hp₀₁]
  exact ⟨B', hasBasisExtendedType_iff.mpr ⟨x', hasOrderedExtendedType_iff.mpr
    ⟨hB', by simp [List.ofFn_succ, hc0, hc1], hpw, by simp [orderedPairInterCards_two, hc01]⟩⟩⟩

/-- Any `7`-dimensional set `C` with a set basis `B` of extended type `7-5-(4)` also possesses a
set basis `B'` of extended type `5-5-(2)`. -/
theorem exists_basis_552_of_754 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [7, 5] [4]) :
    ∃ B', HasBasisExtendedType B' C [5, 5] [2] :=
  exchange_template10_at_three (fitsTemplate_template10_754_of_hasBasisExtendedType hdim hext)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Any `7`-dimensional cap `C` with a set basis `B` of type `7-5` possesses a set basis `B'` of
extended type `5-5-(2)`. -/
theorem exists_basis_552_of_basisType_75 {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (htype : HasBasisType B C [7, 5]) :
    ∃ B', HasBasisExtendedType B' C [5, 5] [2] := by
  obtain ⟨hB, x, h0, h1, hext⟩ := unpack_hasBasisType_two htype
  rw [card_inter_basisSupport_eq_four_of_seven_five hC hdim hB (x 0).2 (x 1).2 h0 h1] at hext
  exact exists_basis_552_of_754 hdim hext

/-- Converse affine basis exchange: any `7`-dimensional set `C` with a set basis `B` of extended
type `5-5-(2)` also possesses a set basis `B'` of extended type `7-5-(4)`. -/
theorem exists_basis_754_of_552 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5] [2]) :
    ∃ B', HasBasisExtendedType B' C [7, 5] [4] :=
  exchange_template10_at_three (fitsTemplate_template10_552_of_hasBasisExtendedType hdim hext)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Characterization of $7$-dimensional $10$-caps -/

/-- A `7`-dimensional subset `C` of size `10` in `AG2 n` is a cap if and only if `C` possesses a
set basis of extended type `5-5-(2)` or `5-5-(3)`. -/
theorem isCap_iff_exists_basis_552_or_553 {n : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hcard : C.card = 10) :
    IsCap C ↔ (∃ B, HasBasisExtendedType B C [5, 5] [2]) ∨
      (∃ B, HasBasisExtendedType B C [5, 5] [3]) := by
  constructor
  · intro hcap
    have hK : IsKCap C 10 := isKCap_iff.mpr ⟨hcap, hcard⟩
    obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
    rcases (hasBasisExtendedType_of_dim7_10cap hK hdim hB).2.2 with h754 | h552 | h553
    · exact Or.inl (exists_basis_552_of_754 hdim h754)
    · exact Or.inl ⟨B, h552⟩
    · exact Or.inr ⟨B, h553⟩
  · rintro (⟨B, h552⟩ | ⟨B, h553⟩)
    · exact isCap_of_fitsTemplate_isCapTemplate
        (fitsTemplate_template10_552_of_hasBasisExtendedType hdim h552)
        isCapTemplate_template10_552
    · exact isCap_of_fitsTemplate_isCapTemplate
        (fitsTemplate_template10_553_of_hasBasisExtendedType hdim h553)
        isCapTemplate_template10_553

/-! ### Active-element invariants, two equivalence classes, and explicit representatives -/

private theorem card_activeInDepRel_of_fitsTemplate_two {n b : ℕ} {B C : Finset (AG2 n)}
    {T : Fin 2 → Finset (Fin b)} (hfit : FitsTemplate B C T) :
    (activeInDepRel C).card = (T 0 ∪ T 1).card + 2 := by
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  let emb : Fin b ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  have hsdiff_eq : C \ B = {(x 0 : AG2 n), (x 1 : AG2 n)} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨eq_zero_or_one_of_equiv_fin_two x,
      fun h ↦ h.elim (fun r ↦ r ▸ (x 0).2) (fun r ↦ r ▸ (x 1).2)⟩
  have hne : (x 0 : AG2 n) ≠ (x 1 : AG2 n) := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (x.injective (Subtype.ext h))
  have hbi : (C \ B).biUnion (basisSupport B) = (T 0 ∪ T 1).map emb := by
    rw [hsdiff_eq, Finset.biUnion_insert, Finset.singleton_biUnion, hsup 0, hsup 1,
      ← Finset.map_union]
  have hdisj : Disjoint ((T 0 ∪ T 1).map emb) (C \ B) :=
    Finset.disjoint_left.mpr fun z hzU hzD ↦ by
      rcases Finset.mem_map.mp hzU with ⟨i, _, hi⟩
      exact (Finset.mem_sdiff.mp hzD).2 (hi ▸ (a i).2)
  rw [activeInDepRel_eq_biUnion_union hB, hbi, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, hsdiff_eq, Finset.card_pair hne]

/-- Every set fitting `template10_552` has `10` elements active in affine dependence relations. -/
theorem card_activeInDepRel_of_fitsTemplate_template10_552 {n : ℕ} {B C : Finset (AG2 n)}
    (hfit : FitsTemplate B C template10_552) : (activeInDepRel C).card = 10 :=
  (card_activeInDepRel_of_fitsTemplate_two hfit).trans (by decide)

/-- Every set fitting `template10_553` has `9` elements active in affine dependence relations. -/
theorem card_activeInDepRel_of_fitsTemplate_template10_553 {n : ℕ} {B C : Finset (AG2 n)}
    (hfit : FitsTemplate B C template10_553) : (activeInDepRel C).card = 9 :=
  (card_activeInDepRel_of_fitsTemplate_two hfit).trans (by decide)

/-- Every `7`-dimensional set `C` with a basis of extended type `5-5-(2)` has
`(activeInDepRel C).card = 10`. -/
theorem card_activeInDepRel_of_hasBasisExtendedType_552 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5] [2]) :
    (activeInDepRel C).card = 10 :=
  card_activeInDepRel_of_fitsTemplate_template10_552
    (fitsTemplate_template10_552_of_hasBasisExtendedType hdim hext)

/-- Every `7`-dimensional set `C` with a basis of extended type `5-5-(3)` has
`(activeInDepRel C).card = 9`. -/
theorem card_activeInDepRel_of_hasBasisExtendedType_553 {n : ℕ} {B C : Finset (AG2 n)}
    (hdim : HasAffineDim C 7) (hext : HasBasisExtendedType B C [5, 5] [3]) :
    (activeInDepRel C).card = 9 :=
  card_activeInDepRel_of_fitsTemplate_template10_553
    (fitsTemplate_template10_553_of_hasBasisExtendedType hdim hext)

/-- No `7`-dimensional set possessing a basis of extended type `5-5-(2)` is affinely equivalent to
a `7`-dimensional set possessing a basis of extended type `5-5-(3)`. -/
theorem not_affinelyEquivalent_of_basis_552_of_basis_553 {n : ℕ} {B₁ C₁ B₂ C₂ : Finset (AG2 n)}
    (hd₁ : HasAffineDim C₁ 7) (h₁ : HasBasisExtendedType B₁ C₁ [5, 5] [2])
    (hd₂ : HasAffineDim C₂ 7) (h₂ : HasBasisExtendedType B₂ C₂ [5, 5] [3]) :
    ¬AffinelyEquivalent C₁ C₂ := by
  intro heq
  have hc := card_activeInDepRel_eq_of_affinelyEquivalent heq
  rw [card_activeInDepRel_of_hasBasisExtendedType_552 hd₁ h₁,
    card_activeInDepRel_of_hasBasisExtendedType_553 hd₂ h₂] at hc
  omega

/-- Any two `7`-dimensional subsets of `AG2 n` possessing bases of extended type `5-5-(2)` are
affinely equivalent. -/
theorem affinelyEquivalent_of_basis_552 {n : ℕ} {B₁ C₁ B₂ C₂ : Finset (AG2 n)}
    (hd₁ : HasAffineDim C₁ 7) (h₁ : HasBasisExtendedType B₁ C₁ [5, 5] [2])
    (hd₂ : HasAffineDim C₂ 7) (h₂ : HasBasisExtendedType B₂ C₂ [5, 5] [2]) :
    AffinelyEquivalent C₁ C₂ :=
  affinelyEquivalent_of_fitsTemplate
    (fitsTemplate_template10_552_of_hasBasisExtendedType hd₁ h₁)
    (fitsTemplate_template10_552_of_hasBasisExtendedType hd₂ h₂)

/-- Any two `7`-dimensional subsets of `AG2 n` possessing bases of extended type `5-5-(3)` are
affinely equivalent. -/
theorem affinelyEquivalent_of_basis_553 {n : ℕ} {B₁ C₁ B₂ C₂ : Finset (AG2 n)}
    (hd₁ : HasAffineDim C₁ 7) (h₁ : HasBasisExtendedType B₁ C₁ [5, 5] [3])
    (hd₂ : HasAffineDim C₂ 7) (h₂ : HasBasisExtendedType B₂ C₂ [5, 5] [3]) :
    AffinelyEquivalent C₁ C₂ :=
  affinelyEquivalent_of_fitsTemplate
    (fitsTemplate_template10_553_of_hasBasisExtendedType hd₁ h₁)
    (fitsTemplate_template10_553_of_hasBasisExtendedType hd₂ h₂)

/-- Basis characterization for the `5-5-(2)` / `7-5-(4)` equivalence class of `7`-dimensional
`10`-caps: any such cap possesses bases of both extended types `5-5-(2)` and `7-5-(4)`, and every
set basis of the cap has extended type `5-5-(2)` or `7-5-(4)`. -/
theorem basis_characterization_of_dim7_10cap_552 {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10) (hdim : HasAffineDim C 7)
    (hex : ∃ B, HasBasisExtendedType B C [5, 5] [2]) :
    (∃ B₁, HasBasisExtendedType B₁ C [5, 5] [2]) ∧
      (∃ B₂, HasBasisExtendedType B₂ C [7, 5] [4]) ∧
      ∀ B, IsSetBasis B C →
        HasBasisExtendedType B C [5, 5] [2] ∨ HasBasisExtendedType B C [7, 5] [4] := by
  obtain ⟨B₁, hB₁⟩ := hex
  refine ⟨⟨B₁, hB₁⟩, exists_basis_754_of_552 hdim hB₁, fun B hB ↦ ?_⟩
  rcases (hasBasisExtendedType_of_dim7_10cap hC hdim hB).2.2 with h754 | h552 | h553
  · exact Or.inr h754
  · exact Or.inl h552
  · exact absurd (AffinelyEquivalent.refl C)
      (not_affinelyEquivalent_of_basis_552_of_basis_553 hdim hB₁ hdim h553)

/-- Basis characterization for the `5-5-(3)` equivalence class of `7`-dimensional `10`-caps: every
set basis of the cap has extended type `5-5-(3)`. -/
theorem basis_characterization_of_dim7_10cap_553 {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10) (hdim : HasAffineDim C 7)
    (hex : ∃ B, HasBasisExtendedType B C [5, 5] [3]) :
    ∀ B, IsSetBasis B C → HasBasisExtendedType B C [5, 5] [3] := by
  obtain ⟨B₀, hB₀⟩ := hex
  intro B hB
  rcases (hasBasisExtendedType_of_dim7_10cap hC hdim hB).2.2 with h754 | h552 | h553
  · obtain ⟨B', h552⟩ := exists_basis_552_of_754 hdim h754
    exact absurd (AffinelyEquivalent.refl C)
      (not_affinelyEquivalent_of_basis_552_of_basis_553 hdim h552 hdim hB₀)
  · exact absurd (AffinelyEquivalent.refl C)
      (not_affinelyEquivalent_of_basis_552_of_basis_553 hdim h552 hdim hB₀)
  · exact h553

private theorem realizeTemplate10_props {n : ℕ} (hn : 7 ≤ n) {T : Fin 2 → Finset (Fin 8)}
    (hT : IsCapTemplate T) :
    FitsTemplate (stdAffineBasis n 8 (by decide) (by omega))
        (realizeTemplate n (by decide) (by omega) T) T ∧
      IsKCap (realizeTemplate n (by decide) (by omega) T) 10 ∧
      HasAffineDim (realizeTemplate n (by decide) (by omega) T) 7 := by
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def T).mp hT
  have hfit := fitsTemplate_realizeTemplate (n := n) (b := 8) (by decide) (by omega)
    hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  exact ⟨hfit, isKCap_iff.mpr ⟨realizeTemplate_isCap (by decide) (by omega) hT, hcard⟩, hdim⟩

/-- Standard representative in `AG2 7` of the `5-5-(2)` equivalence class of `10`-caps. -/
@[expose] def rep10_552 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) template10_552

/-- Unfolding equation for `rep10_552`. -/
theorem rep10_552_def :
    rep10_552 = realizeTemplate 7 (by decide) (by decide) template10_552 := rfl

/-- Standard representative in `AG2 7` of the `5-5-(3)` equivalence class of `10`-caps. -/
@[expose] def rep10_553 : Finset (AG2 7) :=
  realizeTemplate 7 (by decide) (by decide) template10_553

/-- Unfolding equation for `rep10_553`. -/
theorem rep10_553_def :
    rep10_553 = realizeTemplate 7 (by decide) (by decide) template10_553 := rfl

/-- `rep10_552` is a `7`-dimensional `10`-cap in `AG2 7` whose standard basis has extended type
`5-5-(2)` and which also admits a basis of extended type `7-5-(4)`. -/
theorem rep10_552_props :
    IsKCap rep10_552 10 ∧ HasAffineDim rep10_552 7 ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide)) rep10_552 [5, 5] [2] ∧
      ∃ B, HasBasisExtendedType B rep10_552 [7, 5] [4] := by
  rw [rep10_552_def]
  obtain ⟨hfit, hK, hdim⟩ := realizeTemplate10_props (le_refl 7) isCapTemplate_template10_552
  have hext := hasBasisExtendedType_of_fitsTemplate_template10_552 hfit
  exact ⟨hK, hdim, hext, exists_basis_754_of_552 hdim hext⟩

/-- `rep10_553` is a `7`-dimensional `10`-cap in `AG2 7` whose standard basis has type `5-5` and
extended type `5-5-(3)`. -/
theorem rep10_553_props :
    IsKCap rep10_553 10 ∧ HasAffineDim rep10_553 7 ∧
      HasBasisType (stdAffineBasis 7 8 (by decide) (by decide)) rep10_553 [5, 5] ∧
      HasBasisExtendedType (stdAffineBasis 7 8 (by decide) (by decide)) rep10_553 [5, 5] [3] := by
  rw [rep10_553_def]
  obtain ⟨hfit, hK, hdim⟩ := realizeTemplate10_props (le_refl 7) isCapTemplate_template10_553
  have hext := hasBasisExtendedType_of_fitsTemplate_template10_553 hfit
  exact ⟨hK, hdim, hasBasisType_iff.mpr ⟨[3], hext⟩, hext⟩

/-- The explicit `AG2 7` representatives `rep10_552` and `rep10_553` are not affinely
equivalent. -/
theorem not_affinelyEquivalent_rep10_552_rep10_553 :
    ¬AffinelyEquivalent rep10_552 rep10_553 :=
  not_affinelyEquivalent_of_basis_552_of_basis_553
    rep10_552_props.2.1 rep10_552_props.2.2.1 rep10_553_props.2.1 rep10_553_props.2.2.2

/-- For `7 ≤ n`, the `7`-dimensional `10`-caps in `AG2 n` admitting a basis of extended type
`5-5-(2)` form a single affine equivalence class. -/
theorem natCard_quotient_dim7_10caps_552 {n : ℕ} (hn : 7 ≤ n) :
    Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 n) ↦
      IsKCap C 10 ∧ HasAffineDim C 7 ∧ ∃ B, HasBasisExtendedType B C [5, 5] [2]))) = 1 := by
  obtain ⟨hfit₀, hK₀, hd₀⟩ := realizeTemplate10_props hn isCapTemplate_template10_552
  refine natCard_quotient_capClass_eq_one
    ⟨_, hK₀, hd₀, ⟨_, hasBasisExtendedType_of_fitsTemplate_template10_552 hfit₀⟩⟩ ?_
  rintro C₁ C₂ ⟨_, hd₁, B₁, h₁⟩ ⟨_, hd₂, B₂, h₂⟩
  exact affinelyEquivalent_of_basis_552 hd₁ h₁ hd₂ h₂

/-- For `7 ≤ n`, the `7`-dimensional `10`-caps in `AG2 n` admitting a basis of extended type
`5-5-(3)` form a single affine equivalence class. -/
theorem natCard_quotient_dim7_10caps_553 {n : ℕ} (hn : 7 ≤ n) :
    Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 n) ↦
      IsKCap C 10 ∧ HasAffineDim C 7 ∧ ∃ B, HasBasisExtendedType B C [5, 5] [3]))) = 1 := by
  obtain ⟨hfit₀, hK₀, hd₀⟩ := realizeTemplate10_props hn isCapTemplate_template10_553
  refine natCard_quotient_capClass_eq_one
    ⟨_, hK₀, hd₀, ⟨_, hasBasisExtendedType_of_fitsTemplate_template10_553 hfit₀⟩⟩ ?_
  rintro C₁ C₂ ⟨_, hd₁, B₁, h₁⟩ ⟨_, hd₂, B₂, h₂⟩
  exact affinelyEquivalent_of_basis_553 hd₁ h₁ hd₂ h₂

/-- For `7 ≤ n`, there are exactly `2` affine equivalence classes of `7`-dimensional `10`-caps in
`AG2 n`. -/
theorem natCard_quotient_dim7_10caps {n : ℕ} (hn : 7 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 10 ∧ HasAffineDim C 7))) = 2 := by
  obtain ⟨hfit₁, hK₁, hd₁⟩ := realizeTemplate10_props hn isCapTemplate_template10_552
  obtain ⟨hfit₂, hK₂, hd₂⟩ := realizeTemplate10_props hn isCapTemplate_template10_553
  have hext₁ := hasBasisExtendedType_of_fitsTemplate_template10_552 hfit₁
  have hext₂ := hasBasisExtendedType_of_fitsTemplate_template10_553 hfit₂
  refine natCard_quotient_capClass_eq_two ⟨hK₁, hd₁⟩ ⟨hK₂, hd₂⟩
    (not_affinelyEquivalent_of_basis_552_of_basis_553 hd₁ hext₁ hd₂ hext₂) ?_
  rintro C ⟨hKC, hdC⟩
  obtain ⟨hcap, hcard⟩ := isKCap_iff.mp hKC
  rcases (isCap_iff_exists_basis_552_or_553 hdC hcard).mp hcap with ⟨B, h552⟩ | ⟨B, h553⟩
  · exact Or.inl (affinelyEquivalent_of_basis_552 hdC h552 hd₁ hext₁)
  · exact Or.inr (affinelyEquivalent_of_basis_553 hdC h553 hd₂ hext₂)

/-- Every `10`-cap in `AG2 7` is affinely equivalent to `rep10_552` or `rep10_553`. -/
theorem affinelyEquivalent_rep10_552_or_rep10_553 {C : Finset (AG2 7)} (hC : IsKCap C 10) :
    AffinelyEquivalent C rep10_552 ∨ AffinelyEquivalent C rep10_553 := by
  obtain ⟨hcap, hcard⟩ := isKCap_iff.mp hC
  have hdim : HasAffineDim C 7 := hasAffineDim_seven_of_isCap_ag2_7 hcap (by omega)
  rcases (isCap_iff_exists_basis_552_or_553 hdim hcard).mp hcap with ⟨B, h552⟩ | ⟨B, h553⟩
  · exact Or.inl (affinelyEquivalent_of_basis_552 hdim h552
      rep10_552_props.2.1 rep10_552_props.2.2.1)
  · exact Or.inr (affinelyEquivalent_of_basis_553 hdim h553
      rep10_553_props.2.1 rep10_553_props.2.2.2)

/-- In `AG2 7`, there are exactly `2` affine equivalence classes of `10`-caps. -/
theorem natCard_quotient_10caps_ag2_7 :
    Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C 10))) = 2 :=
  natCard_quotient_capClass_eq_two rep10_552_props.1 rep10_553_props.1
    not_affinelyEquivalent_rep10_552_rep10_553
    fun _ hC ↦ affinelyEquivalent_rep10_552_or_rep10_553 hC

end Papers.arxiv_2501_11173
