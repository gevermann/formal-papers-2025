module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanja Rukavina, Vladimir D. Tonchev,
   "Symmetric 2-(35,17,8) designs with an automorphism of order 2", arXiv:2503.13722,
   https://arxiv.org/abs/2503.13722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13722.HadamardThreeDesign
public import Papers.arxiv_2503_13722.OrbitLemma
public import Papers.arxiv_2503_13722.Witness

/-!
# Symmetric `2-(35, 17, 8)` Designs with an Automorphism of Order 2

Formalization of theoretical results, explicit realizability constructions, and table consistency
identities from Sanja Rukavina and Vladimir D. Tonchev,
*"Symmetric $2$-$(35,17,8)$ designs with an automorphism of order 2"* (`arXiv:2503.13722`,
2025-03-17), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalization scope**: All theoretical orbit-matrix bounds, the fixed-point exclusion
  `f ∉ {13, 17}`, the sharp `m ≤ 8` non-fixed row bound (with an explicit `8 × 24` realization),
  explicit constructions on `Fin 35` realizing every `f ∈ {3, 5, 7, 9, 11, 15}`, the general
  `2-(4t - 1, 2t - 1, t - 1) ↔ 3-(4t, 2t, t - 1)` Hadamard extension/uniqueness/derived
  isomorphism/stabilizer correspondence specialized at `t = 9`, and exact arithmetic sums across
  the classification tables are formally verified. Exhaustive computer searches via Ćepulić's
  orbit-matrix program, Janko's indexing algorithm, and GAP/DESIGN isomorphism testing
  (`18,894` orbit matrices, `11,642,495` symmetric `2-(35, 17, 8)` designs, and `1,015,225`
  Hadamard `3-(36, 18, 8)` designs) lie outside this formalization.

## Main declarations

- `Papers.«arxiv-2503.13722».order_two_fixedPoints_spectrum_iff`: complete characterization on
  `Fin 35`: `f` is the fixed-point count of a nontrivial order-`2` automorphism of a symmetric
  `2-(35, 17, 8)` design if and only if `f ∈ {3, 5, 7, 9, 11, 15}`.
- `Papers.«arxiv-2503.13722».hadamardThree_36_18_8_involution_fixedPoints_of_fixed`: every
  nontrivial involution of a `3-(36, 18, 8)` design fixing at least one point fixes
  `f ∈ {4, 6, 8, 10, 12, 16}` points.
- `Papers.«arxiv-2503.13722».witness_hadamardExtend_involutions_realized`: explicit `3-(36, 18, 8)`
  designs on `Option (Fin 35)` realizing every nontrivial fixed-point count in
  `{4, 6, 8, 10, 12, 16}` via lifted order-`2` automorphisms.

## Source correspondence

- `main.tex` (`arXiv:2503.13722`):
  - **Section 2 (`\label{d35}`, Equations `(1)`–`(2)`, Lemma 2.1, Theorem 2.2 first bullet)**:
    `Papers.«arxiv-2503.13722».OrbitLemma` (`involution_orbitMatrix_equations`,
    `fixed_point_bounds_and_parity`, `lemma_2_1`, `fixedPoints_in_allowed_set`,
    `card_le_eight_of_nonFixedRows_f13`, `f13_sharp_eight_rows_witness`) and
    `Papers.«arxiv-2503.13722».Witness` (`exists_isSymmetricBIBD_35_17_8_with_involution`).
  - **Tables 2 and 3 (`\label{OM}`, `\label{tab_inv_all}`)**:
    `Papers.«arxiv-2503.13722».HadamardThreeDesign` (`tableTwo_orbitMatrix_sum`,
    `tableTwo_design_sum`, `tableTwo_largeAut_sum`, `tableThree_total_sum`, `tableThree_nonZ2_sum`,
    `tableTwo_tableThree_balance`).
  - **Section 3 (`\label{3des}`) and Table 4 (`\label{tab_des3_all}`)**:
    `Papers.«arxiv-2503.13722».HadamardThreeDesign` (`isTDesign_hadamardExtend_36_18_8`,
    `isSymmetricBIBD_derivedDesign_35_17_8`, `nonempty_iso_hadamardExtend_35_17_8_iff`,
    `nonempty_iso_derivedDesign_35_17_8_iff_exists_aut`, `stabilizerAutMulEquiv36`,
    `card_derivedIsoClasses_eq_card_orbits_36`, `involution_lift_hadamardExtend_35_17_8`,
    `tableFour_total_sum`, `tableFour_nonZ2_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2503_13722

/-- Exact fixed-point spectrum characterization on `Fin 35` for nontrivial order-`2`
automorphisms of symmetric `2-(35, 17, 8)` designs: there exists such a design and involution on
`Fin 35` fixing `f` points if and only if `f ∈ {3, 5, 7, 9, 11, 15}` (see
`fixedPoints_in_allowed_set` for the forward inclusion on arbitrary finite ground types). -/
theorem order_two_fixedPoints_spectrum_iff (f : ℕ) :
    (∃ (B : Finset (Finset (Fin 35))) (σ : Equiv.Perm (Fin 35)),
      B.IsSymmetricBIBD 35 17 8 ∧ (∀ β ∈ B, β.map σ.toEmbedding ∈ B) ∧
        σ ^ 2 = 1 ∧ σ ≠ 1 ∧ Fintype.card {p : Fin 35 // σ p = p} = f) ↔
      f ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ) := by
  constructor
  · rintro ⟨B, σ, hB, hpres, hsq, hne, rfl⟩
    exact fixedPoints_in_allowed_set hB hpres hsq hne
  · intro hf
    rcases exists_isSymmetricBIBD_35_17_8_with_involution f hf with
      ⟨B, hB, σ, hpres, hsq, hne, hcard⟩
    exact ⟨B, σ, hB, hpres, hsq, hne, hcard⟩

/-- Any nontrivial order-`2` automorphism `g` (`g ^ 2 = 1`, `g ≠ 1`) of a `3-(36, 18, 8)` Hadamard
`3`-design `E` fixing at least one point `p` fixes `f ∈ {4, 6, 8, 10, 12, 16}` points on `V`. -/
theorem hadamardThree_36_18_8_involution_fixedPoints_of_fixed {V : Type*} [Fintype V]
    [DecidableEq V] {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    {g : BlockIncidence.Aut (fun b : E ↦ b.1)} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1)
    {p : V} (hp : g.pointEquiv p = p) :
    Fintype.card {x : V // g.pointEquiv x = x} ∈ ({4, 6, 8, 10, 12, 16} : Finset ℕ) := by
  obtain ⟨hh2, hh_ne, hfix, -⟩ := involution_restrict_derivedDesign_36_18_8 hE hg2 hg_ne hp
  have hB := isSymmetricBIBD_derivedDesign_35_17_8 hE p
  have hB_idx : BlockIncidence.IsBIBD (fun b : E.derivedDesign p ↦ b.1) 35 17 8 :=
    Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD
  have hcard : Fintype.card (E.derivedDesign p) = 35 :=
    (Fintype.card_coe _).trans hB.card_blocks
  have hmem := fixedPoints_in_allowed_set_of_aut hB_idx hcard hh2 hh_ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  omega

/-- Every fixed-point count `fExt ∈ {4, 6, 8, 10, 12, 16}` is realized by a nontrivial order-`2`
automorphism of a `3-(36, 18, 8)` Hadamard `3`-design on `Option (Fin 35)` obtained by extending
an explicit symmetric `2-(35, 17, 8)` witness design. -/
theorem witness_hadamardExtend_involutions_realized :
    ∀ fExt ∈ ({4, 6, 8, 10, 12, 16} : Finset ℕ),
      ∃ (E : Finset (Finset (Option (Fin 35))))
        (gExt : BlockIncidence.Aut (fun b : E ↦ b.1)),
        E.IsTDesign 3 36 18 8 ∧ gExt ^ 2 = 1 ∧ gExt ≠ 1 ∧
          Fintype.card {y : Option (Fin 35) // gExt.pointEquiv y = y} = fExt := by
  intro fExt hfExt
  have hf : fExt - 1 ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfExt ⊢
    omega
  rcases exists_isSymmetricBIBD_35_17_8_with_involution (fExt - 1) hf with
    ⟨B, hB, σ, hpres, hsq, hne, hfix⟩
  let g : BlockIncidence.Aut (fun b : B ↦ b.1) := Finset.autOfPointPerm B σ hpres
  have hg2 : g ^ 2 = 1 := by
    rw [← Finset.autOfPointPerm_pow B σ hpres 2 fun β hβ ↦ by
      rwa [show β.map (σ ^ 2).toEmbedding = β by
        rw [hsq]; ext x; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]],
      Finset.autOfPointPerm_eq_one_iff]
    exact hsq
  have hg_ne : g ≠ 1 := mt (Finset.autOfPointPerm_eq_one_iff B σ hpres).mp hne
  obtain ⟨hgExt2, hgExt_ne, -, -, hcard, -⟩ :=
    involution_lift_hadamardExtend_35_17_8 hB hg2 hg_ne
  refine ⟨B.hadamardExtend, autHadamardExtend B g, isTDesign_hadamardExtend_36_18_8 hB,
    hgExt2, hgExt_ne, ?_⟩
  have h1 : 1 ≤ fExt := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfExt
    omega
  have hg_pt : g.pointEquiv = σ := Finset.pointEquiv_autOfPointPerm B σ hpres
  rw [hcard, hg_pt, hfix]
  omega

end Papers.arxiv_2503_13722
