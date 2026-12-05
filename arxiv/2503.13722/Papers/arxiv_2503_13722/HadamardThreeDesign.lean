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

public import PaperLib.Combinatorics.BlockDesign.HadamardExtension

import PaperLib.Combinatorics.BlockDesign.SymmetricOrbitMatrix

/-!
# Hadamard `3`-`(36, 18, 8)` Designs Derived from Symmetric `2`-`(35, 17, 8)` Designs

Formalization of the Hadamard `3`-design correspondence and numerical table consistency results
from Rukavina and Tonchev, *Symmetric `2-(35, 17, 8)` designs with an automorphism of order `2`*
(`arXiv:2503.13722`, 2025-03-17):

1. **Hadamard parameters, extension, derivation, and uniqueness (`t ≥ 2` and `t = 9`)**:
   - Every `2-(4t - 1, 2t - 1, t - 1)` design (`2 ≤ t`) is automatically symmetric (`#B = 4t - 1`),
     and at `t = 9`, `Finset.IsSymmetricBIBD 35 17 8 ↔ Finset.IsBIBD 35 17 8`.
   - Extending any symmetric `2-(35, 17, 8)` design `B` gives a `3-(36, 18, 8)` Hadamard `3`-design
     `B.hadamardExtend` on `Option V` with `70` blocks, closed under complementation, with `{0, 9}`
     block intersections, whose derived design at `none` is canonically isomorphic to `B`.
   - Deriving any `3-(36, 18, 8)` design `E` at any point `p` produces a symmetric `2-(35, 17, 8)`
     design `E.derivedDesign p`, `E` has `70` blocks and point degree `35`, `(E.derivedDesign
     p).hadamardExtend ≃ E`, and `E ≃ B.hadamardExtend` if and only if some derived design
     `E.derivedDesign p` is isomorphic to `B` (uniqueness of extension up to isomorphism).
   - Two derived `2-(35, 17, 8)` designs `E.derivedDesign i` and `E.derivedDesign j` are isomorphic
     if and only if an automorphism in `BlockIncidence.Aut (fun b : E ↦ b.1)` maps `i` to `j`.
2. **Stabilizer–automorphism isomorphism, orbit-stabilizer, and isomorphism-class counts**:
   - For any `3-(4t, 2t, t - 1)` design `E` (`2 ≤ t`) and point `p : V`, the point stabilizer
     `MulAction.stabilizer (BlockIncidence.Aut (fun b : E ↦ b.1)) p` is multiplicatively
     isomorphic (`MulEquiv`) to `BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)`.
   - Dually, `BlockIncidence.Aut (fun b : B ↦ b.1)` is multiplicatively isomorphic to the
     stabilizer of `none` in `BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1)`.
   - By Orbit-Stabilizer, `|Aut(E)| = |Aut(E)-orbit of p| * |Aut(E.derivedDesign p)|`, and the
     number of isomorphism classes among the `36` derived `2-(35, 17, 8)` designs equals the number
     of `Aut(E)`-orbits on `V` (in particular `≤ 36`, and `= 1` iff `Aut(E)` acts transitively).
3. **Order-`2` automorphisms, fixed-point bounds, and lifting parity**:
   - Any nontrivial involution `g` of a symmetric `2-(35, 17, 8)` design fixes `f` points with
     `3 ≤ f ≤ 17` and `Odd f` (`f ∈ {3, 5, 7, 9, 11, 13, 15, 17}`), and lifts via
     `autHadamardExtend` to a nontrivial involution of `B.hadamardExtend` fixing `none` and `f + 1`
     points (`Even (f + 1)`, `4 ≤ f + 1 ≤ 18`, and `f + 1 ∈ {4, 6, 8, 10, 12, 16}` when
     `f ∈ {3, 5, 7, 9, 11, 15}`).
4. **Classification table arithmetic consistency**:
   - Exact verification of all totals and `Z₂` vs. `|Aut| > 2` balances across the orbit-matrix
     and design classification tables (`18894`, `11670332`, `55854`, `11642495`, `28017`,
     `1015225`, `6553`).

## Main declarations

- `Papers.«arxiv-2503.13722».instMulActionCollineation`,
  `Papers.«arxiv-2503.13722».collineation_smul_apply`
- `Papers.«arxiv-2503.13722».isSymmetricBIBD_hadamard_of_isBIBD`,
  `Papers.«arxiv-2503.13722».isSymmetricBIBD_hadamard_iff_isBIBD`,
  `Papers.«arxiv-2503.13722».isSymmetricBIBD_35_17_8_iff_isBIBD`,
  `Papers.«arxiv-2503.13722».isTDesign_hadamardExtend_36_18_8`,
  `Papers.«arxiv-2503.13722».hadamardExtend_35_17_8_structure`,
  `Papers.«arxiv-2503.13722».isSymmetricBIBD_derivedDesign_35_17_8`,
  `Papers.«arxiv-2503.13722».hadamardThree_36_18_8_structure`,
  `Papers.«arxiv-2503.13722».nonempty_iso_hadamardExtend_iff_exists_derivedDesign_iso`,
  `Papers.«arxiv-2503.13722».nonempty_iso_hadamardExtend_of_derivedDesign_35_17_8`,
  `Papers.«arxiv-2503.13722».nonempty_iso_hadamardExtend_35_17_8_iff`,
  `Papers.«arxiv-2503.13722».nonempty_iso_of_both_derive_35_17_8`,
  `Papers.«arxiv-2503.13722».hadamardExtend_iso_of_iso_35_17_8`,
  `Papers.«arxiv-2503.13722».nonempty_iso_derivedDesign_35_17_8_iff_exists_aut`
- `Papers.«arxiv-2503.13722».stabilizerAutMulEquiv`,
  `Papers.«arxiv-2503.13722».stabilizerAutMulEquiv_apply_pointEquiv`,
  `Papers.«arxiv-2503.13722».stabilizerAutMulEquiv_symm_apply_pointEquiv_self`,
  `Papers.«arxiv-2503.13722».stabilizerAutMulEquiv_symm_apply_pointEquiv_ne`,
  `Papers.«arxiv-2503.13722».stabilizerAutMulEquiv36`,
  `Papers.«arxiv-2503.13722».autHadamardExtend`,
  `Papers.«arxiv-2503.13722».autHadamardExtend_pointEquiv`,
  `Papers.«arxiv-2503.13722».autHadamardExtend_pointEquiv_none`,
  `Papers.«arxiv-2503.13722».autHadamardExtend_pointEquiv_some`,
  `Papers.«arxiv-2503.13722».autHadamardExtend_injective`,
  `Papers.«arxiv-2503.13722».autMulEquivStabilizerNone`,
  `Papers.«arxiv-2503.13722».autMulEquivStabilizerNone35`,
  `Papers.«arxiv-2503.13722».natCard_aut_eq_card_orbit_mul_derived`,
  `Papers.«arxiv-2503.13722».natCard_aut_eq_card_orbit_mul_derived_36`,
  `Papers.«arxiv-2503.13722».card_aut_eq_card_orbit_mul_derived_36`,
  `Papers.«arxiv-2503.13722».card_derivedAut_dvd_card_aut_36`,
  `Papers.«arxiv-2503.13722».natCard_aut_le_36_mul_derived`,
  `Papers.«arxiv-2503.13722».derivedIsoSetoid`,
  `Papers.«arxiv-2503.13722».derivedIsoSetoid_iff`,
  `Papers.«arxiv-2503.13722».derivedIsoSetoid_eq_orbitRel`,
  `Papers.«arxiv-2503.13722».derivedIsoQuotientEquivOrbit`,
  `Papers.«arxiv-2503.13722».card_derivedIsoClasses_eq_card_orbits`,
  `Papers.«arxiv-2503.13722».card_derivedIsoClasses_eq_card_orbits_36`,
  `Papers.«arxiv-2503.13722».natCard_derivedIsoClasses_eq_natCard_orbits_36`,
  `Papers.«arxiv-2503.13722».card_derivedIsoClasses_le_36`,
  `Papers.«arxiv-2503.13722».card_derivedIsoClasses_eq_one_iff_isPretransitive_36`
- `Papers.«arxiv-2503.13722».card_fixedPoints_involution_2_35_17_8`,
  `Papers.«arxiv-2503.13722».fixedPointsEquivOption`,
  `Papers.«arxiv-2503.13722».card_fixedPoints_autHadamardExtend`,
  `Papers.«arxiv-2503.13722».involution_lift_hadamardExtend`,
  `Papers.«arxiv-2503.13722».involution_lift_hadamardExtend_35_17_8`,
  `Papers.«arxiv-2503.13722».even_card_fixedPoints_involution_36_18_8`,
  `Papers.«arxiv-2503.13722».involution_restrict_derivedDesign_36_18_8`,
  `Papers.«arxiv-2503.13722».exists_nontrivial_involution_lift_hadamardExtend_witness`
- `Papers.«arxiv-2503.13722».tableTwoFixedPointCases`,
  `Papers.«arxiv-2503.13722».tableTwoOrbitMatrixCounts`,
  `Papers.«arxiv-2503.13722».tableTwoDesignCounts`,
  `Papers.«arxiv-2503.13722».tableTwoLargeAutCounts`,
  `Papers.«arxiv-2503.13722».tableTwo_orbitMatrix_sum`,
  `Papers.«arxiv-2503.13722».tableTwo_design_sum`,
  `Papers.«arxiv-2503.13722».tableTwo_largeAut_sum`,
  `Papers.«arxiv-2503.13722».tableTwo_orderTwo_sum`,
  `Papers.«arxiv-2503.13722».tableThreeGroupCounts`,
  `Papers.«arxiv-2503.13722».tableThree_length`,
  `Papers.«arxiv-2503.13722».tableThree_total_sum`,
  `Papers.«arxiv-2503.13722».tableThree_nonZ2_sum`,
  `Papers.«arxiv-2503.13722».tableThree_Z2_count_and_diff`,
  `Papers.«arxiv-2503.13722».tableTwo_tableThree_balance`,
  `Papers.«arxiv-2503.13722».tableFourGroupCounts`,
  `Papers.«arxiv-2503.13722».tableFour_length`,
  `Papers.«arxiv-2503.13722».tableFour_total_sum`,
  `Papers.«arxiv-2503.13722».tableFour_nonZ2_sum`,
  `Papers.«arxiv-2503.13722».tableFour_Z2_count_and_diff`

## Source correspondence

- `main.tex`:
  - `\label{3des}` (`2-(4t - 1, 2t - 1, t - 1)` extension, derivation, uniqueness, and derived
    isomorphism criterion, specialized at `t = 9` to `2-(35, 17, 8)` and `3-(36, 18, 8)`):
    `isSymmetricBIBD_hadamard_of_isBIBD`, `isSymmetricBIBD_hadamard_iff_isBIBD`,
    `isSymmetricBIBD_35_17_8_iff_isBIBD`, `isTDesign_hadamardExtend_36_18_8`,
    `hadamardExtend_35_17_8_structure`, `isSymmetricBIBD_derivedDesign_35_17_8`,
    `hadamardThree_36_18_8_structure`, `nonempty_iso_hadamardExtend_iff_exists_derivedDesign_iso`,
    `nonempty_iso_hadamardExtend_of_derivedDesign_35_17_8`,
    `nonempty_iso_hadamardExtend_35_17_8_iff`, `nonempty_iso_of_both_derive_35_17_8`,
    `hadamardExtend_iso_of_iso_35_17_8`, `nonempty_iso_derivedDesign_35_17_8_iff_exists_aut`.
  - Automorphism-stabilizer correspondence and orbit counts for derived designs (bridging
    `\label{3des}` with `\label{tab_inv_all}` and `\label{tab_des3_all}`):
    `instMulActionCollineation`, `collineation_smul_apply`, `stabilizerAutMulEquiv`,
    `stabilizerAutMulEquiv_apply_pointEquiv`, `stabilizerAutMulEquiv_symm_apply_pointEquiv_self`,
    `stabilizerAutMulEquiv_symm_apply_pointEquiv_ne`, `stabilizerAutMulEquiv36`,
    `autHadamardExtend`, `autHadamardExtend_pointEquiv`, `autHadamardExtend_pointEquiv_none`,
    `autHadamardExtend_pointEquiv_some`, `autHadamardExtend_injective`,
    `autMulEquivStabilizerNone`, `autMulEquivStabilizerNone35`,
    `natCard_aut_eq_card_orbit_mul_derived`, `natCard_aut_eq_card_orbit_mul_derived_36`,
    `card_aut_eq_card_orbit_mul_derived_36`, `card_derivedAut_dvd_card_aut_36`,
    `natCard_aut_le_36_mul_derived`, `derivedIsoSetoid`, `derivedIsoSetoid_iff`,
    `derivedIsoSetoid_eq_orbitRel`, `derivedIsoQuotientEquivOrbit`,
    `card_derivedIsoClasses_eq_card_orbits`, `card_derivedIsoClasses_eq_card_orbits_36`,
    `natCard_derivedIsoClasses_eq_natCard_orbits_36`, `card_derivedIsoClasses_le_36`,
    `card_derivedIsoClasses_eq_one_iff_isPretransitive_36`.
  - Fixed-point parity and involution lifting between `2-(35, 17, 8)` and `3-(36, 18, 8)`
    (connecting `\label{d35}` and `\label{3des}`):
    `card_fixedPoints_involution_2_35_17_8`, `fixedPointsEquivOption`,
    `card_fixedPoints_autHadamardExtend`, `involution_lift_hadamardExtend`,
    `involution_lift_hadamardExtend_35_17_8`, `even_card_fixedPoints_involution_36_18_8`,
    `involution_restrict_derivedDesign_36_18_8`,
    `exists_nontrivial_involution_lift_hadamardExtend_witness`.
  - `\label{OM}`, `\label{tab_inv_all}`, `\label{tab_des3_all}`, `\label{des35}` (verified
    table arithmetic consistency identities):
    `tableTwoFixedPointCases`, `tableTwoOrbitMatrixCounts`, `tableTwoDesignCounts`,
    `tableTwoLargeAutCounts`, `tableTwo_orbitMatrix_sum`, `tableTwo_design_sum`,
    `tableTwo_largeAut_sum`, `tableTwo_orderTwo_sum`, `tableThreeGroupCounts`,
    `tableThree_length`, `tableThree_total_sum`, `tableThree_nonZ2_sum`,
    `tableThree_Z2_count_and_diff`, `tableTwo_tableThree_balance`, `tableFourGroupCounts`,
    `tableFour_length`, `tableFour_total_sum`, `tableFour_nonZ2_sum`,
    `tableFour_Z2_count_and_diff`.
-/

@[expose] public section

namespace Papers.arxiv_2503_13722

/-! ### 1. Extension, Derivation, Reconstruction, and Uniqueness -/

section ExtensionAndDerivation

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have hdf := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero] at hdf
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 0 = n + 2 by omega] at hdf
    rw [show n + 2 - 1 = n + 1 by omega]
    linarith

/-- Any `2-(4t - 1, 2t - 1, t - 1)` design (`2 ≤ t`) is automatically symmetric
(`#B = 4 * t - 1`). -/
theorem isSymmetricBIBD_hadamard_of_isBIBD {V : Type*} [Fintype V] {t : ℕ}
    {B : Finset (Finset V)} (hB : B.IsBIBD (4 * t - 1) (2 * t - 1) (t - 1)) (ht : 2 ≤ t) :
    B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1) := by
  refine Finset.isSymmetricBIBD_iff.mpr ⟨hB, ?_⟩
  obtain ⟨k, rfl⟩ := show ∃ k, t = k + 2 from ⟨t - 2, by omega⟩
  have hmul := congrArg (2 * ·) hB.card_mul_choose_eq
  have h2 := two_mul_choose_two_nat (2 * (k + 2) - 1)
  have h4 := two_mul_choose_two_nat (4 * (k + 2) - 1)
  have hpos : 0 < 2 * (2 * (k + 2) - 1).choose 2 := by
    have := Nat.choose_pos (by omega : 2 ≤ 2 * (k + 2) - 1)
    omega
  have heq : B.card * (2 * (2 * (k + 2) - 1).choose 2) =
      (4 * (k + 2) - 1) * (2 * (2 * (k + 2) - 1).choose 2) := by
    calc B.card * (2 * (2 * (k + 2) - 1).choose 2)
        = 2 * (B.card * (2 * (k + 2) - 1).choose 2) := by ring
      _ = ((k + 2) - 1) * (2 * (4 * (k + 2) - 1).choose 2) := by rw [hmul]; ring
      _ = (4 * (k + 2) - 1) * (2 * (2 * (k + 2) - 1).choose 2) := by
            rw [h2, h4]
            have ha : 4 * (k + 2) - 1 = 4 * k + 7 := by omega
            have hb : 4 * k + 7 - 1 = 4 * k + 6 := by omega
            have hc : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
            have hd : 2 * k + 3 - 1 = 2 * k + 2 := by omega
            have he : k + 2 - 1 = k + 1 := by omega
            rw [ha, hb, hc, hd, he]
            ring
  exact Nat.mul_right_cancel hpos heq

/-- For `2 ≤ t`, being a symmetric `2-(4t - 1, 2t - 1, t - 1)` design is equivalent to being a
`2-(4t - 1, 2t - 1, t - 1)` design. -/
theorem isSymmetricBIBD_hadamard_iff_isBIBD {V : Type*} [Fintype V] {t : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) :
    B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1) ↔
      B.IsBIBD (4 * t - 1) (2 * t - 1) (t - 1) :=
  ⟨Finset.IsSymmetricBIBD.isBIBD, fun hB ↦ isSymmetricBIBD_hadamard_of_isBIBD hB ht⟩

/-- A block family is a symmetric `2-(35, 17, 8)` design if and only if it is a `2-(35, 17, 8)`
design. -/
theorem isSymmetricBIBD_35_17_8_iff_isBIBD {V : Type*} [Fintype V] {B : Finset (Finset V)} :
    B.IsSymmetricBIBD 35 17 8 ↔ B.IsBIBD 35 17 8 :=
  isSymmetricBIBD_hadamard_iff_isBIBD (t := 9) (by decide)

/-- Extending any symmetric `2-(35, 17, 8)` design `B` produces a `3-(36, 18, 8)` Hadamard
`3`-design `B.hadamardExtend` on `Option V`. -/
theorem isTDesign_hadamardExtend_36_18_8 {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8) :
    (B.hadamardExtend).IsTDesign 3 36 18 8 :=
  hB.isTDesign_hadamardExtend (t := 9) (by decide)

/-- Full Hadamard extension properties at `(35, 17, 8) → (36, 18, 8)`: `B.hadamardExtend` is a
`3-(36, 18, 8)` design with `70` blocks, closed under complementation, with `{0, 9}` distinct
block intersections, whose derived design at `none` is canonically isomorphic to `B`. -/
theorem hadamardExtend_35_17_8_structure {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8) :
    (B.hadamardExtend).IsTDesign 3 36 18 8 ∧
      (B.hadamardExtend).card = 70 ∧
      (∀ γ : Finset (Option V), Finset.univ \ γ ∈ B.hadamardExtend ↔ γ ∈ B.hadamardExtend) ∧
      (∀ γ₁ ∈ B.hadamardExtend, ∀ γ₂ ∈ B.hadamardExtend, γ₁ ≠ γ₂ →
        (γ₁ ∩ γ₂).card = 0 ∨ (γ₁ ∩ γ₂).card = 9) ∧
      Nonempty (BlockIncidence.Iso (fun b : (B.hadamardExtend).derivedDesign none ↦ b.1)
        (fun b : B ↦ b.1)) := by
  have hE := isTDesign_hadamardExtend_36_18_8 hB
  refine ⟨hE, hB.card_hadamardExtend (t := 9) (by decide),
    fun γ ↦ Finset.sdiff_mem_hadamardExtend,
    fun γ₁ hγ₁ γ₂ hγ₂ hne ↦ hE.card_inter_eq_zero_or_eq_hadamardThree (t := 9) (by decide)
      hγ₁ hγ₂ hne,
    Finset.nonempty_iso_derivedDesign_hadamardExtend_none B⟩

/-- Deriving any `3-(36, 18, 8)` design `E` at any point `p` produces a symmetric
`2-(35, 17, 8)` design `E.derivedDesign p` on `{x : V // x ≠ p}`. -/
theorem isSymmetricBIBD_derivedDesign_35_17_8 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    (E.derivedDesign p).IsSymmetricBIBD 35 17 8 :=
  hE.isSymmetricBIBD_derivedDesign (t := 9) (by decide) p

/-- Structure of any `3-(36, 18, 8)` Hadamard `3`-design `E`: `E.derivedDesign p` is a symmetric
`2-(35, 17, 8)` design, `E` has `70` blocks, every point lies in `35` blocks of `E`, `E` is
closed under complementation, distinct blocks meet in `0` or `9` points, and
`(E.derivedDesign p).hadamardExtend` is canonically isomorphic to `E`. -/
theorem hadamardThree_36_18_8_structure {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    (E.derivedDesign p).IsSymmetricBIBD 35 17 8 ∧
      E.card = 70 ∧
      (∀ x : V, (E.filter (x ∈ ·)).card = 35) ∧
      (∀ γ : Finset V, Finset.univ \ γ ∈ E ↔ γ ∈ E) ∧
      (∀ γ₁ ∈ E, ∀ γ₂ ∈ E, γ₁ ≠ γ₂ → (γ₁ ∩ γ₂).card = 0 ∨ (γ₁ ∩ γ₂).card = 9) ∧
      Nonempty (BlockIncidence.Iso (fun b : (E.derivedDesign p).hadamardExtend ↦ b.1)
        (fun b : E ↦ b.1)) :=
  ⟨isSymmetricBIBD_derivedDesign_35_17_8 hE p,
    hE.card_blocks_hadamardThree (t := 9) (by decide),
    fun x ↦ hE.card_filter_mem_hadamardThree (t := 9) (by decide) x,
    fun γ ↦ hE.sdiff_mem_iff_mem_hadamardThree (t := 9) (by decide) γ,
    fun γ₁ hγ₁ γ₂ hγ₂ hne ↦ hE.card_inter_eq_zero_or_eq_hadamardThree (t := 9) (by decide)
      hγ₁ hγ₂ hne,
    hE.nonempty_iso_hadamardExtend_derivedDesign (t := 9) (by decide) p⟩

/-- A `3-(4t, 2t, t - 1)` design `E` (`2 ≤ t`) is isomorphic to `B.hadamardExtend` for a
symmetric `2-(4t - 1, 2t - 1, t - 1)` design `B` if and only if some derived design
`E.derivedDesign p` is isomorphic to `B`. -/
theorem nonempty_iso_hadamardExtend_iff_exists_derivedDesign_iso {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] {t : ℕ} {B : Finset (Finset V)}
    {E : Finset (Finset W)} (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1))
    (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Nonempty (BlockIncidence.Iso (fun b : E ↦ b.1) (fun b : B.hadamardExtend ↦ b.1)) ↔
      ∃ p : W, Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign p ↦ b.1)
        (fun b : B ↦ b.1)) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.pointEquiv.symm none, ⟨?_⟩⟩
    exact (BlockIncidence.Iso.derivedDesign e (e.pointEquiv.apply_symm_apply none)).trans
      (Finset.derivedDesignHadamardExtendNoneIso B)
  · rintro ⟨p, hp⟩
    exact hE.nonempty_iso_hadamardExtend_of_derivedDesign_iso hB ht p hp

/-- Uniqueness of extension at `(35, 17, 8)`: if `B` is a symmetric `2-(35, 17, 8)` design and
`E` is any `3-(36, 18, 8)` design having a derived design `E.derivedDesign p` isomorphic to `B`,
then `E` is isomorphic to `B.hadamardExtend`. -/
theorem nonempty_iso_hadamardExtend_of_derivedDesign_35_17_8 {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] {B : Finset (Finset V)}
    {E : Finset (Finset W)} (hB : B.IsSymmetricBIBD 35 17 8)
    (hE : E.IsTDesign 3 36 18 8) (p : W)
    (h : Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign p ↦ b.1) (fun b : B ↦ b.1))) :
    Nonempty (BlockIncidence.Iso (fun b : E ↦ b.1) (fun b : B.hadamardExtend ↦ b.1)) :=
  hE.nonempty_iso_hadamardExtend_of_derivedDesign_iso hB (t := 9) (by decide) p h

/-- A `3-(36, 18, 8)` design `E` is isomorphic to `B.hadamardExtend` for a symmetric
`2-(35, 17, 8)` design `B` if and only if `E.derivedDesign p` is isomorphic to `B` for some
point `p`. -/
theorem nonempty_iso_hadamardExtend_35_17_8_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {B : Finset (Finset V)} {E : Finset (Finset W)}
    (hB : B.IsSymmetricBIBD 35 17 8) (hE : E.IsTDesign 3 36 18 8) :
    Nonempty (BlockIncidence.Iso (fun b : E ↦ b.1) (fun b : B.hadamardExtend ↦ b.1)) ↔
      ∃ p : W, Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign p ↦ b.1)
        (fun b : B ↦ b.1)) :=
  nonempty_iso_hadamardExtend_iff_exists_derivedDesign_iso hB hE (t := 9) (by decide)

/-- Any two `3-(36, 18, 8)` designs `E₁` and `E₂` that both derive a design isomorphic to the same
symmetric `2-(35, 17, 8)` design `B` (or have directly isomorphic derived designs) are
isomorphic. -/
theorem nonempty_iso_of_both_derive_35_17_8 {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {E₁ : Finset (Finset V₁)} {E₂ : Finset (Finset V₂)} {B : Finset (Finset V₃)}
    (hE₁ : E₁.IsTDesign 3 36 18 8) (hE₂ : E₂.IsTDesign 3 36 18 8)
    (p₁ : V₁) (p₂ : V₂)
    (h₁ : Nonempty (BlockIncidence.Iso (fun b : E₁.derivedDesign p₁ ↦ b.1) (fun b : B ↦ b.1)))
    (h₂ : Nonempty (BlockIncidence.Iso (fun b : E₂.derivedDesign p₂ ↦ b.1) (fun b : B ↦ b.1))) :
    Nonempty (BlockIncidence.Iso (fun b : E₁ ↦ b.1) (fun b : E₂ ↦ b.1)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact hE₁.nonempty_iso_of_derivedDesign_iso hE₂ (t := 9) (by decide) p₁ p₂
    ⟨e₁.trans e₂.symm⟩

/-- Any isomorphism between symmetric `2-(35, 17, 8)` designs `B₁` and `B₂` lifts to an
isomorphism between their Hadamard extensions `B₁.hadamardExtend` and `B₂.hadamardExtend`. -/
theorem hadamardExtend_iso_of_iso_35_17_8 {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)}
    (h : Nonempty (BlockIncidence.Iso (fun b : B₁ ↦ b.1) (fun b : B₂ ↦ b.1))) :
    Nonempty (BlockIncidence.Iso (fun b : B₁.hadamardExtend ↦ b.1)
      (fun b : B₂.hadamardExtend ↦ b.1)) :=
  BlockIncidence.Iso.hadamardExtend_iso h

/-- Derived isomorphism criterion at `(36, 18, 8)`: for any `3-(36, 18, 8)` design `E` and
points `i, j : V`, `E.derivedDesign i` and `E.derivedDesign j` are isomorphic if and only if
some automorphism of `E` maps `i` to `j`. -/
theorem nonempty_iso_derivedDesign_35_17_8_iff_exists_aut {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (i j : V) :
    Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign i ↦ b.1)
      (fun b : E.derivedDesign j ↦ b.1)) ↔
      ∃ g : BlockIncidence.Aut (fun b : E ↦ b.1), g.pointEquiv i = j :=
  hE.nonempty_iso_derivedDesign_iff_exists_aut (t := 9) (by decide) i j

end ExtensionAndDerivation

/-! ### 2. Stabilizer–Automorphism Isomorphism, Orbit-Stabilizer, and Orbit Counts -/

section AutomorphismAndOrbits

/-- Canonical left action of `Configuration.Collineation P L` on `P` via `pointPermHom`. -/
scoped instance instMulActionCollineation (P L : Type*) [Membership P L] :
    MulAction (Configuration.Collineation P L) P :=
  MulAction.compHom P Configuration.Collineation.pointPermHom

/-- Point action of `g : Configuration.Collineation P L` evaluates to `g.pointEquiv x`. -/
lemma collineation_smul_apply {P L : Type*} [Membership P L]
    (g : Configuration.Collineation P L) (x : P) : g • x = g.pointEquiv x :=
  rfl

private lemma aut_finset_ext_pointEquiv {P : Type*} {B : Finset (Finset P)}
    {g₁ g₂ : BlockIncidence.Aut (fun b : B ↦ b.1)} (h : g₁.pointEquiv = g₂.pointEquiv) :
    g₁ = g₂ :=
  BlockIncidence.autToPointPerm_injective_of_injective Subtype.coe_injective <| by
    simpa [BlockIncidence.autToPointPerm_apply] using h

private lemma optionSubtypeNe_symm_self {V : Type*} [DecidableEq V] (p : V) :
    (Equiv.optionSubtypeNe p).symm p = none :=
  (Equiv.optionSubtypeNe p).symm_apply_eq.mpr rfl

private lemma optionSubtypeNe_symm_ne {V : Type*} [DecidableEq V] {p x : V} (hx : x ≠ p) :
    (Equiv.optionSubtypeNe p).symm x = some ⟨x, hx⟩ :=
  (Equiv.optionSubtypeNe p).symm_apply_eq.mpr rfl

private lemma coe_derivedDesign_pointEquiv {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {E₁ : Finset (Finset P₁)} {E₂ : Finset (Finset P₂)}
    (e : BlockIncidence.Iso (fun b : E₁ ↦ b.1) (fun b : E₂ ↦ b.1)) {p₁ : P₁} {p₂ : P₂}
    (hp : e.pointEquiv p₁ = p₂) (x : {x : P₁ // x ≠ p₁}) :
    ((BlockIncidence.Iso.derivedDesign e hp).pointEquiv x : P₂) = e.pointEquiv x.1 :=
  rfl

private lemma derivedDesignHadamardExtendNoneIso_pointEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) :
    (Finset.derivedDesignHadamardExtendNoneIso B).pointEquiv =
      (Finset.optionSomeNeNoneEquiv V).symm :=
  rfl

/-- For any `3-(4t, 2t, t - 1)` Hadamard `3`-design `E` (`2 ≤ t`) and point `p : V`, the point
stabilizer of `p` in `Aut(E)` is canonically multiplicatively isomorphic to the full automorphism
group `Aut(E.derivedDesign p)`. -/
def stabilizerAutMulEquiv {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) (p : V) :
    ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : E ↦ b.1)) p) ≃*
      BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1) where
  toFun g := ⟨BlockIncidence.Iso.derivedDesign g.1.toIso g.2⟩
  invFun h :=
    let isoE := hE.hadamardExtendDerivedDesignIso ht p
    let lift : BlockIncidence.Aut (fun b : E ↦ b.1) :=
      ⟨isoE.symm.trans ((BlockIncidence.Iso.hadamardExtend h.toIso).trans isoE)⟩
    ⟨lift, by
      change lift.pointEquiv p = p
      simp [lift, isoE]⟩
  left_inv g := by
    apply Subtype.ext
    apply aut_finset_ext_pointEquiv
    ext x
    by_cases hx : x = p
    · subst hx
      have hL : ((⟨(hE.hadamardExtendDerivedDesignIso ht x).symm.trans
          ((BlockIncidence.Iso.hadamardExtend
            (⟨BlockIncidence.Iso.derivedDesign g.1.toIso g.2⟩ :
              BlockIncidence.Aut (fun b : E.derivedDesign x ↦ b.1)).toIso).trans
          (hE.hadamardExtendDerivedDesignIso ht x))⟩ :
          BlockIncidence.Aut (fun b : E ↦ b.1))).pointEquiv x = x := by
        simp
      exact hL.trans g.2.symm
    · have hL : ((⟨(hE.hadamardExtendDerivedDesignIso ht p).symm.trans
          ((BlockIncidence.Iso.hadamardExtend
            (⟨BlockIncidence.Iso.derivedDesign g.1.toIso g.2⟩ :
              BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)).toIso).trans
          (hE.hadamardExtendDerivedDesignIso ht p))⟩ :
          BlockIncidence.Aut (fun b : E ↦ b.1))).pointEquiv x =
          ((BlockIncidence.Iso.derivedDesign g.1.toIso g.2).pointEquiv ⟨x, hx⟩).1 := by
        simp [optionSubtypeNe_symm_ne hx]
      exact hL.trans (coe_derivedDesign_pointEquiv g.1.toIso g.2 ⟨x, hx⟩)
  right_inv h := by
    apply aut_finset_ext_pointEquiv
    ext ⟨x, hx⟩
    have hp : ((⟨(hE.hadamardExtendDerivedDesignIso ht p).symm.trans
        ((BlockIncidence.Iso.hadamardExtend h.toIso).trans
          (hE.hadamardExtendDerivedDesignIso ht p))⟩ :
        BlockIncidence.Aut (fun b : E ↦ b.1))).pointEquiv p = p := by
      simp
    change ((BlockIncidence.Iso.derivedDesign
      (⟨(hE.hadamardExtendDerivedDesignIso ht p).symm.trans
        ((BlockIncidence.Iso.hadamardExtend h.toIso).trans
          (hE.hadamardExtendDerivedDesignIso ht p))⟩ :
        BlockIncidence.Aut (fun b : E ↦ b.1)).toIso hp).pointEquiv ⟨x, hx⟩).1 =
      (h.pointEquiv ⟨x, hx⟩).1
    rw [coe_derivedDesign_pointEquiv]
    simp [optionSubtypeNe_symm_ne hx]
  map_mul' g₁ g₂ := by
    apply aut_finset_ext_pointEquiv
    ext ⟨x, hx⟩
    rfl

/-- Point-permutation evaluation of `stabilizerAutMulEquiv` on `{x : V // x ≠ p}`. -/
@[simp, grind =]
lemma stabilizerAutMulEquiv_apply_pointEquiv {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) (p : V)
    (g : ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : E ↦ b.1)) p))
    (x : {x : V // x ≠ p}) :
    ((stabilizerAutMulEquiv hE ht p g).pointEquiv x : V) = g.1.pointEquiv x.1 :=
  rfl

/-- Inverse of `stabilizerAutMulEquiv` fixes `p`. -/
@[simp, grind =]
lemma stabilizerAutMulEquiv_symm_apply_pointEquiv_self {t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) (p : V) (h : BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) :
    ((stabilizerAutMulEquiv hE ht p).symm h).1.pointEquiv p = p :=
  ((stabilizerAutMulEquiv hE ht p).symm h).2

/-- Inverse of `stabilizerAutMulEquiv` acts on `x ≠ p` via `h.pointEquiv`. -/
@[simp, grind =]
lemma stabilizerAutMulEquiv_symm_apply_pointEquiv_ne {t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) (p : V) (h : BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1))
    {x : V} (hx : x ≠ p) :
    ((stabilizerAutMulEquiv hE ht p).symm h).1.pointEquiv x = (h.pointEquiv ⟨x, hx⟩).1 := by
  change ((⟨(hE.hadamardExtendDerivedDesignIso ht p).symm.trans
    ((BlockIncidence.Iso.hadamardExtend h.toIso).trans
      (hE.hadamardExtendDerivedDesignIso ht p))⟩ :
    BlockIncidence.Aut (fun b : E ↦ b.1))).pointEquiv x = (h.pointEquiv ⟨x, hx⟩).1
  simp [optionSubtypeNe_symm_ne hx]

/-- Specialization of `stabilizerAutMulEquiv` at `t = 9`: for any `3-(36, 18, 8)` design `E`
and point `p`, the stabilizer of `p` in `Aut(E)` is multiplicatively isomorphic to
`Aut(E.derivedDesign p)`. -/
def stabilizerAutMulEquiv36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : E ↦ b.1)) p) ≃*
      BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1) :=
  stabilizerAutMulEquiv hE (t := 9) (by decide) p

/-- Group homomorphism lifting any automorphism of `B : Finset (Finset V)` to an automorphism of
`B.hadamardExtend` via `Equiv.optionCongr`. -/
def autHadamardExtend {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    BlockIncidence.Aut (fun b : B ↦ b.1) →*
      BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1) where
  toFun g := ⟨BlockIncidence.Iso.hadamardExtend g.toIso⟩
  map_one' := by
    apply aut_finset_ext_pointEquiv
    ext y
    rcases y with _ | x <;> rfl
  map_mul' g₁ g₂ := by
    apply aut_finset_ext_pointEquiv
    ext y
    rcases y with _ | x <;> rfl

/-- The point permutation of `autHadamardExtend B g` is `g.pointEquiv.optionCongr`. -/
@[simp, grind =]
lemma autHadamardExtend_pointEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)) :
    (autHadamardExtend B g).pointEquiv = g.pointEquiv.optionCongr :=
  rfl

/-- `autHadamardExtend B g` fixes `none : Option V`. -/
@[grind =]
lemma autHadamardExtend_pointEquiv_none {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)) :
    (autHadamardExtend B g).pointEquiv none = none :=
  rfl

/-- `autHadamardExtend B g` acts on `some x` as `some (g.pointEquiv x)`. -/
@[grind =]
lemma autHadamardExtend_pointEquiv_some {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)) (x : V) :
    (autHadamardExtend B g).pointEquiv (some x) = some (g.pointEquiv x) :=
  rfl

/-- The lifting homomorphism `autHadamardExtend B` is injective. -/
theorem autHadamardExtend_injective {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) : Function.Injective (autHadamardExtend B) := by
  intro g₁ g₂ h
  apply aut_finset_ext_pointEquiv
  ext x
  have hx := Equiv.congr_fun
    (congrArg (fun a : BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1) ↦ a.pointEquiv) h)
    (some x)
  exact Option.some.inj hx

/-- For any symmetric `2-(4t - 1, 2t - 1, t - 1)` design `B` (`2 ≤ t`), `Aut(B)` is canonically
multiplicatively isomorphic to the stabilizer of `none` in `Aut(B.hadamardExtend)`. -/
noncomputable def autMulEquivStabilizerNone {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1))
    (ht : 2 ≤ t) :
    BlockIncidence.Aut (fun b : B ↦ b.1) ≃*
      ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1))
        (none : Option V)) :=
  let hE := hB.isTDesign_hadamardExtend ht
  let stabEquiv := stabilizerAutMulEquiv hE ht (none : Option V)
  let isoNone := Finset.derivedDesignHadamardExtendNoneIso B
  { toFun := fun g ↦ ⟨autHadamardExtend B g, rfl⟩
    invFun := fun g ↦ ⟨isoNone.symm.trans ((stabEquiv g).toIso.trans isoNone)⟩
    left_inv := fun g ↦ by
      apply aut_finset_ext_pointEquiv
      refine Equiv.ext fun x ↦ ?_
      let gStab : ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1))
          (none : Option V)) := ⟨autHadamardExtend B g, rfl⟩
      have heq := stabilizerAutMulEquiv_apply_pointEquiv hE ht (none : Option V) gStab
        (Finset.optionSomeNeNoneEquiv V x)
      have hiso := derivedDesignHadamardExtendNoneIso_pointEquiv B
      change isoNone.pointEquiv ((stabEquiv gStab).pointEquiv (isoNone.pointEquiv.symm x)) =
        g.pointEquiv x
      rw [hiso]
      change (Finset.optionSomeNeNoneEquiv V).symm
        ((stabEquiv gStab).pointEquiv (Finset.optionSomeNeNoneEquiv V x)) = g.pointEquiv x
      apply (Finset.optionSomeNeNoneEquiv V).symm_apply_eq.mpr
      apply Subtype.ext
      exact heq
    right_inv := fun g ↦ by
      apply Subtype.ext
      apply aut_finset_ext_pointEquiv
      refine Equiv.ext fun y ↦ ?_
      rcases y with _ | x
      · exact g.2.symm
      · have hiso := derivedDesignHadamardExtendNoneIso_pointEquiv B
        have heq := stabilizerAutMulEquiv_apply_pointEquiv hE ht (none : Option V) g
          ⟨some x, Option.some_ne_none x⟩
        change some (isoNone.pointEquiv ((stabEquiv g).pointEquiv (isoNone.pointEquiv.symm x))) =
          g.1.pointEquiv (some x)
        rw [hiso]
        change some ((Finset.optionSomeNeNoneEquiv V).symm
          ((stabEquiv g).pointEquiv (Finset.optionSomeNeNoneEquiv V x))) = g.1.pointEquiv (some x)
        have hstep : ((Finset.optionSomeNeNoneEquiv V).symm
            ((stabEquiv g).pointEquiv (Finset.optionSomeNeNoneEquiv V x))) =
            (Finset.optionSomeNeNoneEquiv V).symm ((stabEquiv g).pointEquiv
              ⟨some x, Option.some_ne_none x⟩) := rfl
        have hval : ((stabEquiv g).pointEquiv ⟨some x, Option.some_ne_none x⟩ : Option V) =
            g.1.pointEquiv (some x) := heq
        have hne : g.1.pointEquiv (some x) ≠ none := by
          intro h0
          have hinj : g.1.pointEquiv (some x) = g.1.pointEquiv none := h0.trans g.2.symm
          exact Option.some_ne_none x (g.1.pointEquiv.injective hinj)
        have hpre : (stabEquiv g).pointEquiv ⟨some x, Option.some_ne_none x⟩ =
            ⟨g.1.pointEquiv (some x), hne⟩ := Subtype.ext hval
        rw [hstep, hpre]
        exact congrArg Subtype.val ((Finset.optionSomeNeNoneEquiv V).apply_symm_apply
          ⟨g.1.pointEquiv (some x), hne⟩)
    map_mul' := fun g₁ g₂ ↦ by
      apply Subtype.ext
      exact map_mul (autHadamardExtend B) g₁ g₂ }

/-- Specialization of `autMulEquivStabilizerNone` at `t = 9`: `Aut(B)` is canonically
multiplicatively isomorphic to the stabilizer of `none` in `Aut(B.hadamardExtend)`. -/
noncomputable def autMulEquivStabilizerNone35 {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8) :
    BlockIncidence.Aut (fun b : B ↦ b.1) ≃*
      ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : B.hadamardExtend ↦ b.1))
        (none : Option V)) :=
  autMulEquivStabilizerNone hB (t := 9) (by decide)

/-- Orbit-Stabilizer identity for Hadamard `3`-designs (`2 ≤ t`):
`|Aut(E)| = |Aut(E)-orbit of p| * |Aut(E.derivedDesign p)|`. -/
theorem natCard_aut_eq_card_orbit_mul_derived {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1))
    (ht : 2 ≤ t) (p : V) :
    Nat.card (BlockIncidence.Aut (fun b : E ↦ b.1)) =
      Nat.card (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) *
        Nat.card (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) := by
  classical
  have hfinAut : Finite (BlockIncidence.Aut (fun b : E ↦ b.1)) :=
    Finite.of_injective _ (BlockIncidence.autToPointPerm_injective_of_injective
      Subtype.coe_injective)
  let _ : Fintype (BlockIncidence.Aut (fun b : E ↦ b.1)) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) :=
    Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (BlockIncidence.Aut (fun b : E ↦ b.1)) p
  simp only [← Nat.card_eq_fintype_card] at hos
  rw [← hos, Nat.card_congr (stabilizerAutMulEquiv hE ht p).toEquiv]

/-- Orbit-Stabilizer identity at `(36, 18, 8)`:
`|Aut(E)| = |Aut(E)-orbit of p| * |Aut(E.derivedDesign p)|`. -/
theorem natCard_aut_eq_card_orbit_mul_derived_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    Nat.card (BlockIncidence.Aut (fun b : E ↦ b.1)) =
      Nat.card (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) *
        Nat.card (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) :=
  natCard_aut_eq_card_orbit_mul_derived hE (t := 9) (by decide) p

/-- `Fintype.card` form of Orbit-Stabilizer at `(36, 18, 8)`. -/
theorem card_aut_eq_card_orbit_mul_derived_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V)
    [Fintype (BlockIncidence.Aut (fun b : E ↦ b.1))]
    [Fintype (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p)]
    [Fintype (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1))] :
    Fintype.card (BlockIncidence.Aut (fun b : E ↦ b.1)) =
      Fintype.card (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) *
        Fintype.card (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) := by
  simpa only [Nat.card_eq_fintype_card] using natCard_aut_eq_card_orbit_mul_derived_36 hE p

/-- For any `3-(36, 18, 8)` design `E` and point `p : V`, `|Aut(E.derivedDesign p)|` divides
`|Aut(E)|`. -/
theorem card_derivedAut_dvd_card_aut_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    Nat.card (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) ∣
      Nat.card (BlockIncidence.Aut (fun b : E ↦ b.1)) :=
  ⟨Nat.card (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p),
    (natCard_aut_eq_card_orbit_mul_derived_36 hE p).trans (mul_comm _ _)⟩

/-- For any `3-(36, 18, 8)` design `E` and point `p : V`,
`|Aut(E)| ≤ 36 * |Aut(E.derivedDesign p)|`. -/
theorem natCard_aut_le_36_mul_derived {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) (p : V) :
    Nat.card (BlockIncidence.Aut (fun b : E ↦ b.1)) ≤
      36 * Nat.card (BlockIncidence.Aut (fun b : E.derivedDesign p ↦ b.1)) := by
  classical
  have hle : Nat.card (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) ≤ 36 := by
    let _ : Fintype (MulAction.orbit (BlockIncidence.Aut (fun b : E ↦ b.1)) p) :=
      Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hE.card_ground]
    exact Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
  rw [natCard_aut_eq_card_orbit_mul_derived_36 hE p]
  exact Nat.mul_le_mul_right _ hle

/-- Isomorphism equivalence relation on points `V` of a block family `E`: `i ~ j` iff
`E.derivedDesign i` is isomorphic to `E.derivedDesign j`. -/
def derivedIsoSetoid {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Setoid V where
  r i j := Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign i ↦ b.1)
    (fun b : E.derivedDesign j ↦ b.1))
  iseqv :=
    { refl := fun _ ↦ ⟨Configuration.Iso.refl _ _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Characterization of `derivedIsoSetoid E`: points `i` and `j` are related iff
`E.derivedDesign i` and `E.derivedDesign j` are isomorphic. -/
lemma derivedIsoSetoid_iff {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (i j : V) :
    (derivedIsoSetoid E).r i j ↔
      Nonempty (BlockIncidence.Iso (fun b : E.derivedDesign i ↦ b.1)
        (fun b : E.derivedDesign j ↦ b.1)) :=
  Iff.rfl

/-- For any `3-(4t, 2t, t - 1)` design `E` (`2 ≤ t`), isomorphism of derived designs coincides with
the `Aut(E)`-orbit relation on `V`. -/
theorem derivedIsoSetoid_eq_orbitRel {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    derivedIsoSetoid E = MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V := by
  ext i j
  rw [derivedIsoSetoid_iff, hE.nonempty_iso_derivedDesign_iff_exists_aut ht i j,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change g⁻¹.pointEquiv (g.pointEquiv i) = i
    exact g.pointEquiv.symm_apply_apply i
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    exact g.pointEquiv.symm_apply_apply j

/-- Canonical bijection between isomorphism classes of derived designs `{E.derivedDesign p | p : V}`
and `Aut(E)`-orbits on `V` (`2 ≤ t`). -/
def derivedIsoQuotientEquivOrbit {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t) :
    Quotient (derivedIsoSetoid E) ≃
      Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V) :=
  Quotient.congr (Equiv.refl V) fun i j ↦ by
    rw [derivedIsoSetoid_eq_orbitRel hE ht]; rfl

/-- The number of isomorphism classes among the derived designs `{E.derivedDesign p | p : V}`
equals the number of `Aut(E)`-orbits on `V` (`2 ≤ t`). -/
theorem card_derivedIsoClasses_eq_card_orbits {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 (4 * t) (2 * t) (t - 1)) (ht : 2 ≤ t)
    [Fintype (Quotient (derivedIsoSetoid E))]
    [Fintype (Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V))] :
    Fintype.card (Quotient (derivedIsoSetoid E)) =
      Fintype.card (Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V)) :=
  Fintype.card_congr (derivedIsoQuotientEquivOrbit hE ht)

/-- For any `3-(36, 18, 8)` design `E`, the number of isomorphism classes among the `36` derived
`2-(35, 17, 8)` designs `{E.derivedDesign p | p : V}` equals the number of `Aut(E)`-orbits on
`V`. -/
theorem card_derivedIsoClasses_eq_card_orbits_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    [Fintype (Quotient (derivedIsoSetoid E))]
    [Fintype (Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V))] :
    Fintype.card (Quotient (derivedIsoSetoid E)) =
      Fintype.card (Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V)) :=
  card_derivedIsoClasses_eq_card_orbits hE (t := 9) (by decide)

/-- `Nat.card` form of the equality between derived isomorphism classes and `Aut(E)`-orbits for a
`3-(36, 18, 8)` design `E`. -/
theorem natCard_derivedIsoClasses_eq_natCard_orbits_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8) :
    Nat.card (Quotient (derivedIsoSetoid E)) =
      Nat.card (Quotient (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V)) :=
  Nat.card_congr (derivedIsoQuotientEquivOrbit hE (t := 9) (by decide))

/-- A `3-(36, 18, 8)` design `E` gives rise to at most `36` pairwise nonisomorphic derived
`2-(35, 17, 8)` designs. -/
theorem card_derivedIsoClasses_le_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    [Fintype (Quotient (derivedIsoSetoid E))] :
    Fintype.card (Quotient (derivedIsoSetoid E)) ≤ 36 := by
  rw [← hE.card_ground]
  exact Fintype.card_le_of_surjective _ Quotient.mk_surjective

/-- All `36` derived `2-(35, 17, 8)` designs of a `3-(36, 18, 8)` design `E` belong to a single
isomorphism class if and only if `Aut(E)` acts transitively on the `36` points of `E`. -/
theorem card_derivedIsoClasses_eq_one_iff_isPretransitive_36 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    [Fintype (Quotient (derivedIsoSetoid E))] :
    Fintype.card (Quotient (derivedIsoSetoid E)) = 1 ↔
      MulAction.IsPretransitive (BlockIncidence.Aut (fun b : E ↦ b.1)) V := by
  have hneV : Nonempty V := by
    rw [← Fintype.card_pos_iff, hE.card_ground]
    decide
  rw [Fintype.card_eq_one_iff, MulAction.isPretransitive_iff]
  constructor
  · rintro ⟨q, hq⟩ x y
    have hmk : Quotient.mk (derivedIsoSetoid E) y = Quotient.mk (derivedIsoSetoid E) x :=
      (hq _).trans (hq _).symm
    have hrel : (MulAction.orbitRel (BlockIncidence.Aut (fun b : E ↦ b.1)) V).r y x := by
      rw [← derivedIsoSetoid_eq_orbitRel hE (t := 9) (by decide)]
      exact Quotient.exact hmk
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  · intro htrans
    obtain ⟨x₀⟩ := hneV
    refine ⟨Quotient.mk (derivedIsoSetoid E) x₀, fun q ↦ Quotient.inductionOn q fun y ↦ ?_⟩
    apply Quotient.sound
    change (derivedIsoSetoid E).r y x₀
    rw [derivedIsoSetoid_eq_orbitRel hE (t := 9) (by decide), MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    exact htrans x₀ y

end AutomorphismAndOrbits

/-! ### 3. Order-`2` Automorphisms, Fixed-Point Bounds, and Involution Lifting Parity -/

section InvolutionLifting

/-- Fixed-point bounds for any nontrivial involution `g` (`g ^ 2 = 1`, `g ≠ 1`) of a symmetric
`2-(35, 17, 8)` design: `f` is odd and `3 ≤ f ≤ 17`, so `f ∈ {3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem card_fixedPoints_involution_2_35_17_8 {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8)
    {g : BlockIncidence.Aut (fun b : B ↦ b.1)} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    let f := Fintype.card {x : V // g.pointEquiv x = x}
    3 ≤ f ∧ f ≤ 17 ∧ Odd f ∧ f ∈ ({3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
  intro f
  have hbibd := Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD
  have hcard : Fintype.card B = 35 := (Fintype.card_coe B).trans hB.card_blocks
  have hle : f + 2 * (17 - 8) ≤ 35 :=
    hbibd.card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one hcard (by decide) hg2 hg_ne
  have hne1 : f ≠ 1 :=
    hbibd.card_fixedPoints_ne_one_of_even_l hcard (by decide) hg2 hg_ne (by decide : Even 8)
  have heven_iff := hbibd.even_v_iff_even_card_fixedPoints_of_sq_eq_one hg2
  have hodd : Odd f := by
    rw [← Nat.not_even_iff_odd, ← heven_iff]
    decide
  have h3 : 3 ≤ f := by
    rcases hodd with ⟨m, hm⟩
    omega
  have h17 : f ≤ 17 := by omega
  refine ⟨h3, h17, hodd, ?_⟩
  rcases hodd with ⟨m, hm⟩
  have hm_lt : m ≤ 8 := by omega
  interval_cases m <;> simp_all

/-- Canonical equivalence between the fixed points of `autHadamardExtend B g` on `Option V` and
`Option {x : V // g.pointEquiv x = x}`. -/
def fixedPointsEquivOption {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)) :
    {y : Option V // (autHadamardExtend B g).pointEquiv y = y} ≃
      Option {x : V // g.pointEquiv x = x} where
  toFun y :=
    match y with
    | ⟨none, _⟩ => none
    | ⟨some x, hx⟩ => some ⟨x, Option.some.inj hx⟩
  invFun y :=
    match y with
    | none => ⟨none, rfl⟩
    | some ⟨x, hx⟩ => ⟨some x, congrArg some hx⟩
  left_inv y := by
    rcases y with ⟨_ | x, hx⟩ <;> rfl
  right_inv y := by
    rcases y with _ | ⟨x, hx⟩ <;> rfl

/-- The lifted automorphism `autHadamardExtend B g` fixes `f + 1` points on `Option V`, where `f`
is the number of fixed points of `g` on `V`. -/
theorem card_fixedPoints_autHadamardExtend {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)) :
    Fintype.card {y : Option V // (autHadamardExtend B g).pointEquiv y = y} =
      Fintype.card {x : V // g.pointEquiv x = x} + 1 :=
  (Fintype.card_congr (fixedPointsEquivOption B g)).trans (Fintype.card_option)

/-- Lifting an involution `g` (`g ^ 2 = 1`, `g ≠ 1`) of any symmetric `2-(4t - 1, 2t - 1, t - 1)`
design `B` (`2 ≤ t`) produces a nontrivial involution `autHadamardExtend B g` of order `2` on
`B.hadamardExtend` fixing `none` and fixing `f + 1` points (`Even (f + 1)`). -/
theorem involution_lift_hadamardExtend {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD (4 * t - 1) (2 * t - 1) (t - 1))
    {g : BlockIncidence.Aut (fun b : B ↦ b.1)} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    let gExt := autHadamardExtend B g
    gExt ^ 2 = 1 ∧ gExt ≠ 1 ∧ orderOf gExt = 2 ∧
      gExt.pointEquiv none = none ∧
      Fintype.card {y : Option V // gExt.pointEquiv y = y} =
        Fintype.card {x : V // g.pointEquiv x = x} + 1 ∧
      Even (Fintype.card {y : Option V // gExt.pointEquiv y = y}) := by
  intro gExt
  have ht : 2 ≤ t := by
    have hpos := hB.isBIBD.pos
    omega
  have hgExt2 : gExt ^ 2 = 1 := by
    simpa [gExt, ← map_pow] using congrArg (autHadamardExtend B) hg2
  have hgExt_ne : gExt ≠ 1 := fun h1 ↦
    hg_ne (autHadamardExtend_injective B (h1.trans (map_one _).symm))
  have hord : orderOf gExt = 2 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hgExt2
    have hne1 : orderOf gExt ≠ 1 := fun h1 ↦ hgExt_ne (orderOf_eq_one_iff.mp h1)
    have hpos : 0 < orderOf gExt := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hdvd; exact absurd hdvd (by decide)
    have hle : orderOf gExt ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hevenV : Even (Fintype.card (Option V)) := by
    rw [Fintype.card_option, hB.isBIBD.card_ground]
    exact ⟨2 * t, by omega⟩
  have hperm2 : gExt.pointEquiv ^ 2 = 1 := by
    simpa [map_pow, Equiv.Perm.one_def] using
      congrArg (BlockIncidence.autToPointPerm (fun b : B.hadamardExtend ↦ b.1)) hgExt2
  have hevenFix : Even (Fintype.card {y : Option V // gExt.pointEquiv y = y}) :=
    (MulAction.even_card_iff_even_card_fixedPoints gExt.pointEquiv hperm2).mp hevenV
  exact ⟨hgExt2, hgExt_ne, hord, rfl, card_fixedPoints_autHadamardExtend B g, hevenFix⟩

/-- Involution lifting for `2-(35, 17, 8)` → `3-(36, 18, 8)`: any nontrivial order-`2`
automorphism `g` of `B` fixing `f` points lifts to an order-`2` automorphism of `B.hadamardExtend`
fixing `none` and `f + 1` points with `Even (f + 1)`, `4 ≤ f + 1 ≤ 18`, and
`f + 1 ∈ {4, 6, 8, 10, 12, 16}` whenever `f ∈ {3, 5, 7, 9, 11, 15}`. -/
theorem involution_lift_hadamardExtend_35_17_8 {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8)
    {g : BlockIncidence.Aut (fun b : B ↦ b.1)} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    let f := Fintype.card {x : V // g.pointEquiv x = x}
    let gExt := autHadamardExtend B g
    let fExt := Fintype.card {y : Option V // gExt.pointEquiv y = y}
    gExt ^ 2 = 1 ∧ gExt ≠ 1 ∧ orderOf gExt = 2 ∧
      gExt.pointEquiv none = none ∧
      fExt = f + 1 ∧ Even fExt ∧ 4 ≤ fExt ∧ fExt ≤ 18 ∧
      (f ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ) →
        fExt ∈ ({4, 6, 8, 10, 12, 16} : Finset ℕ)) := by
  intro f gExt fExt
  obtain ⟨hgExt2, hgExt_ne, hord, hnone, hcard, heven⟩ :=
    involution_lift_hadamardExtend (t := 9) hB hg2 hg_ne
  obtain ⟨h3, h17, -, _⟩ := card_fixedPoints_involution_2_35_17_8 hB hg2 hg_ne
  have hcard' : fExt = f + 1 := hcard
  have h3' : 3 ≤ f := h3
  have h17' : f ≤ 17 := h17
  have h4 : 4 ≤ fExt := by omega
  have h18 : fExt ≤ 18 := by omega
  refine ⟨hgExt2, hgExt_ne, hord, hnone, hcard', heven, h4, h18, fun hf ↦ ?_⟩
  have hf' : f = 3 ∨ f = 5 ∨ f = 7 ∨ f = 9 ∨ f = 11 ∨ f = 15 := by simpa using hf
  rcases hf' with h | h | h | h | h | h <;> simp [hcard', h]

/-- Every involution `g` (`g ^ 2 = 1`) of a `3-(36, 18, 8)` design `E` fixes an even number of
points. -/
theorem even_card_fixedPoints_involution_36_18_8 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    {g : BlockIncidence.Aut (fun b : E ↦ b.1)} (hg2 : g ^ 2 = 1) :
    Even (Fintype.card {x : V // g.pointEquiv x = x}) := by
  have hevenV : Even (Fintype.card V) := by
    rw [hE.card_ground]
    exact ⟨18, by decide⟩
  have hperm2 : g.pointEquiv ^ 2 = 1 := by
    simpa [map_pow, Equiv.Perm.one_def] using
      congrArg (BlockIncidence.autToPointPerm (fun b : E ↦ b.1)) hg2
  exact (MulAction.even_card_iff_even_card_fixedPoints g.pointEquiv hperm2).mp hevenV

/-- Any nontrivial involution `g` of a `3-(36, 18, 8)` design `E` fixing a point `p : V`
restricts via `stabilizerAutMulEquiv36` to a nontrivial involution on `E.derivedDesign p` fixing
`f - 1` points, forcing `4 ≤ f ∧ f ≤ 18` and `Even f`. -/
theorem involution_restrict_derivedDesign_36_18_8 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : E.IsTDesign 3 36 18 8)
    {g : BlockIncidence.Aut (fun b : E ↦ b.1)} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1)
    {p : V} (hp : g.pointEquiv p = p) :
    let h := stabilizerAutMulEquiv36 hE p ⟨g, hp⟩
    let f := Fintype.card {x : V // g.pointEquiv x = x}
    h ^ 2 = 1 ∧ h ≠ 1 ∧
      Fintype.card {x : {y : V // y ≠ p} // h.pointEquiv x = x} + 1 = f ∧
      Even f ∧ 4 ≤ f ∧ f ≤ 18 := by
  intro h f
  have hg_stab2 :
      (⟨g, hp⟩ : ↥(MulAction.stabilizer (BlockIncidence.Aut (fun b : E ↦ b.1)) p)) ^ 2 = 1 :=
    Subtype.ext hg2
  have hh2 : h ^ 2 = 1 := by
    simpa [h, ← map_pow] using congrArg (stabilizerAutMulEquiv36 hE p) hg_stab2
  have hh_ne : h ≠ 1 := fun h1 ↦
    hg_ne (congrArg Subtype.val ((stabilizerAutMulEquiv36 hE p).injective
      (h1.trans (map_one _).symm)))
  have hval : ∀ (x : V) (hxp : x ≠ p),
      (h.pointEquiv ⟨x, hxp⟩ : V) = g.pointEquiv x := fun x hxp ↦
    stabilizerAutMulEquiv_apply_pointEquiv hE (t := 9) (by decide) p ⟨g, hp⟩ ⟨x, hxp⟩
  have hfix : Fintype.card {x : {y : V // y ≠ p} // h.pointEquiv x = x} + 1 = f := by
    let e : Option {x : {y : V // y ≠ p} // h.pointEquiv x = x} ≃
        {x : V // g.pointEquiv x = x} :=
      { toFun := fun
          | none => ⟨p, hp⟩
          | some ⟨⟨x, hxp⟩, hx⟩ => ⟨x, (hval x hxp).symm.trans (congrArg Subtype.val hx)⟩
        invFun := fun ⟨x, hx⟩ ↦
          if hxp : x = p then none
          else some ⟨⟨x, hxp⟩, Subtype.ext ((hval x hxp).trans hx)⟩
        left_inv := fun y ↦ by
          rcases y with _ | ⟨⟨x, hxp⟩, hx⟩
          · simp
          · simp [hxp]
        right_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hxp : x = p
          · subst hxp; simp
          · simp [hxp] }
    exact (Fintype.card_option).symm.trans (Fintype.card_congr e)
  have hB := isSymmetricBIBD_derivedDesign_35_17_8 hE p
  obtain ⟨h3, h17, -, _⟩ := card_fixedPoints_involution_2_35_17_8 hB hh2 hh_ne
  exact ⟨hh2, hh_ne, hfix, even_card_fixedPoints_involution_36_18_8 hE hg2,
    by omega, by omega⟩

/-- Concrete `[Nontrivial]` non-vacuity witness (`t = 2`, realized by the Fano `(7, 3, 1)`
design): an order-`2` automorphism fixing `3` points lifts via `autHadamardExtend` to an
order-`2` automorphism of the `3-(8, 4, 1)` Hadamard extension fixing `4` points. -/
theorem exists_nontrivial_involution_lift_hadamardExtend_witness :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (_ : DecidableEq V)
      (B : Finset (Finset V)) (g : BlockIncidence.Aut (fun b : B ↦ b.1)),
      B.IsSymmetricBIBD 7 3 1 ∧ (B.hadamardExtend).IsTDesign 3 8 4 1 ∧
        g ^ 2 = 1 ∧ g ≠ 1 ∧
        Fintype.card {x : V // g.pointEquiv x = x} = 3 ∧
        (autHadamardExtend B g) ^ 2 = 1 ∧ autHadamardExtend B g ≠ 1 ∧
        Fintype.card {y : Option V // (autHadamardExtend B g).pointEquiv y = y} = 4 := by
  let B := (Finset.paleySevenDiffSet).differenceSetDevelopment
  have hB : B.IsSymmetricBIBD 7 3 1 :=
    Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet
  obtain ⟨hinv2, hinv_ne, hpres, hfix3, _⟩ := BlockIncidence.fanoZMod7Inv_symmetricBIBD_witness
  let g : BlockIncidence.Aut (fun b : B ↦ b.1) :=
    Finset.autOfPointPerm B BlockIncidence.fanoZMod7Inv hpres
  have hg2 : g ^ 2 = 1 := by
    apply aut_finset_ext_pointEquiv
    have hpow := (BlockIncidence.autToPointPerm (fun b : B ↦ b.1)).map_pow g 2
    simpa [g, hinv2, Equiv.Perm.one_def] using hpow
  have hg_ne : g ≠ 1 := fun h1 ↦ by
    have hpt := congrArg (fun a : BlockIncidence.Aut (fun b : B ↦ b.1) ↦ a.pointEquiv) h1
    exact hinv_ne (by simpa [g, Equiv.Perm.one_def] using hpt)
  obtain ⟨hl2, hl_ne, -, -, hlcard, -⟩ :=
    involution_lift_hadamardExtend (t := 2) hB hg2 hg_ne
  have hfix3' : Fintype.card {x : ZMod 7 // g.pointEquiv x = x} = 3 := hfix3
  refine ⟨ZMod 7, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance, B, g, hB,
    hB.isTDesign_hadamardExtend (t := 2) (by decide), hg2, hg_ne, hfix3', hl2, hl_ne,
    by rw [hlcard, hfix3']⟩

end InvolutionLifting

/-! ### 4. Classification Table Arithmetic Consistency Identities -/

section TableConsistency

/-- Fixed-point counts `f` appearing in the `2-(35, 17, 8)` involution classification table. -/
def tableTwoFixedPointCases : List ℕ :=
  [3, 5, 7, 9, 11, 15]

/-- Orbit-matrix counts across `f ∈ {3, 5, 7, 9, 11, 15}`. -/
def tableTwoOrbitMatrixCounts : List ℕ :=
  [9007, 3752, 3291, 275, 1506, 1063]

/-- Non-isomorphic `2-(35, 17, 8)` design counts per order-`2` action across
`f ∈ {3, 5, 7, 9, 11, 15}`. -/
def tableTwoDesignCounts : List ℕ :=
  [111098, 237058, 687649, 430654, 8386387, 1817486]

/-- Counts of `2-(35, 17, 8)` designs with `|Aut(D)| > 2` per order-`2` action across
`f ∈ {3, 5, 7, 9, 11, 15}`. -/
def tableTwoLargeAutCounts : List ℕ :=
  [5237, 4301, 16811, 3116, 15945, 10444]

/-- Total number of orbit matrices across the six fixed-point cases equals `18894`. -/
theorem tableTwo_orbitMatrix_sum : tableTwoOrbitMatrixCounts.sum = 18894 := by
  decide

/-- Total number of designs counted per order-`2` action equals `11670332`. -/
theorem tableTwo_design_sum : tableTwoDesignCounts.sum = 11670332 := by
  decide

/-- Total number of designs with `|Aut(D)| > 2` counted per order-`2` action equals `55854`. -/
theorem tableTwo_largeAut_sum : tableTwoLargeAutCounts.sum = 55854 := by
  decide

/-- Total number of designs with `|Aut(D)| = 2` across all six fixed-point actions equals
`11614478`, matching `11670332 - 55854`. -/
theorem tableTwo_orderTwo_sum :
    (List.zipWith (· - ·) tableTwoDesignCounts tableTwoLargeAutCounts).sum = 11614478 ∧
      11670332 - 55854 = 11614478 := by
  decide

/-- All `66` `(order, count)` entries of the full automorphism group classification of symmetric
`2-(35, 17, 8)` designs with an automorphism of order `2`. -/
def tableThreeGroupCounts : List (ℕ × ℕ) :=
  [ (40320, 1), (1152, 1), (720, 1), (420, 1), (384, 1), (288, 1), (192, 1), (168, 1),
    (144, 1), (144, 1), (136, 1), (128, 1), (96, 2), (96, 2), (72, 2), (72, 1),
    (72, 1), (72, 2), (64, 1), (64, 2), (64, 2), (60, 1), (48, 3), (48, 1),
    (40, 1), (36, 3), (36, 6), (36, 2), (36, 2), (32, 12), (32, 5), (32, 4),
    (24, 4), (24, 27), (24, 4), (24, 2), (24, 5), (24, 7), (18, 26), (18, 15),
    (18, 2), (16, 32), (16, 10), (16, 60), (16, 12), (16, 2), (16, 1), (16, 2),
    (16, 2), (12, 47), (12, 14), (12, 62), (12, 29), (12, 4), (10, 2), (10, 1),
    (8, 333), (8, 493), (8, 139), (8, 202), (8, 58), (6, 249), (6, 1667),
    (4, 20171), (4, 4266), (2, 11614478) ]

/-- The `2-(35, 17, 8)` automorphism group classification list has `66` entries. -/
theorem tableThree_length : tableThreeGroupCounts.length = 66 := by
  decide

/-- Sum of all `66` design counts in the `2-(35, 17, 8)` automorphism group table equals
`11642495`. -/
theorem tableThree_total_sum : (tableThreeGroupCounts.map Prod.snd).sum = 11642495 := by
  decide

/-- Sum of the `65` non-`Z₂` (`|Aut| > 2`) entries in the `2-(35, 17, 8)` automorphism group table
equals `28017`. -/
theorem tableThree_nonZ2_sum :
    ((tableThreeGroupCounts.filter (fun p ↦ 2 < p.1)).map Prod.snd).sum = 28017 := by
  decide

/-- Unique `|Aut| = 2` entry `11614478` and difference `11642495 - 11614478 = 28017`. -/
theorem tableThree_Z2_count_and_diff :
    (tableThreeGroupCounts.filter (fun p ↦ p.1 = 2)).map Prod.snd = [11614478] ∧
      11642495 - 11614478 = 28017 := by
  decide

/-- Exact overcounting balance between the action-indexed counts and the isomorphism-class counts
for `|Aut| > 2`: `11670332 - 11642495 = 55854 - 28017`. -/
theorem tableTwo_tableThree_balance :
    11670332 - 11642495 = 55854 - 28017 ∧ 55854 - 28017 = 27837 := by
  decide

/-- All `72` `(order, count)` entries of the full automorphism group classification of the
`3-(36, 18, 8)` designs deriving a symmetric `2-(35, 17, 8)` design with an automorphism of
order `2`. -/
def tableFourGroupCounts : List (ℕ × ℕ) :=
  [ (40320, 1), (720, 1), (576, 1), (432, 1), (420, 1), (384, 1), (272, 1), (192, 1),
    (168, 1), (144, 1), (144, 1), (108, 1), (96, 3), (96, 1), (96, 1), (72, 2),
    (72, 1), (72, 1), (64, 1), (64, 1), (64, 3), (60, 1), (54, 2), (54, 2),
    (48, 3), (40, 1), (36, 2), (36, 3), (36, 2), (32, 1), (32, 4), (32, 2),
    (32, 2), (32, 2), (32, 1), (32, 1), (32, 1), (24, 14), (24, 6), (24, 1),
    (24, 2), (24, 1), (24, 4), (18, 28), (18, 3), (16, 10), (16, 6), (16, 5),
    (16, 30), (16, 5), (16, 1), (16, 18), (16, 1), (16, 1), (16, 3), (12, 26),
    (12, 6), (12, 44), (12, 25), (12, 2), (10, 2), (10, 1), (8, 102), (8, 36),
    (8, 49), (8, 70), (8, 50), (6, 82), (6, 696), (4, 3792), (4, 1375), (2, 1008672) ]

/-- The `3-(36, 18, 8)` automorphism group classification list has `72` entries. -/
theorem tableFour_length : tableFourGroupCounts.length = 72 := by
  decide

/-- Sum of all `72` design counts in the `3-(36, 18, 8)` automorphism group table equals
`1015225`. -/
theorem tableFour_total_sum : (tableFourGroupCounts.map Prod.snd).sum = 1015225 := by
  decide

/-- Sum of the `71` non-`Z₂` (`|Aut| > 2`) entries in the `3-(36, 18, 8)` automorphism group table
equals `6553`. -/
theorem tableFour_nonZ2_sum :
    ((tableFourGroupCounts.filter (fun p ↦ 2 < p.1)).map Prod.snd).sum = 6553 := by
  decide

/-- Unique `|Aut| = 2` entry `1008672` and difference `1015225 - 1008672 = 6553`. -/
theorem tableFour_Z2_count_and_diff :
    (tableFourGroupCounts.filter (fun p ↦ p.1 = 2)).map Prod.snd = [1008672] ∧
      1015225 - 1008672 = 6553 := by
  decide

end TableConsistency

end Papers.arxiv_2503_13722
