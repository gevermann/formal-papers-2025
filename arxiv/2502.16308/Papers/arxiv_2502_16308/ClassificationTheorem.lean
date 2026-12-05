module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16308.ExhaustiveSearch

/-!
# Classification of Single-Vertex Möbius–Kantor Complexes

This module establishes the complete combinatorial and topological classification of
single-vertex Möbius–Kantor complexes in Lean with standard Lean axioms, building on the
$27$ canonical complexes (`TwentySevenComplexes`) and the orbit-reduced exhaustive search
(`ExhaustiveSearch`):

1. **The $27$ single-vertex Möbius–Kantor complexes**:
   Every single-vertex Möbius–Kantor `TauCeti.PolygonalComplex` (and every `WiredMK`) is
   combinatorially isomorphic to a unique `mk27Complex i` (`i : Fin 27`), yielding an explicit
   equivalence `wiredMKIsoQuotientEquivFin27 : Quotient wiredMKIsoSetoid ≃ Fin 27` and
   cardinality `27`.
2. **The $13$ positively oriented complexes**:
   Every positively oriented single-vertex Möbius–Kantor complex is isomorphic to a unique
   `mk27PositiveComplex j` (`j : Fin 13`), yielding an explicit equivalence between the positive
   isomorphism classes and `Fin 13` (`card_wiredMK_positive_isoClasses`).
3. **Identification of the Section 2 presentation complex**:
   `sec2PresentationComplex` is a positively oriented single-vertex Möbius–Kantor complex
   combinatorially isomorphic to `mk27PositiveComplex 2` (`mk27Complex 5`).
4. **Topological CW cell counts**:
   For each $i : \mathrm{Fin}\ 27$, the CW realization `mk27GeometricRealization i` has $1$
   $0$-cell, $8$ $1$-cells, $8$ $2$-cells, and $0$ cells of dimension $m \ge 3$.

## Main declarations

- `existsUnique_iso_mk27Complex_of_wiredMK`,
  `existsUnique_iso_mk27Complex_of_isMoebiusKantorComplex`,
  `wiredMKIsoSetoid`, `wiredMKIsoQuotientEquivFin27`, `card_wiredMK_isoClasses`.
- `existsUnique_iso_mk27PositiveComplex_of_wiredMK`,
  `existsUnique_iso_mk27PositiveComplex_of_admitsPositiveOrientation`,
  `existsUnique_iso_mk27PositiveComplex_of_hasAllSidesInOrientation`,
  `wiredMKIsoClassPositive`, `wiredMKPositiveQuotientEquivFin13`,
  `card_wiredMK_positive_isoClasses`.
- `isMoebiusKantorComplex_sec2PresentationComplex`,
  `isSingleVertexComplex_sec2PresentationComplex`,
  `hasAllSidesInOrientation_sec2PresentationComplex`,
  `admitsPositiveOrientation_sec2PresentationComplex`,
  `sec2PresentationComplex_iso_mk27Complex`,
  `sec2PresentationComplex_iso_mk27PositiveComplex`.
- `card_cell_zero_mk27GeometricRealization`, `card_cell_one_mk27GeometricRealization`,
  `card_cell_two_mk27GeometricRealization`, `card_cell_of_three_le_mk27GeometricRealization`.

## Source correspondence

Corresponds to Theorem 1 / classification of the $27$ complexes ($13$ positively oriented) in §0,
§1, and §2 (`\label{S - code}` presentation complex) of `arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

universe u₁ v₁ w₁

/-! ### 1. Exact 27-Complex Classification -/

section Classification27

/-- Every `W : WiredMK` is combinatorially isomorphic to a unique canonical complex
`mk27Complex i` (`i : Fin 27`). -/
theorem existsUnique_iso_mk27Complex_of_wiredMK (W : WiredMK) :
    ∃! i : Fin 27, Nonempty (PolygonalComplexIso W.toPolygonalComplex (mk27Complex i)) := by
  obtain ⟨i, ⟨hi⟩⟩ := exists_iso_mk27Complex_of_wiredMK W
  exact ⟨i, ⟨hi⟩, fun j ⟨hj⟩ ↦ pairwise_non_iso_mk27 j i ⟨hj.symm.trans hi⟩⟩

/-- **Classification theorem (§0, §1)**: every single-vertex Möbius–Kantor `PolygonalComplex`
is combinatorially isomorphic to `mk27Complex i` for a unique `i : Fin 27`. -/
theorem existsUnique_iso_mk27Complex_of_isMoebiusKantorComplex
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) :
    ∃! i : Fin 27, Nonempty (PolygonalComplexIso C (mk27Complex i)) := by
  obtain ⟨W, ⟨isoW⟩⟩ := WiredMK.exists_iso_of_isMoebiusKantorComplex hMK hV
  obtain ⟨i, ⟨hi⟩, huniq⟩ := existsUnique_iso_mk27Complex_of_wiredMK W
  exact ⟨i, ⟨isoW.trans hi⟩, fun j ⟨hj⟩ ↦ huniq j ⟨isoW.symm.trans hj⟩⟩

/-- Combinatorial isomorphism equivalence relation on `WiredMK`. -/
def wiredMKIsoSetoid : Setoid WiredMK where
  r W₁ W₂ := Nonempty (PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex)
  iseqv :=
    { refl := fun W ↦ ⟨PolygonalComplexIso.refl W.toPolygonalComplex⟩
      symm := fun ⟨iso⟩ ↦ ⟨iso.symm⟩
      trans := fun ⟨iso₁⟩ ⟨iso₂⟩ ↦ ⟨iso₁.trans iso₂⟩ }

/-- Characterization of `wiredMKIsoSetoid.r` as existence of a `PolygonalComplexIso`. -/
@[simp]
theorem wiredMKIsoSetoid_iff (W₁ W₂ : WiredMK) :
    wiredMKIsoSetoid.r W₁ W₂ ↔
      Nonempty (PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) :=
  Iff.rfl

/-- Bijection between combinatorial isomorphism classes of `WiredMK` complexes and `Fin 27`. -/
noncomputable def wiredMKIsoQuotientEquivFin27 : Quotient wiredMKIsoSetoid ≃ Fin 27 where
  toFun := Quotient.lift (fun W ↦ (existsUnique_iso_mk27Complex_of_wiredMK W).choose)
    fun W₁ W₂ ⟨iso⟩ ↦ by
      have h1 := (existsUnique_iso_mk27Complex_of_wiredMK W₁).choose_spec
      have h2 := (existsUnique_iso_mk27Complex_of_wiredMK W₂).choose_spec
      exact h2.2 _ ⟨iso.symm.trans h1.1.some⟩
  invFun i := Quotient.mk wiredMKIsoSetoid (mk27Wired i)
  left_inv := Quotient.ind fun W ↦ Quotient.sound <|
    ⟨(existsUnique_iso_mk27Complex_of_wiredMK W).choose_spec.1.some.symm⟩
  right_inv i := by
    have h := (existsUnique_iso_mk27Complex_of_wiredMK (mk27Wired i)).choose_spec
    exact (h.2 i ⟨PolygonalComplexIso.refl (mk27Complex i)⟩).symm

/-- `wiredMKIsoQuotientEquivFin27.symm i` is the quotient class of `mk27Wired i`. -/
@[simp]
theorem wiredMKIsoQuotientEquivFin27_symm_apply (i : Fin 27) :
    wiredMKIsoQuotientEquivFin27.symm i = ⟦mk27Wired i⟧ := by rfl

/-- Evaluating `wiredMKIsoQuotientEquivFin27` on the class of `mk27Wired i` recovers `i`. -/
@[simp]
theorem wiredMKIsoQuotientEquivFin27_mk (i : Fin 27) :
    wiredMKIsoQuotientEquivFin27 ⟦mk27Wired i⟧ = i :=
  wiredMKIsoQuotientEquivFin27.apply_symm_apply i

/-- There are exactly $27$ combinatorial isomorphism classes of single-vertex Möbius–Kantor
complexes. -/
theorem card_wiredMK_isoClasses : Nat.card (Quotient wiredMKIsoSetoid) = 27 := by
  rw [Nat.card_congr wiredMKIsoQuotientEquivFin27, Nat.card_fin]

end Classification27

/-! ### 2. Exact 13 Positively Oriented Complexes -/

section Classification13

/-- Every positively oriented `W : WiredMK` is combinatorially isomorphic to a unique complex
`mk27PositiveComplex j` (`j : Fin 13`). -/
theorem existsUnique_iso_mk27PositiveComplex_of_wiredMK (W : WiredMK)
    (hPos : AdmitsPositiveOrientation W.toPolygonalComplex) :
    ∃! j : Fin 13,
      Nonempty (PolygonalComplexIso W.toPolygonalComplex (mk27PositiveComplex j)) := by
  obtain ⟨i, ⟨hi⟩, huniq⟩ := existsUnique_iso_mk27Complex_of_wiredMK W
  have hiPos : AdmitsPositiveOrientation (mk27Complex i) :=
    (hi.admitsPositiveOrientation_iff).mp hPos
  obtain ⟨j, hj⟩ := (mem_mk27PositiveIndices_iff i).mp
    ((admitsPositiveOrientation_mk27_iff i).mp hiPos)
  subst hj
  refine ⟨j, ⟨hi⟩, fun j' ⟨hj'⟩ ↦ ?_⟩
  exact strictMono_mk27PositiveList.injective (huniq (mk27PositiveList j') ⟨hj'⟩)

/-- Every positively oriented single-vertex Möbius–Kantor `PolygonalComplex` is combinatorially
isomorphic to `mk27PositiveComplex j` for a unique `j : Fin 13`. -/
theorem existsUnique_iso_mk27PositiveComplex_of_admitsPositiveOrientation
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) (hPos : AdmitsPositiveOrientation C) :
    ∃! j : Fin 13, Nonempty (PolygonalComplexIso C (mk27PositiveComplex j)) := by
  obtain ⟨W, ⟨isoW⟩⟩ := WiredMK.exists_iso_of_isMoebiusKantorComplex hMK hV
  have hPosW : AdmitsPositiveOrientation W.toPolygonalComplex :=
    (isoW.admitsPositiveOrientation_iff).mp hPos
  obtain ⟨j, ⟨hj⟩, huniq⟩ := existsUnique_iso_mk27PositiveComplex_of_wiredMK W hPosW
  exact ⟨j, ⟨isoW.trans hj⟩, fun j' ⟨hj'⟩ ↦ huniq j' ⟨isoW.symm.trans hj'⟩⟩

/-- Every single-vertex Möbius–Kantor complex all of whose recorded sides lie in a single
$1$-skeleton orientation is isomorphic to a unique `mk27PositiveComplex j` (`j : Fin 13`). -/
theorem existsUnique_iso_mk27PositiveComplex_of_hasAllSidesInOrientation
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) (hAll : HasAllSidesInOrientation C) :
    ∃! j : Fin 13, Nonempty (PolygonalComplexIso C (mk27PositiveComplex j)) :=
  existsUnique_iso_mk27PositiveComplex_of_admitsPositiveOrientation hMK hV
    hAll.admitsPositiveOrientation

/-- Well-defined predicate on `Quotient wiredMKIsoSetoid` selecting isomorphism classes that
admit a positive orientation. -/
def wiredMKIsoClassPositive : Quotient wiredMKIsoSetoid → Prop :=
  Quotient.lift (fun W : WiredMK ↦ AdmitsPositiveOrientation W.toPolygonalComplex)
    fun _ _ ⟨iso⟩ ↦ propext iso.admitsPositiveOrientation_iff

/-- A quotient class `⟦W⟧` satisfies `wiredMKIsoClassPositive` iff `W.toPolygonalComplex`
admits a positive orientation. -/
@[simp]
theorem wiredMKIsoClassPositive_mk (W : WiredMK) :
    wiredMKIsoClassPositive ⟦W⟧ ↔ AdmitsPositiveOrientation W.toPolygonalComplex :=
  Iff.rfl

/-- Under `wiredMKIsoQuotientEquivFin27`, the positively oriented classes correspond to
`mk27PositiveIndices`. -/
theorem wiredMKIsoClassPositive_iff_mem_mk27PositiveIndices
    (q : Quotient wiredMKIsoSetoid) :
    wiredMKIsoClassPositive q ↔ wiredMKIsoQuotientEquivFin27 q ∈ mk27PositiveIndices := by
  induction q using Quotient.ind with
  | _ W =>
      obtain ⟨i, ⟨hi⟩, _⟩ := existsUnique_iso_mk27Complex_of_wiredMK W
      have hq : (⟦W⟧ : Quotient wiredMKIsoSetoid) = ⟦mk27Wired i⟧ := Quotient.sound ⟨hi⟩
      rw [hq, wiredMKIsoClassPositive_mk, wiredMKIsoQuotientEquivFin27_mk,
        ← mk27Complex_def, admitsPositiveOrientation_mk27_iff]

private noncomputable def fin13EquivMk27PositiveIndices :
    Fin 13 ≃ { i : Fin 27 // i ∈ mk27PositiveIndices } :=
  Equiv.ofBijective
    (fun j ↦ ⟨mk27PositiveList j, (mem_mk27PositiveIndices_iff _).mpr ⟨j, rfl⟩⟩)
    ⟨fun _ _ h ↦ strictMono_mk27PositiveList.injective (congrArg Subtype.val h),
      fun ⟨i, hi⟩ ↦ by
        obtain ⟨j, rfl⟩ := (mem_mk27PositiveIndices_iff i).mp hi
        exact ⟨j, rfl⟩⟩

/-- Bijection between positively oriented single-vertex Möbius–Kantor isomorphism classes and
`Fin 13`. -/
noncomputable def wiredMKPositiveQuotientEquivFin13 :
    { q : Quotient wiredMKIsoSetoid // wiredMKIsoClassPositive q } ≃ Fin 13 :=
  (Equiv.subtypeEquiv wiredMKIsoQuotientEquivFin27
    wiredMKIsoClassPositive_iff_mem_mk27PositiveIndices).trans
    fin13EquivMk27PositiveIndices.symm

/-- The underlying quotient class of `wiredMKPositiveQuotientEquivFin13.symm j` is
`⟦mk27Wired (mk27PositiveList j)⟧`. -/
@[simp]
theorem wiredMKPositiveQuotientEquivFin13_symm_val (j : Fin 13) :
    (wiredMKPositiveQuotientEquivFin13.symm j).1 = ⟦mk27Wired (mk27PositiveList j)⟧ := by
  rfl

/-- Evaluating `wiredMKPositiveQuotientEquivFin13` on the positive class of
`mk27Wired (mk27PositiveList j)` recovers `j`. -/
@[simp]
theorem wiredMKPositiveQuotientEquivFin13_mk (j : Fin 13)
    (hj : wiredMKIsoClassPositive ⟦mk27Wired (mk27PositiveList j)⟧) :
    wiredMKPositiveQuotientEquivFin13 ⟨⟦mk27Wired (mk27PositiveList j)⟧, hj⟩ = j := by
  have hEq :
      (⟨⟦mk27Wired (mk27PositiveList j)⟧, hj⟩ :
        { q : Quotient wiredMKIsoSetoid // wiredMKIsoClassPositive q }) =
      wiredMKPositiveQuotientEquivFin13.symm j := by
    exact Subtype.ext (wiredMKPositiveQuotientEquivFin13_symm_val j).symm
  rw [hEq, wiredMKPositiveQuotientEquivFin13.apply_symm_apply]

/-- There are exactly $13$ positively oriented single-vertex Möbius–Kantor isomorphism classes. -/
theorem card_wiredMK_positive_isoClasses :
    Nat.card { q : Quotient wiredMKIsoSetoid // wiredMKIsoClassPositive q } = 13 := by
  rw [Nat.card_congr wiredMKPositiveQuotientEquivFin13, Nat.card_fin]

end Classification13

/-! ### 3. Section 2 Presentation Complex Identification -/

section Section2Identification

private def sec2PresentationComplexIsoZero :
    PolygonalComplexIso sec2PresentationComplex.{u₁}.toPolygonalComplex
      sec2PresentationComplex.{0}.toPolygonalComplex where
  graphIso :=
    { equivV :=
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      equivE := Equiv.refl (Fin 8 × Bool)
      map_src _ := rfl
      map_rev _ := rfl }
  equivF := Equiv.refl (Fin 8)
  orient _ := true
  equivSide _ := Equiv.refl (Fin 3)
  equivSide_step _ _ := rfl
  map_side _ _ := rfl

/-- The Section 2 presentation complex `sec2PresentationComplex` is a Möbius–Kantor
complex. -/
theorem isMoebiusKantorComplex_sec2PresentationComplex :
    IsMoebiusKantorComplex sec2PresentationComplex.{u₁}.toPolygonalComplex :=
  (sec2Iso.trans sec2PresentationComplexIsoZero.symm).isMoebiusKantorComplex_iff.mp
    sec2WiredMK.isMoebiusKantorComplex

/-- The Section 2 presentation complex `sec2PresentationComplex` has a single vertex. -/
theorem isSingleVertexComplex_sec2PresentationComplex :
    IsSingleVertexComplex sec2PresentationComplex.{u₁}.toPolygonalComplex :=
  (sec2Iso.trans sec2PresentationComplexIsoZero.symm).isSingleVertexComplex_iff.mp
    sec2WiredMK.isSingleVertexComplex

private theorem sec2PresentationComplex_faces_all_true :
    (sec2PresentationComplex.{0}.faces.all fun g ↦
      (List.finRange 3).all fun i ↦ (g i).2) = true := by
  decide

/-- All recorded face sides of `sec2PresentationComplex` lie in the forward $1$-skeleton
orientation. -/
theorem hasAllSidesInOrientation_sec2PresentationComplex :
    HasAllSidesInOrientation sec2PresentationComplex.{u₁}.toPolygonalComplex := by
  refine ⟨{ d : Fin 8 × Bool | d.2 = true },
    (TauCeti.SerreGraph.isOrientation_iff _ _).mpr fun d ↦ ?_, fun ⟨f, i⟩ ↦ ?_⟩
  · change d.2 = true ↔ (!d.2) ≠ true
    cases d.2 <;> decide
  · rw [TauCeti.PolygonalComplex.outgoing_def]
    have hmem : sec2PresentationComplex.{0}.faces[f.1]'(f.2) ∈
        sec2PresentationComplex.{0}.faces := List.getElem_mem f.2
    have h1 := List.all_eq_true.mp sec2PresentationComplex_faces_all_true _ hmem
    exact List.all_eq_true.mp h1 i (List.mem_finRange i)

/-- The Section 2 presentation complex `sec2PresentationComplex` admits a positive
orientation. -/
theorem admitsPositiveOrientation_sec2PresentationComplex :
    AdmitsPositiveOrientation sec2PresentationComplex.{u₁}.toPolygonalComplex :=
  hasAllSidesInOrientation_sec2PresentationComplex.admitsPositiveOrientation

private theorem wiredMKIsoBool_sec2_mk27_5 :
    wiredMKIsoBool sec2WiredMK (mk27Wired 5) 63 = true := by
  decide

/-- The Section 2 presentation complex `sec2PresentationComplex` realizes the canonical
complex $V_6$ (`mk27Complex 5`). -/
theorem sec2PresentationComplex_iso_mk27Complex :
    Nonempty
      (PolygonalComplexIso sec2PresentationComplex.{u₁}.toPolygonalComplex (mk27Complex 5)) := by
  obtain ⟨iso⟩ := nonempty_polygonalComplexIso_of_wiredMKIsoBool wiredMKIsoBool_sec2_mk27_5
  exact ⟨(sec2PresentationComplexIsoZero.trans sec2Iso.symm).trans iso⟩

/-- The Section 2 presentation complex `sec2PresentationComplex` realizes the $3$-rd positively
oriented canonical complex `mk27PositiveComplex 2` (`mk27Complex 5`). -/
theorem sec2PresentationComplex_iso_mk27PositiveComplex :
    Nonempty (PolygonalComplexIso sec2PresentationComplex.{u₁}.toPolygonalComplex
      (mk27PositiveComplex 2)) :=
  sec2PresentationComplex_iso_mk27Complex

end Section2Identification

/-! ### 4. Topological CW Cell Counts of the 27 Realizations -/

section GeometricCellCounts

open Topology

/-- Canonical `Topology.CWComplex` structure on `mk27GeometricRealization i`. -/
theorem cwComplex_mk27GeometricRealization (i : Fin 27) :
    Nonempty (Topology.CWComplex (Set.univ : Set (mk27GeometricRealization i))) :=
  ⟨inferInstance⟩

/-- Each CW realization `mk27GeometricRealization i` has exactly $1$ $0$-cell. -/
theorem card_cell_zero_mk27GeometricRealization (i : Fin 27) :
    Nat.card (RelCWComplex.cell (Set.univ : Set (mk27GeometricRealization i)) 0) = 1 :=
  (mk27Complex i).card_cell_zero_realization.trans (isSingleVertexComplex_mk27 i)

/-- Each CW realization `mk27GeometricRealization i` has exactly $8$ $1$-cells. -/
theorem card_cell_one_mk27GeometricRealization (i : Fin 27) :
    Nat.card (RelCWComplex.cell (Set.univ : Set (mk27GeometricRealization i)) 1) = 8 :=
  (mk27Complex i).card_cell_one_realization.trans (card_geomEdge_mk27 i)

/-- Each CW realization `mk27GeometricRealization i` has exactly $8$ $2$-cells. -/
theorem card_cell_two_mk27GeometricRealization (i : Fin 27) :
    Nat.card (RelCWComplex.cell (Set.univ : Set (mk27GeometricRealization i)) 2) = 8 :=
  (mk27Complex i).card_cell_two_realization.trans (card_face_mk27 i)

/-- Each CW realization `mk27GeometricRealization i` has $0$ cells of dimension $m \ge 3$. -/
theorem card_cell_of_three_le_mk27GeometricRealization (i : Fin 27) {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (RelCWComplex.cell (Set.univ : Set (mk27GeometricRealization i)) m) = 0 :=
  @Nat.card_of_isEmpty _ ((mk27Complex i).isEmpty_cell_realization hm)

end GeometricCellCounts

end Papers.arxiv_2502_16308
