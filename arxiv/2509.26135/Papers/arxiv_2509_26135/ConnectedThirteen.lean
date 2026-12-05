module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26135.ConnectedTriangleFree
public import Papers.arxiv_2509_26135.DiamondSubcaseD
public import Papers.arxiv_2509_26135.GraphCharacterization

/-!
# Classification of 13-Vertex 4-Regular `FOR(3)` Graphs and Main Result

Completes Section III of `arXiv:2509.26135v3` under standard Lean axioms:

1. **Connected 13-vertex 4-regular `O_3`-free and `FOR(3)` classification**:
   Every connected 13-vertex 4-regular `O_3`-free graph (and hence every connected 13-vertex
   4-regular graph admitting a `FOR(3)`) is isomorphic to `graphM5057` (`M_{5057}`).
2. **Full 13-vertex 4-regular `FOR(3)` classification**:
   A 13-vertex 4-regular graph admits a `FOR(3)` if and only if it is isomorphic to
   `graphM5057` or `graphD6 ⊕g graphD7a`.
3. **Main Result (Section III.D)**:
   There does not exist a three-qutrit GUPB of cardinality `13` (`IsIndexedGUPB`, `IsGUPB`,
   `IsGUPB₃`), raising the lower bound from `13` (Eq. 2) to `14 ≤ B.ncard`.

## Main declarations

* `Papers.arxiv_2509_26135.connected_fourRegular_card13_isO3Free_iso_graphM5057`
* `Papers.arxiv_2509_26135.connected_fourRegular_card13_hasFOR3_iff`
* `Papers.arxiv_2509_26135.fourRegular_card13_hasFOR3_iff`
* `Papers.arxiv_2509_26135.not_exists_threeQutrit_indexedGUPB_card13`
* `Papers.arxiv_2509_26135.not_exists_threeQutrit_gupb_card13`
* `Papers.arxiv_2509_26135.not_exists_threeQutrit_gupb3_card13`
* `Papers.arxiv_2509_26135.card_threeQutrit_gupb_ge_14`
* `Papers.arxiv_2509_26135.card_threeQutrit_gupb3_ge_14`

## Source correspondence

* Section III.C.2, Section III.C.3, and Section III.D (Main Result) in
  `GUPB-forbidden-induced-arXiv-v3-FINAL.tex` (`arXiv:2509.26135v3`).
-/

public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

/-- Every connected 13-vertex 4-regular `O_3`-free simple graph is isomorphic to `M_{5057}`
(`graphM5057`). -/
theorem connected_fourRegular_card13_isO3Free_iso_graphM5057 {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G) :
    Nonempty (G ≃g graphM5057) := by
  classical
  by_cases htri : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w
  · let : DecidableRel G.Adj := Classical.decRel G.Adj
    exact case3d_iso_graphM5057 hcard (by convert hreg) hconn ho3 htri
  · have hcf : G.CliqueFree 3 := by
      intro s ⟨hcli, hsc⟩
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hsc
      exact htri ⟨u, v, w, hcli (by simp) (by simp) huv,
        hcli (by simp) (by simp) huw, hcli (by simp) (by simp) hvw⟩
    exact False.elim
      (ho3.2.2.2.false (not_exists_fourRegular_card13_triangleFree_a6Free hcard hreg hcf).some)

/-- A connected 13-vertex 4-regular simple graph admits a `FOR(3)` if and only if it is
isomorphic to `M_{5057}` (`graphM5057`). -/
theorem connected_fourRegular_card13_hasFOR3_iff {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) :
    HasFOR G 3 ↔ Nonempty (G ≃g graphM5057) :=
  ⟨fun hFOR ↦ connected_fourRegular_card13_isO3Free_iso_graphM5057 hcard hreg hconn
    (hasFOR3_imp_isO3Free hFOR),
   fun ⟨e⟩ ↦ (HasFOR.congr e).mpr hasFOR_graphM5057_3⟩

/-- Complete classification of 13-vertex 4-regular `FOR(3)` graphs: a 13-vertex 4-regular
simple graph admits a `FOR(3)` if and only if it is isomorphic to `graphM5057` or
`graphD6 ⊕g graphD7a`. -/
theorem fourRegular_card13_hasFOR3_iff {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 4) :
    HasFOR G 3 ↔ Nonempty (G ≃g graphM5057) ∨ Nonempty (G ≃g (graphD6 ⊕g graphD7a)) := by
  refine ⟨fun hFOR ↦ ?_, ?_⟩
  · by_cases hconn : G.Connected
    · exact Or.inl ((connected_fourRegular_card13_hasFOR3_iff hcard hreg hconn).mp hFOR)
    · exact Or.inr ((disconnected_fourRegular_card13_hasFOR3_iff hcard hreg hconn).mp hFOR)
  · rintro (h | h)
    · obtain ⟨e⟩ := h; exact (HasFOR.congr e).mpr hasFOR_graphM5057_3
    · obtain ⟨e⟩ := h; exact (HasFOR.congr e).mpr hasFOR_graphD6_sum_graphD7a_3

private lemma transport_hasLocalSpanning {V W : Type*} {r d : ℕ} {f : V → QuditSpace d}
    (hspan : HasLocalSpanning r f) (e : V ≃ W) : HasLocalSpanning r (f ∘ e.symm) := by
  intro S hS
  have himg : (f ∘ e.symm) '' (S : Set W) =
      f '' ((S.map e.symm.toEmbedding : Finset V) : Set V) := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.symm w, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w, hw, rfl⟩), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact ⟨w, hw, rfl⟩
  rw [himg]
  exact hspan (S.map e.symm.toEmbedding) (by simpa using hS)

/-- Main result (Section III.D): there does not exist a `13`-element tuple-indexed three-qutrit
GUPB. -/
theorem not_exists_threeQutrit_indexedGUPB_card13 :
    ¬ ∃ φ : Fin 13 → Fin 3 → QuditSpace 3, IsIndexedGUPB φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨hLreg, hLfor, _⟩ := hφ.isRegular_localOrthogonalityGraph_of_saturating
    (by decide : 2 ≤ 3) (by decide : (3 - 1) * 13 = 3 * 3 ^ (3 - 1) - 1)
  have hspan : HasLocalSpanning 5 (fun j ↦ φ j 0) :=
    hφ.hasLocalSpanning (by decide : 2 ≤ 3) 0
  have hLreg0 : (localOrthogonalityGraph φ 0).IsRegularOfDegree 4 := by simpa using hLreg 0
  rcases (fourRegular_card13_hasFOR3_iff (Fintype.card_fin 13) hLreg0).mp ⟨_, hLfor 0⟩ with
      h | h
  · obtain ⟨e⟩ := h
    exact not_hasLocalSpanning_5_graphM5057 ((hLfor 0).comp_embedding e.symm.toEmbedding)
      (transport_hasLocalSpanning hspan e.toEquiv)
  · obtain ⟨e⟩ := h
    exact not_hasLocalSpanning_5_D6_sum_D7a ((hLfor 0).comp_embedding e.symm.toEmbedding)
      (transport_hasLocalSpanning hspan e.toEquiv)

/-- Main result (set-based `MultipartiteSpace 3 3`): no GUPB in `(ℂ^3)^{⊗ 3}` has cardinality
`13`. -/
theorem not_exists_threeQutrit_gupb_card13 {B : Set (MultipartiteSpace 3 3)} (hB : IsGUPB B) :
    B.ncard ≠ 13 := fun hcard ↦
  not_exists_threeQutrit_indexedGUPB_card13
    (exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB.mp ⟨B, hcard, hB⟩)

/-- Main result (binary tensor space `ThreeQuditTensor 3`): no GUPB in `ℂ^3 ⊗ ℂ^3 ⊗ ℂ^3` has
cardinality `13`. -/
theorem not_exists_threeQutrit_gupb3_card13 {B : Set (ThreeQuditTensor 3)} (hB : IsGUPB₃ B) :
    B.ncard ≠ 13 := fun hcard ↦
  not_exists_threeQutrit_gupb_card13 ((isGUPB₃_iff_isGUPB_image B).mp hB)
    (by rw [ncard_threeQuditEquiv_image]; exact hcard)

/-- Every three-qutrit GUPB in `MultipartiteSpace 3 3` has cardinality at least `14`. -/
theorem card_threeQutrit_gupb_ge_14 {B : Set (MultipartiteSpace 3 3)} (hB : IsGUPB B) :
    14 ≤ B.ncard := by
  have h13 := card_threeQutrit_gupb_ge_13 hB
  have hne := not_exists_threeQutrit_gupb_card13 hB
  omega

/-- Every three-qutrit GUPB in `ThreeQuditTensor 3` has cardinality at least `14`. -/
theorem card_threeQutrit_gupb3_ge_14 {B : Set (ThreeQuditTensor 3)} (hB : IsGUPB₃ B) :
    14 ≤ B.ncard := by
  rw [← ncard_threeQuditEquiv_image 3 B]
  exact card_threeQutrit_gupb_ge_14 ((isGUPB₃_iff_isGUPB_image B).mp hB)

/-- Every tuple-indexed three-qutrit GUPB has at least `14` elements. -/
theorem card_threeQutrit_indexedGUPB_ge_14 {k : ℕ} {φ : Fin k → Fin 3 → QuditSpace 3}
    (hφ : IsIndexedGUPB φ) : 14 ≤ k := by
  obtain ⟨B, hcard, hB⟩ := exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB.mpr ⟨φ, hφ⟩
  have h14 := card_threeQutrit_gupb_ge_14 hB
  omega

end Papers.arxiv_2509_26135
