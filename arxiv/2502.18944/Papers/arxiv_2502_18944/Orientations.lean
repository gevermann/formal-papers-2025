module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.Basic

import Mathlib.Tactic.FinCases

/-!
# Property (*), Orientations of 2-qBMGs, and UW-Orientations

This module formalizes property `(*)` (`L117-121`), orientation stability of thin 2-qBMGs
(`L131`, `L169`), and Section 6 (`L591-618`) of Annachiara Korchmaros, "Automorphisms and
quotients of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), placed in
`namespace Papers.arxiv_2502_18944`:

1. **Property `(*)` and multi-symmetric vertices (`HasPropertyStar`, `multiSymmVertices`)**:
   invariance of the set `S` of vertices incident to at least two distinct symmetric edges under
   automorphisms (`Iso.image_multiSymmVertices`, `autComplMultiSymmHom`), property `(*)` on the
   complement `Sᶜ` (`hasPropertyStar_induce_compl_multiSymmVertices`), symmetric-component
   bipartite saturation (`IsTwoQBMG.symmSubdigraph_adj_iff_of_reachable`), and non-bipartite-block
   witness `multiSymmCrossDigraph` on `D[S]`.
2. **Orientations of 2-qBMGs (`IsOrientation`, `IsTwoQBMG.isTwoQBMG_of_isOrientation`)**:
   formalizing `Theorem thm:orientation2qBMG` (`L594-605`), proving that every orientation of a
   2-qBMG satisfying `(*)` (in particular, every thin 2-qBMG,
   `IsTwoQBMG.hasPropertyStar_of_isTwinFree`) is again a 2-qBMG, acyclic, and topologically
   orderable (`L169`).
3. **`UW`-orientations and automorphism subgroups (`uwOrientation`, `Theorem th06112024`)**:
   embedding `Aut_I(D) ↪ Aut_I(O)` (`colorPreservingAutUWEmbedding`), constructing a 4-vertex
   2-qBMG whose `UW`-orientation has strictly larger color-preserving automorphism group
   (`exists_twoQBMG_uwOrientation_aut_strict_lt`), and proving `Aut_I(D) ≃* Aut_I(O)` when `D` is
   symmetric, oriented, or when `Aut_I(O)` preserves symmetric edges of `D`.

## Main declarations

- `Papers.arxiv_2502_18944.HasPropertyStar`, `Papers.arxiv_2502_18944.multiSymmVertices`,
  `Papers.arxiv_2502_18944.Iso.image_multiSymmVertices`,
  `Papers.arxiv_2502_18944.hasPropertyStar_induce_compl_multiSymmVertices`,
  `Papers.arxiv_2502_18944.autComplMultiSymmHom`,
  `Papers.arxiv_2502_18944.colorPreservingAutComplMultiSymmHom`,
  `Papers.arxiv_2502_18944.symmSubdigraph`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.symmSubdigraph_adj_iff_of_reachable`,
  `Papers.arxiv_2502_18944.multiSymmCrossDigraph`
- `Papers.arxiv_2502_18944.IsOrientation`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.isTwoQBMG_of_isOrientation`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.isAcyclic_of_isOrientation`,
  `Papers.arxiv_2502_18944.HasN2.hasPropertyStar_of_isTwinFree`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.isTwoQBMG_of_isOrientation_of_isTwinFree`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.isAcyclic_of_isOrientation_of_isTwinFree`
- `Papers.arxiv_2502_18944.uwOrientation`,
  `Papers.arxiv_2502_18944.isOrientation_uwOrientation`,
  `Papers.arxiv_2502_18944.colorPreservingAutUWEmbedding`,
  `Papers.arxiv_2502_18944.mem_range_colorPreservingAutUWEmbedding_iff`,
  `Papers.arxiv_2502_18944.exists_twoQBMG_uwOrientation_aut_strict_lt`,
  `Papers.arxiv_2502_18944.colorPreservingAutUWEquivOfIsSymmetric`,
  `Papers.arxiv_2502_18944.colorPreservingAutUWEquivOfIsOriented`

## Source correspondence (`main_arxiv.tex`)

- `L117-121`: `HasPropertyStar`, `multiSymmVertices`, `Iso.image_multiSymmVertices`,
  `hasPropertyStar_induce_compl_multiSymmVertices`, `autComplMultiSymmHom`, `symmSubdigraph`,
  `IsTwoQBMG.symmSubdigraph_adj_iff_of_reachable`, `multiSymmCrossDigraph`.
- `L131`, `L169`: `IsOrientation`, `HasN2.hasPropertyStar_of_isTwinFree`,
  `IsTwoQBMG.isTwoQBMG_of_isOrientation_of_isTwinFree`,
  `IsTwoQBMG.isAcyclic_of_isOrientation_of_isTwinFree`,
  `IsTwoQBMG.exists_linearOrder_of_isOrientation_of_isTwinFree`.
- `L594-605` (`Theorem thm:orientation2qBMG`): `IsTwoQBMG.isTwoQBMG_of_isOrientation`.
- `L607-617` (`Theorem th06112024`): `uwOrientation`, `isOrientation_uwOrientation`,
  `colorPreservingAutUWEmbedding`, `mem_range_colorPreservingAutUWEmbedding_iff`,
  `exists_twoQBMG_uwOrientation_aut_strict_lt`, `colorPreservingAutUWEquivOfIsSymmetric`,
  `colorPreservingAutUWEquivOfIsOriented`.

## Formalization Notes

- Section 6 (`L608-617`, `Theorem th06112024`, `arXiv:2502.18944v1`): for a 2-qBMG `(D, U, W)` and
  its `UW`-orientation `O`, `Aut_I(D)` embeds into `Aut_I(O)` (`colorPreservingAutUWEmbedding`),
  but `Aut_I(O)` can be strictly larger than `Aut_I(D)` when `D` combines a symmetric edge and a
  non-symmetric edge in the same `Aut_I(O)`-orbit (e.g., `0 ↔ 1 ⊔ 2 → 3` on `Fin 4`, where
  `|Aut_I(D)| = 1` and `|Aut_I(O)| = 2`; see `exists_twoQBMG_uwOrientation_aut_strict_lt`).
  Equality holds when `D` is symmetric, oriented, or when `Aut_I(O)` preserves the symmetric edges
  of `D`.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Property (*) and Multi-Symmetric Vertices -/

section PropertyStar
variable {V : Type*}

/-- Property `(*)` (`L119`): no two distinct symmetric edges of `D` share an endpoint. -/
def HasPropertyStar (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w

lemma hasPropertyStar_def (D : Digraph V) :
    HasPropertyStar D =
      ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w := rfl

@[grind =] theorem hasPropertyStar_iff {D : Digraph V} :
    HasPropertyStar D ↔
      ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w := .rfl

/-- Every oriented digraph satisfies `HasPropertyStar` vacuously. -/
theorem IsOriented.hasPropertyStar {D : Digraph V} (h : D.IsOriented) : HasPropertyStar D :=
  fun _ _ _ huv hvu _ _ ↦ (h huv hvu).elim

/-- The set `S` of vertices shared by at least two distinct symmetric edges (`L117`). -/
def multiSymmVertices (D : Digraph V) : Set V :=
  {u : V | ∃ v w : V, v ≠ w ∧ D.Adj u v ∧ D.Adj v u ∧ D.Adj u w ∧ D.Adj w u}

lemma multiSymmVertices_def (D : Digraph V) :
    multiSymmVertices D =
      {u : V | ∃ v w : V, v ≠ w ∧ D.Adj u v ∧ D.Adj v u ∧ D.Adj u w ∧ D.Adj w u} := rfl

@[simp, grind =] theorem mem_multiSymmVertices_iff {D : Digraph V} {u : V} :
    u ∈ multiSymmVertices D ↔
      ∃ v w : V, v ≠ w ∧ D.Adj u v ∧ D.Adj v u ∧ D.Adj u w ∧ D.Adj w u := .rfl

/-- `D` satisfies `HasPropertyStar` if and only if `multiSymmVertices D = ∅`. -/
theorem hasPropertyStar_iff_multiSymmVertices_eq_empty {D : Digraph V} :
    HasPropertyStar D ↔ multiSymmVertices D = ∅ := by
  rw [hasPropertyStar_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h u ⟨v, w, hne, huv, hvu, huw, hwu⟩ ↦ hne (h huv hvu huw hwu),
    fun h u v w huv hvu huw hwu ↦ by_contra fun hne ↦ h u ⟨v, w, hne, huv, hvu, huw, hwu⟩⟩

/-- Digraph isomorphisms map `multiSymmVertices D` onto `multiSymmVertices E` (`L121`). -/
theorem Iso.image_multiSymmVertices {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Iso E) : φ '' multiSymmVertices D = multiSymmVertices E := by
  ext y; obtain ⟨u, rfl⟩ := φ.surjective y
  simp only [φ.injective.mem_set_image, mem_multiSymmVertices_iff]
  constructor
  · rintro ⟨v, w, hne, huv, hvu, huw, hwu⟩
    exact ⟨φ v, φ w, φ.injective.ne hne, φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvu,
      φ.map_rel_iff.mpr huw, φ.map_rel_iff.mpr hwu⟩
  · rintro ⟨v', w', hne, huv, hvu, huw, hwu⟩
    obtain ⟨v, rfl⟩ := φ.surjective v'
    obtain ⟨w, rfl⟩ := φ.surjective w'
    exact ⟨v, w, fun h ↦ hne (congrArg φ h), φ.map_rel_iff.mp huv, φ.map_rel_iff.mp hvu,
      φ.map_rel_iff.mp huw, φ.map_rel_iff.mp hwu⟩

/-- Automorphisms of `D` leave `multiSymmVertices D` invariant (`L121`). -/
theorem mem_multiSymmVertices_iff_of_iso {D : Digraph V} (σ : D.Iso D) (u : V) :
    σ u ∈ multiSymmVertices D ↔ u ∈ multiSymmVertices D := by
  have himg := Iso.image_multiSymmVertices σ
  exact ⟨fun h ↦ σ.injective.mem_set_image.mp (himg.symm ▸ h),
    fun h ↦ himg ▸ ⟨u, h, rfl⟩⟩

/-- The subdigraph induced on `(multiSymmVertices D)ᶜ` satisfies property `(*)` (`L117-120`). -/
theorem hasPropertyStar_induce_compl_multiSymmVertices (D : Digraph V) :
    HasPropertyStar (D.induce (multiSymmVertices D)ᶜ) := by
  intro u v w huv hvu huw hwu
  by_contra hne
  exact u.2 ⟨v.1, w.1, Subtype.coe_ne_coe.mpr hne,
    induce_adj.mp huv, induce_adj.mp hvu, induce_adj.mp huw, induce_adj.mp hwu⟩

/-- Every automorphism `σ : D.Iso D` restricts to an automorphism of `D[(multiSymmVertices D)ᶜ]`,
giving the restriction homomorphism `Aut(D) →* Aut(D[Sᶜ])` (`L121`). -/
def autComplMultiSymmHom (D : Digraph V) :
    (D.Iso D) →* (D.induce (multiSymmVertices D)ᶜ).Iso (D.induce (multiSymmVertices D)ᶜ) where
  toFun σ :=
    { toFun := fun v ↦ ⟨σ v.1, fun h ↦ v.2 ((mem_multiSymmVertices_iff_of_iso σ v.1).mp h)⟩
      invFun := fun v ↦
        ⟨σ.symm v.1, fun h ↦ v.2 ((mem_multiSymmVertices_iff_of_iso σ.symm v.1).mp h)⟩
      left_inv := fun v ↦ Subtype.ext (σ.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (σ.apply_symm_apply v.1)
      map_rel_iff' := fun {_ _} ↦ induce_adj.trans (σ.map_rel_iff.trans induce_adj.symm) }
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- Restricting color-preserving automorphisms to `(multiSymmVertices D)ᶜ` (`L121`). -/
def colorPreservingAutComplMultiSymmHom (D : Digraph V) (U : Set V) :
    D.colorPreservingAut U →*
      (D.induce (multiSymmVertices D)ᶜ).colorPreservingAut (Subtype.val ⁻¹' U) where
  toFun g := ⟨autComplMultiSymmHom D g.1, fun v ↦ g.2 v.1⟩
  map_one' := Subtype.ext (RelIso.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (RelIso.ext fun _ ↦ rfl)

/-- The symmetric subdigraph of `D`, retaining precisely the symmetric edges `u ↔ v` (`L117`). -/
def symmSubdigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ D.Adj v u

@[simp] theorem symmSubdigraph_adj {D : Digraph V} {u v : V} :
    (symmSubdigraph D).Adj u v ↔ D.Adj u v ∧ D.Adj v u := .rfl

/-- **Connected components of the symmetric subdigraph on `S` (`[korchmaros2021structure,
Thm 4.16]`, `L117`)**: in a 2-qBMG `(D, U, W)`, any two opposite-color vertices in the same
connected component of `symmSubdigraph D` are joined by a symmetric edge in `D`. -/
theorem IsTwoQBMG.symmSubdigraph_adj_of_reachable_opposite {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) {u v : V}
    (hreach : (symmSubdigraph D).toSimpleGraphInclusive.Reachable u v)
    (hopp : (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :
    D.Adj u v ∧ D.Adj v u := by
  obtain ⟨p⟩ := hreach
  suffices hlen : ∀ (n : ℕ) {a b : V} (q : (symmSubdigraph D).toSimpleGraphInclusive.Walk a b),
      q.length ≤ n →
      (a ∈ U → b ∈ W → D.Adj a b ∧ D.Adj b a) ∧
      (a ∈ W → b ∈ U → D.Adj a b ∧ D.Adj b a) by
    rcases hopp with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (hlen p.length p le_rfl).1 hu hv
    · exact (hlen p.length p le_rfl).2 hu hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b q hq
    cases q with
    | nil =>
      exact ⟨fun ha hb ↦ (h.isBipartiteWith.not_mem_right_of_mem_left ha hb).elim,
        fun ha hb ↦ (h.isBipartiteWith.not_mem_left_of_mem_right ha hb).elim⟩
    | @cons _ y _ hxy q₁ =>
      have hsymm1 : D.Adj a y ∧ D.Adj y a := hxy.2.elim id And.symm
      cases q₁ with
      | nil => exact ⟨fun _ _ ↦ hsymm1, fun _ _ ↦ hsymm1⟩
      | @cons _ t _ hyt q₂ =>
        have hsymm2 : D.Adj y t ∧ D.Adj t y := hyt.2.elim id And.symm
        have hlt : q₂.length < n := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
        have hrec := ih q₂.length hlt q₂ le_rfl
        refine ⟨fun haU hbW ↦ ?_, fun haW hbU ↦ ?_⟩
        · have hyW : y ∈ W := h.isBipartiteWith.mem_right_of_adj_left hsymm1.1 haU
          have htU : t ∈ U := h.isBipartiteWith.mem_left_of_adj_right hsymm2.1 hyW
          obtain ⟨htb, hbt⟩ := hrec.1 htU hbW
          exact ⟨h.hasN2 hsymm1.1 hsymm2.1 htb, h.hasN2 hbt hsymm2.2 hsymm1.2⟩
        · have hyU : y ∈ U := h.isBipartiteWith.mem_left_of_adj_right hsymm1.1 haW
          have htW : t ∈ W := h.isBipartiteWith.mem_right_of_adj_left hsymm2.1 hyU
          obtain ⟨htb, hbt⟩ := hrec.2 htW hbU
          exact ⟨h.hasN2 hsymm1.1 hsymm2.1 htb, h.hasN2 hbt hsymm2.2 hsymm1.2⟩

/-- Within each connected component of `symmSubdigraph D`, two vertices are joined by a symmetric
edge of `D` if and only if they lie in opposite color classes (`L117`). -/
theorem IsTwoQBMG.symmSubdigraph_adj_iff_of_reachable {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) {u v : V}
    (hreach : (symmSubdigraph D).toSimpleGraphInclusive.Reachable u v) :
    (D.Adj u v ∧ D.Adj v u) ↔ (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) :=
  ⟨fun ⟨huv, _⟩ ↦ h.isBipartiteWith.mem_of_adj huv,
    h.symmSubdigraph_adj_of_reachable_opposite hreach⟩

/-- Two symmetric `K_{2,2}` blocks `{0,1} ↔ {2,3}` and `{4,5} ↔ {6,7}` joined by asymmetric
cross arcs `{0,1} → {6,7}` and `{2,3} → {4,5}`, showing that `D[S]` (as opposed to
`symmSubdigraph D` on `S`) need not decompose into complete bipartite components (`L117`). -/
def multiSymmCrossDigraph : Digraph (Fin 8) where
  Adj u v :=
    ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3 ∨ v = 6 ∨ v = 7)) ∨
    ((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
    ((u = 4 ∨ u = 5) ∧ (v = 6 ∨ v = 7)) ∨
    ((u = 6 ∨ u = 7) ∧ (v = 4 ∨ v = 5))

private instance : DecidableRel multiSymmCrossDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3 ∨ v = 6 ∨ v = 7)) ∨
    ((u = 2 ∨ u = 3) ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)) ∨
    ((u = 4 ∨ u = 5) ∧ (v = 6 ∨ v = 7)) ∨
    ((u = 6 ∨ u = 7) ∧ (v = 4 ∨ v = 5))))

/-- `multiSymmCrossDigraph` is a connected 2-qBMG whose multi-symmetric vertex set is all of
`Fin 8`, yet `D.induce S` is not a complete bipartite digraph (`¬ D.Adj 6 0`, `¬ D.Adj 4 2`). -/
theorem exists_twoQBMG_multiSymmVertices_connected_not_completeBipartite :
    IsTwoQBMG multiSymmCrossDigraph {0, 1, 4, 5} {2, 3, 6, 7} ∧
    multiSymmVertices multiSymmCrossDigraph = Set.univ ∧
    multiSymmCrossDigraph.toSimpleGraphInclusive.Connected ∧
    ¬ multiSymmCrossDigraph.Adj 6 0 := by
  let D := multiSymmCrossDigraph
  have hbip : D.IsBipartiteWith {0, 1, 4, 5} {2, 3, 6, 7} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  have hD : IsTwoQBMG D {0, 1, 4, 5} {2, 3, 6, 7} := by
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · exact fun u v w t ↦ by revert u v w t; decide
    · exact fun u v w t ↦ by revert u v w t; decide
    · exact fun u v w ↦ by revert u v w; decide
  have hS : multiSymmVertices D = Set.univ := by
    ext v; simp only [Set.mem_univ, iff_true, mem_multiSymmVertices_iff]
    fin_cases v
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 7, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide⟩
  have hconn : D.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hadj_reach : ∀ a b : Fin 8, D.Adj a b → D.toSimpleGraphInclusive.Reachable a b :=
      fun a b hab ↦ SimpleGraph.Adj.reachable ⟨fun h ↦ hbip.isLoopless.not_adj_self a (h ▸ hab),
        .inl hab⟩
    have hr0 : ∀ x : Fin 8, D.toSimpleGraphInclusive.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact .refl 0
      · exact (hadj_reach 0 2 (by decide)).trans (hadj_reach 2 1 (by decide))
      · exact hadj_reach 0 2 (by decide)
      · exact hadj_reach 0 3 (by decide)
      · exact (hadj_reach 0 2 (by decide)).trans (hadj_reach 2 4 (by decide))
      · exact (hadj_reach 0 2 (by decide)).trans (hadj_reach 2 5 (by decide))
      · exact hadj_reach 0 6 (by decide)
      · exact hadj_reach 0 7 (by decide)
    exact (hr0 u).symm.trans (hr0 v)
  exact ⟨hD, hS, hconn, by decide⟩

end PropertyStar

/-! ### 2. Orientations of 2-qBMGs (Theorem 6.1) -/

section Orientations
variable {V : Type*}

/-- `O` is an orientation of `D` (`L131`) if `O` is oriented (`O.IsOriented`), `O ≤ D`, and every
arc of `D` is retained in at least one direction in `O`. -/
def IsOrientation (O D : Digraph V) : Prop :=
  O.IsOriented ∧ O ≤ D ∧ ∀ ⦃u v : V⦄, D.Adj u v → O.Adj u v ∨ O.Adj v u

lemma isOrientation_def (O D : Digraph V) :
    IsOrientation O D =
      (O.IsOriented ∧ O ≤ D ∧ ∀ ⦃u v : V⦄, D.Adj u v → O.Adj u v ∨ O.Adj v u) := rfl

@[grind =] theorem isOrientation_iff {O D : Digraph V} :
    IsOrientation O D ↔
      O.IsOriented ∧ O ≤ D ∧ ∀ ⦃u v : V⦄, D.Adj u v → O.Adj u v ∨ O.Adj v u := .rfl

theorem IsOrientation.isOriented {O D : Digraph V} (h : IsOrientation O D) : O.IsOriented := h.1
theorem IsOrientation.le {O D : Digraph V} (h : IsOrientation O D) : O ≤ D := h.2.1
theorem IsOrientation.adj_or_adj_symm {O D : Digraph V} (h : IsOrientation O D) {u v : V}
    (hadj : D.Adj u v) : O.Adj u v ∨ O.Adj v u := h.2.2 hadj

/-- If `O` is an orientation of `D`, `D.Adj u v`, and `¬ O.Adj u v`, then `u ↔ v` is a symmetric
edge of `D` and `O.Adj v u`. -/
theorem IsOrientation.symm_of_not_adj {O D : Digraph V} (h : IsOrientation O D) {u v : V}
    (hD : D.Adj u v) (hnO : ¬ O.Adj u v) : D.Adj v u ∧ O.Adj v u := by
  have hOvu : O.Adj v u := (h.adj_or_adj_symm hD).resolve_left hnO
  exact ⟨h.le hOvu, hOvu⟩

/-- **Theorem 6.1 (`thm:orientation2qBMG`, `L594-605`)**: every orientation `O` of a 2-qBMG
`(D, U, W)` satisfying property `(*)` is again a 2-qBMG with parts `(U, W)`. -/
theorem IsTwoQBMG.isTwoQBMG_of_isOrientation {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hstar : HasPropertyStar D) (hO : IsOrientation O D) :
    IsTwoQBMG O U W := by
  have hbip : O.IsBipartiteWith U W := h.isBipartiteWith.mono hO.le
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    rcases h.hasN1 (hO.le hut) (hO.le hvw) (hO.le htw) with huv | hvu
    · exact hO.adj_or_adj_symm huv
    · exact (hO.adj_or_adj_symm hvu).symm
  · intro u v w t huv hvw hwt
    have hutD : D.Adj u t := h.hasN2 (hO.le huv) (hO.le hvw) (hO.le hwt)
    by_cases hutO : O.Adj u t
    · exact hutO
    · exfalso
      obtain ⟨htuD, _⟩ := hO.symm_of_not_adj hutD hutO
      have htwD : D.Adj t w := h.hasN2 htuD (hO.le huv) (hO.le hvw)
      have huw : u = w := hstar htuD hutD htwD (hO.le hwt)
      subst huw
      exact hO.isOriented huv hvw
  · intro u v w huw hvw
    by_cases hsub : (∀ x, O.Adj u x → O.Adj v x) ∨ (∀ x, O.Adj v x → O.Adj u x)
    · exact hsub
    · exfalso
      push Not at hsub
      obtain ⟨⟨v', huv', hnv'⟩, ⟨u', hvu', hnu'⟩⟩ := hsub
      have hsymm_pair : D.Adj u u' ∧ D.Adj u' u ∧ D.Adj v v' ∧ D.Adj v' v := by
        rcases (hasN3_iff_adj.mp h.hasN3) (hO.le huw) (hO.le hvw) with hDuv | hDvu
        · have hDvv' : D.Adj v v' := hDuv v' (hO.le huv')
          obtain ⟨hDv'v, _⟩ := hO.symm_of_not_adj hDvv' hnv'
          have hDuu' : D.Adj u u' := h.hasN2 (hO.le huv') hDv'v (hO.le hvu')
          obtain ⟨hDu'u, _⟩ := hO.symm_of_not_adj hDuu' hnu'
          exact ⟨hDuu', hDu'u, hDvv', hDv'v⟩
        · have hDuu' : D.Adj u u' := hDvu u' (hO.le hvu')
          obtain ⟨hDu'u, _⟩ := hO.symm_of_not_adj hDuu' hnu'
          have hDvv' : D.Adj v v' := h.hasN2 (hO.le hvu') hDu'u (hO.le huv')
          obtain ⟨hDv'v, _⟩ := hO.symm_of_not_adj hDvv' hnv'
          exact ⟨hDuu', hDu'u, hDvv', hDv'v⟩
      obtain ⟨hDuu', hDu'u, hDvv', hDv'v⟩ := hsymm_pair
      have hcol : (u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W) := by
        rcases hbip.mem_or_mem w with hwU | hwW
        · exact .inr ⟨hbip.mem_right_of_adj_left' huw hwU, hbip.mem_right_of_adj_left' hvw hwU⟩
        · exact .inl ⟨hbip.mem_left_of_adj_right' huw hwW, hbip.mem_left_of_adj_right' hvw hwW⟩
      have hno2 : ¬ ∃ z : V, (D.Adj u z ∧ D.Adj z v) ∨ (D.Adj v z ∧ D.Adj z u) := by
        rintro ⟨z, ⟨_, hzv⟩ | ⟨_, hzu⟩⟩
        · have hDv'u : D.Adj v' u := h.hasN2 hDv'v (hO.le hvu') hDu'u
          have hv_eq : v' = u' := hstar (hO.le huv') hDv'u hDuu' hDu'u
          subst hv_eq
          exact hnu' huv'
        · have hDu'v : D.Adj u' v := h.hasN2 hDu'u (hO.le huv') hDv'v
          have hv_eq : u' = v' := hstar (hO.le hvu') hDu'v hDvv' hDv'v
          subst hv_eq
          exact hnu' huv'
      obtain ⟨hin, _⟩ := h.hasN3Star hcol
        ⟨w, mem_outNeighborSet_iff.mpr (hO.le huw), mem_outNeighborSet_iff.mpr (hO.le hvw)⟩ hno2
      have hDu'v : D.Adj u' v := mem_inNeighborSet_iff.mp
        ((Set.ext_iff.mp hin u').mp (mem_inNeighborSet_iff.mpr hDu'u))
      have hv_eq : u' = v' := hstar (hO.le hvu') hDu'v hDvv' hDv'v
      subst hv_eq
      exact hnu' huv'

/-- Every orientation of a 2-qBMG satisfying `(*)` is acyclic (`L169`). -/
theorem IsTwoQBMG.isAcyclic_of_isOrientation {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hstar : HasPropertyStar D) (hO : IsOrientation O D) : O.IsAcyclic :=
  (h.isTwoQBMG_of_isOrientation hstar hO).isAcyclic_of_isOriented hO.isOriented

/-- Any thin (`IsTwinFree`) bi-transitive (`HasN2`) digraph satisfies property `(*)`: two
symmetric neighbors `v ↔ u ↔ w` share all out- and in-neighbors via `(N2)`, hence coincide (`L169`).
-/
theorem HasN2.hasPropertyStar_of_isTwinFree {D : Digraph V}
    (h2 : HasN2 D) (hthin : D.IsTwinFree) : HasPropertyStar D := by
  intro u v w huv hvu huw hwu
  apply isTwinFree_iff_sameNeighbor_eq.mp hthin
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  exact ⟨fun x ↦ ⟨fun hvx ↦ h2 hwu huv hvx, fun hwx ↦ h2 hvu huw hwx⟩,
    fun x ↦ ⟨fun hxv ↦ h2 hxv hvu huw, fun hxw ↦ h2 hxw hwu huv⟩⟩

/-- Every thin 2-qBMG satisfies property `(*)` (`L169`). -/
theorem IsTwoQBMG.hasPropertyStar_of_isTwinFree {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) : HasPropertyStar D :=
  h.hasN2.hasPropertyStar_of_isTwinFree hthin

/-- Every orientation of a thin 2-qBMG is again a 2-qBMG (`L169`, `Theorem 6.1`). -/
theorem IsTwoQBMG.isTwoQBMG_of_isOrientation_of_isTwinFree {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) (hO : IsOrientation O D) :
    IsTwoQBMG O U W :=
  h.isTwoQBMG_of_isOrientation (h.hasPropertyStar_of_isTwinFree hthin) hO

/-- Every orientation of a thin 2-qBMG is acyclic (`L169`). -/
theorem IsTwoQBMG.isAcyclic_of_isOrientation_of_isTwinFree {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) (hO : IsOrientation O D) : O.IsAcyclic :=
  h.isAcyclic_of_isOrientation (h.hasPropertyStar_of_isTwinFree hthin) hO

/-- Every orientation of a 2-qBMG satisfying `(*)` admits a strict topological linear order
(`L169`). -/
theorem IsTwoQBMG.exists_linearOrder_of_isOrientation {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hstar : HasPropertyStar D) (hO : IsOrientation O D) :
    ∃ l : LinearOrder V, ∀ ⦃u v : V⦄, O.Adj u v → @LT.lt V l.toLT u v :=
  (h.isTwoQBMG_of_isOrientation hstar hO).exists_linearOrder_of_isOriented hO.isOriented

/-- Every orientation of a thin 2-qBMG admits a strict topological linear order (`L169`). -/
theorem IsTwoQBMG.exists_linearOrder_of_isOrientation_of_isTwinFree {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) (hO : IsOrientation O D) :
    ∃ l : LinearOrder V, ∀ ⦃u v : V⦄, O.Adj u v → @LT.lt V l.toLT u v :=
  h.exists_linearOrder_of_isOrientation (h.hasPropertyStar_of_isTwinFree hthin) hO

/-- Every orientation of a finite 2-qBMG satisfying `(*)` admits a topological vertex numbering
(`L169`). -/
theorem IsTwoQBMG.exists_equiv_fin_of_isOrientation [Fintype V] {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hstar : HasPropertyStar D) (hO : IsOrientation O D) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, O.Adj u v → e u < e v :=
  (h.isTwoQBMG_of_isOrientation hstar hO).exists_equiv_fin_of_isOriented hO.isOriented

/-- Every orientation of a finite thin 2-qBMG admits a topological vertex numbering (`L169`). -/
theorem IsTwoQBMG.exists_equiv_fin_of_isOrientation_of_isTwinFree [Fintype V]
    {D O : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hthin : D.IsTwinFree) (hO : IsOrientation O D) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, O.Adj u v → e u < e v :=
  h.exists_equiv_fin_of_isOrientation (h.hasPropertyStar_of_isTwinFree hthin) hO

end Orientations

/-! ### 3. UW-Orientations and Automorphism Subgroups (Theorem 6.2) -/

section UWOrientation
variable {V : Type*}

/-- The `UW`-orientation of a bipartite digraph `(D, U, W)` (`L607`): retains all non-symmetric
edges of `D` and directs every symmetric edge from `U` to `W`. -/
def uwOrientation (D : Digraph V) (U : Set V) : Digraph V where
  Adj u v := D.Adj u v ∧ (¬ D.Adj v u ∨ u ∈ U)

lemma uwOrientation_def (D : Digraph V) (U : Set V) :
    uwOrientation D U = ⟨fun u v ↦ D.Adj u v ∧ (¬ D.Adj v u ∨ u ∈ U)⟩ := rfl

@[simp, grind =] theorem uwOrientation_adj {D : Digraph V} {U : Set V} {u v : V} :
    (uwOrientation D U).Adj u v ↔ D.Adj u v ∧ (¬ D.Adj v u ∨ u ∈ U) := .rfl

/-- For any bipartite digraph `(D, U, W)`, `uwOrientation D U` is an orientation of `D`. -/
theorem isOrientation_uwOrientation {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) : IsOrientation (uwOrientation D U) D := by
  refine ⟨fun u v huv hvu ↦ ?_, fun _ _ h ↦ h.1, fun u v huv ↦ ?_⟩
  · rcases huv.2 with hnvu | huU
    · exact hnvu hvu.1
    · rcases hvu.2 with hnuv | hvU
      · exact hnuv huv.1
      · exact absurd (hbip.mem_right_of_adj_left huv.1 huU) (hbip.not_mem_right_of_mem_left hvU)
  · by_cases hvu : D.Adj v u
    · rcases hbip.mem_of_adj huv with ⟨huU, _⟩ | ⟨_, hvU⟩
      · exact .inl ⟨huv, .inr huU⟩
      · exact .inr ⟨hvu, .inr hvU⟩
    · exact .inl ⟨huv, .inl hvu⟩

/-- When `D` is already oriented, `uwOrientation D U = D`. -/
theorem uwOrientation_eq_of_isOriented {D : Digraph V} (hor : D.IsOriented) (U : Set V) :
    uwOrientation D U = D := by
  ext u v; simp only [uwOrientation_adj]
  exact ⟨And.left, fun huv ↦ ⟨huv, .inl (hor huv)⟩⟩

/-- Every color-preserving automorphism of `(D, U, W)` is a color-preserving automorphism of
`uwOrientation D U` (`L614`). -/
def colorPreservingAutUWEmbedding (D : Digraph V) (U : Set V) :
    D.colorPreservingAut U →* (uwOrientation D U).colorPreservingAut U where
  toFun g :=
    ⟨{ toEquiv := g.1.toEquiv
       map_rel_iff' := fun {u v} ↦ by
         simp only [uwOrientation_adj, RelIso.coe_fn_toEquiv, g.1.map_rel_iff, g.2 u] },
     g.2⟩
  map_one' := Subtype.ext (RelIso.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (RelIso.ext fun _ ↦ rfl)

theorem injective_colorPreservingAutUWEmbedding (D : Digraph V) (U : Set V) :
    Injective (colorPreservingAutUWEmbedding D U) := fun _ _ h ↦
  Subtype.ext (RelIso.ext fun v ↦
    RelIso.ext_iff.mp (congrArg Subtype.val h) v)

/-- **Sharp characterization of `Aut_I(O) = Aut_I(D)`**: a color-preserving automorphism `g` of
`uwOrientation D U` lifts to `D.colorPreservingAut U` if and only if `g` preserves the symmetric
edges of `D`. -/
theorem mem_range_colorPreservingAutUWEmbedding_iff {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (g : (uwOrientation D U).colorPreservingAut U) :
    g ∈ (colorPreservingAutUWEmbedding D U).range ↔
      ∀ ⦃u v : V⦄, (D.Adj u v ∧ D.Adj v u) ↔ (D.Adj (g.1 u) (g.1 v) ∧ D.Adj (g.1 v) (g.1 u)) := by
  constructor
  · rintro ⟨f, rfl⟩ u v
    exact ⟨fun ⟨huv, hvu⟩ ↦ ⟨f.1.map_rel_iff.mpr huv, f.1.map_rel_iff.mpr hvu⟩,
      fun ⟨huv, hvu⟩ ↦ ⟨f.1.map_rel_iff.mp huv, f.1.map_rel_iff.mp hvu⟩⟩
  · intro hsymm
    have hD_adj : ∀ u v : V, D.Adj (g.1 u) (g.1 v) ↔ D.Adj u v := fun u v ↦ by
      have hO : (uwOrientation D U).Adj (g.1 u) (g.1 v) ↔ (uwOrientation D U).Adj u v :=
        g.1.map_rel_iff
      by_cases hrev : D.Adj v u
      · constructor
        · intro hguv
          rcases (isOrientation_uwOrientation hbip).adj_or_adj_symm hrev with h1 | h2
          · have hgvu : D.Adj (g.1 v) (g.1 u) :=
              (isOrientation_uwOrientation hbip).le (g.1.map_rel_iff.mpr h1)
            exact (hsymm.mpr ⟨hguv, hgvu⟩).1
          · exact (isOrientation_uwOrientation hbip).le h2
        · intro huv
          exact (hsymm.mp ⟨huv, hrev⟩).1
      · constructor
        · intro huv
          by_cases hrev' : D.Adj (g.1 v) (g.1 u)
          · exact absurd ((hsymm (u := u) (v := v)).mpr ⟨huv, hrev'⟩).2 hrev
          · exact (hO.mp ⟨huv, .inl hrev'⟩).1
        · intro huv
          exact (hO.mpr ⟨huv, .inl hrev⟩).1
    refine ⟨⟨{ toEquiv := g.1.toEquiv, map_rel_iff' := fun {u v} ↦ hD_adj u v }, g.2⟩, ?_⟩
    exact Subtype.ext (RelIso.ext fun _ ↦ rfl)

/-- When `D` is symmetric (`D.IsSymmetric`), `Aut_I(D) ≃* Aut_I(uwOrientation D U)`. -/
noncomputable def colorPreservingAutUWEquivOfIsSymmetric {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (hsymm : D.IsSymmetric) :
    D.colorPreservingAut U ≃* (uwOrientation D U).colorPreservingAut U :=
  MulEquiv.ofBijective (colorPreservingAutUWEmbedding D U)
    ⟨injective_colorPreservingAutUWEmbedding D U, fun g ↦
      (mem_range_colorPreservingAutUWEmbedding_iff hbip g).mpr fun u v ↦
        ⟨fun ⟨huv, _⟩ ↦
          let hO := (isOrientation_uwOrientation hbip).adj_or_adj_symm huv
          let hD : D.Adj (g.1 u) (g.1 v) := hO.elim
            (fun h ↦ (isOrientation_uwOrientation hbip).le (g.1.map_rel_iff.mpr h))
            (fun h ↦ hsymm ((isOrientation_uwOrientation hbip).le (g.1.map_rel_iff.mpr h)))
          ⟨hD, hsymm hD⟩,
         fun ⟨huv, _⟩ ↦
          let hO := (isOrientation_uwOrientation hbip).adj_or_adj_symm huv
          let hD : D.Adj u v := hO.elim
            (fun h ↦ (isOrientation_uwOrientation hbip).le (g.1.map_rel_iff.mp h))
            (fun h ↦ hsymm ((isOrientation_uwOrientation hbip).le (g.1.map_rel_iff.mp h)))
          ⟨hD, hsymm hD⟩⟩⟩

/-- When `D` is already oriented (`D.IsOriented`), `uwOrientation D U = D` gives
`Aut_I(D) ≃* Aut_I(uwOrientation D U)`. -/
noncomputable def colorPreservingAutUWEquivOfIsOriented {D : Digraph V} (hor : D.IsOriented)
    (U : Set V) :
    D.colorPreservingAut U ≃* (uwOrientation D U).colorPreservingAut U :=
  MulEquiv.ofBijective (colorPreservingAutUWEmbedding D U)
    ⟨injective_colorPreservingAutUWEmbedding D U, fun g ↦
      ⟨⟨{ toEquiv := g.1.toEquiv
          map_rel_iff' := fun {u v} ↦ by
            simpa [uwOrientation_eq_of_isOriented hor U] using g.1.map_rel_iff }, g.2⟩,
       Subtype.ext (RelIso.ext fun _ ↦ rfl)⟩⟩

private def erratumUWD : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3)

private instance : DecidableRel erratumUWD.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3)))

/-- **Erratum witness for `Theorem th06112024` (`L608-617`)**: on `Fin 4` with parts `{0, 2}` and
`{1, 3}`, the 2-qBMG `0 ↔ 1 ⊔ 2 → 3` has `|Aut_I(D)| = 1` whereas its `UW`-orientation
`0 → 1 ⊔ 2 → 3` has `|Aut_I(O)| = 2` (swapping `0 ↔ 2` and `1 ↔ 3`). -/
theorem exists_twoQBMG_uwOrientation_aut_strict_lt :
    ∃ (V : Type) (D : Digraph V) (U W : Set V),
      IsTwoQBMG D U W ∧
      Nat.card (D.colorPreservingAut U) < Nat.card ((uwOrientation D U).colorPreservingAut U) := by
  let D := erratumUWD
  have hbip : D.IsBipartiteWith {0, 2} {1, 3} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  have hD : IsTwoQBMG D {0, 2} {1, 3} := by
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> revert hut hvw htw <;> decide
    · intro u v w t huv hvw hwt
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> revert huv hvw hwt <;> decide
    · intro u v w huw hvw
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        first | exact absurd huw (by decide) | exact absurd hvw (by decide) |
          exact .inl (fun _ h ↦ h)
  have hsubD : Subsingleton (D.colorPreservingAut {0, 2}) := by
    refine ⟨fun a b ↦ Subtype.ext (RelIso.ext fun x ↦ ?_)⟩
    have hfix : ∀ g : D.colorPreservingAut {0, 2}, ∀ v : Fin 4, g.1 v = v := by
      intro g v
      have h0 : g.1 0 = 0 := by
        rcases (g.2 0).mpr (by simp) with h | h
        · exact h
        · have hadj : D.Adj (g.1 1) (g.1 0) := g.1.map_rel_iff.mpr (by decide : D.Adj 1 0)
          have h1 : g.1 1 ∈ ({1, 3} : Set (Fin 4)) :=
            (hbip.mem_colorPreservingAut_iff_right.mp g.2 1).mpr (by simp)
          rcases h1 with h1 | h1 <;> rw [h, h1] at hadj <;> exact absurd hadj (by decide)
      have h2 : g.1 2 = 2 := by
        rcases (g.2 2).mpr (by simp) with h | h
        · exact absurd (h.trans h0.symm) (g.1.injective.ne (by decide))
        · exact h
      have h1 : g.1 1 = 1 := by
        rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 1).mpr (by simp) with h | h
        · exact h
        · have hadj : D.Adj (g.1 0) (g.1 1) := g.1.map_rel_iff.mpr (by decide : D.Adj 0 1)
          rw [h0, h] at hadj; exact absurd hadj (by decide)
      have h3 : g.1 3 = 3 := by
        rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 3).mpr (by simp) with h | h
        · exact absurd (h.trans h1.symm) (g.1.injective.ne (by decide))
        · exact h
      fin_cases v <;> simp [h0, h1, h2, h3]
    exact (hfix a x).trans (hfix b x).symm
  let sw : (uwOrientation D {0, 2}).colorPreservingAut {0, 2} :=
    ⟨{ toEquiv := Equiv.swap 0 2 * Equiv.swap 1 3
       map_rel_iff' := fun {u v} ↦ by
         simp only [uwOrientation_adj, D, Set.mem_insert_iff, Set.mem_singleton_iff,
           Equiv.Perm.coe_mul, Function.comp_apply]
         fin_cases u <;> fin_cases v <;> decide },
     fun v ↦ by fin_cases v <;> decide⟩
  have hne : sw ≠ 1 := fun h ↦
    absurd (RelIso.ext_iff.mp (congrArg Subtype.val h) 0) (by decide)
  have hcardD : Nat.card (D.colorPreservingAut {0, 2}) = 1 := Nat.card_unique
  have hcardO : 2 ≤ Nat.card ((uwOrientation D {0, 2}).colorPreservingAut {0, 2}) := by
    have hfin : Finite ((uwOrientation D {0, 2}).colorPreservingAut {0, 2}) :=
      Finite.of_injective
        (fun g : (uwOrientation D {0, 2}).colorPreservingAut {0, 2} ↦ (g : Fin 4 → Fin 4))
        (fun _ _ h ↦ Subtype.ext (RelIso.ext (congrFun h)))
    let f : Bool → (uwOrientation D {0, 2}).colorPreservingAut {0, 2} :=
      fun b ↦ if b then sw else 1
    have hinj : Injective f := fun a b hab ↦ by
      cases a <;> cases b <;> simp [f, hne, hne.symm] at hab ⊢
    let _ := hfin
    simpa using Nat.card_le_card_of_injective f hinj
  refine ⟨Fin 4, D, {0, 2}, {1, 3}, hD, ?_⟩
  omega

end UWOrientation

end Papers.arxiv_2502_18944
