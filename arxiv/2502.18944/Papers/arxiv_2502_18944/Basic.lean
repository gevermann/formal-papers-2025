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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Bipartite
public import PaperLib.Combinatorics.Digraph.Twin

/-!
# Foundations, Axioms, and Structure of 2-Colored Quasi Best Match Graphs

This module formalizes the foundational definitions and structural results in Sections 1 and 2 of
Annachiara Korchmaros, "Automorphisms and quotients of 2-colored quasi best match graphs"
(`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944`:

1. **Quasi-best-match axioms (`HasN1`, `IsN1Config`, `HasN2`, `HasN3`, `HasN3Star`)**: axioms
   (N1), (N2), (N3), and (N3*) on arbitrary vertex types, with isomorphism transport and
   induced-subdigraph inheritance (`induce`).
2. **2-qBMG predicates and Lemma 2.2 (`IsQBMG`, `IsTwoQBMG`)**: characterization of 2-qBMGs as
   bipartite digraphs satisfying (N1), (N2), and (N3), and equivalence with (N1), (N2), and (N3*)
   via `isTwoQBMG_iff_hasN3Star`.
3. **Triviality regimes (`IsN1Trivial`, `IsN2Trivial`, `IsN3Trivial`, `IsN3StarTrivial`,
   `IsProperTwoQBMG`, `IsNTrivial`)**: automatic looplessness of (N1)- or (N2)-trivial digraphs,
   `(N3)-trivial → (N3*)-trivial`, and non-triviality propagation from `¬ IsN2Trivial`.
4. **Acyclicity and topological ordering (`IsTwoQBMG.isAcyclic_of_isOriented`,
   `IsTwoQBMG.exists_equiv_fin_of_isOriented`)**: any oriented 2-qBMG is acyclic (shortening closed
   walks of length `≥ 4` via (N2)) and admits a topological numbering on finite vertex types.

## Main declarations

- `Papers.arxiv_2502_18944.HasN1`, `Papers.arxiv_2502_18944.IsN1Config`,
  `Papers.arxiv_2502_18944.HasN2`, `Papers.arxiv_2502_18944.HasN3`,
  `Papers.arxiv_2502_18944.HasN3Star`
- `Papers.arxiv_2502_18944.IsQBMG`, `Papers.arxiv_2502_18944.IsTwoQBMG`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.hasN3Star`,
  `Papers.arxiv_2502_18944.isTwoQBMG_iff_hasN3Star`
- `Papers.arxiv_2502_18944.IsN1Trivial`, `Papers.arxiv_2502_18944.IsN2Trivial`,
  `Papers.arxiv_2502_18944.IsN3Trivial`, `Papers.arxiv_2502_18944.IsN3StarTrivial`,
  `Papers.arxiv_2502_18944.IsProperTwoQBMG`, `Papers.arxiv_2502_18944.IsNTrivial`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.not_isN1Trivial_of_not_isN2Trivial`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`
- `Papers.arxiv_2502_18944.IsTwoQBMG.isAcyclic_of_isOriented`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.exists_equiv_fin_of_isOriented`

## Source correspondence (`main_arxiv.tex`)

- `L93-105`, `L167`: `HasN1`, `IsN1Config`, `HasN2`, `HasN3`, `HasN3Star`,
  `hasN1_iff_forall_isN1Config`.
- `L99-103` (`[korchmaros2023quasi, Lemma 2.2]`): `IsQBMG`, `IsTwoQBMG`,
  `IsTwoQBMG.hasN3Star`, `isTwoQBMG_iff_hasN3Star`, `induce`, `Iso` transport.
- `L131`, `L169`: `IsTwoQBMG.isAcyclic_of_isOriented`, `IsTwoQBMG.exists_equiv_fin_of_isOriented`.
- `L161-165`: `IsN1Trivial`, `IsN2Trivial`, `IsN3Trivial`, `IsN3StarTrivial`, `IsProperTwoQBMG`,
  `IsNTrivial`, `IsN3Trivial.isN3StarTrivial`, `IsNTrivial.isQBMG`,
  `IsTwoQBMG.not_isN1Trivial_of_not_isN2Trivial`,
  `IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`.

## Formalization Notes

- Section 2.3 (`L164`, `arXiv:2502.18944v1`): the implication from non-`(N2)`-triviality to
  non-`(N3)`-triviality requires `D.IsOriented` (see `symmEdgeFinTwo` in
  `CompleteBipartite.lean`); formalized sharply in
  `IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph

/-! ### 1. Quasi Best Match Axioms (N1), (N2), (N3), (N3*) -/

section Axioms
variable {V : Type*}

/-- Axiom (N1): whenever `u → t`, `v → w`, and `t → w`, the vertices `u` and `v` are adjacent in
at least one direction. -/
def HasN1 (D : Digraph V) : Prop :=
  ∀ ⦃u v w t : V⦄, D.Adj u t → D.Adj v w → D.Adj t w → D.Adj u v ∨ D.Adj v u
lemma hasN1_def (D : Digraph V) :
    HasN1 D = ∀ ⦃u v w t : V⦄, D.Adj u t → D.Adj v w → D.Adj t w → D.Adj u v ∨ D.Adj v u := rfl
@[grind =] theorem hasN1_iff {D : Digraph V} :
    HasN1 D ↔ ∀ ⦃u v w t : V⦄, D.Adj u t → D.Adj v w → D.Adj t w → D.Adj u v ∨ D.Adj v u := .rfl

/-- `(N1)`-configuration condition for `[x₁, x₂, x₃, y]`: `x₁ → x₂ → x₃` and `y → x₃` imply
`x₁ → y` or `y → x₁`. -/
def IsN1Config (D : Digraph V) (x₁ x₂ x₃ y : V) : Prop :=
  D.Adj x₁ x₂ → D.Adj x₂ x₃ → D.Adj y x₃ → D.Adj x₁ y ∨ D.Adj y x₁
lemma isN1Config_def (D : Digraph V) (x₁ x₂ x₃ y : V) :
    IsN1Config D x₁ x₂ x₃ y = (D.Adj x₁ x₂ → D.Adj x₂ x₃ → D.Adj y x₃ → D.Adj x₁ y ∨ D.Adj y x₁) :=
  rfl
@[grind =] theorem isN1Config_iff {D : Digraph V} {x₁ x₂ x₃ y : V} :
    IsN1Config D x₁ x₂ x₃ y ↔ (D.Adj x₁ x₂ → D.Adj x₂ x₃ → D.Adj y x₃ → D.Adj x₁ y ∨ D.Adj y x₁) :=
  .rfl

/-- `D` satisfies `(N1)` if and only if every quadruple `[x₁, x₂, x₃, y]` satisfies `IsN1Config`.
-/
theorem hasN1_iff_forall_isN1Config {D : Digraph V} :
    HasN1 D ↔ ∀ x₁ x₂ x₃ y : V, IsN1Config D x₁ x₂ x₃ y :=
  ⟨fun h _ _ _ _ h12 h23 hy3 ↦ h h12 hy3 h23, fun h _ _ _ _ hut hvw htw ↦ h _ _ _ _ hut htw hvw⟩

/-- Bi-transitivity (N2): any 3-step directed walk `u → v → w → t` has the shortcut arc `u → t`. -/
def HasN2 (D : Digraph V) : Prop :=
  ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t
lemma hasN2_def (D : Digraph V) :
    HasN2 D = ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t := rfl
@[grind =] theorem hasN2_iff {D : Digraph V} :
    HasN2 D ↔ ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t := .rfl

/-- Axiom (N3): any two vertices sharing a common out-neighbor have comparable out-neighborhoods. -/
def HasN3 (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
    D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u
lemma hasN3_def (D : Digraph V) :
    HasN3 D =
      ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u := rfl
@[grind =] theorem hasN3_iff {D : Digraph V} :
    HasN3 D ↔
      ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u := .rfl

/-- Elementwise adjacency characterization of `HasN3`. -/
theorem hasN3_iff_adj {D : Digraph V} :
    HasN3 D ↔
      ∀ ⦃u v w : V⦄, D.Adj u w → D.Adj v w →
        (∀ x, D.Adj u x → D.Adj v x) ∨ (∀ x, D.Adj v x → D.Adj u x) := by
  refine ⟨fun h u v w huw hvw ↦ ?_, fun h u v ⟨w, huw, hvw⟩ ↦ ?_⟩
  · simpa only [Set.subset_def, mem_outNeighborSet_iff] using
      h ⟨w, mem_outNeighborSet_iff.mpr huw, mem_outNeighborSet_iff.mpr hvw⟩
  · simpa only [Set.subset_def, mem_outNeighborSet_iff] using
      h (mem_outNeighborSet_iff.mp huw) (mem_outNeighborSet_iff.mp hvw)

/-- Axiom (N3*): for two same-color vertices `u, v` with a common out-neighbor and no length-2
directed path between them, `u` and `v` have equal in-neighborhoods and comparable
out-neighborhoods. -/
def HasN3Star (D : Digraph V) (U W : Set V) : Prop :=
  ∀ ⦃u v : V⦄, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) →
    (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
    (¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u)) →
    D.inNeighborSet u = D.inNeighborSet v ∧
      (D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u)
lemma hasN3Star_def (D : Digraph V) (U W : Set V) :
    HasN3Star D U W =
      ∀ ⦃u v : V⦄, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) →
        (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        (¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u)) →
        D.inNeighborSet u = D.inNeighborSet v ∧
          (D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u) :=
  rfl
@[grind =] theorem hasN3Star_iff {D : Digraph V} {U W : Set V} :
    HasN3Star D U W ↔
      ∀ ⦃u v : V⦄, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) →
        (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        (¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u)) →
        D.inNeighborSet u = D.inNeighborSet v ∧
          (D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u) :=
  .rfl

/-- Symmetry of `HasN3Star` in the two color parts. -/
theorem HasN3Star.symm {D : Digraph V} {U W : Set V} (h : HasN3Star D U W) : HasN3Star D W U :=
  fun _ _ hcol ↦ h hcol.symm
theorem hasN3Star_comm {D : Digraph V} {U W : Set V} : HasN3Star D U W ↔ HasN3Star D W U :=
  ⟨HasN3Star.symm, HasN3Star.symm⟩

/-- Induced subdigraphs inherit `(N1)`. -/
theorem HasN1.induce {D : Digraph V} (h : HasN1 D) (S : Set V) : HasN1 (D.induce S) :=
  fun _ _ _ _ hut hvw htw ↦
    (h (induce_adj.mp hut) (induce_adj.mp hvw) (induce_adj.mp htw)).imp
      induce_adj.mpr induce_adj.mpr
/-- Induced subdigraphs inherit `(N2)`. -/
theorem HasN2.induce {D : Digraph V} (h : HasN2 D) (S : Set V) : HasN2 (D.induce S) :=
  fun _ _ _ _ huv hvw hwt ↦
    induce_adj.mpr (h (induce_adj.mp huv) (induce_adj.mp hvw) (induce_adj.mp hwt))
/-- Induced subdigraphs inherit `(N3)`. -/
theorem HasN3.induce {D : Digraph V} (h : HasN3 D) (S : Set V) : HasN3 (D.induce S) := by
  rw [hasN3_iff_adj] at h ⊢
  intro u v w huw hvw
  rcases h (induce_adj.mp huw) (induce_adj.mp hvw) with hsub | hsub
  · exact .inl fun x hux ↦ induce_adj.mpr (hsub x.1 (induce_adj.mp hux))
  · exact .inr fun x hvx ↦ induce_adj.mpr (hsub x.1 (induce_adj.mp hvx))

/-- Induced subdigraphs inherit `(N3*)` in the presence of `(N1)` and `(N2)` (needed when a
length-2 bypass vertex lies outside `S`). -/
theorem HasN3Star.induce {D : Digraph V} {U W : Set V} (h : HasN3Star D U W)
    (h1 : HasN1 D) (h2 : HasN2 D) (S : Set V) :
    HasN3Star (D.induce S) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' W) := by
  intro u v hcol ⟨c, huc, hvc⟩ hnoS
  have huc' : D.Adj u.1 c.1 := induce_adj.mp (mem_outNeighborSet_iff.mp huc)
  have hvc' : D.Adj v.1 c.1 := induce_adj.mp (mem_outNeighborSet_iff.mp hvc)
  have hstep : ∀ {a b : S}, D.Adj a.1 c.1 → D.Adj b.1 c.1 →
      (∃ w : V, D.Adj a.1 w ∧ D.Adj w b.1) →
      (¬ ∃ w : S, (D.induce S).Adj a w ∧ (D.induce S).Adj w b) →
      (D.induce S).inNeighborSet a = (D.induce S).inNeighborSet b ∧
        (D.induce S).outNeighborSet b ⊆ (D.induce S).outNeighborSet a := by
    intro a b hac hbc ⟨w, haw, hwb⟩ hnoab
    refine ⟨Set.ext fun x ↦ ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩, fun y hby ↦ ?_⟩
    · exact mem_inNeighborSet_iff.mpr (induce_adj.mpr
        (h2 (induce_adj.mp (mem_inNeighborSet_iff.mp hxa)) haw hwb))
    · have hxb' : D.Adj x.1 b.1 := induce_adj.mp (mem_inNeighborSet_iff.mp hxb)
      rcases h1 hxb' hac hbc with hxa | hax
      · exact mem_inNeighborSet_iff.mpr (induce_adj.mpr hxa)
      · exact (hnoab ⟨x, induce_adj.mpr hax, induce_adj.mpr hxb'⟩).elim
    · exact mem_outNeighborSet_iff.mpr (induce_adj.mpr
        (h2 haw hwb (induce_adj.mp (mem_outNeighborSet_iff.mp hby))))
  by_cases hw : ∃ w : V, (D.Adj u.1 w ∧ D.Adj w v.1) ∨ (D.Adj v.1 w ∧ D.Adj w u.1)
  · rcases hw with ⟨w, ⟨huw, hwv⟩ | ⟨hvw, hwu⟩⟩
    · obtain ⟨hin, hout⟩ := hstep huc' hvc' ⟨w, huw, hwv⟩ fun ⟨x, hx⟩ ↦ hnoS ⟨x, .inl hx⟩
      exact ⟨hin, .inr hout⟩
    · obtain ⟨hin, hout⟩ := hstep hvc' huc' ⟨w, hvw, hwu⟩ fun ⟨x, hx⟩ ↦ hnoS ⟨x, .inr hx⟩
      exact ⟨hin.symm, .inl hout⟩
  · obtain ⟨hin, hout⟩ := h hcol ⟨c.1, mem_outNeighborSet_iff.mpr huc',
      mem_outNeighborSet_iff.mpr hvc'⟩ hw
    refine ⟨Set.ext fun x ↦ ?_, hout.imp (fun hsub x hx ↦ ?_) (fun hsub x hx ↦ ?_)⟩
    · have hin' := Set.ext_iff.mp hin x.1
      simpa only [mem_inNeighborSet_iff, induce_adj] using hin'
    · exact mem_outNeighborSet_iff.mpr (induce_adj.mpr (mem_outNeighborSet_iff.mp
        (hsub (mem_outNeighborSet_iff.mpr (induce_adj.mp (mem_outNeighborSet_iff.mp hx))))))
    · exact mem_outNeighborSet_iff.mpr (induce_adj.mpr (mem_outNeighborSet_iff.mp
        (hsub (mem_outNeighborSet_iff.mpr (induce_adj.mp (mem_outNeighborSet_iff.mp hx))))))

/-- Digraph isomorphisms preserve and reflect `(N1)`. -/
theorem hasN1_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'} (φ : D.Iso E) :
    HasN1 D ↔ HasN1 E := by
  constructor
  · intro h x y z s hxs hyz hsz
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z; obtain ⟨t, rfl⟩ := φ.surjective s
    exact (h (φ.map_rel_iff.mp hxs) (φ.map_rel_iff.mp hyz) (φ.map_rel_iff.mp hsz)).imp
      φ.map_rel_iff.mpr φ.map_rel_iff.mpr
  · intro h u v w t hut hvw htw
    exact (h (φ.map_rel_iff.mpr hut) (φ.map_rel_iff.mpr hvw) (φ.map_rel_iff.mpr htw)).imp
      φ.map_rel_iff.mp φ.map_rel_iff.mp

/-- Digraph isomorphisms preserve and reflect `(N2)`. -/
theorem hasN2_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'} (φ : D.Iso E) :
    HasN2 D ↔ HasN2 E := by
  constructor
  · intro h x y z s hxy hyz hzs
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z; obtain ⟨t, rfl⟩ := φ.surjective s
    exact φ.map_rel_iff.mpr (h (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyz)
      (φ.map_rel_iff.mp hzs))
  · intro h u v w t huv hvw hwt
    exact φ.map_rel_iff.mp (h (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvw)
      (φ.map_rel_iff.mpr hwt))

/-- Digraph isomorphisms preserve and reflect `(N3)`. -/
theorem hasN3_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'} (φ : D.Iso E) :
    HasN3 D ↔ HasN3 E := by
  rw [hasN3_iff_adj, hasN3_iff_adj]
  constructor
  · intro h x y z hxz hyz
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨w, rfl⟩ := φ.surjective z
    rcases h (φ.map_rel_iff.mp hxz) (φ.map_rel_iff.mp hyz) with hsub | hsub
    · exact .inl fun a hua ↦ by
        obtain ⟨b, rfl⟩ := φ.surjective a; exact φ.map_rel_iff.mpr (hsub b (φ.map_rel_iff.mp hua))
    · exact .inr fun a hva ↦ by
        obtain ⟨b, rfl⟩ := φ.surjective a; exact φ.map_rel_iff.mpr (hsub b (φ.map_rel_iff.mp hva))
  · intro h u v w huw hvw
    rcases h (φ.map_rel_iff.mpr huw) (φ.map_rel_iff.mpr hvw) with hsub | hsub
    · exact .inl fun b hub ↦ φ.map_rel_iff.mp (hsub (φ b) (φ.map_rel_iff.mpr hub))
    · exact .inr fun b hvb ↦ φ.map_rel_iff.mp (hsub (φ b) (φ.map_rel_iff.mpr hvb))

/-- Digraph isomorphisms preserve and reflect `(N3*)` via image color parts. -/
theorem hasN3Star_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Iso E) {U W : Set V} :
    HasN3Star D U W ↔ HasN3Star E (φ '' U) (φ '' W) := by
  have himg_in : ∀ u v : V,
      D.inNeighborSet u = D.inNeighborSet v ↔ E.inNeighborSet (φ u) = E.inNeighborSet (φ v) :=
    fun u v ↦ by
      rw [← φ.image_inNeighborSet u, ← φ.image_inNeighborSet v]
      exact (Set.image_injective.mpr φ.injective).eq_iff.symm
  have himg_out : ∀ u v : V,
      D.outNeighborSet u ⊆ D.outNeighborSet v ↔
        E.outNeighborSet (φ u) ⊆ E.outNeighborSet (φ v) :=
    fun u v ↦ by
      rw [← φ.image_outNeighborSet u, ← φ.image_outNeighborSet v]
      exact (Set.image_subset_image_iff φ.injective).symm
  constructor
  · intro h x y hcol ⟨z, hxz, hyz⟩ hno
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨c, rfl⟩ := φ.surjective z
    have hcol' : (u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W) := by
      simpa only [φ.injective.mem_set_image] using hcol
    have hc' : c ∈ D.outNeighborSet u ∩ D.outNeighborSet v :=
      ⟨mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mp (mem_outNeighborSet_iff.mp hxz)),
        mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mp (mem_outNeighborSet_iff.mp hyz))⟩
    have hno' : ¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u) := fun ⟨w, hw⟩ ↦
      hno ⟨φ w, hw.imp (fun ⟨h1, h2⟩ ↦ ⟨φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2⟩)⟩
    obtain ⟨hin, hout⟩ := h hcol' ⟨c, hc'⟩ hno'
    exact ⟨(himg_in u v).mp hin, hout.imp (himg_out u v).mp (himg_out v u).mp⟩
  · intro h u v hcol ⟨c, huc, hvc⟩ hno
    have hcol' : (φ u ∈ φ '' U ∧ φ v ∈ φ '' U) ∨ (φ u ∈ φ '' W ∧ φ v ∈ φ '' W) := by
      simpa only [φ.injective.mem_set_image] using hcol
    have hc' : φ c ∈ E.outNeighborSet (φ u) ∩ E.outNeighborSet (φ v) :=
      ⟨mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mpr (mem_outNeighborSet_iff.mp huc)),
        mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mpr (mem_outNeighborSet_iff.mp hvc))⟩
    have hno' : ¬ ∃ z : V', (E.Adj (φ u) z ∧ E.Adj z (φ v)) ∨ (E.Adj (φ v) z ∧ E.Adj z (φ u)) := by
      rintro ⟨z, hz⟩; obtain ⟨w, rfl⟩ := φ.surjective z
      exact hno ⟨w, hz.imp (fun ⟨h1, h2⟩ ↦ ⟨φ.map_rel_iff.mp h1, φ.map_rel_iff.mp h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨φ.map_rel_iff.mp h1, φ.map_rel_iff.mp h2⟩)⟩
    obtain ⟨hin, hout⟩ := h hcol' ⟨φ c, hc'⟩ hno'
    exact ⟨(himg_in u v).mpr hin, hout.imp (himg_out u v).mpr (himg_out v u).mpr⟩

end Axioms

/-! ### 2. Quasi Best Match Graphs (`IsQBMG`, `IsTwoQBMG`) and Lemma 2.2 -/

section TwoQBMG
variable {V : Type*}

/-- A digraph `D` is a quasi best match graph (`IsQBMG`) if it is loopless and satisfies `(N1)`,
`(N2)`, and `(N3)`. -/
def IsQBMG (D : Digraph V) : Prop := D.IsLoopless ∧ HasN1 D ∧ HasN2 D ∧ HasN3 D
lemma isQBMG_def (D : Digraph V) :
    IsQBMG D = (D.IsLoopless ∧ HasN1 D ∧ HasN2 D ∧ HasN3 D) := rfl
@[grind =] theorem isQBMG_iff {D : Digraph V} :
    IsQBMG D ↔ D.IsLoopless ∧ HasN1 D ∧ HasN2 D ∧ HasN3 D := .rfl

theorem IsQBMG.isLoopless {D : Digraph V} (h : IsQBMG D) : D.IsLoopless := h.1
theorem IsQBMG.hasN1 {D : Digraph V} (h : IsQBMG D) : HasN1 D := h.2.1
theorem IsQBMG.hasN2 {D : Digraph V} (h : IsQBMG D) : HasN2 D := h.2.2.1
theorem IsQBMG.hasN3 {D : Digraph V} (h : IsQBMG D) : HasN3 D := h.2.2.2
/-- Induced subdigraphs of a `qBMG` are `qBMG`s. -/
theorem IsQBMG.induce {D : Digraph V} (h : IsQBMG D) (S : Set V) : IsQBMG (D.induce S) :=
  ⟨h.isLoopless.induce S, h.hasN1.induce S, h.hasN2.induce S, h.hasN3.induce S⟩
/-- Digraph isomorphisms preserve and reflect `IsQBMG`. -/
theorem isQBMG_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'} (φ : D.Iso E) :
    IsQBMG D ↔ IsQBMG E := by
  rw [isQBMG_iff, isQBMG_iff, φ.isLoopless_iff, hasN1_iff_of_iso φ, hasN2_iff_of_iso φ,
    hasN3_iff_of_iso φ]

/-- A digraph `D` is a 2-colored quasi best match graph (`IsTwoQBMG`) with parts `(U, W)` if
`D.IsBipartiteWith U W` and `IsQBMG D`. -/
def IsTwoQBMG (D : Digraph V) (U W : Set V) : Prop := D.IsBipartiteWith U W ∧ IsQBMG D
lemma isTwoQBMG_def (D : Digraph V) (U W : Set V) :
    IsTwoQBMG D U W = (D.IsBipartiteWith U W ∧ IsQBMG D) := rfl
@[grind =] theorem isTwoQBMG_iff {D : Digraph V} {U W : Set V} :
    IsTwoQBMG D U W ↔ D.IsBipartiteWith U W ∧ IsQBMG D := .rfl

namespace IsTwoQBMG
variable {D : Digraph V} {U W : Set V}

theorem symm (h : IsTwoQBMG D U W) : IsTwoQBMG D W U := ⟨h.1.symm, h.2⟩
theorem isBipartiteWith (h : IsTwoQBMG D U W) : D.IsBipartiteWith U W := h.1
theorem isQBMG (h : IsTwoQBMG D U W) : IsQBMG D := h.2
theorem isLoopless (h : IsTwoQBMG D U W) : D.IsLoopless := h.2.isLoopless
theorem hasN1 (h : IsTwoQBMG D U W) : HasN1 D := h.2.hasN1
theorem hasN2 (h : IsTwoQBMG D U W) : HasN2 D := h.2.hasN2
theorem hasN3 (h : IsTwoQBMG D U W) : HasN3 D := h.2.hasN3
/-- Hereditary property: every induced subdigraph of a 2-qBMG is a 2-qBMG with preimage parts. -/
theorem induce (h : IsTwoQBMG D U W) (S : Set V) :
    IsTwoQBMG (D.induce S) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' W) :=
  ⟨h.1.induce S, h.2.induce S⟩

end IsTwoQBMG

theorem isTwoQBMG_comm {D : Digraph V} {U W : Set V} : IsTwoQBMG D U W ↔ IsTwoQBMG D W U :=
  ⟨IsTwoQBMG.symm, IsTwoQBMG.symm⟩
/-- Digraph isomorphisms preserve and reflect `IsTwoQBMG` via image parts. -/
theorem isTwoQBMG_iff_of_iso {V' : Type*} {D : Digraph V} {E : Digraph V'}
    (φ : D.Iso E) {U W : Set V} : IsTwoQBMG D U W ↔ IsTwoQBMG E (φ '' U) (φ '' W) := by
  rw [isTwoQBMG_iff, isTwoQBMG_iff, φ.isBipartiteWith_iff, isQBMG_iff_of_iso φ]

/-- Every 2-qBMG satisfies `(N3*)` (`Lemma 2.2` forward direction). -/
theorem IsTwoQBMG.hasN3Star {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W) :
    HasN3Star D U W := by
  intro u v _ ⟨c, huc, hvc⟩ hno
  refine ⟨Set.ext fun x ↦ ⟨fun hxu ↦ ?_, fun hxv ↦ ?_⟩, h.hasN3 ⟨c, huc, hvc⟩⟩
  · have hxu' : D.Adj x u := mem_inNeighborSet_iff.mp hxu
    rcases h.hasN1 hxu' (mem_outNeighborSet_iff.mp hvc) (mem_outNeighborSet_iff.mp huc) with
      hxv | hvx
    · exact mem_inNeighborSet_iff.mpr hxv
    · exact (hno ⟨x, .inr ⟨hvx, hxu'⟩⟩).elim
  · have hxv' : D.Adj x v := mem_inNeighborSet_iff.mp hxv
    rcases h.hasN1 hxv' (mem_outNeighborSet_iff.mp huc) (mem_outNeighborSet_iff.mp hvc) with
      hxu | hux
    · exact mem_inNeighborSet_iff.mpr hxu
    · exact (hno ⟨x, .inl ⟨hux, hxv'⟩⟩).elim

/-- A bipartite digraph `(D, U, W)` is a 2-qBMG if and only if it satisfies `(N1)`, `(N2)`, and
`(N3*)`. -/
theorem isTwoQBMG_iff_hasN3Star {D : Digraph V} {U W : Set V} :
    IsTwoQBMG D U W ↔ D.IsBipartiteWith U W ∧ HasN1 D ∧ HasN2 D ∧ HasN3Star D U W := by
  refine ⟨fun h ↦ ⟨h.isBipartiteWith, h.hasN1, h.hasN2, h.hasN3Star⟩,
    fun ⟨hbip, hn1, hn2, hn3s⟩ ↦ ⟨hbip, hbip.isLoopless, hn1, hn2, fun u v ⟨c, huc, hvc⟩ ↦ ?_⟩⟩
  have huc' : D.Adj u c := mem_outNeighborSet_iff.mp huc
  have hvc' : D.Adj v c := mem_outNeighborSet_iff.mp hvc
  have hcol : (u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W) := by
    rcases hbip.mem_or_mem c with hcU | hcW
    · exact .inr ⟨hbip.mem_right_of_adj_left' huc' hcU, hbip.mem_right_of_adj_left' hvc' hcU⟩
    · exact .inl ⟨hbip.mem_left_of_adj_right' huc' hcW, hbip.mem_left_of_adj_right' hvc' hcW⟩
  by_cases hpath : ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u)
  · rcases hpath with ⟨w, ⟨huw, hwv⟩ | ⟨hvw, hwu⟩⟩
    · exact .inr fun y hy ↦ mem_outNeighborSet_iff.mpr
        (hn2 huw hwv (mem_outNeighborSet_iff.mp hy))
    · exact .inl fun y hy ↦ mem_outNeighborSet_iff.mpr
        (hn2 hvw hwu (mem_outNeighborSet_iff.mp hy))
  · exact (hn3s hcol ⟨c, huc, hvc⟩ hpath).2

end TwoQBMG

/-! ### 3. Triviality Regimes -/

section Triviality
variable {V : Type*}

/-- `D` is `(N1)`-trivial if it contains no quadruple `(u, v, w, t)` with `u → t`, `v → w`, and
`t → w`. -/
def IsN1Trivial (D : Digraph V) : Prop := ¬ ∃ u v w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w
lemma isN1Trivial_def (D : Digraph V) :
    IsN1Trivial D = ¬ ∃ u v w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w := rfl
@[grind =] theorem isN1Trivial_iff {D : Digraph V} :
    IsN1Trivial D ↔ ¬ ∃ u v w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w := .rfl

/-- `D` is `(N2)`-trivial if it contains no 3-arc directed walk `u → v → w → t`. -/
def IsN2Trivial (D : Digraph V) : Prop := ¬ ∃ u v w t : V, D.Adj u v ∧ D.Adj v w ∧ D.Adj w t
lemma isN2Trivial_def (D : Digraph V) :
    IsN2Trivial D = ¬ ∃ u v w t : V, D.Adj u v ∧ D.Adj v w ∧ D.Adj w t := rfl
@[grind =] theorem isN2Trivial_iff {D : Digraph V} :
    IsN2Trivial D ↔ ¬ ∃ u v w t : V, D.Adj u v ∧ D.Adj v w ∧ D.Adj w t := .rfl

/-- `D` is `(N3)`-trivial if no two distinct vertices share a common out-neighbor. -/
def IsN3Trivial (D : Digraph V) : Prop := ¬ ∃ u v w : V, u ≠ v ∧ D.Adj u w ∧ D.Adj v w
lemma isN3Trivial_def (D : Digraph V) :
    IsN3Trivial D = ¬ ∃ u v w : V, u ≠ v ∧ D.Adj u w ∧ D.Adj v w := rfl
@[grind =] theorem isN3Trivial_iff {D : Digraph V} :
    IsN3Trivial D ↔ ¬ ∃ u v w : V, u ≠ v ∧ D.Adj u w ∧ D.Adj v w := .rfl

/-- `D` is `(N3*)`-trivial with respect to `(U, W)` if no two distinct same-color vertices with a
common out-neighbor lack a length-2 directed path between them. -/
def IsN3StarTrivial (D : Digraph V) (U W : Set V) : Prop :=
  ¬ ∃ u v w₀ : V, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) ∧ u ≠ v ∧
    D.Adj u w₀ ∧ D.Adj v w₀ ∧ ¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u)
lemma isN3StarTrivial_def (D : Digraph V) (U W : Set V) :
    IsN3StarTrivial D U W =
      ¬ ∃ u v w₀ : V, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) ∧ u ≠ v ∧
        D.Adj u w₀ ∧ D.Adj v w₀ ∧
        ¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u) := rfl
@[grind =] theorem isN3StarTrivial_iff {D : Digraph V} {U W : Set V} :
    IsN3StarTrivial D U W ↔
      ¬ ∃ u v w₀ : V, ((u ∈ U ∧ v ∈ U) ∨ (u ∈ W ∧ v ∈ W)) ∧ u ≠ v ∧
        D.Adj u w₀ ∧ D.Adj v w₀ ∧
        ¬ ∃ w : V, (D.Adj u w ∧ D.Adj w v) ∨ (D.Adj v w ∧ D.Adj w u) := .rfl
theorem IsN3StarTrivial.symm {D : Digraph V} {U W : Set V} (h : IsN3StarTrivial D U W) :
    IsN3StarTrivial D W U := fun ⟨u, v, w₀, hcol, hrest⟩ ↦ h ⟨u, v, w₀, hcol.symm, hrest⟩
theorem isN3StarTrivial_comm {D : Digraph V} {U W : Set V} :
    IsN3StarTrivial D U W ↔ IsN3StarTrivial D W U := ⟨IsN3StarTrivial.symm, IsN3StarTrivial.symm⟩

/-- A 2-qBMG `(D, U, W)` is proper if none of `(N1)`, `(N2)`, `(N3)` holds trivially. -/
def IsProperTwoQBMG (D : Digraph V) (U W : Set V) : Prop :=
  IsTwoQBMG D U W ∧ ¬ IsN1Trivial D ∧ ¬ IsN2Trivial D ∧ ¬ IsN3Trivial D
lemma isProperTwoQBMG_def (D : Digraph V) (U W : Set V) :
    IsProperTwoQBMG D U W =
      (IsTwoQBMG D U W ∧ ¬ IsN1Trivial D ∧ ¬ IsN2Trivial D ∧ ¬ IsN3Trivial D) := rfl
@[grind =] theorem isProperTwoQBMG_iff {D : Digraph V} {U W : Set V} :
    IsProperTwoQBMG D U W ↔
      IsTwoQBMG D U W ∧ ¬ IsN1Trivial D ∧ ¬ IsN2Trivial D ∧ ¬ IsN3Trivial D :=
  .rfl
theorem IsProperTwoQBMG.symm {D : Digraph V} {U W : Set V} (h : IsProperTwoQBMG D U W) :
    IsProperTwoQBMG D W U := ⟨h.1.symm, h.2⟩
theorem isProperTwoQBMG_comm {D : Digraph V} {U W : Set V} :
    IsProperTwoQBMG D U W ↔ IsProperTwoQBMG D W U :=
  ⟨IsProperTwoQBMG.symm, IsProperTwoQBMG.symm⟩

/-- A digraph `D` is `(N)`-trivial if `(N1)`, `(N2)`, and `(N3)` all hold trivially. -/
def IsNTrivial (D : Digraph V) : Prop := IsN1Trivial D ∧ IsN2Trivial D ∧ IsN3Trivial D
lemma isNTrivial_def (D : Digraph V) :
    IsNTrivial D = (IsN1Trivial D ∧ IsN2Trivial D ∧ IsN3Trivial D) := rfl
@[grind =] theorem isNTrivial_iff {D : Digraph V} :
    IsNTrivial D ↔ IsN1Trivial D ∧ IsN2Trivial D ∧ IsN3Trivial D := .rfl

theorem IsN1Trivial.hasN1 {D : Digraph V} (h : IsN1Trivial D) : HasN1 D :=
  fun u v w t hut hvw htw ↦ (h ⟨u, v, w, t, hut, hvw, htw⟩).elim
theorem IsN2Trivial.hasN2 {D : Digraph V} (h : IsN2Trivial D) : HasN2 D :=
  fun u v w t huv hvw hwt ↦ (h ⟨u, v, w, t, huv, hvw, hwt⟩).elim
theorem IsN3Trivial.hasN3 {D : Digraph V} (h : IsN3Trivial D) : HasN3 D := by
  intro u v ⟨w, huw, hvw⟩
  rcases eq_or_ne u v with rfl | hne
  · exact .inl Set.Subset.rfl
  · exact (h ⟨u, v, w, hne, mem_outNeighborSet_iff.mp huw, mem_outNeighborSet_iff.mp hvw⟩).elim
theorem IsN1Trivial.isLoopless {D : Digraph V} (h : IsN1Trivial D) : D.IsLoopless :=
  fun v hv ↦ h ⟨v, v, v, v, hv, hv, hv⟩
theorem IsN2Trivial.isLoopless {D : Digraph V} (h : IsN2Trivial D) : D.IsLoopless :=
  fun v hv ↦ h ⟨v, v, v, v, hv, hv, hv⟩
theorem IsNTrivial.isLoopless {D : Digraph V} (h : IsNTrivial D) : D.IsLoopless := h.1.isLoopless

/-- Any `(N3)`-trivial digraph is also `(N3*)`-trivial. -/
theorem IsN3Trivial.isN3StarTrivial {D : Digraph V} (h : IsN3Trivial D) (U W : Set V) :
    IsN3StarTrivial D U W := fun ⟨u, v, w₀, _, hne, huw, hvw, _⟩ ↦ h ⟨u, v, w₀, hne, huw, hvw⟩
/-- Every `(N)`-trivial digraph is automatically a `qBMG` (including looplessness). -/
theorem IsNTrivial.isQBMG {D : Digraph V} (h : IsNTrivial D) : IsQBMG D :=
  ⟨h.isLoopless, h.1.hasN1, h.2.1.hasN2, h.2.2.hasN3⟩

/-- If a 2-qBMG is not `(N2)`-trivial, then it is not `(N1)`-trivial. -/
theorem IsTwoQBMG.not_isN1Trivial_of_not_isN2Trivial {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hn2 : ¬ IsN2Trivial D) : ¬ IsN1Trivial D := by
  intro hn1; rw [isN2Trivial_iff, not_not] at hn2
  obtain ⟨u, v, w, t, huv, hvw, hwt⟩ := hn2
  exact hn1 ⟨v, u, t, w, hvw, h.hasN2 huv hvw hwt, hwt⟩

/-- If an oriented 2-qBMG is not `(N2)`-trivial, then it is not `(N3)`-trivial. -/
theorem IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hor : D.IsOriented) (hn2 : ¬ IsN2Trivial D) : ¬ IsN3Trivial D := by
  intro hn3; rw [isN2Trivial_iff, not_not] at hn2
  obtain ⟨u, v, w, t, huv, hvw, hwt⟩ := hn2
  exact hn3 ⟨u, w, t, fun heq ↦ hor.not_adj_symm huv (heq ▸ hvw), h.hasN2 huv hvw hwt, hwt⟩

/-- Every oriented non-`(N2)`-trivial 2-qBMG is proper. -/
theorem IsTwoQBMG.isProperTwoQBMG_of_isOriented_of_not_isN2Trivial {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hor : D.IsOriented) (hn2 : ¬ IsN2Trivial D) :
    IsProperTwoQBMG D U W :=
  ⟨h, h.not_isN1Trivial_of_not_isN2Trivial hn2, hn2,
    h.not_isN3Trivial_of_isOriented_of_not_isN2Trivial hor hn2⟩

end Triviality

/-! ### 4. Acyclicity and Topological Ordering of Oriented 2-qBMGs -/

section AcyclicityAndOrdering
variable {V : Type*}

/-- Every oriented bipartite bi-transitive digraph is acyclic: a minimal positive closed
`ArrowWalk` cannot have length `1` (loopless), `2` (`IsOriented`), `3` (bipartite), and any
closed walk of length `≥ 4` is shortened by `(N2)`. -/
theorem isAcyclic_of_isBipartiteWith_of_hasN2_of_isOriented {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (hn2 : HasN2 D) (hor : D.IsOriented) : D.IsAcyclic := by
  rw [isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  suffices hlen : ∀ n : ℕ, 0 < n → ∀ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v),
      p.length = n → False by
    intro v p; by_contra hne; exact hlen p.length (Nat.pos_of_ne_zero hne) v p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hpos v p hp
    cases p with
    | nil => exact hpos.ne' hp.symm
    | @cons x₁ _ q e₁ =>
      cases q with
      | nil => exact hbip.isLoopless.not_adj_self v e₁.down
      | @cons x₂ _ r e₂ =>
        cases r with
        | nil => exact hor.not_adj_symm e₂.down e₁.down
        | @cons x₃ _ s e₃ =>
          cases s with
          | nil =>
            rcases hbip.mem_or_mem v with hvU | hvW
            · have hx₂W := hbip.mem_right_of_adj_left e₃.down hvU
              have hx₁U := hbip.mem_left_of_adj_right e₂.down hx₂W
              exact hbip.not_mem_right_of_mem_left hvU (hbip.mem_right_of_adj_left e₁.down hx₁U)
            · have hx₂U := hbip.mem_left_of_adj_right e₃.down hvW
              have hx₁W := hbip.mem_right_of_adj_left e₂.down hx₂U
              exact hbip.not_mem_left_of_mem_right hvW (hbip.mem_left_of_adj_right e₁.down hx₁W)
          | @cons x₄ _ t e₄ =>
            let p' : TauCeti.ArrowWalk D.AdjHom v v :=
              TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons t ⟨hn2 e₄.down e₃.down e₂.down⟩) e₁
            have hlen_p' : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ p' =
                @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ t + 2 := rfl
            have hlen_p : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ t + 4 = n := hp
            exact ih (@Quiver.Path.length V ⟨D.AdjHom⟩ _ _ t + 2) (by omega) (by omega) v p'
              hlen_p'

/-- Every oriented 2-qBMG is acyclic. -/
theorem IsTwoQBMG.isAcyclic_of_isOriented {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hor : D.IsOriented) : D.IsAcyclic :=
  isAcyclic_of_isBipartiteWith_of_hasN2_of_isOriented h.isBipartiteWith h.hasN2 hor

/-- Every oriented 2-qBMG on an arbitrary vertex type admits a strict topological linear order. -/
theorem IsTwoQBMG.exists_linearOrder_of_isOriented {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hor : D.IsOriented) :
    ∃ l : LinearOrder V, ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v :=
  isAcyclic_iff_exists_linearOrder.mp (h.isAcyclic_of_isOriented hor)

/-- Every finite oriented 2-qBMG admits a topological vertex numbering
`e : V ≃ Fin (Fintype.card V)`. -/
theorem IsTwoQBMG.exists_equiv_fin_of_isOriented [Fintype V] {D : Digraph V} {U W : Set V}
    (h : IsTwoQBMG D U W) (hor : D.IsOriented) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, D.Adj u v → e u < e v :=
  isAcyclic_iff_exists_equiv_fin.mp (h.isAcyclic_of_isOriented hor)

end AcyclicityAndOrdering

end Papers.arxiv_2502_18944
