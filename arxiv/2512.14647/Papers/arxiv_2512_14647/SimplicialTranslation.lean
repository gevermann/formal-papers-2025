module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14647.RelationalSemantics
public import Papers.arxiv_2512_14647.SimplicialValidity
import Mathlib.Tactic

/-!
# Simplicial Translation of Introspective Relational Models (`arXiv:2512.14647v2`)

Faithful formalization of the relational-to-simplicial model translations from Adam Bjorndahl and
Philip Sink, *"A Semantics for Belief in Simplicial Complexes"* (`arXiv:2512.14647v2`,
`AIML26Submission6.25.26.tex`), stated on `LowerSet (Set N)` and `SetRel W W` under standard Lean
axioms.

## Main declarations

* `RelNode`: perspective nodes $([w]_a, a)$ extracted from a relational frame.
* `RelationalFrame.relComplex`, `RelationalFrame.worldFacet`, `RelationalFrame.isUCF_relComplex`,
  `RelationalFrame.toSimplicialFrame`: the simplicial frame $(N_{\mathcal{N}}, V_{\mathcal{N}},
  S_{\mathcal{N}})$ of an introspective relational frame and Proposition 3.1 (Proposition 2, UCF;
  Section 3, line 380).
* `RelationalFrame.IsProper`, `RelationalModel.toSimplicialModel`,
  `RelationalModel.satisfies_toSimplicialModel_iff`: properness and the truth-preserving epistemic
  translation (Theorem 3.2, i.e. Theorem 1, Section 3, lines 405–477; moved
  into Section 3 in v2).
* `RelationalBeliefFrame.relBeliefComplex`, `RelationalBeliefModel.toSimplicialBeliefModel`,
  `RelationalBeliefModel.isPerspectiveSerial_toSimplicialBeliefModel`,
  `RelationalBeliefModel.isNodeCovering_toSimplicialBeliefModel`,
  `RelationalBeliefModel.satisfies_toSimplicialBeliefModel_iff`: belief subcomplexes
  $S_{\mathcal{N}, a}$, the v2 node-covering condition (Section 5, lines 960–962), and the
  truth-preserving doxastic translation (Lemma 5.2, Section 5, lines 979–1029).
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped SetRel

/-! ### Perspective Nodes of a Relational Frame -/

/-- The node type $N_{\mathcal{N}} = \{([w]_a, a) \mid w \in W, a \in Ag\}$ of the simplicial
frame associated to a relational frame `F`. -/
def RelNode {Ag W : Type*} (F : RelationalFrame Ag W) : Type _ :=
  {p : Set W × Ag // ∃ w : W, p.1 = F.equivClass p.2 w}

namespace RelNode

variable {Ag W : Type*}

/-- Constructor building the node $([w]_a, a) \in N_{\mathcal{N}}$ from $w \in W$ and
$a \in Ag$. -/
def mkNode (F : RelationalFrame Ag W) (w : W) (a : Ag) : RelNode F :=
  ⟨(F.equivClass a w, a), ⟨w, rfl⟩⟩
/-- The coloring function $V_{\mathcal{N}} : N_{\mathcal{N}} \to Ag$ mapping $([w]_a, a)$ to
$a$. -/
def color {F : RelationalFrame Ag W} (n : RelNode F) : Ag := n.1.2
/-- First-coordinate projection $e : N_{\mathcal{N}} \to 2^W$ mapping $([w]_a, a)$ to $[w]_a$. -/
def equivSet {F : RelationalFrame Ag W} (n : RelNode F) : Set W := n.1.1

/-- The color of `mkNode F w a` is `a`. -/
@[simp, grind =]
theorem color_mkNode (F : RelationalFrame Ag W) (w : W) (a : Ag) : (mkNode F w a).color = a := rfl
/-- The equivalence class of `mkNode F w a` is `F.equivClass a w`. -/
@[simp, grind =]
theorem equivSet_mkNode (F : RelationalFrame Ag W) (w : W) (a : Ag) :
    (mkNode F w a).equivSet = F.equivClass a w := rfl
/-- Two nodes in `RelNode F` are equal iff they have the same equivalence set and color. -/
theorem ext_iff {F : RelationalFrame Ag W} {n₁ n₂ : RelNode F} :
    n₁ = n₂ ↔ n₁.equivSet = n₂.equivSet ∧ n₁.color = n₂.color :=
  Subtype.ext_iff.trans Prod.ext_iff
/-- Every node $n \in N_{\mathcal{N}}$ has the form `mkNode F w n.color` for some $w \in W$. -/
theorem exists_eq_mkNode {F : RelationalFrame Ag W} (n : RelNode F) :
    ∃ w : W, n = mkNode F w n.color :=
  let ⟨w, hw⟩ := n.2; ⟨w, ext_iff.2 ⟨hw, rfl⟩⟩
/-- In an introspective relational frame, if $w \in e(n)$, then $n = ([w]_{V(n)}, V(n))$. -/
theorem eq_mkNode_of_mem_equivSet {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {n : RelNode F} {w : W} (hw : w ∈ n.equivSet) : n = mkNode F w n.color := by
  obtain ⟨w₀, hw₀⟩ := n.2
  have hmem : w ∈ F.equivClass n.color w₀ := hw₀ ▸ hw
  exact ext_iff.2 ⟨hw₀.trans ((F.equivClass_eq_iff hF).2 (F.mem_equivClass_iff.1 hmem)), rfl⟩
/-- In an introspective frame, $([w]_a, a) = ([w']_{a'}, a') \iff a = a' \land w \sim[R_a] w'$. -/
theorem mkNode_eq_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective) {w w' : W} {a a' : Ag} :
    mkNode F w a = mkNode F w' a' ↔ a = a' ∧ w ~[F.rel a] w' := by
  rw [ext_iff]; simp only [equivSet_mkNode, color_mkNode]
  exact ⟨fun ⟨hSet, hCol⟩ => ⟨hCol, (F.equivClass_eq_iff hF).1 (hCol ▸ hSet)⟩,
    fun ⟨hCol, hRel⟩ => ⟨hCol ▸ (F.equivClass_eq_iff hF).2 hRel, hCol⟩⟩
/-- In an introspective relational frame, $([w]_a, a) = ([w']_a, a) \iff w \sim[R_a] w'$. -/
theorem mkNode_same_color_eq_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {w w' : W} {a : Ag} : mkNode F w a = mkNode F w' a ↔ w ~[F.rel a] w' := by
  simp [mkNode_eq_iff hF]

end RelNode

/-! ### Section 3: Simplicial Frame and Proposition 3.1 (Proposition 2, UCF; v2 line 380) -/

namespace RelationalFrame

variable {Ag W : Type*}

/-- The simplicial complex $S_{\mathcal{N}} = \{X \subseteq N_{\mathcal{N}} \mid
\bigcap_{n \in X} e(n) \neq \emptyset\}$ associated to a relational frame `F`. -/
def relComplex (F : RelationalFrame Ag W) : LowerSet (Set (RelNode F)) :=
  ⟨{X : Set (RelNode F) | (⋂ n ∈ X, n.equivSet).Nonempty},
    fun _ _ hYX ⟨w, hw⟩ =>
      ⟨w, Set.mem_iInter₂.2 fun n hnY => Set.mem_iInter₂.1 hw n (hYX hnY)⟩⟩
/-- Definitional expansion of `RelationalFrame.relComplex`. -/
theorem relComplex_def (F : RelationalFrame Ag W) :
    F.relComplex =
      ⟨{X : Set (RelNode F) | (⋂ n ∈ X, n.equivSet).Nonempty},
        fun _ _ hYX ⟨w, hw⟩ =>
          ⟨w, Set.mem_iInter₂.2 fun n hnY => Set.mem_iInter₂.1 hw n (hYX hnY)⟩⟩ := rfl
/-- Membership in $S_{\mathcal{N}}$ unfolds to nonemptiness of $\bigcap_{n \in X} e(n)$. -/
@[simp, grind =]
theorem mem_relComplex_iff (F : RelationalFrame Ag W) {X : Set (RelNode F)} :
    X ∈ F.relComplex ↔ (⋂ n ∈ X, n.equivSet).Nonempty := Iff.rfl

/-- The world-to-facet map $f : W \to 2^{N_{\mathcal{N}}}$ defined by
$f(w) = \{([w]_a, a) \mid a \in Ag\}$. -/
def worldFacet (F : RelationalFrame Ag W) (w : W) : Set (RelNode F) :=
  {n : RelNode F | ∃ a : Ag, n = RelNode.mkNode F w a}
/-- Definitional expansion of `RelationalFrame.worldFacet`. -/
theorem worldFacet_def (F : RelationalFrame Ag W) (w : W) :
    F.worldFacet w = {n : RelNode F | ∃ a : Ag, n = RelNode.mkNode F w a} := rfl
/-- A node $n$ belongs to $f(w)$ iff $n = ([w]_a, a)$ for some agent $a \in Ag$. -/
@[simp, grind =]
theorem mem_worldFacet_iff (F : RelationalFrame Ag W) {w : W} {n : RelNode F} :
    n ∈ F.worldFacet w ↔ ∃ a : Ag, n = RelNode.mkNode F w a := Iff.rfl
/-- For every world $w$ and agent $a$, $([w]_a, a) \in f(w)$. -/
theorem mkNode_mem_worldFacet (F : RelationalFrame Ag W) (w : W) (a : Ag) :
    RelNode.mkNode F w a ∈ F.worldFacet w := ⟨a, rfl⟩

/-- In an introspective relational frame, $w \in \bigcap_{n \in f(w)} e(n)$. -/
theorem self_mem_iInter_worldFacet {F : RelationalFrame Ag W} (hF : F.IsIntrospective) (w : W) :
    w ∈ ⋂ n ∈ F.worldFacet w, n.equivSet := by
  rw [Set.mem_iInter₂]; rintro n hn; obtain ⟨a, rfl⟩ := F.mem_worldFacet_iff.1 hn
  exact F.self_mem_equivClass hF a w
/-- In an introspective relational frame, $f(w) \in S_{\mathcal{N}}$ for every world $w \in W$. -/
theorem worldFacet_mem_relComplex {F : RelationalFrame Ag W} (hF : F.IsIntrospective) (w : W) :
    F.worldFacet w ∈ F.relComplex :=
  F.mem_relComplex_iff.2 ⟨w, F.self_mem_iInter_worldFacet hF w⟩
/-- In an introspective relational frame, if $w \in \bigcap_{n \in X} e(n)$, then
$X \subseteq f(w)$. -/
theorem subset_worldFacet_of_mem_inter {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {X : Set (RelNode F)} {w : W} (hw : w ∈ ⋂ n ∈ X, n.equivSet) : X ⊆ F.worldFacet w :=
  fun n hnX => F.mem_worldFacet_iff.2
    ⟨n.color, RelNode.eq_mkNode_of_mem_equivSet hF (Set.mem_iInter₂.1 hw n hnX)⟩
/-- In an introspective relational frame, if $X \in S_{\mathcal{N}}$ and $f(w) \subseteq X$,
then $f(w) = X$. -/
theorem worldFacet_eq_of_subset_of_mem_relComplex {F : RelationalFrame Ag W}
    (hF : F.IsIntrospective) {w : W} {X : Set (RelNode F)}
    (hX : X ∈ F.relComplex) (hSub : F.worldFacet w ⊆ X) : F.worldFacet w = X := by
  obtain ⟨u, hu⟩ := F.mem_relComplex_iff.1 hX
  have hX_sub_u : X ⊆ F.worldFacet u := F.subset_worldFacet_of_mem_inter hF hu
  refine Set.Subset.antisymm hSub (fun n hnX => ?_)
  obtain ⟨a, rfl⟩ := F.mem_worldFacet_iff.1 (hX_sub_u hnX)
  have hw_in_u : u ∈ F.equivClass a w :=
    Set.mem_iInter₂.1 hu (RelNode.mkNode F w a) (hSub (F.mkNode_mem_worldFacet w a))
  exact F.mem_worldFacet_iff.2
    ⟨a, (RelNode.mkNode_same_color_eq_iff hF).2 (hF.symm (F.mem_equivClass_iff.1 hw_in_u))⟩
/-- In an introspective relational frame, $f(w)$ is a facet of $S_{\mathcal{N}}$ for every $w$. -/
theorem worldFacet_mem_facets {F : RelationalFrame Ag W} (hF : F.IsIntrospective) (w : W) :
    F.worldFacet w ∈ F.relComplex.facets :=
  LowerSet.mem_facets_iff.2 (LowerSet.isFacet_iff_eq.2
    ⟨F.worldFacet_mem_relComplex hF w,
      fun _ hY hSub => (F.worldFacet_eq_of_subset_of_mem_relComplex hF hY hSub).symm⟩)
/-- In an introspective relational frame, $\mathcal{F}(S_{\mathcal{N}}) = \{f(w) \mid w \in W\}$,
so $f : W \to \mathcal{F}(S_{\mathcal{N}})$ is surjective. -/
theorem mem_facets_relComplex_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {X : Set (RelNode F)} : X ∈ F.relComplex.facets ↔ ∃ w : W, F.worldFacet w = X := by
  rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff_eq]
  refine ⟨fun ⟨hX, hMax⟩ => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := F.mem_relComplex_iff.1 hX
    exact ⟨w, hMax (F.worldFacet_mem_relComplex hF w) (F.subset_worldFacet_of_mem_inter hF hw)⟩
  · rintro ⟨w, rfl⟩
    exact LowerSet.isFacet_iff_eq.1 (LowerSet.mem_facets_iff.1 (F.worldFacet_mem_facets hF w))
/-- In an introspective relational frame, $S_{\mathcal{N}}$ is facet-generated. -/
theorem isFacetGenerated_relComplex {F : RelationalFrame Ag W} (hF : F.IsIntrospective) :
    IsFacetGenerated F.relComplex := by
  rw [isFacetGenerated_iff]; intro X hX; obtain ⟨w, hw⟩ := F.mem_relComplex_iff.1 hX
  exact ⟨F.worldFacet w, F.worldFacet_mem_facets hF w, F.subset_worldFacet_of_mem_inter hF hw⟩
/-- For any world $w$ and agent $a$, `mkNode F w a` is the unique $a$-colored node in $f(w)$. -/
theorem existsUnique_mem_worldFacet_color (F : RelationalFrame Ag W) (w : W) (a : Ag) :
    ∃! n : RelNode F, n ∈ F.worldFacet w ∧ n.color = a := by
  refine ⟨RelNode.mkNode F w a, ⟨F.mkNode_mem_worldFacet w a, rfl⟩, ?_⟩
  rintro n ⟨hn, hcol⟩; obtain ⟨a', rfl⟩ := F.mem_worldFacet_iff.1 hn
  rw [RelNode.color_mkNode] at hcol; subst hcol; rfl
/-- The simplicial frame $(N_{\mathcal{N}}, V_{\mathcal{N}}, S_{\mathcal{N}})$ associated to an
introspective relational frame satisfies the Uniquely Colored Facets (UCF) condition. -/
theorem isUCF_relComplex {F : RelationalFrame Ag W} (hF : F.IsIntrospective) :
    IsUCF RelNode.color F.relComplex := by
  rw [isUCF_iff]; intro X hX a
  obtain ⟨w, rfl⟩ := (F.mem_facets_relComplex_iff hF).1 hX
  exact F.existsUnique_mem_worldFacet_color w a
/-- The simplicial frame $(N_{\mathcal{N}}, V_{\mathcal{N}}, S_{\mathcal{N}})$ associated to an
introspective relational frame. -/
def toSimplicialFrame (F : RelationalFrame Ag W) (hF : F.IsIntrospective) :
    SimplicialFrame Ag (RelNode F) where
  color := RelNode.color
  complex := F.relComplex
  isUCF := F.isUCF_relComplex hF
/-- The coloring of `F.toSimplicialFrame hF` is `RelNode.color`. -/
@[simp, grind =]
theorem toSimplicialFrame_color (F : RelationalFrame Ag W) (hF : F.IsIntrospective) :
    (F.toSimplicialFrame hF).color = RelNode.color := rfl
/-- The complex of `F.toSimplicialFrame hF` is `F.relComplex`. -/
@[simp, grind =]
theorem toSimplicialFrame_complex (F : RelationalFrame Ag W) (hF : F.IsIntrospective) :
    (F.toSimplicialFrame hF).complex = F.relComplex := rfl

/-- The $a$-projection $\pi_a(f(w))$ of a world facet $f(w)$ is $\{([w]_a, a)\}$. -/
theorem proj_worldFacet (F : RelationalFrame Ag W) (w : W) (a : Ag) :
    proj RelNode.color a (F.worldFacet w) = {RelNode.mkNode F w a} := by
  ext n; simp only [mem_proj_iff, mem_worldFacet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h => h ▸ ⟨RelNode.color_mkNode F w a, a, rfl⟩⟩
  rintro ⟨hCol, a', rfl⟩; rw [RelNode.color_mkNode] at hCol; subst hCol; rfl
/-- In an introspective relational frame, $\pi_a(f(w)) = \pi_a(f(w')) \iff w \sim[R_a] w'$. -/
theorem proj_worldFacet_eq_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    (w w' : W) (a : Ag) :
    proj RelNode.color a (F.worldFacet w) = proj RelNode.color a (F.worldFacet w') ↔
      w ~[F.rel a] w' := by
  rw [F.proj_worldFacet w a, F.proj_worldFacet w' a, Set.singleton_eq_singleton_iff,
    RelNode.mkNode_same_color_eq_iff hF]
/-- In an introspective relational frame, $f(w) = f(w') \iff \forall a \in Ag, [w]_a = [w']_a$. -/
theorem worldFacet_eq_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective) (w w' : W) :
    F.worldFacet w = F.worldFacet w' ↔ ∀ a : Ag, F.equivClass a w = F.equivClass a w' := by
  refine ⟨fun hEq a => ?_, fun hAll => Set.ext fun n => ?_⟩
  · have hProj : proj RelNode.color a (F.worldFacet w) =
        proj RelNode.color a (F.worldFacet w') := by rw [hEq]
    exact (F.equivClass_eq_iff hF).2 ((F.proj_worldFacet_eq_iff hF w w' a).1 hProj)
  · simp only [mem_worldFacet_iff]; refine exists_congr fun a => ?_
    rw [RelNode.ext_iff, RelNode.ext_iff]
    simp only [RelNode.equivSet_mkNode, RelNode.color_mkNode, hAll a]
/-- In an introspective relational frame, $f(w) = f(w') \iff \forall a \in Ag, w \sim[R_a] w'$. -/
theorem worldFacet_eq_iff_forall_rel {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    (w w' : W) : F.worldFacet w = F.worldFacet w' ↔ ∀ a : Ag, w ~[F.rel a] w' := by
  rw [F.worldFacet_eq_iff hF]; exact forall_congr' fun _ => F.equivClass_eq_iff hF

/-! ### Section 3: Proper Models & Theorem 3.2 (Theorem 1, v2 405–477) -/

/-- A relational frame is proper if worlds related under $R_a$ for all agents $a \in Ag$ are
equal. For introspective frames, this is equivalent to
$\left|\bigcap_{a \in Ag} [w]_a\right| = 1$. -/
def IsProper (F : RelationalFrame Ag W) : Prop :=
  ∀ ⦃w w' : W⦄, (∀ a : Ag, w ~[F.rel a] w') → w = w'
/-- Definitional expansion of `RelationalFrame.IsProper`. -/
theorem isProper_def (F : RelationalFrame Ag W) :
    F.IsProper = (∀ ⦃w w' : W⦄, (∀ a : Ag, w ~[F.rel a] w') → w = w') := rfl
/-- Characterization of `RelationalFrame.IsProper`. -/
@[simp, grind =]
theorem isProper_iff (F : RelationalFrame Ag W) :
    F.IsProper ↔ ∀ ⦃w w' : W⦄, (∀ a : Ag, w ~[F.rel a] w') → w = w' := Iff.rfl

/-- In an introspective relational frame, properness is equivalent to
$\bigcap_{a \in Ag} [w]_a = \{w\}$ for all $w \in W$. -/
theorem isProper_iff_iInter_equivClass_eq_singleton {F : RelationalFrame Ag W}
    (hF : F.IsIntrospective) : F.IsProper ↔ ∀ w : W, (⋂ a : Ag, F.equivClass a w) = {w} := by
  refine ⟨fun hProp w => Set.ext fun w' => ?_, fun hSing w w' hRel => ?_⟩
  · simp only [Set.mem_iInter, mem_equivClass_iff, Set.mem_singleton_iff]
    exact ⟨fun h => (hProp h).symm, fun h => h ▸ fun a => hF.refl a w'⟩
  · have hw' : w' ∈ ⋂ a : Ag, F.equivClass a w :=
      Set.mem_iInter.2 fun a => F.mem_equivClass_iff.2 (hRel a)
    rw [hSing w, Set.mem_singleton_iff] at hw'; exact hw'.symm
/-- In an introspective relational frame, properness is equivalent to
$\left|\bigcap_{a \in Ag} [w]_a\right| = 1$ for all $w \in W$. -/
theorem isProper_iff_ncard_iInter_equivClass_eq_one {F : RelationalFrame Ag W}
    (hF : F.IsIntrospective) :
    F.IsProper ↔ ∀ w : W, (⋂ a : Ag, F.equivClass a w).ncard = 1 := by
  rw [F.isProper_iff_iInter_equivClass_eq_singleton hF]
  refine forall_congr' fun w => ?_; rw [Set.ncard_eq_one]
  refine ⟨fun hEq => ⟨w, hEq⟩, ?_⟩; rintro ⟨u, hu⟩
  have hw : w ∈ ⋂ a : Ag, F.equivClass a w :=
    Set.mem_iInter.2 fun a => F.self_mem_equivClass hF a w
  have hwu : w = u := by rwa [hu, Set.mem_singleton_iff] at hw
  rwa [← hwu] at hu
/-- In an introspective relational frame, $f : W \to 2^{N_{\mathcal{N}}}$ is injective iff the
frame is proper. -/
theorem injective_worldFacet_iff_isProper {F : RelationalFrame Ag W} (hF : F.IsIntrospective) :
    Function.Injective F.worldFacet ↔ F.IsProper := by
  simp only [Function.Injective, F.worldFacet_eq_iff_forall_rel hF, isProper_iff]
/-- In a proper introspective relational frame, the world-to-facet map $f$ is injective. -/
theorem IsProper.injective_worldFacet {F : RelationalFrame Ag W}
    (hF : F.IsIntrospective) (hProp : F.IsProper) : Function.Injective F.worldFacet :=
  (F.injective_worldFacet_iff_isProper hF).2 hProp

end RelationalFrame

namespace RelationalModel

variable {Ag P W : Type*}

/-- The simplicial model $\mathcal{M}_{\mathcal{N}} = (N_{\mathcal{N}}, V_{\mathcal{N}},
S_{\mathcal{N}}, L_{\mathcal{N}})$ of an introspective relational model $\mathcal{N}$, with
valuation $L_{\mathcal{N}}(P) = f[v(P)]$. -/
def toSimplicialModel (N : RelationalModel Ag P W) (hN : N.IsIntrospective) :
    SimplicialModel Ag P (RelNode N.toRelationalFrame) where
  toSimplicialFrame := N.toRelationalFrame.toSimplicialFrame hN
  val p := N.worldFacet '' N.val p
/-- The coloring of `N.toSimplicialModel hN` is `RelNode.color`. -/
@[simp, grind =]
theorem toSimplicialModel_color (N : RelationalModel Ag P W) (hN : N.IsIntrospective) :
    (N.toSimplicialModel hN).color = RelNode.color := rfl
/-- The complex of `N.toSimplicialModel hN` is `N.relComplex`. -/
@[simp, grind =]
theorem toSimplicialModel_complex (N : RelationalModel Ag P W) (hN : N.IsIntrospective) :
    (N.toSimplicialModel hN).complex = N.relComplex := rfl
/-- The valuation of `N.toSimplicialModel hN` at atom `p` is `N.worldFacet '' N.val p`. -/
@[simp, grind =]
theorem toSimplicialModel_val (N : RelationalModel Ag P W) (hN : N.IsIntrospective) (p : P) :
    (N.toSimplicialModel hN).val p = N.worldFacet '' N.val p := rfl

/-- In a proper introspective relational model $\mathcal{N}$, $f(w) \in L_{\mathcal{N}}(P) \iff
w \in v(P)$. -/
theorem worldFacet_mem_toSimplicialModel_val_iff (N : RelationalModel Ag P W)
    (hN : N.IsIntrospective) (hProp : N.IsProper) (p : P) (w : W) :
    N.worldFacet w ∈ (N.toSimplicialModel hN).val p ↔ w ∈ N.val p :=
  (hProp.injective_worldFacet hN).mem_set_image

/-- Truth-preserving translation from a proper introspective relational model $\mathcal{N}$ to
its associated simplicial model $\mathcal{M}_{\mathcal{N}}$ for all
$\varphi \in \mathcal{L}_K(Ag)$. -/
theorem satisfies_toSimplicialModel_iff (N : RelationalModel Ag P W)
    (hN : N.IsIntrospective) (hProp : N.IsProper) (φ : EpistemicFormula Ag P) (w : W) :
    N.Satisfies w φ ↔ (N.toSimplicialModel hN).Satisfies (N.worldFacet w) φ := by
  induction φ generalizing w with
  | var p =>
    simp only [satisfies_var, SimplicialModel.satisfies_var,
      N.worldFacet_mem_toSimplicialModel_val_iff hN hProp]
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [satisfies_imp, SimplicialModel.satisfies_imp, ihφ w, ihψ w]
  | know a φ ih =>
    simp only [satisfies_know, SimplicialModel.satisfies_know, RelationalFrame.mem_succ_iff,
      SimplicialFrame.facets_def, SimplicialFrame.proj_def, toSimplicialModel_complex,
      toSimplicialModel_color]
    constructor
    · intro h Y hY hπ; obtain ⟨w', rfl⟩ := (N.mem_facets_relComplex_iff hN).1 hY
      rw [N.proj_worldFacet_eq_iff hN] at hπ; exact (ih w').1 (h w' (hN.symm hπ))
    · intro h w' hw'
      refine (ih w').2 (h (N.worldFacet w') (N.worldFacet_mem_facets hN w') ?_)
      exact (N.proj_worldFacet_eq_iff hN w' w a).2 (hN.symm hw')

/-- For a proper introspective relational model $\mathcal{N}$, validity of $\varphi \in
\mathcal{L}_K(Ag)$ in $\mathcal{N}$ is equivalent to validity in $\mathcal{M}_{\mathcal{N}}$. -/
theorem valid_toSimplicialModel_iff (N : RelationalModel Ag P W)
    (hN : N.IsIntrospective) (hProp : N.IsProper) (φ : EpistemicFormula Ag P) :
    N.Valid φ ↔ (N.toSimplicialModel hN).Valid φ := by
  simp only [valid_iff, SimplicialModel.valid_iff, SimplicialFrame.facets_def,
    toSimplicialModel_complex]
  refine ⟨fun hNVal Y hY => ?_, fun hMVal w => ?_⟩
  · obtain ⟨w, rfl⟩ := (N.mem_facets_relComplex_iff hN).1 hY
    exact (N.satisfies_toSimplicialModel_iff hN hProp φ w).1 (hNVal w)
  · exact (N.satisfies_toSimplicialModel_iff hN hProp φ w).2
      (hMVal (N.worldFacet w) (N.worldFacet_mem_facets hN w))

end RelationalModel

/-! ### Section 5: Belief Subcomplexes, Node Covering, and Lemma 5.2 (v2 lines 960–1029) -/

namespace RelationalBeliefFrame

variable {Ag W : Type*}

/-- The belief subcomplex $S_{\mathcal{N}, a} = \{X \subseteq N_{\mathcal{N}} \mid
\exists u \in W, u \sim[Q_a] u \land X \subseteq f(u)\}$ for agent $a \in Ag$. -/
def relBeliefComplex (F : RelationalBeliefFrame Ag W) (a : Ag) :
    LowerSet (Set (RelNode F.toRelationalFrame)) :=
  ⟨{X : Set (RelNode F.toRelationalFrame) | ∃ u : W, u ~[F.bel a] u ∧ X ⊆ F.worldFacet u},
    fun _ _ hYX ⟨u, hu, hXu⟩ => ⟨u, hu, Set.Subset.trans hYX hXu⟩⟩
/-- Definitional expansion of `RelationalBeliefFrame.relBeliefComplex`. -/
theorem relBeliefComplex_def (F : RelationalBeliefFrame Ag W) (a : Ag) :
    F.relBeliefComplex a =
      ⟨{X : Set (RelNode F.toRelationalFrame) | ∃ u : W, u ~[F.bel a] u ∧ X ⊆ F.worldFacet u},
        fun _ _ hYX ⟨u, hu, hXu⟩ => ⟨u, hu, Set.Subset.trans hYX hXu⟩⟩ := rfl
/-- Membership in $S_{\mathcal{N}, a}$ unfolds to containment in some $Q_a$-reflexive facet. -/
@[simp, grind =]
theorem mem_relBeliefComplex_iff (F : RelationalBeliefFrame Ag W) (a : Ag)
    {X : Set (RelNode F.toRelationalFrame)} :
    X ∈ F.relBeliefComplex a ↔ ∃ u : W, u ~[F.bel a] u ∧ X ⊆ F.worldFacet u := Iff.rfl

/-- For every agent $a$, $S_{\mathcal{N}, a} \le S_{\mathcal{N}}$. -/
theorem relBeliefComplex_le_relComplex (F : RelationalBeliefFrame Ag W) (a : Ag) :
    F.relBeliefComplex a ≤ F.relComplex :=
  fun _ ⟨u, _, hXu⟩ => F.relComplex.lower hXu (F.worldFacet_mem_relComplex F.isIntrospective u)
/-- If $u \sim[Q_a] u$, then $f(u)$ is a facet of $S_{\mathcal{N}, a}$. -/
theorem worldFacet_mem_facets_relBeliefComplex (F : RelationalBeliefFrame Ag W)
    {a : Ag} {u : W} (hu : u ~[F.bel a] u) : F.worldFacet u ∈ (F.relBeliefComplex a).facets := by
  rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff_eq]
  refine ⟨(F.mem_relBeliefComplex_iff a).2 ⟨u, hu, Set.Subset.rfl⟩, fun Y hY hSub => ?_⟩
  exact (F.worldFacet_eq_of_subset_of_mem_relComplex F.isIntrospective
    (F.relBeliefComplex_le_relComplex a hY) hSub).symm
/-- The facets of $S_{\mathcal{N}, a}$ are precisely $f(u)$ for worlds $u$ with
$u \sim[Q_a] u$. -/
theorem mem_facets_relBeliefComplex_iff (F : RelationalBeliefFrame Ag W) (a : Ag)
    {X : Set (RelNode F.toRelationalFrame)} :
    X ∈ (F.relBeliefComplex a).facets ↔ ∃ u : W, u ~[F.bel a] u ∧ F.worldFacet u = X := by
  rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff_eq]
  refine ⟨fun ⟨hX, hMax⟩ => ?_, fun ⟨u, hu, hEq⟩ => ?_⟩
  · obtain ⟨u, hu, hXu⟩ := (F.mem_relBeliefComplex_iff a).1 hX
    exact ⟨u, hu, hMax ((F.mem_relBeliefComplex_iff a).2 ⟨u, hu, Set.Subset.rfl⟩) hXu⟩
  · subst hEq; exact LowerSet.isFacet_iff_eq.1
      (LowerSet.mem_facets_iff.1 (F.worldFacet_mem_facets_relBeliefComplex hu))
/-- For every agent $a$, $\mathcal{F}(S_{\mathcal{N}, a})$ is nonempty. -/
theorem facets_relBeliefComplex_nonempty (F : RelationalBeliefFrame Ag W) (a : Ag) :
    (F.relBeliefComplex a).facets.Nonempty := by
  obtain ⟨u, hu⟩ := F.exists_bel_self a
  exact ⟨F.worldFacet u, F.worldFacet_mem_facets_relBeliefComplex hu⟩
/-- For every agent $a$, $S_{\mathcal{N}, a} \neq \bot$ as a simplicial complex. -/
theorem relBeliefComplex_ne_bot (F : RelationalBeliefFrame Ag W) (a : Ag) :
    F.relBeliefComplex a ≠ ⊥ := by
  rw [← LowerSet.empty_mem_iff_ne_bot, mem_relBeliefComplex_iff]
  obtain ⟨u, hu⟩ := F.exists_bel_self a; exact ⟨u, hu, Set.empty_subset _⟩
/-- For every agent $a$, $\mathcal{F}(S_{\mathcal{N}, a}) \subseteq
\mathcal{F}(S_{\mathcal{N}})$. -/
theorem facets_relBeliefComplex_subset_facets_relComplex (F : RelationalBeliefFrame Ag W)
    (a : Ag) : (F.relBeliefComplex a).facets ⊆ F.relComplex.facets := by
  intro X hX; obtain ⟨u, _, rfl⟩ := (F.mem_facets_relBeliefComplex_iff a).1 hX
  exact F.worldFacet_mem_facets F.isIntrospective u
/-- For every agent $a$, $S_{\mathcal{N}, a}$ satisfies the UCF condition. -/
theorem isUCF_relBeliefComplex (F : RelationalBeliefFrame Ag W) (a : Ag) :
    IsUCF RelNode.color (F.relBeliefComplex a) := by
  rw [isUCF_iff]; intro X hX b
  exact (isUCF_iff.1 (F.isUCF_relComplex F.isIntrospective))
    (F.facets_relBeliefComplex_subset_facets_relComplex a hX) b
/-- In a proper `RelationalBeliefFrame`, $f(u) \in \mathcal{F}(S_{\mathcal{N}, a}) \iff
u \sim[Q_a] u$. -/
theorem worldFacet_mem_facets_relBeliefComplex_iff (F : RelationalBeliefFrame Ag W)
    (hProp : F.IsProper) (a : Ag) (u : W) :
    F.worldFacet u ∈ (F.relBeliefComplex a).facets ↔ u ~[F.bel a] u := by
  rw [F.mem_facets_relBeliefComplex_iff a]; refine ⟨?_, fun hu => ⟨u, hu, rfl⟩⟩
  rintro ⟨_, hu', hEq⟩; rwa [← hProp.injective_worldFacet F.isIntrospective hEq]

end RelationalBeliefFrame

namespace RelationalBeliefModel

variable {Ag P W : Type*}

/-- The simplicial belief model $\mathcal{M}_{\mathcal{N}} = (N_{\mathcal{N}}, V_{\mathcal{N}},
S_{\mathcal{N}}, \{S_{\mathcal{N}, a}\}_{a \in Ag}, L_{\mathcal{N}})$ associated to a
`RelationalBeliefModel` $\mathcal{N}$. -/
def toSimplicialBeliefModel (N : RelationalBeliefModel Ag P W) :
    SimplicialBeliefModel Ag P (RelNode N.toRelationalFrame) where
  toSimplicialModel := N.toRelationalModel.toSimplicialModel N.isIntrospective
  beliefComplex := N.relBeliefComplex
  belief_ne_bot := N.relBeliefComplex_ne_bot
  belief_le := N.relBeliefComplex_le_relComplex
  isUCF_belief := N.isUCF_relBeliefComplex
  facets_belief_subset := N.facets_relBeliefComplex_subset_facets_relComplex

/-- The coloring of `N.toSimplicialBeliefModel` is `RelNode.color`. -/
@[simp, grind =]
theorem toSimplicialBeliefModel_color (N : RelationalBeliefModel Ag P W) :
    N.toSimplicialBeliefModel.color = RelNode.color := rfl
/-- The complex of `N.toSimplicialBeliefModel` is `N.relComplex`. -/
@[simp, grind =]
theorem toSimplicialBeliefModel_complex (N : RelationalBeliefModel Ag P W) :
    N.toSimplicialBeliefModel.complex = N.relComplex := rfl
/-- The valuation of `N.toSimplicialBeliefModel` at atom `p` is `N.worldFacet '' N.val p`. -/
@[simp, grind =]
theorem toSimplicialBeliefModel_val (N : RelationalBeliefModel Ag P W) (p : P) :
    N.toSimplicialBeliefModel.val p = N.worldFacet '' N.val p := rfl
/-- The belief subcomplex of `N.toSimplicialBeliefModel` for agent `a`. -/
@[simp, grind =]
theorem toSimplicialBeliefModel_beliefComplex (N : RelationalBeliefModel Ag P W) (a : Ag) :
    N.toSimplicialBeliefModel.beliefComplex a = N.relBeliefComplex a := rfl

/-- The simplicial belief model $\mathcal{M}_{\mathcal{N}}$ translated from any
`RelationalBeliefModel` $\mathcal{N}$ is always perspective-serial. -/
theorem isPerspectiveSerial_toSimplicialBeliefModel (N : RelationalBeliefModel Ag P W) :
    N.toSimplicialBeliefModel.IsPerspectiveSerial := by
  rw [SimplicialBeliefModel.isPerspectiveSerial_iff]
  intro a X hX
  rw [SimplicialFrame.facets_def, toSimplicialBeliefModel_complex] at hX
  obtain ⟨w, rfl⟩ := (N.mem_facets_relComplex_iff N.isIntrospective).1 hX
  obtain ⟨u, hRel, hBel⟩ := N.exists_bel_self_in_equivClass a w
  refine ⟨N.worldFacet u, ?_, ?_⟩
  · rw [SimplicialBeliefModel.beliefFacets_def, toSimplicialBeliefModel_beliefComplex]
    exact N.worldFacet_mem_facets_relBeliefComplex hBel
  · rw [SimplicialFrame.proj_def, toSimplicialBeliefModel_color]
    exact (N.proj_worldFacet_eq_iff N.isIntrospective u w a).2 (N.isIntrospective.symm hRel)

/-- The simplicial belief model $\mathcal{M}_{\mathcal{N}}$ translated from any
`RelationalBeliefModel` $\mathcal{N}$ satisfies the v2 node-covering condition (`IsNodeCovering`,
`arXiv:2512.14647v2`, Section 5, lines 960–962): every $a$-colored node $n = ([w]_a, a)$
belongs to $f(u) \in \mathcal{F}(S_{\mathcal{N}, a})$ for a $Q_a$-reflexive world
$u \in [w]_a$. -/
theorem isNodeCovering_toSimplicialBeliefModel (N : RelationalBeliefModel Ag P W) :
    N.toSimplicialBeliefModel.IsNodeCovering := by
  rw [SimplicialBeliefModel.isNodeCovering_iff]
  intro a n hn
  rw [toSimplicialBeliefModel_color] at hn
  obtain ⟨w, hw⟩ := RelNode.exists_eq_mkNode n
  rw [hn] at hw
  subst hw
  obtain ⟨u, hRel, hBel⟩ := N.exists_bel_self_in_equivClass a w
  refine ⟨N.worldFacet u, ?_, ?_⟩
  · rw [SimplicialBeliefModel.beliefFacets_def, toSimplicialBeliefModel_beliefComplex]
    exact N.worldFacet_mem_facets_relBeliefComplex hBel
  · exact N.mem_worldFacet_iff.2
      ⟨a, (RelNode.mkNode_same_color_eq_iff N.isIntrospective).2 hRel⟩

/-- Truth-preserving translation from a proper relational model for introspective knowledge and
belief $\mathcal{N}$ to its associated simplicial belief model $\mathcal{M}_{\mathcal{N}}$:
for all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$ and all worlds $w \in W$,
$\mathcal{N}, w \models \varphi \iff \mathcal{M}_{\mathcal{N}}, f(w) \models \varphi$. -/
theorem satisfies_toSimplicialBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    (hProp : N.IsProper) (φ : Formula Ag P) (w : W) :
    N.Satisfies w φ ↔ N.toSimplicialBeliefModel.Satisfies (N.worldFacet w) φ := by
  induction φ generalizing w with
  | var p =>
    simp only [satisfies_var, SimplicialBeliefModel.satisfies_var, toSimplicialBeliefModel_val]
    exact (hProp.injective_worldFacet N.isIntrospective).mem_set_image.symm
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [satisfies_imp, SimplicialBeliefModel.satisfies_imp, ihφ w, ihψ w]
  | know a φ ih =>
    simp only [satisfies_know, SimplicialBeliefModel.satisfies_know, RelationalFrame.mem_succ_iff,
      SimplicialFrame.facets_def, SimplicialFrame.proj_def, toSimplicialBeliefModel_complex,
      toSimplicialBeliefModel_color]
    constructor
    · intro h Y hY hπ; obtain ⟨w', rfl⟩ := (N.mem_facets_relComplex_iff N.isIntrospective).1 hY
      rw [N.proj_worldFacet_eq_iff N.isIntrospective] at hπ
      exact (ih w').1 (h w' (N.isIntrospective.symm hπ))
    · intro h w' hw'
      refine (ih w').2 (h (N.worldFacet w') (N.worldFacet_mem_facets N.isIntrospective w') ?_)
      exact (N.proj_worldFacet_eq_iff N.isIntrospective w' w a).2 (N.isIntrospective.symm hw')
  | believe a φ ih =>
    simp only [satisfies_believe, SimplicialBeliefModel.satisfies_believe,
      RelationalBeliefFrame.mem_belSucc_iff, SimplicialBeliefModel.beliefFacets_def,
      SimplicialFrame.proj_def, toSimplicialBeliefModel_beliefComplex,
      toSimplicialBeliefModel_color]
    constructor
    · intro h Y hY hπ; obtain ⟨u, hu, rfl⟩ := (N.mem_facets_relBeliefComplex_iff a).1 hY
      rw [N.proj_worldFacet_eq_iff N.isIntrospective] at hπ
      exact (ih u).1 (h u (N.bel_of_rel_of_bel_self (N.isIntrospective.symm hπ) hu))
    · intro h u hu
      refine (ih u).2 (h (N.worldFacet u)
        (N.worldFacet_mem_facets_relBeliefComplex (N.bel_refl_of_bel hu)) ?_)
      exact (N.proj_worldFacet_eq_iff N.isIntrospective u w a).2
        (N.isIntrospective.symm (N.bel_sub_rel a hu))

/-- For a proper `RelationalBeliefModel` $\mathcal{N}$, validity of a formula
$\varphi \in \mathcal{L}_{KB}(Ag)$ in $\mathcal{N}$ is equivalent to validity in
$\mathcal{M}_{\mathcal{N}}$. -/
theorem valid_toSimplicialBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    (hProp : N.IsProper) (φ : Formula Ag P) :
    N.Valid φ ↔ N.toSimplicialBeliefModel.Valid φ := by
  simp only [valid_iff, SimplicialBeliefModel.valid_iff, SimplicialFrame.facets_def,
    toSimplicialBeliefModel_complex]
  refine ⟨fun hNVal Y hY => ?_, fun hMVal w => ?_⟩
  · obtain ⟨w, rfl⟩ := (N.mem_facets_relComplex_iff N.isIntrospective).1 hY
    exact (N.satisfies_toSimplicialBeliefModel_iff hProp φ w).1 (hNVal w)
  · exact (N.satisfies_toSimplicialBeliefModel_iff hProp φ w).2
      (hMVal (N.worldFacet w) (N.worldFacet_mem_facets N.isIntrospective w))

end RelationalBeliefModel

end Papers.arxiv_2512_14647
