module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodolfo E. Maza, "Continuity of Functions
   on Bare Representation of Graphs under Star Topology", arXiv:2507.13968 (v1),
   https://arxiv.org/abs/2507.13968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2507_13968.ContinuousMaps
import Mathlib.Tactic.FinCases

/-!
# Factorization, Preimages, and Weak Homomorphism Characterization

This module formalizes vertex-identification descent, contraction-incidence factorizations,
preimage decompositions, uniqueness of canonical factorizations, and the sharp characterization of
continuous vertex maps via weak graph homomorphisms under standard Lean axioms, following
Section 4 (Lemma 4.17 through Theorem 4.21) of Rodolfo E. Maza, *Continuity of Functions on Bare
Representation of Graphs under Star Topology* (`arXiv:2507.13968v1`).

## Main declarations

* `not_exists_factor_vertexIdBareMap_of_vert_ne`, `not_exists_factor_vertexIdBareMap_id_k2`,
  `danglingVertexMapK3`, `not_exists_factor_vertexIdBareMap_danglingVertexMapK3`,
  `exists_factor_vertexIdBareMap_iff`, `exists_factor_vertexIdBareMap_of_collapsesMonoEdges`,
  `fig3SevenGraph`, `fig3SixGraph`, `fig3SevenGraphContractIso`:
  vertex-identification descent counterexamples, sharp fiber-constancy descent characterization,
  monochromatic-edge specialization, and the concrete seven-vertex edge-contraction isomorphism.
* `not_exists_contraction_incidence_factor_danglingVertexMapK3`,
  `exists_contraction_faithfulIncidence_factor`,
  `exists_contraction_incidence_factor_of_connected`, `exists_incidence_contraction_factor`,
  `exists_faithfulIncidence_contraction_factor`:
  dangling-edge counterexample to contraction-followed-by-incidence factorization, sharp finite
  contraction-then-faithful-incidence factorization, and unconditional finite
  incidence-then-contraction factorizations.
* `exists_connected_component_partition_vert_fiber`,
  `not_preimage_eq_iUnion_induce_danglingIncidenceMapK2`,
  `exists_complete_indepSet_partition_vert_fiber`:
  connected-component and optimal-coloring independent-set partitions of vertex fibers.
* `isoOfContractionIncidenceFactor`, `nonempty_iso_of_contraction_incidence_factor`:
  unconditional uniqueness up to graph isomorphism of the intermediate graph in a
  contraction-then-incidence factorization.
* `exists_isVertexMap_isWeakHom_not_continuous`, `isWeakHom_iff_exists_continuous_bareRep`,
  `continuous_of_isVertexMap_of_collapsesMonoEdges_iff`:
  counterexample to the literal weak-homomorphism converse and sharp characterizations of
  continuous vertex maps.

## Source correspondence

Corresponds to Section 4 (`Main.tex`, lines 675–852):
Lemma 4.17 (lines 677–726), Figure 3 (`fig3SevenGraph`, `fig3SixGraph`,
`fig3SevenGraphContractIso`), Theorem 4.18 (lines 759–786), Corollary 4.19 (lines 821–836),
Corollary 4.20 (lines 838–840), and Theorem 4.21 (lines 842–851).
-/

public section

namespace Papers.arxiv_2507_13968

universe u v u₁ u₂

/-! ### Vertex-Identification Descent and Figure 3 -/

section VertexIdentificationDescent

variable {V : Type*} {W : Type*}

/-- If `f (.vert u) ≠ f (.vert v)`, then `f` cannot factor through `vertexIdBareMap G u v`,
because `vertexIdBareMap G u v` identifies `.vert u` and `.vert v`. -/
theorem not_exists_factor_vertexIdBareMap_of_vert_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} {u v : V} (huv : f (.vert u) ≠ f (.vert v)) :
    ¬ ∃ h : BareRep (G.contractEdge s(u, v)) → BareRep H,
      h ∘ vertexIdBareMap G u v = f := by
  rintro ⟨h, hh⟩
  have hid : vertexIdBareMap G u v (.vert u) = vertexIdBareMap G u v (.vert v) := by
    rw [vertexIdBareMap_vert, vertexIdBareMap_vert,
      SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)]
  have heq : f (.vert u) = f (.vert v) := by
    calc
      f (.vert u) = h (vertexIdBareMap G u v (.vert u)) := (congrFun hh (.vert u)).symm
      _ = h (vertexIdBareMap G u v (.vert v)) := congrArg h hid
      _ = f (.vert v) := congrFun hh (.vert v)
  exact huv heq

/-- Concrete counterexample on $K_2$ showing that `id : BareRep K_2 → BareRep K_2` does not
factor through `vertexIdBareMap (completeGraph (Fin 2)) 0 1`. -/
theorem not_exists_factor_vertexIdBareMap_id_k2 :
    ¬ ∃ h : BareRep ((SimpleGraph.completeGraph (Fin 2)).contractEdge s(0, 1)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)),
      h ∘ vertexIdBareMap (SimpleGraph.completeGraph (Fin 2)) 0 1 = id :=
  not_exists_factor_vertexIdBareMap_of_vert_ne fun h ↦ by cases BareRep.vert.inj h

/-- Counterexample map $B(K_3) \to B(K_2)$ sending all three vertices and the edges `s(0, 1)` and
`s(0, 2)` to `.vert 0`, while sending `s(1, 2)` to the dangling edge `.edge ⟨s(0, 1), _⟩`. -/
@[expose, nolint defsWithUnderscore]
def danglingVertexMapK3 :
    BareRep (SimpleGraph.completeGraph (Fin 3)) → BareRep (SimpleGraph.completeGraph (Fin 2))
  | .vert _ => .vert 0
  | .edge e =>
    if e.1 = s(1, 2) then .edge ⟨s(0, 1), by decide⟩ else .vert 0

/-- Evaluation of `danglingVertexMapK3` on any vertex of $K_3$. -/
@[simp, grind =]
lemma danglingVertexMapK3_vert (v : Fin 3) :
    danglingVertexMapK3 (.vert v) = .vert 0 := by rfl

/-- Evaluation of `danglingVertexMapK3` on an edge `e` equal to `s(1, 2)`. -/
@[simp]
lemma danglingVertexMapK3_edge_eq {e : (SimpleGraph.completeGraph (Fin 3)).edgeSet}
    (he : e.1 = s(1, 2)) :
    danglingVertexMapK3 (.edge e) = .edge ⟨s(0, 1), by decide⟩ := by
  dsimp [danglingVertexMapK3]
  exact ite_eq_left he

/-- Evaluation of `danglingVertexMapK3` on an edge `e` distinct from `s(1, 2)`. -/
@[simp]
lemma danglingVertexMapK3_edge_ne {e : (SimpleGraph.completeGraph (Fin 3)).edgeSet}
    (he : e.1 ≠ s(1, 2)) :
    danglingVertexMapK3 (.edge e) = .vert 0 := by
  dsimp [danglingVertexMapK3]
  exact ite_eq_right he

/-- `danglingVertexMapK3` is continuous under the star topology. -/
theorem continuous_danglingVertexMapK3 : Continuous danglingVertexMapK3 := by
  rw [continuous_bareRep_iff_preserves_incidence]
  intro v e _
  by_cases he : e.1 = s(1, 2)
  · exact Or.inr ⟨0, ⟨s(0, 1), by decide⟩, rfl, danglingVertexMapK3_edge_eq he,
      Sym2.mem_mk_left 0 1⟩
  · exact Or.inl (danglingVertexMapK3_edge_ne he).symm

/-- `danglingVertexMapK3` is a vertex map. -/
theorem isVertexMap_danglingVertexMapK3 : IsVertexMap danglingVertexMapK3 :=
  isVertexMap_iff.mpr fun _ ↦ ⟨0, rfl⟩

/-- `danglingVertexMapK3` identifies vertices `0` and `1` (sending both to `.vert 0`). -/
theorem danglingVertexMapK3_vert_zero_eq_one :
    danglingVertexMapK3 (.vert 0) = danglingVertexMapK3 (.vert 1) := by rfl

/-- Even though `danglingVertexMapK3` is a continuous vertex map on the connected graph $K_3$
with `f (.vert 0) = f (.vert 1)` and `f (.edge s(0, 1)) = f (.vert 0)`, it does not factor through
`vertexIdBareMap (completeGraph (Fin 3)) 0 1` because `s(2, 0)` and `s(2, 1)` map differently. -/
theorem not_exists_factor_vertexIdBareMap_danglingVertexMapK3 :
    ¬ ∃ h : BareRep ((SimpleGraph.completeGraph (Fin 3)).contractEdge s(0, 1)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)),
      h ∘ vertexIdBareMap (SimpleGraph.completeGraph (Fin 3)) 0 1 = danglingVertexMapK3 := by
  rintro ⟨h, hh⟩
  have h20 : (SimpleGraph.completeGraph (Fin 3)).Adj 2 0 := by decide
  have h21 : (SimpleGraph.completeGraph (Fin 3)).Adj 2 1 := by decide
  have h01 :
      SimpleGraph.contractProj s((0 : Fin 3), 1) 0 =
        SimpleGraph.contractProj s((0 : Fin 3), 1) 1 :=
    SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
  have hedge_eq :
      vertexIdBareMap (SimpleGraph.completeGraph (Fin 3)) 0 1 (.edge ⟨s(2, 0), h20⟩) =
        vertexIdBareMap (SimpleGraph.completeGraph (Fin 3)) 0 1 (.edge ⟨s(2, 1), h21⟩) := by
    rw [vertexIdBareMap_edge_of_ne h20 (by decide), vertexIdBareMap_edge_of_ne h21 (by decide)]
    exact congrArg BareRep.edge (Subtype.ext (by simp [h01]))
  have hmap_eq :
      danglingVertexMapK3 (.edge ⟨s(2, 0), h20⟩) =
        danglingVertexMapK3 (.edge ⟨s(2, 1), h21⟩) := by
    calc
      danglingVertexMapK3 (.edge ⟨s(2, 0), h20⟩) =
          h (vertexIdBareMap (SimpleGraph.completeGraph (Fin 3)) 0 1 (.edge ⟨s(2, 0), h20⟩)) :=
        (congrFun hh _).symm
      _ = h (vertexIdBareMap (SimpleGraph.completeGraph (Fin 3)) 0 1 (.edge ⟨s(2, 1), h21⟩)) :=
        congrArg h hedge_eq
      _ = danglingVertexMapK3 (.edge ⟨s(2, 1), h21⟩) := congrFun hh _
  rw [danglingVertexMapK3_edge_ne (show s((2 : Fin 3), 0) ≠ s(1, 2) by decide),
    danglingVertexMapK3_edge_eq (show s((2 : Fin 3), 1) = s(1, 2) by decide)] at hmap_eq
  cases hmap_eq

private lemma mem_eq_or_of_sym2_eq {α : Type*} {a b u v : α} (h : s(a, b) = s(u, v)) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
  Sym2.eq_iff.mp h

private lemma vertexIdBareMap_fibers_eq_of_conditions {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} {u v : V}
    (huv_vert : f (.vert u) = f (.vert v))
    (huv_edge : ∀ hadj : G.Adj u v, f (.edge ⟨s(u, v), hadj⟩) = f (.vert u))
    (h_common : ∀ ⦃x : V⦄, x ≠ u → x ≠ v → ∀ (hu : G.Adj x u) (hv : G.Adj x v),
      f (.edge ⟨s(x, u), hu⟩) = f (.edge ⟨s(x, v), hv⟩))
    {x y : BareRep G} (hxy : vertexIdBareMap G u v x = vertexIdBareMap G u v y) :
    f x = f y := by
  classical
  have hvert_proj : ∀ {a b : V},
      SimpleGraph.contractProj s(u, v) a = SimpleGraph.contractProj s(u, v) b →
        f (.vert a) = f (.vert b) := fun hab ↦ by
    rcases SimpleGraph.contractProj_eq_iff.mp hab with rfl | hpair
    · rfl
    · rcases mem_eq_or_of_sym2_eq hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huv_vert, huv_vert.symm]
  have hedge_vert : ∀ {a : V} {e : G.edgeSet},
      vertexIdBareMap G u v (.vert a) = vertexIdBareMap G u v (.edge e) →
        f (.vert a) = f (.edge e) := by
    intro a ⟨e1, he1⟩ hve
    induction e1 using Sym2.ind with | _ p q =>
    have hpq : G.Adj p q := G.mem_edgeSet.mp he1
    by_cases hpair : s(p, q) = s(u, v)
    · rw [vertexIdBareMap_vert, vertexIdBareMap_edge_self hpq hpair] at hve
      have hau : f (.vert a) = f (.vert u) := hvert_proj (BareRep.vert.inj hve)
      have hadj : G.Adj u v := by
        rcases mem_eq_or_of_sym2_eq hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hpq, hpq.symm]
      rw [(Subtype.ext hpair : (⟨s(p, q), he1⟩ : G.edgeSet) = ⟨s(u, v), hadj⟩),
        huv_edge hadj, hau]
    · rw [vertexIdBareMap_vert, vertexIdBareMap_edge_of_ne hpq hpair] at hve; cases hve
  have hpair_right : ∀ {a b₁ b₂ : V} (h₁ : G.Adj a b₁) (h₂ : G.Adj a b₂),
      SimpleGraph.contractProj s(u, v) b₁ = SimpleGraph.contractProj s(u, v) b₂ →
      f (.edge ⟨s(a, b₁), h₁⟩) = f (.edge ⟨s(a, b₂), h₂⟩) := by
    intro a b₁ b₂ h₁ h₂ hb
    rcases SimpleGraph.contractProj_eq_iff.mp hb with rfl | hb_pair
    · rfl
    · have hbu : a ≠ u := fun h ↦ by
        subst h; rcases mem_eq_or_of_sym2_eq hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₁.ne rfl, h₂.ne rfl]
      have hbv : a ≠ v := fun h ↦ by
        subst h; rcases mem_eq_or_of_sym2_eq hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₂.ne rfl, h₁.ne rfl]
      rcases mem_eq_or_of_sym2_eq hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h_common hbu hbv h₁ h₂, (h_common hbu hbv h₂ h₁).symm]
  have hpair_common : ∀ {a₁ a₂ b₁ b₂ : V} (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂),
      s(a₁, b₁) ≠ s(u, v) →
      SimpleGraph.contractProj s(u, v) a₁ = SimpleGraph.contractProj s(u, v) a₂ →
      SimpleGraph.contractProj s(u, v) b₁ = SimpleGraph.contractProj s(u, v) b₂ →
      f (.edge ⟨s(a₁, b₁), h₁⟩) = f (.edge ⟨s(a₂, b₂), h₂⟩) := by
    intro a₁ a₂ b₁ b₂ h₁ h₂ hne₁ ha hb
    rcases SimpleGraph.contractProj_eq_iff.mp ha with rfl | ha_pair
    · exact hpair_right h₁ h₂ hb
    · rcases SimpleGraph.contractProj_eq_iff.mp hb with rfl | hb_pair
      · have s₁ : (⟨s(a₁, b₁), h₁⟩ : G.edgeSet) = ⟨s(b₁, a₁), h₁.symm⟩ := Subtype.ext Sym2.eq_swap
        have s₂ : (⟨s(a₂, b₁), h₂⟩ : G.edgeSet) = ⟨s(b₁, a₂), h₂.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [s₁, s₂]; exact hpair_right h₁.symm h₂.symm ha
      · exfalso
        rcases mem_eq_or_of_sym2_eq ha_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases mem_eq_or_of_sym2_eq hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₁.ne rfl, hne₁ rfl, hne₁ Sym2.eq_swap, h₁.ne rfl]
  cases x with
  | vert a =>
    cases y with
    | vert _ =>
      rw [vertexIdBareMap_vert, vertexIdBareMap_vert] at hxy
      exact hvert_proj (BareRep.vert.inj hxy)
    | edge _ => exact hedge_vert hxy
  | edge e =>
    cases y with
    | vert _ => exact (hedge_vert hxy.symm).symm
    | edge e₂ =>
      rcases e with ⟨e1, he1⟩; rcases e₂ with ⟨e2, he2⟩
      induction e1 using Sym2.ind with | _ a₁ b₁ =>
      induction e2 using Sym2.ind with | _ a₂ b₂ =>
      have h₁ : G.Adj a₁ b₁ := G.mem_edgeSet.mp he1
      have h₂ : G.Adj a₂ b₂ := G.mem_edgeSet.mp he2
      by_cases hp₁ : s(a₁, b₁) = s(u, v) <;> by_cases hp₂ : s(a₂, b₂) = s(u, v)
      · exact congrArg (fun e' : G.edgeSet ↦ f (.edge e')) (Subtype.ext (hp₁.trans hp₂.symm))
      · rw [vertexIdBareMap_edge_self h₁ hp₁, vertexIdBareMap_edge_of_ne h₂ hp₂] at hxy; cases hxy
      · rw [vertexIdBareMap_edge_of_ne h₁ hp₁, vertexIdBareMap_edge_self h₂ hp₂] at hxy; cases hxy
      · rw [vertexIdBareMap_edge_of_ne h₁ hp₁, vertexIdBareMap_edge_of_ne h₂ hp₂] at hxy
        rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp (BareRep.edge.inj hxy)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hpair_common h₁ h₂ hp₁ ha hb
        · rw [(Subtype.ext Sym2.eq_swap : (⟨s(a₂, b₂), h₂⟩ : G.edgeSet) = ⟨s(b₂, a₂), h₂.symm⟩)]
          exact hpair_common h₁ h₂.symm hp₁ ha hb

/-- **Sharp Vertex-Identification Descent Characterization**: a continuous vertex map
`f : BareRep G → BareRep H` factors continuously as `h ∘ vertexIdBareMap G u v` for a continuous
vertex map `h` if and only if `f` identifies `.vert u` and `.vert v`, collapses `s(u, v)` to
`f (.vert u)` whenever `G.Adj u v`, and assigns equal values to `s(x, u)` and `s(x, v)` for every
common neighbor `x` of `u` and `v`. -/
theorem exists_factor_vertexIdBareMap_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} (hf_cont : Continuous f) (hf_vert : IsVertexMap f)
    (u v : V) :
    (∃ h : BareRep (G.contractEdge s(u, v)) → BareRep H,
      Continuous h ∧ IsVertexMap h ∧ h ∘ vertexIdBareMap G u v = f) ↔
    f (.vert u) = f (.vert v) ∧
      (∀ hadj : G.Adj u v, f (.edge ⟨s(u, v), hadj⟩) = f (.vert u)) ∧
      ∀ ⦃x : V⦄, x ≠ u → x ≠ v → ∀ (hu : G.Adj x u) (hv : G.Adj x v),
        f (.edge ⟨s(x, u), hu⟩) = f (.edge ⟨s(x, v), hv⟩) := by
  constructor
  · rintro ⟨h, _, _, hh⟩
    refine ⟨?_, ?_, ?_⟩
    · have hid : vertexIdBareMap G u v (.vert u) = vertexIdBareMap G u v (.vert v) := by
        rw [vertexIdBareMap_vert, vertexIdBareMap_vert,
          SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)]
      rw [← hh]; exact congrArg h hid
    · intro hadj
      have hid : vertexIdBareMap G u v (.edge ⟨s(u, v), hadj⟩) =
          vertexIdBareMap G u v (.vert u) := by
        rw [vertexIdBareMap_edge_self hadj rfl, vertexIdBareMap_vert]
      rw [← hh]; exact congrArg h hid
    · intro x hxu hxv hu hv
      have hne : ∀ {z : V}, z = u ∨ z = v → s(x, z) ≠ s(u, v) := by
        intro z _ hp
        rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hxu rfl; exact hxv rfl]
      have huv_proj :
          SimpleGraph.contractProj s(u, v) u = SimpleGraph.contractProj s(u, v) v :=
        SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
      have hid :
          vertexIdBareMap G u v (.edge ⟨s(x, u), hu⟩) =
            vertexIdBareMap G u v (.edge ⟨s(x, v), hv⟩) := by
        rw [vertexIdBareMap_edge_of_ne hu (hne (Or.inl rfl)),
          vertexIdBareMap_edge_of_ne hv (hne (Or.inr rfl))]
        exact congrArg BareRep.edge (Subtype.ext (by simp [huv_proj]))
      rw [← hh]; exact congrArg h hid
  · rintro ⟨huv_vert, huv_edge, h_common⟩
    have hconst : ∀ x y : BareRep G,
        vertexIdBareMap G u v x = vertexIdBareMap G u v y → f x = f y :=
      fun x y hxy ↦ vertexIdBareMap_fibers_eq_of_conditions huv_vert huv_edge h_common hxy
    let h : BareRep (G.contractEdge s(u, v)) → BareRep H :=
      fun z ↦ f (surjective_vertexIdBareMap G u v z).choose
    have hcomp : h ∘ vertexIdBareMap G u v = f := by
      ext x
      exact hconst _ _ (surjective_vertexIdBareMap G u v (vertexIdBareMap G u v x)).choose_spec
    have hcont : Continuous h :=
      (isQuotientMap_vertexIdBareMap G u v).continuous_iff.mpr (hcomp ▸ hf_cont)
    have hvert : IsVertexMap h := by
      rw [isVertexMap_iff]; intro c; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      change ∃ w, h (.vert (SimpleGraph.contractProj s(u, v) x)) = .vert w
      rw [← vertexIdBareMap_vert G u v x, ← Function.comp_apply (f := h), hcomp]
      exact isVertexMap_iff.mp hf_vert x
    exact ⟨h, hcont, hvert, hcomp⟩

private lemma continuous_isVertexMap_edge_image_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} (hf_cont : Continuous f) (hf_vert : IsVertexMap f)
    {a b : V} (hadj : G.Adj a b) (hne : vertRestrict hf_vert a ≠ vertRestrict hf_vert b) :
    ∃ h' : H.Adj (vertRestrict hf_vert a) (vertRestrict hf_vert b),
      f (.edge ⟨s(a, b), hadj⟩) =
        .edge ⟨s(vertRestrict hf_vert a, vertRestrict hf_vert b), h'⟩ := by
  have hwh : H.Adj (vertRestrict hf_vert a) (vertRestrict hf_vert b) :=
    (isWeakHom_iff.mp (isWeakHom_vertRestrict hf_cont hf_vert) hadj).resolve_left hne
  have hia := continuous_preserves_incidence hf_cont
    (e := ⟨s(a, b), hadj⟩) (Sym2.mem_mk_left a b)
  have hib := continuous_preserves_incidence hf_cont
    (e := ⟨s(a, b), hadj⟩) (Sym2.mem_mk_right a b)
  rcases hia with ha_eq | ⟨w₁, e₁, hfa, he₁, hw₁⟩
  · rcases hib with hb_eq | ⟨_, _, _, he₁, _⟩
    · exact False.elim (hne (BareRep.vert.inj
        ((vert_vertRestrict hf_vert a).trans (ha_eq.trans (hb_eq.symm.trans
          (vert_vertRestrict hf_vert b).symm)))))
    · rw [← ha_eq, ← vert_vertRestrict hf_vert a] at he₁; cases he₁
  · rcases hib with hb_eq | ⟨w₂, e₂, hfb, he₂, hw₂⟩
    · rw [← hb_eq, ← vert_vertRestrict hf_vert b] at he₁; cases he₁
    · rw [he₁] at he₂; cases BareRep.edge.inj he₂
      rw [BareRep.vert.inj (hfa.symm.trans (vert_vertRestrict hf_vert a).symm)] at hw₁
      rw [BareRep.vert.inj (hfb.symm.trans (vert_vertRestrict hf_vert b).symm)] at hw₂
      rcases e₁ with ⟨e1, _⟩; induction e1 using Sym2.ind with | _ c d =>
      have hcd : s(vertRestrict hf_vert a, vertRestrict hf_vert b) = s(c, d) := by
        rcases Sym2.mem_iff.mp hw₁ with h1 | h1 <;> rcases Sym2.mem_iff.mp hw₂ with h2 | h2
        · exact False.elim (hne (h1.trans h2.symm))
        · rw [← h1, ← h2]
        · rw [← h1, ← h2, Sym2.eq_swap]
        · exact False.elim (hne (h1.trans h2.symm))
      exact ⟨hwh, he₁.trans (congrArg BareRep.edge (Subtype.ext hcd.symm))⟩

/-- If `f : BareRep G → BareRep H` is a continuous vertex map collapsing monochromatic edges and
`f (.vert u) = f (.vert v)`, then `f` factors continuously through `vertexIdBareMap G u v` via a
continuous vertex map `h` that also collapses monochromatic edges. -/
theorem exists_factor_vertexIdBareMap_of_collapsesMonoEdges {G : SimpleGraph V} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} (hf_cont : Continuous f) (hf_vert : IsVertexMap f)
    (hf_col : CollapsesMonoEdges f) {u v : V} (huv : f (.vert u) = f (.vert v)) :
    ∃ h : BareRep (G.contractEdge s(u, v)) → BareRep H,
      Continuous h ∧ IsVertexMap h ∧ CollapsesMonoEdges h ∧ h ∘ vertexIdBareMap G u v = f := by
  have h_common : ∀ ⦃x : V⦄, x ≠ u → x ≠ v → ∀ (hu : G.Adj x u) (hv : G.Adj x v),
      f (.edge ⟨s(x, u), hu⟩) = f (.edge ⟨s(x, v), hv⟩) := by
    intro x _ _ hu hv
    have huv_r : vertRestrict hf_vert u = vertRestrict hf_vert v :=
      BareRep.vert.inj ((vert_vertRestrict hf_vert u).trans (huv.trans
        (vert_vertRestrict hf_vert v).symm))
    by_cases hxr : vertRestrict hf_vert x = vertRestrict hf_vert u
    · have hxu : f (.vert x) = f (.vert u) := by
        rw [← vert_vertRestrict hf_vert x, ← vert_vertRestrict hf_vert u, hxr]
      have hxv : f (.vert x) = f (.vert v) := hxu.trans huv
      rw [collapsesMonoEdges_iff.mp hf_col hu hxu, collapsesMonoEdges_iff.mp hf_col hv hxv]
    · obtain ⟨_, hexu⟩ := continuous_isVertexMap_edge_image_ne hf_cont hf_vert hu hxr
      obtain ⟨_, hexv⟩ := continuous_isVertexMap_edge_image_ne hf_cont hf_vert hv
        (huv_r ▸ hxr)
      rw [hexu, hexv]
      exact congrArg BareRep.edge
        (Subtype.ext (congrArg (fun z ↦ s(vertRestrict hf_vert x, z)) huv_r))
  obtain ⟨h, hcont, hvert, hh⟩ :=
    (exists_factor_vertexIdBareMap_iff hf_cont hf_vert u v).mpr
      ⟨huv, fun hadj ↦ collapsesMonoEdges_iff.mp hf_col hadj huv, h_common⟩
  refine ⟨h, hcont, hvert, collapsesMonoEdges_iff.mpr fun c₁ c₂ hadj hc_eq ↦ ?_, hh⟩
  obtain ⟨_, x, y, hxy, rfl, rfl⟩ := SimpleGraph.contractEdge_adj_iff.mp hadj
  have hpair : s(x, y) ≠ s(u, v) := fun hp ↦
    hadj.ne (SimpleGraph.contractProj_eq_iff.mpr (Or.inr hp))
  have hf_xy : f (.vert x) = f (.vert y) := by
    rw [← hh]; change h (vertexIdBareMap G u v (.vert x)) = h (vertexIdBareMap G u v (.vert y))
    rw [vertexIdBareMap_vert, vertexIdBareMap_vert]; exact hc_eq
  calc h (.edge ⟨s(SimpleGraph.contractProj s(u, v) x, SimpleGraph.contractProj s(u, v) y), hadj⟩)
      = h (vertexIdBareMap G u v (.edge ⟨s(x, y), hxy⟩)) :=
        congrArg h (vertexIdBareMap_edge_of_ne hxy hpair).symm
    _ = f (.edge ⟨s(x, y), hxy⟩) := congrFun hh _
    _ = f (.vert x) := collapsesMonoEdges_iff.mp hf_col hxy hf_xy
    _ = h (.vert (SimpleGraph.contractProj s(u, v) x)) := by
        rw [← hh, Function.comp_apply, vertexIdBareMap_vert]

/-- Seven-vertex source graph on `Fin 7` (`v_1..v_7` mapped to `0..6`) with edge `s(4, 5)` ready for
contraction into `fig3SixGraph`. -/
@[expose, nolint defsWithUnderscore]
def fig3SevenGraph : SimpleGraph (Fin 7) where
  Adj i j :=
    s(i, j) = s(6, 3) ∨ s(i, j) = s(6, 4) ∨ s(i, j) = s(6, 5) ∨
      s(i, j) = s(3, 0) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨
      s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 2)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl i := by fin_cases i <;> decide

/-- Decidable adjacency instance for `fig3SevenGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelFig3SevenGraphAdj : DecidableRel fig3SevenGraph.Adj := by
  intro i j; dsimp [fig3SevenGraph]; infer_instance

/-- Definitional unfolding of adjacency in `fig3SevenGraph`. -/
lemma fig3SevenGraph_def (i j : Fin 7) :
    fig3SevenGraph.Adj i j =
      (s(i, j) = s(6, 3) ∨ s(i, j) = s(6, 4) ∨ s(i, j) = s(6, 5) ∨
        s(i, j) = s(3, 0) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨
        s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 2)) := by rfl

/-- Adjacency characterization for `fig3SevenGraph`. -/
@[simp, grind =]
lemma fig3SevenGraph_adj (i j : Fin 7) :
    fig3SevenGraph.Adj i j ↔
      s(i, j) = s(6, 3) ∨ s(i, j) = s(6, 4) ∨ s(i, j) = s(6, 5) ∨
        s(i, j) = s(3, 0) ∨ s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨
        s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2) ∨ s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 2) := Iff.rfl

/-- Six-vertex target graph on `Fin 6` (`v_1, v_2, v_3, v_4, v_5, v_7` mapped to `0..5`) obtained by
identifying vertices `4` and `5` in `fig3SevenGraph`. -/
@[expose, nolint defsWithUnderscore]
def fig3SixGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    s(i, j) = s(5, 3) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(3, 0) ∨
      s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl i := by fin_cases i <;> decide

/-- Decidable adjacency instance for `fig3SixGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelFig3SixGraphAdj : DecidableRel fig3SixGraph.Adj := by
  intro i j; dsimp [fig3SixGraph]; infer_instance

/-- Definitional unfolding of adjacency in `fig3SixGraph`. -/
lemma fig3SixGraph_def (i j : Fin 6) :
    fig3SixGraph.Adj i j =
      (s(i, j) = s(5, 3) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(3, 0) ∨
        s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2)) := by rfl

/-- Adjacency characterization for `fig3SixGraph`. -/
@[simp, grind =]
lemma fig3SixGraph_adj (i j : Fin 6) :
    fig3SixGraph.Adj i j ↔
      s(i, j) = s(5, 3) ∨ s(i, j) = s(5, 4) ∨ s(i, j) = s(3, 0) ∨
        s(i, j) = s(3, 1) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(4, 1) ∨ s(i, j) = s(4, 2) := Iff.rfl

/-- Explicit graph isomorphism between `fig3SevenGraph.contractEdge s(4, 5)` and
`fig3SixGraph`. -/
@[nolint defsWithUnderscore]
def fig3SevenGraphContractIso : fig3SevenGraph.contractEdge s(4, 5) ≃g fig3SixGraph where
  toFun := Quotient.lift (![0, 1, 2, 3, 4, 4, 5] : Fin 7 → Fin 6) fun x y hxy ↦ by
    rcases SimpleGraph.edgeSetoid_rel_iff.mp hxy with rfl | hpair
    · rfl
    · fin_cases x <;> fin_cases y <;> revert hpair <;> decide
  invFun a := SimpleGraph.contractProj s(4, 5) (![0, 1, 2, 3, 4, 6] a)
  left_inv c := by
    induction c using Quotient.ind with | _ x =>
    change SimpleGraph.contractProj s(4, 5) (![0, 1, 2, 3, 4, 6] (![0, 1, 2, 3, 4, 4, 5] x)) =
      SimpleGraph.contractProj s(4, 5) x
    rw [SimpleGraph.contractProj_eq_iff]; fin_cases x <;> decide
  right_inv a := by fin_cases a <;> rfl
  map_rel_iff' := by
    intro c₁ c₂
    induction c₁ using Quotient.ind with | _ x =>
    induction c₂ using Quotient.ind with | _ y =>
    change fig3SixGraph.Adj (![0, 1, 2, 3, 4, 4, 5] x) (![0, 1, 2, 3, 4, 4, 5] y) ↔
      (fig3SevenGraph.contractEdge s(4, 5)).Adj
        (SimpleGraph.contractProj s(4, 5) x) (SimpleGraph.contractProj s(4, 5) y)
    rw [SimpleGraph.contractEdge_adj_iff]
    have hdec : ∀ i j : Fin 7,
        (fig3SixGraph.Adj (![0, 1, 2, 3, 4, 4, 5] i) (![0, 1, 2, 3, 4, 4, 5] j) ↔
          ((i = j ∨ s(i, j) = s(4, 5)) → False) ∧
            ∃ a b : Fin 7, fig3SevenGraph.Adj a b ∧
              (a = i ∨ s(a, i) = s(4, 5)) ∧ (b = j ∨ s(b, j) = s(4, 5))) := by decide
    simpa [SimpleGraph.contractProj_eq_iff] using hdec x y

/-- `fig3SevenGraph.contractEdge s(4, 5)` is isomorphic to `fig3SixGraph`. -/
theorem nonempty_fig3SevenGraph_contract_iso_fig3SixGraph :
    Nonempty (fig3SevenGraph.contractEdge s(4, 5) ≃g fig3SixGraph) :=
  ⟨fig3SevenGraphContractIso⟩

end VertexIdentificationDescent

/-! ### Factorization of Continuous Vertex Maps -/

section Factorization

/-- Counterexample showing that a continuous vertex map `danglingVertexMapK3` on the finite
connected graph $K_3$ cannot factor as a contraction map followed by an incidence map. -/
theorem not_exists_contraction_incidence_factor_danglingVertexMapK3 :
    ¬ ∃ (U : Type) (L : SimpleGraph U)
        (g : BareRep (SimpleGraph.completeGraph (Fin 3)) → BareRep L)
        (h : BareRep L → BareRep (SimpleGraph.completeGraph (Fin 2))),
      IsContractionMap (SimpleGraph.completeGraph (Fin 3)) L g ∧
      IsIncidenceMap h ∧ h ∘ g = danglingVertexMapK3 := by
  rintro ⟨U, L, g, h, hg, hh, hf⟩
  have h01 : (SimpleGraph.completeGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (SimpleGraph.completeGraph (Fin 3)).Adj 0 2 := by decide
  have h12 : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2 := by decide
  have hg_edge_vert : ∀ {a b : Fin 3} (hab : (SimpleGraph.completeGraph (Fin 3)).Adj a b),
      s(a, b) ≠ s(1, 2) → ∃ u : U, g (.edge ⟨s(a, b), hab⟩) = .vert u := fun {a b} hab hne ↦ by
    cases hge : g (.edge ⟨s(a, b), hab⟩) with
    | vert u => exact ⟨u, rfl⟩
    | edge eL =>
      rcases isEdgeMap_iff.mp (isIncidenceMap_iff.mp hh).2.2 eL with ⟨eH, heH⟩
      have hval : h (g (.edge ⟨s(a, b), hab⟩)) = .edge eH := by rw [hge, heH]
      rw [← Function.comp_apply (f := h), hf, danglingVertexMapK3_edge_ne hne] at hval; cases hval
  obtain ⟨u₀₁, hu₀₁⟩ := hg_edge_vert h01 (by decide)
  obtain ⟨u₀₂, hu₀₂⟩ := hg_edge_vert h02 (by decide)
  have hvert_of_edge : ∀ {a b : Fin 3} (hab : (SimpleGraph.completeGraph (Fin 3)).Adj a b)
      {u : U}, g (.edge ⟨s(a, b), hab⟩) = .vert u →
      g (.vert a) = .vert u ∧ g (.vert b) = .vert u := fun {a b} hab u heq ↦ by
    have ha := continuous_preserves_incidence hg.continuous
      (e := ⟨s(a, b), hab⟩) (Sym2.mem_mk_left a b)
    have hb := continuous_preserves_incidence hg.continuous
      (e := ⟨s(a, b), hab⟩) (Sym2.mem_mk_right a b)
    rw [heq] at ha hb
    exact ⟨ha.elim id (fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2),
      hb.elim id (fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2)⟩
  obtain ⟨h0_01, h1_01⟩ := hvert_of_edge h01 hu₀₁
  obtain ⟨h0_02, h2_02⟩ := hvert_of_edge h02 hu₀₂
  have hg2 : g (.vert 2) = .vert u₀₁ :=
    h2_02.trans (congrArg BareRep.vert (BareRep.vert.inj (h0_01.symm.trans h0_02)).symm)
  have hmem12 : (.edge ⟨s(1, 2), h12⟩ : BareRep (SimpleGraph.completeGraph (Fin 3))) ∈
      subgraphBareSet (SimpleGraph.Subgraph.induce
        (⊤ : (SimpleGraph.completeGraph (Fin 3)).Subgraph)
        {x : Fin 3 | g (.vert x) = .vert u₀₁}) := by
    rw [edge_mem_subgraphBareSet_iff, SimpleGraph.Subgraph.mem_edgeSet,
      SimpleGraph.Subgraph.induce_adj]
    exact ⟨h1_01, hg2, by simp [h12]⟩
  rw [← (hg.preimage_vert_eq_induce_and_connected u₀₁).1] at hmem12
  rcases isVertexMap_iff.mp (isIncidenceMap_iff.mp hh).2.1 u₀₁ with ⟨w, hw⟩
  have hval : danglingVertexMapK3 (.edge ⟨s(1, 2), h12⟩) = .vert w := by
    rw [← hf, Function.comp_apply, Set.mem_singleton_iff.mp hmem12, hw]
  rw [danglingVertexMapK3_edge_eq (show s((1 : Fin 3), 2) = s(1, 2) by decide)] at hval; cases hval

private lemma exists_contraction_faithfulIncidence_factor_aux :
    ∀ (n : ℕ) {V : Type u} {W : Type v} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
      {f : BareRep G → BareRep H}, Nat.card V = n →
      Continuous f → IsVertexMap f → CollapsesMonoEdges f →
      ∃ (U : Type u) (_ : Finite U) (L : SimpleGraph U) (g : BareRep G → BareRep L)
        (h : BareRep L → BareRep H),
        IsContractionMap G L g ∧ IsFaithfulIncidenceMap h ∧ h ∘ g = f := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W _ G H f hn hf_cont hf_vert hf_col; classical
    by_cases hadj_eq : ∃ u v : V, G.Adj u v ∧ f (.vert u) = f (.vert v)
    · rcases hadj_eq with ⟨u, v, hadj, huv⟩
      obtain ⟨f', hf'_cont, hf'_vert, hf'_col, hf'_comp⟩ :=
        exists_factor_vertexIdBareMap_of_collapsesMonoEdges hf_cont hf_vert hf_col huv
      have hfin : Finite (Quotient (SimpleGraph.edgeSetoid s(u, v))) := Quotient.finite _
      have hcard : Nat.card (Quotient (SimpleGraph.edgeSetoid s(u, v))) < n := by
        have hsum := hadj.natCard_quotient_edgeSetoid_add_one; omega
      obtain ⟨U, hU_fin, L, g', h, hg', hh, hcomp⟩ :=
        ih _ hcard (G := G.contractEdge s(u, v)) (f := f') rfl hf'_cont hf'_vert hf'_col
      refine ⟨U, hU_fin, L, g' ∘ vertexIdBareMap G u v, h, IsContractionMap.step hadj hg', hh, ?_⟩
      rw [← Function.comp_assoc, hcomp, hf'_comp]
    · have hne_adj : ∀ ⦃u v : V⦄, G.Adj u v → f (.vert u) ≠ f (.vert v) :=
        fun u v hadj heq ↦ hadj_eq ⟨u, v, hadj, heq⟩
      have hf_edge : IsEdgeMap f := by
        rw [isEdgeMap_iff]; rintro ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp he1
        have hu := continuous_preserves_incidence hf_cont
          (e := ⟨s(u, v), he1⟩) (Sym2.mem_mk_left u v)
        have hv := continuous_preserves_incidence hf_cont
          (e := ⟨s(u, v), he1⟩) (Sym2.mem_mk_right u v)
        rcases hu with hu_eq | ⟨_, e', _, he', _⟩
        · rcases hv with hv_eq | ⟨_, e', _, he', _⟩
          · exact False.elim (hne_adj huv (hu_eq.trans hv_eq.symm))
          · exact ⟨e', he'⟩
        · exact ⟨e', he'⟩
      refine ⟨V, ‹Finite V›, G, id, f, IsContractionMap.id G, ?_, rfl⟩
      exact isFaithfulIncidenceMap_iff.mpr
        ⟨isIncidenceMap_iff.mpr ⟨hf_cont, hf_vert, hf_edge⟩, hf_col⟩

/-- **Contraction-then-Faithful-Incidence Factorization**: every continuous vertex map
`f : BareRep G → BareRep H` on a finite graph `G` that collapses monochromatic edges factors as a
contraction map followed by a faithful incidence map (without requiring `G` to be connected). -/
theorem exists_contraction_faithfulIncidence_factor {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf_cont : Continuous f) (hf_vert : IsVertexMap f) (hf_col : CollapsesMonoEdges f) :
    ∃ (U : Type u) (_ : Finite U) (L : SimpleGraph U) (g : BareRep G → BareRep L)
      (h : BareRep L → BareRep H),
      IsContractionMap G L g ∧ IsFaithfulIncidenceMap h ∧ h ∘ g = f :=
  exists_contraction_faithfulIncidence_factor_aux (Nat.card V) rfl hf_cont hf_vert hf_col

/-- Connected specialization of `exists_contraction_faithfulIncidence_factor`: when `G` is
connected, the intermediate graph `L` is also connected and `h` is an incidence map. -/
theorem exists_contraction_incidence_factor_of_connected {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) {f : BareRep G → BareRep H}
    (hf_cont : Continuous f) (hf_vert : IsVertexMap f) (hf_col : CollapsesMonoEdges f) :
    ∃ (U : Type u) (_ : Finite U) (L : SimpleGraph U) (g : BareRep G → BareRep L)
      (h : BareRep L → BareRep H),
      IsContractionMap G L g ∧ IsIncidenceMap h ∧ IsFaithfulIncidenceMap h ∧
      L.Connected ∧ h ∘ g = f := by
  obtain ⟨U, hU_fin, L, g, h, hg, hh, hcomp⟩ :=
    exists_contraction_faithfulIncidence_factor hf_cont hf_vert hf_col
  exact ⟨U, hU_fin, L, g, h, hg, (isFaithfulIncidenceMap_iff.mp hh).1, hh,
    connected_of_continuous_surjective_bareRep hG hg.continuous hg.surjective, hcomp⟩

private lemma isEmpty_of_finite_natCard_eq_zero {α : Type*} [Finite α] (h : Nat.card α = 0) :
    IsEmpty α := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  have hpos : 0 < Nat.card α := Nat.card_pos
  omega

private lemma natCard_ne_subtype_add_one {α : Type*} [Finite α] (x₀ : α) :
    Nat.card {x : α // x ≠ x₀} + 1 = Nat.card α := by
  classical
  let eqv : {x : α // x ≠ x₀} ⊕ PUnit.{1} ≃ α :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ x₀)
      invFun := fun x ↦ if h : x = x₀ then Sum.inr PUnit.unit else Sum.inl ⟨x, h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl x => simp [x.2]
        | inr u => cases u; simp
      right_inv := fun x ↦ by by_cases h : x = x₀ <;> simp [h] }
  have hfin : Finite {x : α // x ≠ x₀} := inferInstance
  rw [← Nat.card_congr eqv, Nat.card_sum, Nat.card_unique (α := PUnit.{1})]

private def attachLeaves {W : Type v} {K : Type u} (H : SimpleGraph W) (a : K → W) :
    SimpleGraph (W ⊕ K) where
  Adj x y := match x, y with
    | Sum.inl w₁, Sum.inl w₂ => H.Adj w₁ w₂
    | Sum.inl w, Sum.inr k => w = a k
    | Sum.inr k, Sum.inl w => w = a k
    | Sum.inr _, Sum.inr _ => False
  symm.symm x y h := by
    cases x <;> cases y
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless.irrefl x := by cases x <;> simp

private lemma attachLeaves_inl_mem_edgeSet {W : Type v} {K : Type u} (H : SimpleGraph W)
    (a : K → W) (e : H.edgeSet) :
    Sym2.map Sum.inl e.1 ∈ (attachLeaves H a).edgeSet := by
  rcases e with ⟨e1, he1⟩
  induction e1 using Sym2.ind with | _ w₁ w₂ =>
  exact (attachLeaves H a).mem_edgeSet.mpr (H.mem_edgeSet.mp he1)

private noncomputable def contractEdgeIsoOfRel {α : Type u} {β : Type v} {G : SimpleGraph α}
    {G' : SimpleGraph β} (u₀ v₀ : α) (toFun0 : α → β) (invFun0 : β → α)
    (hrel : ∀ x y : α, (SimpleGraph.edgeSetoid s(u₀, v₀)).r x y → toFun0 x = toFun0 y)
    (hleft : ∀ x : α, (SimpleGraph.edgeSetoid s(u₀, v₀)).r (invFun0 (toFun0 x)) x)
    (hright : ∀ z : β, toFun0 (invFun0 z) = z)
    (hinv_adj : ∀ z₁ z₂ : β, G'.Adj z₁ z₂ →
      ¬ (SimpleGraph.edgeSetoid s(u₀, v₀)).r (invFun0 z₁) (invFun0 z₂) ∧
        G.Adj (invFun0 z₁) (invFun0 z₂))
    (hmap_adj : ∀ p q : α, G.Adj p q →
      ¬ (SimpleGraph.edgeSetoid s(u₀, v₀)).r p q → G'.Adj (toFun0 p) (toFun0 q)) :
    G.contractEdge s(u₀, v₀) ≃g G' :=
  let proj := SimpleGraph.contractProj s(u₀, v₀)
  { toFun := Quotient.lift toFun0 fun _ _ hxy ↦ hrel _ _ hxy
    invFun := fun z ↦ proj (invFun0 z)
    left_inv := fun c ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      exact SimpleGraph.contractProj_eq_iff.mpr (SimpleGraph.edgeSetoid_rel_iff.mp (hleft x))
    right_inv := hright
    map_rel_iff' := fun {c₁ c₂} ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
      change G'.Adj (toFun0 a) (toFun0 b) ↔ (G.contractEdge s(u₀, v₀)).Adj (proj a) (proj b)
      constructor
      · intro h
        obtain ⟨hne, hadj⟩ := hinv_adj _ _ h
        have hq : (G.contractEdge s(u₀, v₀)).Adj (proj (invFun0 (toFun0 a)))
            (proj (invFun0 (toFun0 b))) :=
          SimpleGraph.contractEdge_adj_iff.mpr ⟨fun hp ↦
            hne (SimpleGraph.edgeSetoid_rel_iff.mpr (SimpleGraph.contractProj_eq_iff.mp hp)),
            invFun0 (toFun0 a), invFun0 (toFun0 b), hadj, rfl, rfl⟩
        dsimp only [proj] at hq
        rwa [SimpleGraph.contractProj_eq_iff.mpr (SimpleGraph.edgeSetoid_rel_iff.mp (hleft a)),
          SimpleGraph.contractProj_eq_iff.mpr (SimpleGraph.edgeSetoid_rel_iff.mp (hleft b))] at hq
      · intro hq
        obtain ⟨hne, p, q, hpq, hpa, hqb⟩ := SimpleGraph.contractEdge_adj_iff.mp hq
        rw [← hrel _ _
              (SimpleGraph.edgeSetoid_rel_iff.mpr (SimpleGraph.contractProj_eq_iff.mp hpa)),
          ← hrel _ _
              (SimpleGraph.edgeSetoid_rel_iff.mpr (SimpleGraph.contractProj_eq_iff.mp hqb))]
        exact hmap_adj p q hpq fun hr ↦ hne (hpa.symm.trans ((SimpleGraph.contractProj_eq_iff.mpr
          (SimpleGraph.edgeSetoid_rel_iff.mp hr)).trans hqb)) }

private noncomputable def attachLeavesStepIso {W : Type v} {K : Type u} (H : SimpleGraph W)
    (a : K → W) (k₀ : K) :
    (attachLeaves H a).contractEdge s(Sum.inl (a k₀), Sum.inr k₀) ≃g
      attachLeaves H (fun k : {k : K // k ≠ k₀} ↦ a k.1) := by
  classical
  let a' : {k : K // k ≠ k₀} → W := fun k ↦ a k.1
  let toFun0 : W ⊕ K → W ⊕ {k : K // k ≠ k₀}
    | Sum.inl w => Sum.inl w
    | Sum.inr k => if hk : k = k₀ then Sum.inl (a k₀) else Sum.inr ⟨k, hk⟩
  let invFun0 : W ⊕ {k : K // k ≠ k₀} → W ⊕ K
    | Sum.inl w => Sum.inl w
    | Sum.inr k => Sum.inr k.1
  refine contractEdgeIsoOfRel (Sum.inl (a k₀)) (Sum.inr k₀) toFun0 invFun0
    (fun x y hxy ↦ ?_) (fun x ↦ ?_) (fun z ↦ ?_) (fun z₁ z₂ hz ↦ ?_) (fun p q hpq hne ↦ ?_)
  · rcases SimpleGraph.edgeSetoid_rel_iff.mp hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [toFun0]
  · cases x with
    | inl _ => exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inl rfl)
    | inr k =>
      by_cases hk : k = k₀
      · subst hk; simp only [toFun0, dite_eq_left, invFun0]
        exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inr rfl)
      · simp only [toFun0, dite_eq_right hk, invFun0]
        exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inl rfl)
  · cases z with
    | inl _ => rfl
    | inr k => simp only [invFun0, toFun0, dite_eq_right k.2]
  · refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases SimpleGraph.edgeSetoid_rel_iff.mp hr with heq | hpair
      · cases z₁ <;> cases z₂ <;> simp only [invFun0] at heq
        · exact H.ne_of_adj hz (Sum.inl.inj heq)
        · cases heq
        · cases heq
        · cases hz
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases z₂ <;> simp only [invFun0] at h2
          · cases h2
          · exact ‹{k : K // k ≠ k₀}›.2 (Sum.inr.inj h2)
        · cases z₁ <;> simp only [invFun0] at h1
          · cases h1
          · exact ‹{k : K // k ≠ k₀}›.2 (Sum.inr.inj h1)
    · cases z₁ <;> cases z₂ <;> exact hz
  · cases p with
    | inl _ => cases q with
      | inl _ => exact hpq
      | inr k₂ =>
        by_cases hk₂ : k₂ = k₀
        · subst hk₂; exact False.elim (hne (SimpleGraph.edgeSetoid_rel_iff.mpr
            (Or.inr (by rw [show _ = a k₂ from hpq]))))
        · simp only [toFun0, dite_eq_right hk₂]; exact hpq
    | inr k₁ => cases q with
      | inl _ =>
        by_cases hk₁ : k₁ = k₀
        · subst hk₁; exact False.elim (hne (SimpleGraph.edgeSetoid_rel_iff.mpr
            (Or.inr (by rw [show _ = a k₁ from hpq, Sym2.eq_swap]))))
        · simp only [toFun0, dite_eq_right hk₁]; exact hpq
      | inr _ => cases hpq

private lemma exists_isContractionMap_attachLeaves :
    ∀ (n : ℕ) {W : Type v} {K : Type u} [Finite K] (H : SimpleGraph W) (a : K → W),
      Nat.card K = n →
      ∃ h' : BareRep (attachLeaves H a) → BareRep H,
        IsContractionMap (attachLeaves H a) H h' ∧
        (∀ w : W, h' (.vert (Sum.inl w)) = .vert w) ∧
        (∀ k : K, h' (.vert (Sum.inr k)) = .vert (a k)) ∧
        ∀ e : H.edgeSet,
          h' (.edge ⟨Sym2.map Sum.inl e.1, attachLeaves_inl_mem_edgeSet H a e⟩) = .edge e := by
  intro n
  induction n with
  | zero =>
    intro W K hK H a hn
    have hk_empty : IsEmpty K := isEmpty_of_finite_natCard_eq_zero hn
    let iso : attachLeaves H a ≃g H :=
      { toFun := Sum.elim id isEmptyElim, invFun := Sum.inl
        left_inv := fun x ↦ by cases x with | inl _ => rfl | inr k => exact isEmptyElim k
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          cases x with
          | inl _ => exact (by cases y with | inl _ => rfl | inr k => exact isEmptyElim k)
          | inr k => exact isEmptyElim k }
    refine ⟨isoBareHomeomorph iso, IsContractionMap.iso iso,
      fun w ↦ by rw [isoBareHomeomorph_apply, homBareMap_vert]; rfl,
      fun k ↦ isEmptyElim k, fun e ↦ ?_⟩
    rw [isoBareHomeomorph_apply, homBareMap_edge]; congr 1; apply Subtype.ext
    rcases e with ⟨e1, _⟩; induction e1 using Sym2.ind with | _ w₁ w₂ =>
    change Sym2.map iso.toHom (Sym2.map Sum.inl s(w₁, w₂)) = s(w₁, w₂)
    rw [Sym2.map_mk, Sym2.map_mk]; rfl
  | succ m ih =>
    intro W K hK H a hn
    have hne_K : Nonempty K := (Nat.card_pos_iff.mp (by omega)).1
    let k₀ : K := hne_K.some
    let K' := {k : K // k ≠ k₀}
    let a' : K' → W := fun k ↦ a k.1
    have hcard_K' : Nat.card K' = m := by
      change Nat.card {k : K // k ≠ k₀} = m; have hsum := natCard_ne_subtype_add_one k₀; omega
    obtain ⟨h'', hh''_con, hh''_inl, hh''_inr, hh''_edge⟩ := ih (K := K') H a' hcard_K'
    let stepIso := attachLeavesStepIso H a k₀
    have hadj_step : (attachLeaves H a).Adj (Sum.inl (a k₀)) (Sum.inr k₀) := rfl
    let stepMap := vertexIdBareMap (attachLeaves H a) (Sum.inl (a k₀)) (Sum.inr k₀)
    refine ⟨(h'' ∘ isoBareHomeomorph stepIso) ∘ stepMap,
      IsContractionMap.step hadj_step (hh''_con.comp (IsContractionMap.iso stepIso)), ?_, ?_, ?_⟩
    · intro w
      change h'' (isoBareHomeomorph stepIso (stepMap (.vert (Sum.inl w)))) = .vert w
      dsimp only [stepMap]; rw [vertexIdBareMap_vert, isoBareHomeomorph_apply, homBareMap_vert]
      exact hh''_inl w
    · intro k; classical
      change h'' (isoBareHomeomorph stepIso (stepMap (.vert (Sum.inr k)))) = .vert (a k)
      dsimp only [stepMap]; rw [vertexIdBareMap_vert, isoBareHomeomorph_apply, homBareMap_vert]
      by_cases hk : k = k₀
      · have hstep_k₀ : stepIso.toHom (SimpleGraph.contractProj
            s(Sum.inl (a k₀), Sum.inr k₀) (Sum.inr k)) = Sum.inl (a k₀) := by
          change dite (k = k₀) _ _ = _; exact dite_eq_left hk
        rw [hstep_k₀, hh''_inl, hk]
      · have hstep_k : stepIso.toHom (SimpleGraph.contractProj
            s(Sum.inl (a k₀), Sum.inr k₀) (Sum.inr k)) = Sum.inr ⟨k, hk⟩ := by
          change dite (k = k₀) _ _ = _; exact dite_eq_right hk
        rw [hstep_k, hh''_inr]
    · intro e; rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ w₁ w₂ =>
      have hne_pair : s(Sum.inl w₁, Sum.inl w₂) ≠ s(Sum.inl (a k₀), (Sum.inr k₀ : W ⊕ K)) :=
        fun hp ↦ by rcases Sym2.eq_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      have hstep_edge := vertexIdBareMap_edge_of_ne (G := attachLeaves H a)
        (show (attachLeaves H a).Adj (Sum.inl w₁) (Sum.inl w₂) from H.mem_edgeSet.mp he1) hne_pair
      change h'' (isoBareHomeomorph stepIso
        (stepMap (.edge ⟨s(Sum.inl w₁, Sum.inl w₂), _⟩))) = .edge ⟨s(w₁, w₂), he1⟩
      dsimp only [stepMap] at hstep_edge ⊢
      rw [hstep_edge, isoBareHomeomorph_apply, homBareMap_edge]
      have hsub : ∀ hmem, (⟨Sym2.map stepIso.toHom s(SimpleGraph.contractProj
          s(Sum.inl (a k₀), Sum.inr k₀) (Sum.inl w₁), SimpleGraph.contractProj
          s(Sum.inl (a k₀), Sum.inr k₀) (Sum.inl w₂)), hmem⟩ : (attachLeaves H a').edgeSet) =
          ⟨Sym2.map Sum.inl s(w₁, w₂),
            attachLeaves_inl_mem_edgeSet H a' ⟨s(w₁, w₂), he1⟩⟩ := fun _ ↦ by
        apply Subtype.ext; change Sym2.map stepIso.toHom s(_, _) = Sym2.map Sum.inl s(w₁, w₂)
        rw [Sym2.map_mk, Sym2.map_mk]; rfl
      rw [hsub]; exact hh''_edge ⟨s(w₁, w₂), he1⟩

/-- **Unconditional Incidence-then-Contraction Factorization**: every continuous vertex map
`f : BareRep G → BareRep H` on a finite graph `G` factors as an incidence map followed by a
contraction map (requiring neither connectedness of `G` nor `CollapsesMonoEdges f`). -/
theorem exists_incidence_contraction_factor {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H} (hf_cont : Continuous f)
    (hf_vert : IsVertexMap f) :
    ∃ (U : Type (max u v)) (L' : SimpleGraph U) (g' : BareRep G → BareRep L')
      (h' : BareRep L' → BareRep H),
      IsIncidenceMap g' ∧ IsContractionMap L' H h' ∧ h' ∘ g' = f := by
  classical
  let S_coll := {e : G.edgeSet // f (.edge e) ∈ vertSet H}
  have _ : Finite (Sym2 V) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have _ : Finite S_coll := inferInstance
  let collVert : S_coll → W := fun e ↦ (mem_vertSet_iff.mp e.2).choose
  have hcollVert : ∀ e : S_coll, f (.edge e.1) = .vert (collVert e) :=
    fun e ↦ (mem_vertSet_iff.mp e.2).choose_spec
  let L' := attachLeaves H collVert
  let g'_edge : G.edgeSet → L'.edgeSet := fun e ↦
    if he : f (.edge e) ∈ vertSet H then
      ⟨s(Sum.inl (collVert ⟨e, he⟩), Sum.inr ⟨e, he⟩), L'.mem_edgeSet.mpr rfl⟩
    else
      let he_edge : f (.edge e) ∈ edgeRepSet H :=
        compl_vertSet H ▸ (he : f (.edge e) ∈ (vertSet H)ᶜ)
      let eH : H.edgeSet := (mem_edgeRepSet_iff.mp he_edge).choose
      ⟨Sym2.map Sum.inl eH.1, attachLeaves_inl_mem_edgeSet H collVert eH⟩
  let g' : BareRep G → BareRep L'
    | .vert x => .vert (Sum.inl (vertRestrict hf_vert x))
    | .edge e => .edge (g'_edge e)
  have hg'_cont : Continuous g' := by
    rw [continuous_bareRep_iff_preserves_incidence]; intro v e hve
    rcases continuous_preserves_incidence hf_cont hve with hEq | ⟨w, e', hfv, hfe, hw⟩
    · have he_mem : f (.edge e) ∈ vertSet H := by
        rw [← hEq, ← vert_vertRestrict hf_vert v]; exact vert_mem_vertSet _
      have hg_e : g' (.edge e) = .edge ⟨s(Sum.inl (collVert ⟨e, he_mem⟩),
          Sum.inr ⟨e, he_mem⟩), L'.mem_edgeSet.mpr rfl⟩ := by
        change BareRep.edge (g'_edge e) = _; simp only [g'_edge, dite_eq_left he_mem]
      have hw_eq : collVert ⟨e, he_mem⟩ = vertRestrict hf_vert v :=
        BareRep.vert.inj ((hcollVert ⟨e, he_mem⟩).symm.trans (hEq.symm.trans
          (vert_vertRestrict hf_vert v).symm))
      refine Or.inr ⟨Sum.inl (vertRestrict hf_vert v), _, rfl, hg_e, ?_⟩
      rw [← hw_eq]; exact Sym2.mem_mk_left _ _
    · have he_not : f (.edge e) ∉ vertSet H := by rw [hfe]; exact edge_not_mem_vertSet e'
      have hw_eq : w = vertRestrict hf_vert v :=
        BareRep.vert.inj (hfv.symm.trans (vert_vertRestrict hf_vert v).symm)
      have hg_e : g' (.edge e) =
          .edge ⟨Sym2.map Sum.inl e'.1, attachLeaves_inl_mem_edgeSet H collVert e'⟩ := by
        change BareRep.edge (g'_edge e) = _; simp only [g'_edge, dite_eq_right he_not]
        have he_edge : f (.edge e) ∈ edgeRepSet H :=
          compl_vertSet H ▸ (he_not : f (.edge e) ∈ (vertSet H)ᶜ)
        have heH_eq : (mem_edgeRepSet_iff.mp he_edge).choose = e' :=
          BareRep.edge.inj ((mem_edgeRepSet_iff.mp he_edge).choose_spec.symm.trans hfe)
        congr 1; exact Subtype.ext (congrArg (fun a : H.edgeSet ↦ Sym2.map Sum.inl a.1) heH_eq)
      refine Or.inr ⟨Sum.inl (vertRestrict hf_vert v), _, rfl, hg_e, ?_⟩
      rw [← hw_eq]; exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
  obtain ⟨h', hh'_con, hh'_inl, hh'_inr, hh'_edge⟩ :=
    exists_isContractionMap_attachLeaves (Nat.card S_coll) H collVert rfl
  refine ⟨W ⊕ S_coll, L', g', h',
    isIncidenceMap_iff.mpr
      ⟨hg'_cont, isVertexMap_iff.mpr fun x ↦ ⟨Sum.inl (vertRestrict hf_vert x), rfl⟩,
        isEdgeMap_iff.mpr fun e ↦ ⟨g'_edge e, rfl⟩⟩,
    hh'_con, ?_⟩
  ext x; cases x with
  | vert v => change h' (.vert (Sum.inl (vertRestrict hf_vert v))) = f (.vert v)
              rw [hh'_inl, vert_vertRestrict]
  | edge e =>
    change h' (.edge (g'_edge e)) = f (.edge e)
    by_cases he : f (.edge e) ∈ vertSet H
    · have hg_e : g'_edge e = ⟨s(Sum.inl (collVert ⟨e, he⟩), Sum.inr ⟨e, he⟩),
          L'.mem_edgeSet.mpr rfl⟩ := by simp [g'_edge, he]
      rw [hg_e]
      have hsame : h' (.vert (Sum.inl (collVert ⟨e, he⟩))) = h' (.vert (Sum.inr ⟨e, he⟩)) := by
        rw [hh'_inl, hh'_inr]
      have hadj : L'.Adj (Sum.inl (collVert ⟨e, he⟩)) (Sum.inr ⟨e, he⟩) := rfl
      rw [collapsesMonoEdges_iff.mp hh'_con.collapsesMonoEdges hadj hsame, hh'_inl,
        hcollVert ⟨e, he⟩]
    · have he_edge : f (.edge e) ∈ edgeRepSet H :=
        compl_vertSet H ▸ (he : f (.edge e) ∈ (vertSet H)ᶜ)
      have hg_e : g'_edge e = ⟨Sym2.map Sum.inl ((mem_edgeRepSet_iff.mp he_edge).choose).1,
          attachLeaves_inl_mem_edgeSet H collVert _⟩ := by simp [g'_edge, he]
      rw [hg_e, hh'_edge]; exact (mem_edgeRepSet_iff.mp he_edge).choose_spec.symm

private def bridgeGraph {S : Type u} {W : Type v} (G_S : SimpleGraph S) (H : SimpleGraph W)
    (f₀ : S → W) : SimpleGraph (S ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl x₁, Sum.inl x₂ => G_S.Adj x₁ x₂
    | Sum.inl x, Sum.inr w => w = f₀ x ∨ H.Adj (f₀ x) w
    | Sum.inr w, Sum.inl x => w = f₀ x ∨ H.Adj (f₀ x) w
    | Sum.inr w₁, Sum.inr w₂ => H.Adj w₁ w₂
  symm.symm x y h := by
    cases x <;> cases y <;> [exact G_S.adj_symm h; exact h; exact h; exact H.adj_symm h]
  loopless.irrefl x := by cases x <;> simp

private noncomputable def bridgeGraphStepIso {S : Type u} {W : Type v} {G_S : SimpleGraph S}
    {H : SimpleGraph W} {f₀ : S → W} (hf₀ : IsWeakHom G_S H f₀) (x₀ : S) :
    (bridgeGraph G_S H f₀).contractEdge s(Sum.inl x₀, Sum.inr (f₀ x₀)) ≃g
      bridgeGraph (G_S.induce {x : S | x ≠ x₀}) H (fun x ↦ f₀ x.1) := by
  classical
  let S' : Set S := {x | x ≠ x₀}
  let toFun0 : S ⊕ W → S' ⊕ W
    | Sum.inl x => if hx : x = x₀ then Sum.inr (f₀ x₀) else Sum.inl ⟨x, hx⟩
    | Sum.inr w => Sum.inr w
  let invFun0 : S' ⊕ W → S ⊕ W | Sum.inl x => Sum.inl x.1 | Sum.inr w => Sum.inr w
  refine contractEdgeIsoOfRel (Sum.inl x₀) (Sum.inr (f₀ x₀)) toFun0 invFun0
    (fun a b hab ↦ ?_) (fun a ↦ ?_) (fun z ↦ ?_) (fun z₁ z₂ hz ↦ ?_) (fun p q hpq hne ↦ ?_)
  · rcases SimpleGraph.edgeSetoid_rel_iff.mp hab with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [toFun0]
  · cases a with
    | inr _ => exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inl rfl)
    | inl x =>
      by_cases hx : x = x₀
      · subst hx; simp only [toFun0, dite_eq_left, invFun0]
        exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inr Sym2.eq_swap)
      · simp only [toFun0, dite_eq_right hx, invFun0]
        exact SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inl rfl)
  · cases z with
    | inl x => change toFun0 (Sum.inl x.1) = Sum.inl x; have hx : x.1 ≠ x₀ := x.2; simp [toFun0, hx]
    | inr _ => rfl
  · refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases SimpleGraph.edgeSetoid_rel_iff.mp hr with heq | hpair
      · cases z₁ <;> cases z₂ <;> simp only [invFun0] at heq
        · exact G_S.ne_of_adj hz (Sum.inl.inj heq)
        · cases heq
        · cases heq
        · exact H.ne_of_adj hz (Sum.inr.inj heq)
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases z₁ <;> simp only [invFun0] at h1
          · exact ‹S'›.2 (Sum.inl.inj h1)
          · cases h1
        · cases z₂ <;> simp only [invFun0] at h2
          · exact ‹S'›.2 (Sum.inl.inj h2)
          · cases h2
    · cases z₁ <;> cases z₂ <;> exact hz
  · cases p with
    | inl xp => cases q with
      | inl xq =>
        by_cases hxp : xp = x₀ <;> by_cases hxq : xq = x₀
        · subst hxp hxq; exact False.elim (hpq.ne rfl)
        · subst hxp; simp only [toFun0, dite_eq_left, dite_eq_right hxq]
          exact (isWeakHom_iff.mp hf₀ hpq).imp id H.adj_symm
        · subst hxq; simp only [toFun0, dite_eq_right hxp, dite_eq_left]
          exact (isWeakHom_iff.mp hf₀ hpq).imp Eq.symm id
        · simp only [toFun0, dite_eq_right hxp, dite_eq_right hxq]; exact hpq
      | inr wq =>
        by_cases hxp : xp = x₀
        · subst hxp; simp only [toFun0, dite_eq_left]
          exact (hpq : wq = f₀ xp ∨ H.Adj (f₀ xp) wq).resolve_left fun h ↦
            hne (SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inr (by rw [h])))
        · simp only [toFun0, dite_eq_right hxp]; exact hpq
    | inr wp => cases q with
      | inl xq =>
        by_cases hxq : xq = x₀
        · subst hxq; simp only [toFun0, dite_eq_left]
          exact ((hpq : wp = f₀ xq ∨ H.Adj (f₀ xq) wp).resolve_left fun h ↦
            hne (SimpleGraph.edgeSetoid_rel_iff.mpr (Or.inr (by rw [h, Sym2.eq_swap])))).symm
        · simp only [toFun0, dite_eq_right hxq]; exact hpq
      | inr _ => exact hpq

private lemma exists_isContractionMap_bridgeGraph :
    ∀ (n : ℕ) {S : Type u} {W : Type v} [Finite S] (G_S : SimpleGraph S) (H : SimpleGraph W)
      (f₀ : S → W), Nat.card S = n → IsWeakHom G_S H f₀ →
      ∃ h' : BareRep (bridgeGraph G_S H f₀) → BareRep H,
        IsContractionMap (bridgeGraph G_S H f₀) H h' ∧
        (∀ x : S, h' (.vert (Sum.inl x)) = .vert (f₀ x)) ∧
        (∀ w : W, h' (.vert (Sum.inr w)) = .vert w) := by
  intro n
  induction n with
  | zero =>
    intro S W hS G_S H f₀ hn _
    have hs_empty : IsEmpty S := isEmpty_of_finite_natCard_eq_zero hn
    let iso : bridgeGraph G_S H f₀ ≃g H :=
      { toFun := Sum.elim isEmptyElim id, invFun := Sum.inr
        left_inv := fun x ↦ by cases x with | inl s => exact isEmptyElim s | inr _ => rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          cases x with
          | inl s => exact isEmptyElim s
          | inr _ => exact (by cases y with | inl s => exact isEmptyElim s | inr _ => rfl) }
    exact ⟨isoBareHomeomorph iso, IsContractionMap.iso iso, fun s ↦ isEmptyElim s,
      fun w ↦ by rw [isoBareHomeomorph_apply, homBareMap_vert]; rfl⟩
  | succ m ih =>
    intro S W hS G_S H f₀ hn hf₀
    have hne_S : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
    let x₀ : S := hne_S.some
    let S' : Set S := {x | x ≠ x₀}
    let G' := G_S.induce S'
    let f₀' : S' → W := fun x ↦ f₀ x.1
    have hcard_S' : Nat.card S' = m := by
      change Nat.card {x : S // x ≠ x₀} = m; have hsum := natCard_ne_subtype_add_one x₀; omega
    obtain ⟨h'', hh''_con, hh''_inl, hh''_inr⟩ :=
      ih (S := S') G' H f₀' hcard_S' (isWeakHom_iff.mpr fun _ _ h ↦ isWeakHom_iff.mp hf₀ h)
    let stepIso := bridgeGraphStepIso hf₀ x₀
    have hadj_step : (bridgeGraph G_S H f₀).Adj (Sum.inl x₀) (Sum.inr (f₀ x₀)) := Or.inl rfl
    let stepMap := vertexIdBareMap (bridgeGraph G_S H f₀) (Sum.inl x₀) (Sum.inr (f₀ x₀))
    refine ⟨(h'' ∘ isoBareHomeomorph stepIso) ∘ stepMap,
      IsContractionMap.step hadj_step (hh''_con.comp (IsContractionMap.iso stepIso)), ?_, ?_⟩
    · intro x; classical
      change h'' (isoBareHomeomorph stepIso (stepMap (.vert (Sum.inl x)))) = .vert (f₀ x)
      dsimp only [stepMap]; rw [vertexIdBareMap_vert, isoBareHomeomorph_apply, homBareMap_vert]
      by_cases hx : x = x₀
      · have hstep : stepIso.toHom (SimpleGraph.contractProj
            s(Sum.inl x₀, Sum.inr (f₀ x₀)) (Sum.inl x)) = Sum.inr (f₀ x₀) := by
          change dite (x = x₀) _ _ = _; exact dite_eq_left hx
        rw [hstep, hh''_inr, hx]
      · have hstep : stepIso.toHom (SimpleGraph.contractProj
            s(Sum.inl x₀, Sum.inr (f₀ x₀)) (Sum.inl x)) = Sum.inl ⟨x, hx⟩ := by
          change dite (x = x₀) _ _ = _; exact dite_eq_right hx
        rw [hstep, hh''_inl]
    · intro w
      change h'' (isoBareHomeomorph stepIso (stepMap (.vert (Sum.inr w)))) = .vert w
      dsimp only [stepMap]; rw [vertexIdBareMap_vert, isoBareHomeomorph_apply, homBareMap_vert]
      exact hh''_inr w

/-- **Faithful Incidence-then-Contraction Factorization**: every continuous vertex map
`f : BareRep G → BareRep H` on a finite graph `G` that collapses monochromatic edges factors as a
faithful incidence map followed by a contraction map. -/
theorem exists_faithfulIncidence_contraction_factor {V : Type u} {W : Type v} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H} (hf_cont : Continuous f)
    (hf_vert : IsVertexMap f) (hf_col : CollapsesMonoEdges f) :
    ∃ (U : Type (max u v)) (L' : SimpleGraph U) (g' : BareRep G → BareRep L')
      (h' : BareRep L' → BareRep H),
      IsFaithfulIncidenceMap g' ∧ IsContractionMap L' H h' ∧ h' ∘ g' = f := by
  let f₀ := vertRestrict hf_vert
  let L' := bridgeGraph G H f₀
  let homInl : G →g L' := ⟨Sum.inl, fun h ↦ h⟩
  let g' := homBareMap homInl
  have hf₀ : IsWeakHom G H f₀ := isWeakHom_vertRestrict hf_cont hf_vert
  obtain ⟨h', hh'_con, hh'_inl, _⟩ :=
    exists_isContractionMap_bridgeGraph (Nat.card V) G H f₀ rfl hf₀
  refine ⟨V ⊕ W, L', g', h', isFaithfulIncidenceMap_homBareMap homInl, hh'_con, ?_⟩
  have hcomp_cont : Continuous (h' ∘ g') := hh'_con.continuous.comp (continuous_homBareMap homInl)
  have hcomp_vert : IsVertexMap (h' ∘ g') := isVertexMap_iff.mpr fun v ↦ by
    change ∃ w, h' (homBareMap homInl (.vert v)) = .vert w
    rw [homBareMap_vert]; exact ⟨f₀ v, hh'_inl v⟩
  have hcomp_col : CollapsesMonoEdges (h' ∘ g') := collapsesMonoEdges_iff.mpr fun a b hab heq ↦ by
    have hge : homBareMap homInl (.edge ⟨s(a, b), hab⟩) =
        .edge ⟨s(Sum.inl a, Sum.inl b), hab⟩ := by
      rw [homBareMap_edge]; exact congrArg BareRep.edge (Subtype.ext (Sym2.map_mk homInl a b))
    change h' (homBareMap homInl (.edge ⟨s(a, b), hab⟩)) = h' (homBareMap homInl (.vert a))
    rw [hge, homBareMap_vert]
    rw [Function.comp_apply, Function.comp_apply, show g' (.vert a) = .vert (Sum.inl a) from
      homBareMap_vert homInl a, show g' (.vert b) = .vert (Sum.inl b) from
      homBareMap_vert homInl b] at heq
    exact collapsesMonoEdges_iff.mp hh'_con.collapsesMonoEdges
      (show L'.Adj (Sum.inl a) (Sum.inl b) from hab) heq
  have hvert_eq : vertRestrict hcomp_vert = vertRestrict hf_vert := by
    ext v
    apply BareRep.vert.inj
    rw [vert_vertRestrict hcomp_vert v, vert_vertRestrict hf_vert v]
    change h' (homBareMap homInl (.vert v)) = f (.vert v)
    rw [homBareMap_vert]
    exact (hh'_inl v).trans (vert_vertRestrict hf_vert v)
  rw [eq_weakHomBareMap_of_collapsesMonoEdges hcomp_cont hcomp_vert hcomp_col,
    eq_weakHomBareMap_of_collapsesMonoEdges hf_cont hf_vert hf_col]
  congr 1

end Factorization

/-! ### Preimage Structure of Vertex Fibers -/

section PreimageStructure

/-- **Connected-Component Partition of Vertex Fibers**: for a continuous map
`f : BareRep G → BareRep H` on a finite graph `G` collapsing monochromatic edges, the vertex fiber
`{u | f (.vert u) = .vert w}` decomposes into `k` pairwise disjoint connected induced components
with no edges between distinct components, and `f ⁻¹' {.vert w}` equals the union of their bare
representations. -/
theorem exists_connected_component_partition_vert_fiber {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf_cont : Continuous f) (hf_col : CollapsesMonoEdges f) (w : W) :
    ∃ (k : ℕ) (C : Fin k → Set V),
      (⋃ i, C i = {u : V | f (.vert u) = .vert w}) ∧
      (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ∧
      f ⁻¹' ({.vert w} : Set (BareRep H)) =
        ⋃ i, subgraphBareSet (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) (C i)) := by
  classical
  let U : Set V := {u | f (.vert u) = .vert w}
  let G_U := G.induce U
  have _ : Finite G_U.ConnectedComponent :=
    Finite.of_surjective G_U.connectedComponentMk Quot.exists_rep
  obtain ⟨k, ⟨eqv⟩⟩ := Finite.exists_equiv_fin G_U.ConnectedComponent
  let C : Fin k → Set V := fun i ↦ Subtype.val '' (eqv.symm i).supp
  have hmem_C : ∀ {i : Fin k} {u : V}, u ∈ C i ↔ ∃ hu : u ∈ U,
      G_U.connectedComponentMk ⟨u, hu⟩ = eqv.symm i := by
    intro i u; constructor
    · rintro ⟨⟨v, hv⟩, hvs, rfl⟩; exact ⟨hv, hvs⟩
    · rintro ⟨hu, hmk⟩; exact ⟨⟨u, hu⟩, hmk, rfl⟩
  refine ⟨k, C, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, hmem_C]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨eqv (G_U.connectedComponentMk ⟨u, hu⟩),
      hu, (eqv.symm_apply_apply _).symm⟩⟩
  · intro i
    let iso : G.induce (C i) ≃g (eqv.symm i).toSimpleGraph :=
      { toFun := fun x ↦ ⟨⟨x.1, (hmem_C.mp x.2).1⟩, (hmem_C.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1.1, hmem_C.mpr ⟨x.1.2, x.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mpr (eqv.symm i).connected_toSimpleGraph
  · intro i j hij
    refine Set.disjoint_left.mpr fun u hui huj ↦ hij (eqv.symm.injective ?_)
    obtain ⟨_, h1⟩ := hmem_C.mp hui; obtain ⟨_, h2⟩ := hmem_C.mp huj
    exact h1.symm.trans h2
  · intro i j hij u hui v hvj hadj
    obtain ⟨hu, h1⟩ := hmem_C.mp hui; obtain ⟨hv, h2⟩ := hmem_C.mp hvj
    have hcomp : G_U.connectedComponentMk ⟨u, hu⟩ = G_U.connectedComponentMk ⟨v, hv⟩ :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hij (eqv.symm.injective (h1.symm.trans (hcomp.trans h2)))
  · rw [preimage_singleton_vert_eq_subgraphBareSet_induce hf_cont hf_col w]
    ext x
    cases x with
    | vert v =>
      simp only [Set.mem_iUnion, vert_mem_subgraphBareSet_iff, SimpleGraph.Subgraph.induce_verts,
        hmem_C]
      exact ⟨fun hv ↦ ⟨eqv (G_U.connectedComponentMk ⟨v, hv⟩), hv,
        (eqv.symm_apply_apply _).symm⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
    | edge e =>
      rcases e with ⟨e1, he1⟩
      induction e1 using Sym2.ind with | _ a b =>
      simp only [Set.mem_iUnion, edge_mem_subgraphBareSet_iff, SimpleGraph.Subgraph.mem_edgeSet,
        SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj, Set.mem_ofPred_eq, hmem_C]
      constructor
      · rintro ⟨ha, hb, hab⟩
        refine ⟨eqv (G_U.connectedComponentMk ⟨a, ha⟩), ⟨ha, (eqv.symm_apply_apply _).symm⟩,
          ⟨hb, ?_⟩, hab⟩
        rw [eqv.symm_apply_apply]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show G_U.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).symm
      · rintro ⟨_, ⟨ha, _⟩, ⟨hb, _⟩, hab⟩; exact ⟨ha, hb, hab⟩

/-- Counterexample showing that without `CollapsesMonoEdges`, the full preimage
`danglingIncidenceMapK2 ⁻¹' {.vert 0}` strictly disagrees with the bare representation of the
induced subgraph on `{u | danglingIncidenceMapK2 (.vert u) = .vert 0}`. -/
theorem not_preimage_eq_iUnion_induce_danglingIncidenceMapK2 :
    danglingIncidenceMapK2 ⁻¹' ({.vert 0} : Set (BareRep (SimpleGraph.completeGraph (Fin 2)))) ≠
      subgraphBareSet (SimpleGraph.Subgraph.induce
        (⊤ : (SimpleGraph.completeGraph (Fin 2)).Subgraph)
        {u : Fin 2 | danglingIncidenceMapK2 (.vert u) = .vert 0}) := by
  intro heq
  have hadj : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by decide
  have hmem_rhs : (.edge ⟨s(0, 1), hadj⟩ : BareRep (SimpleGraph.completeGraph (Fin 2))) ∈
      subgraphBareSet (SimpleGraph.Subgraph.induce
        (⊤ : (SimpleGraph.completeGraph (Fin 2)).Subgraph)
        {u : Fin 2 | danglingIncidenceMapK2 (.vert u) = .vert 0}) := by
    rw [edge_mem_subgraphBareSet_iff, SimpleGraph.Subgraph.mem_edgeSet,
      SimpleGraph.Subgraph.induce_adj]
    exact ⟨rfl, rfl, hadj⟩
  rw [← heq] at hmem_rhs
  have hval : danglingIncidenceMapK2 (.edge ⟨s(0, 1), hadj⟩) = .vert 0 :=
    Set.mem_singleton_iff.mp hmem_rhs
  have hactual : danglingIncidenceMapK2 (.edge ⟨s(0, 1), hadj⟩) = .edge ⟨s(0, 1), hadj⟩ := rfl
  rw [hactual] at hval; cases hval

/-- **Complete Independent-Set Partition of Vertex Fibers**: for any map
`f : BareRep G → BareRep H` on a finite graph `G` and `w : W`, the vertex fiber
`{u | f (.vert u) = .vert w}` partitions into `l` pairwise disjoint nonempty independent sets of
`G` (given by an optimal vertex coloring of the induced fiber subgraph) with at least one edge of
`G` between every pair of distinct color classes. -/
theorem exists_complete_indepSet_partition_vert_fiber {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : BareRep G → BareRep H) (w : W) :
    ∃ (l : ℕ) (S : Fin l → Set V),
      (⋃ i, S i = {u : V | f (.vert u) = .vert w}) ∧
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i, G.IsIndepSet (S i)) ∧
      (∀ i, (S i).Nonempty) ∧
      ∀ i j, i < j → ∃ u ∈ S i, ∃ v ∈ S j, G.Adj u v := by
  classical
  let U : Set V := {u | f (.vert u) = .vert w}
  let G_U := G.induce U
  let l := ENat.toNat G_U.chromaticNumber
  have hcol : G_U.Colorable l := G_U.colorable_chromaticNumber_of_fintype
  let C : G_U.Coloring (Fin l) := hcol.some
  let S : Fin l → Set V := fun i ↦ Subtype.val '' C.colorClass i
  have hchr_ne_top : G_U.chromaticNumber ≠ ⊤ := by
    have _ : Fintype U := Fintype.ofFinite U
    exact ne_top_of_le_ne_top (WithTop.natCast_ne_top _)
      (SimpleGraph.colorable_of_fintype G_U).chromaticNumber_le
  have hchr_eq : (l : ℕ∞) = G_U.chromaticNumber := ENat.natCast_toNat hchr_ne_top
  have hsurj : Function.Surjective C :=
    (G_U.chromaticNumber_eq_iff_forall_surjective hcol).mp hchr_eq.symm C
  have hmem_S : ∀ {i : Fin l} {u : V}, u ∈ S i ↔ ∃ hu : u ∈ U, C ⟨u, hu⟩ = i := by
    intro i u; constructor
    · rintro ⟨⟨v, hv⟩, hvc, rfl⟩; exact ⟨hv, hvc⟩
    · rintro ⟨hu, hvc⟩; exact ⟨⟨u, hu⟩, hvc, rfl⟩
  refine ⟨l, S, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, hmem_S]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨C ⟨u, hu⟩, hu, rfl⟩⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun u hui huj ↦ hij ?_
    obtain ⟨_, h1⟩ := hmem_S.mp hui; obtain ⟨_, h2⟩ := hmem_S.mp huj; exact h1.symm.trans h2
  · intro i u hui v hvj _ hadj
    obtain ⟨hu, h1⟩ := hmem_S.mp hui; obtain ⟨hv, h2⟩ := hmem_S.mp hvj
    exact C.valid (G := G_U) (show G_U.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) (h1.trans h2.symm)
  · intro i; obtain ⟨⟨u, hu⟩, hcu⟩ := hsurj i; exact ⟨u, hmem_S.mpr ⟨hu, hcu⟩⟩
  · intro i j hij
    by_contra hno
    push Not at hno
    let D : G_U.Coloring {a : Fin l // a ≠ j} :=
      SimpleGraph.Coloring.mk
        (fun x ↦ if hx : C x = j then ⟨i, hij.ne⟩ else ⟨C x, hx⟩)
        (fun {x y} hadj hxy ↦ by
          by_cases hx : C x = j <;> by_cases hy : C y = j
          · exact C.valid hadj (hx.trans hy.symm)
          · simp only [dite_eq_left hx, dite_eq_right hy, Subtype.mk.injEq] at hxy
            exact hno y.1 (hmem_S.mpr ⟨y.2, hxy.symm⟩) x.1 (hmem_S.mpr ⟨x.2, hx⟩)
              (G.adj_symm hadj)
          · simp only [dite_eq_right hx, dite_eq_left hy, Subtype.mk.injEq] at hxy
            exact hno x.1 (hmem_S.mpr ⟨x.2, hxy⟩) y.1 (hmem_S.mpr ⟨y.2, hy⟩) hadj
          · simp only [dite_eq_right hx, dite_eq_right hy, Subtype.mk.injEq] at hxy
            exact C.valid hadj hxy)
    have hl_pos : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le i.1)
      ((Fin.lt_def.mp hij).trans j.isLt)
    have hcard : Fintype.card {a : Fin l // a ≠ j} = l - 1 := by
      have hsum := Fintype.card_subtype_compl (fun a : Fin l ↦ a = j)
      have h1 : Fintype.card {a : Fin l // a = j} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨a, ha⟩ ↦ Subtype.ext ha⟩
      change Fintype.card {a : Fin l // ¬a = j} = l - 1
      rw [hsum, Fintype.card_fin, h1]
    have hcol' : G_U.Colorable (l - 1) := by have hc := D.colorable; rwa [hcard] at hc
    have hle : G_U.chromaticNumber ≤ ((l - 1 : ℕ) : ℕ∞) := hcol'.chromaticNumber_le
    rw [← hchr_eq] at hle
    exact not_le_of_gt (Nat.cast_lt.mpr (by omega) : ((l - 1 : ℕ) : ℕ∞) < l) hle

end PreimageStructure

/-! ### Uniqueness of Contraction-Incidence Factorization -/

section FactorizationUniqueness

private lemma eq_of_contraction_incidence_factor_eq
    {V : Type u} {W : Type v} {A : Type u₁} {B : Type u₂}
    {G : SimpleGraph V} {H : SimpleGraph W} {M₁ : SimpleGraph A} {M₂ : SimpleGraph B}
    {f : BareRep G → BareRep H}
    {p₁ : BareRep G → BareRep M₁} {q₁ : BareRep M₁ → BareRep H}
    {p₂ : BareRep G → BareRep M₂} {q₂ : BareRep M₂ → BareRep H}
    (hp₁ : IsContractionMap G M₁ p₁) (hq₁ : IsIncidenceMap q₁) (hfp₁ : q₁ ∘ p₁ = f)
    (hp₂ : IsContractionMap G M₂ p₂) (hq₂ : IsIncidenceMap q₂) (hfp₂ : q₂ ∘ p₂ = f)
    {a b : V} (hab : p₁ (.vert a) = p₁ (.vert b)) : p₂ (.vert a) = p₂ (.vert b) := by
  obtain ⟨m₁, hm₁⟩ := isVertexMap_iff.mp hp₁.isVertexMap a
  have hb : p₁ (.vert b) = .vert m₁ := hab.symm.trans hm₁
  have hconn := (hp₁.preimage_vert_eq_induce_and_connected m₁).2
  obtain ⟨wlk⟩ := hconn ⟨a, hm₁⟩ ⟨b, hb⟩
  have hwalk : ∀ {x y : {x : V | p₁ (.vert x) = .vert m₁}},
      (G.induce {x : V | p₁ (.vert x) = .vert m₁}).Walk x y →
        p₂ (.vert x.1) = p₂ (.vert y.1) := by
    intro x y wp
    induction wp with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      refine Eq.trans ?_ ih
      have hadj : G.Adj x.1 y.1 := hxy
      have hp₁e : p₁ (.edge ⟨s(x.1, y.1), hadj⟩) = .vert m₁ :=
        (collapsesMonoEdges_iff.mp hp₁.collapsesMonoEdges hadj (x.2.trans y.2.symm)).trans x.2
      obtain ⟨w, hw⟩ := isVertexMap_iff.mp (isIncidenceMap_iff.mp hq₁).2.1 m₁
      have hfe : f (.edge ⟨s(x.1, y.1), hadj⟩) = .vert w := by
        rw [← hfp₁, Function.comp_apply, hp₁e, hw]
      have hp₂e_vert : ∃ m₂ : B, p₂ (.edge ⟨s(x.1, y.1), hadj⟩) = .vert m₂ := by
        cases hval : p₂ (.edge ⟨s(x.1, y.1), hadj⟩) with
        | vert m₂ => exact ⟨m₂, rfl⟩
        | edge e₂ =>
          rcases isEdgeMap_iff.mp (isIncidenceMap_iff.mp hq₂).2.2 e₂ with ⟨eH, heH⟩
          have hcontra : (.edge eH : BareRep H) = .vert w := by
            rw [← heH, ← hval, ← Function.comp_apply (f := q₂), hfp₂, hfe]
          cases hcontra
      obtain ⟨m₂, hm₂⟩ := hp₂e_vert
      have hx := continuous_preserves_incidence hp₂.continuous
        (e := ⟨s(x.1, y.1), hadj⟩) (Sym2.mem_mk_left x.1 y.1)
      have hy := continuous_preserves_incidence hp₂.continuous
        (e := ⟨s(x.1, y.1), hadj⟩) (Sym2.mem_mk_right x.1 y.1)
      rw [hm₂] at hx hy
      exact (hx.elim id fun ⟨_, _, _, h, _⟩ ↦ nomatch h).trans
        (hy.elim id fun ⟨_, _, _, h, _⟩ ↦ nomatch h).symm
  exact hwalk wlk

/-- Canonical graph isomorphism between the intermediate graphs `L₁` and `L₂` of any two
contraction-followed-by-incidence factorizations of the same map `f : BareRep G → BareRep H`. -/
@[nolint defsWithUnderscore]
noncomputable def isoOfContractionIncidenceFactor
    {V : Type u} {U₁ : Type u₁} {U₂ : Type u₂} {W : Type v}
    {G : SimpleGraph V} {L₁ : SimpleGraph U₁} {L₂ : SimpleGraph U₂} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} {g₁ : BareRep G → BareRep L₁} {h₁ : BareRep L₁ → BareRep H}
    {g₂ : BareRep G → BareRep L₂} {h₂ : BareRep L₂ → BareRep H}
    (hg₁ : IsContractionMap G L₁ g₁) (hh₁ : IsIncidenceMap h₁) (hf₁ : h₁ ∘ g₁ = f)
    (hg₂ : IsContractionMap G L₂ g₂) (hh₂ : IsIncidenceMap h₂) (hf₂ : h₂ ∘ g₂ = f) :
    L₁ ≃g L₂ :=
  let toV (u₁ : U₁) : V := (hg₁.vert_surjective u₁).choose
  let invV (u₂ : U₂) : V := (hg₂.vert_surjective u₂).choose
  let toF (u₁ : U₁) : U₂ := (isVertexMap_iff.mp hg₂.isVertexMap (toV u₁)).choose
  let invF (u₂ : U₂) : U₁ := (isVertexMap_iff.mp hg₁.isVertexMap (invV u₂)).choose
  have htoV : ∀ u₁, g₁ (.vert (toV u₁)) = .vert u₁ :=
    fun u₁ ↦ (hg₁.vert_surjective u₁).choose_spec
  have hinvV : ∀ u₂, g₂ (.vert (invV u₂)) = .vert u₂ :=
    fun u₂ ↦ (hg₂.vert_surjective u₂).choose_spec
  have htoF : ∀ u₁, g₂ (.vert (toV u₁)) = .vert (toF u₁) :=
    fun u₁ ↦ (isVertexMap_iff.mp hg₂.isVertexMap (toV u₁)).choose_spec
  have hinvF : ∀ u₂, g₁ (.vert (invV u₂)) = .vert (invF u₂) :=
    fun u₂ ↦ (isVertexMap_iff.mp hg₁.isVertexMap (invV u₂)).choose_spec
  have h12 : ∀ {a b : V}, g₁ (.vert a) = g₁ (.vert b) → g₂ (.vert a) = g₂ (.vert b) :=
    eq_of_contraction_incidence_factor_eq hg₁ hh₁ hf₁ hg₂ hh₂ hf₂
  have h21 : ∀ {a b : V}, g₂ (.vert a) = g₂ (.vert b) → g₁ (.vert a) = g₁ (.vert b) :=
    eq_of_contraction_incidence_factor_eq hg₂ hh₂ hf₂ hg₁ hh₁ hf₁
  have hleft : Function.LeftInverse invF toF := fun u₁ ↦ BareRep.vert.inj (G := L₁) <| by
    have h := h21 ((hinvV (toF u₁)).trans (htoF u₁).symm)
    rw [hinvF (toF u₁), htoV u₁] at h; exact h
  have hright : Function.RightInverse invF toF := fun u₂ ↦ BareRep.vert.inj (G := L₂) <| by
    have h := h12 ((htoV (invF u₂)).trans (hinvF u₂).symm)
    rw [htoF (invF u₂), hinvV u₂] at h; exact h
  { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright
    map_rel_iff' := fun {u₁ v₁} ↦ by
      change L₂.Adj (toF u₁) (toF v₁) ↔ L₁.Adj u₁ v₁
      rw [hg₂.adj_iff, hg₁.adj_iff]
      constructor
      · rintro ⟨hne, a, b, hab, ha, hb⟩
        refine ⟨mt (congrArg toF) hne, a, b, hab, ?_, ?_⟩
        · rw [← htoV u₁]; exact h21 (ha.trans (htoF u₁).symm)
        · rw [← htoV v₁]; exact h21 (hb.trans (htoF v₁).symm)
      · rintro ⟨hne, a, b, hab, ha, hb⟩
        refine ⟨fun heq ↦ hne ((hleft u₁).symm.trans ((congrArg invF heq).trans (hleft v₁))),
          a, b, hab, ?_, ?_⟩
        · rw [← htoF u₁]; exact h12 (ha.trans (htoV u₁).symm)
        · rw [← htoF v₁]; exact h12 (hb.trans (htoV v₁).symm) }

/-- **Uniqueness of Contraction-Incidence Factorization**: any two contraction-followed-by-incidence
factorizations of the same map `f : BareRep G → BareRep H` have isomorphic intermediate graphs
`L₁ ≃g L₂`. -/
theorem nonempty_iso_of_contraction_incidence_factor
    {V : Type u} {U₁ : Type u₁} {U₂ : Type u₂} {W : Type v}
    {G : SimpleGraph V} {L₁ : SimpleGraph U₁} {L₂ : SimpleGraph U₂} {H : SimpleGraph W}
    {f : BareRep G → BareRep H} {g₁ : BareRep G → BareRep L₁} {h₁ : BareRep L₁ → BareRep H}
    {g₂ : BareRep G → BareRep L₂} {h₂ : BareRep L₂ → BareRep H}
    (hg₁ : IsContractionMap G L₁ g₁) (hh₁ : IsIncidenceMap h₁) (hf₁ : h₁ ∘ g₁ = f)
    (hg₂ : IsContractionMap G L₂ g₂) (hh₂ : IsIncidenceMap h₂) (hf₂ : h₂ ∘ g₂ = f) :
    Nonempty (L₁ ≃g L₂) :=
  ⟨isoOfContractionIncidenceFactor hg₁ hh₁ hf₁ hg₂ hh₂ hf₂⟩

end FactorizationUniqueness

/-! ### Weak Graph Homomorphism Characterization -/

section WeakHomCharacterization

/-- Counterexample map $B(K_2) \to B(K_2)$ sending both vertices to `.vert 0` (so its vertex
restriction is a constant weak homomorphism) while sending the edge `s(0, 1)` to `.vert 1`. -/
@[nolint defsWithUnderscore]
def nonContinuousWeakHomMapK2 :
    BareRep (SimpleGraph.completeGraph (Fin 2)) → BareRep (SimpleGraph.completeGraph (Fin 2))
  | .vert _ => .vert 0
  | .edge _ => .vert 1

/-- Counterexample to the literal converse of the weak-homomorphism characterization:
`nonContinuousWeakHomMapK2` is a vertex map whose vertex restriction is a weak graph homomorphism,
yet it is not continuous. -/
theorem exists_isVertexMap_isWeakHom_not_continuous :
    ∃ (f : BareRep (SimpleGraph.completeGraph (Fin 2)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)))
      (hf : IsVertexMap f),
      IsWeakHom (SimpleGraph.completeGraph (Fin 2)) (SimpleGraph.completeGraph (Fin 2))
        (vertRestrict hf) ∧ ¬ Continuous f := by
  have hf : IsVertexMap nonContinuousWeakHomMapK2 := isVertexMap_iff.mpr fun _ ↦ ⟨0, rfl⟩
  refine ⟨nonContinuousWeakHomMapK2, hf, ?_, ?_⟩
  · rw [isWeakHom_iff]; intro u v _
    left
    apply BareRep.vert.inj
    rw [vert_vertRestrict hf u, vert_vertRestrict hf v]
    rfl
  · intro hcont
    have hadj : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by decide
    have hinc := continuous_preserves_incidence hcont
      (e := ⟨s(0, 1), hadj⟩) (Sym2.mem_mk_left 0 1)
    rcases hinc with hEq | ⟨_, _, _, heq, _⟩
    · have h0 : nonContinuousWeakHomMapK2 (.vert 0) = .vert 0 := rfl
      have h1 : nonContinuousWeakHomMapK2 (.edge ⟨s(0, 1), hadj⟩) = .vert 1 := rfl
      rw [h0, h1] at hEq
      cases BareRep.vert.inj hEq
    · have h1 : nonContinuousWeakHomMapK2 (.edge ⟨s(0, 1), hadj⟩) = .vert 1 := rfl
      rw [h1] at heq
      cases heq

/-- **Weak Homomorphism Extension Characterization**: a map `f₀ : V → W` between vertex sets is a
weak graph homomorphism from `G` to `H` if and only if it extends to a continuous map
`f : BareRep G → BareRep H` satisfying `f (.vert u) = .vert (f₀ u)` for all `u : V`. -/
theorem isWeakHom_iff_exists_continuous_bareRep {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f₀ : V → W} :
    IsWeakHom G H f₀ ↔
      ∃ f : BareRep G → BareRep H, Continuous f ∧ ∀ u : V, f (.vert u) = .vert (f₀ u) := by
  constructor
  · intro hf₀
    exact ⟨weakHomBareMap hf₀, continuous_weakHomBareMap hf₀, weakHomBareMap_vert hf₀⟩
  · rintro ⟨f, hf_cont, hf_eq⟩
    have hf_vert : IsVertexMap f := isVertexMap_iff.mpr fun u ↦ ⟨f₀ u, hf_eq u⟩
    have hrest : vertRestrict hf_vert = f₀ := by
      ext u; apply BareRep.vert.inj; rw [vert_vertRestrict hf_vert u, hf_eq u]
    simpa [hrest] using isWeakHom_vertRestrict hf_cont hf_vert

/-- **Sharp Continuity Criterion for Monochromatic-Edge-Collapsing Vertex Maps**: a vertex map
`f : BareRep G → BareRep H` that collapses monochromatic edges is continuous if and only if
`vertRestrict hf` is a weak graph homomorphism and every non-monochromatic edge `s(u, v)` maps to
the corresponding edge `s(vertRestrict hf u, vertRestrict hf v)` in `H`. -/
theorem continuous_of_isVertexMap_of_collapsesMonoEdges_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : BareRep G → BareRep H} (hf : IsVertexMap f)
    (hcol : CollapsesMonoEdges f) :
    Continuous f ↔
      IsWeakHom G H (vertRestrict hf) ∧
      ∀ ⦃u v : V⦄ (hadj : G.Adj u v), vertRestrict hf u ≠ vertRestrict hf v →
        ∃ h' : H.Adj (vertRestrict hf u) (vertRestrict hf v),
          f (.edge ⟨s(u, v), hadj⟩) = .edge ⟨s(vertRestrict hf u, vertRestrict hf v), h'⟩ := by
  constructor
  · intro hcont
    exact ⟨isWeakHom_vertRestrict hcont hf,
      fun _ _ hadj hne ↦ continuous_isVertexMap_edge_image_ne hcont hf hadj hne⟩
  · rintro ⟨_, hedge⟩
    rw [continuous_bareRep_iff_preserves_incidence]
    intro v ⟨e1, he1⟩ hve
    induction e1 using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he1
    by_cases hmono : vertRestrict hf a = vertRestrict hf b
    · have hfab : f (.vert a) = f (.vert b) := by
        rw [← vert_vertRestrict hf a, ← vert_vertRestrict hf b, hmono]
      have hcol_e := collapsesMonoEdges_iff.mp hcol hab hfab
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact Or.inl hcol_e.symm
      · exact Or.inl (hcol_e.trans hfab).symm
    · obtain ⟨h', he'⟩ := hedge hab hmono
      refine Or.inr ⟨vertRestrict hf v, ⟨s(vertRestrict hf a, vertRestrict hf b), h'⟩,
        (vert_vertRestrict hf v).symm, he', ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _

end WeakHomCharacterization

end Papers.arxiv_2507_13968
