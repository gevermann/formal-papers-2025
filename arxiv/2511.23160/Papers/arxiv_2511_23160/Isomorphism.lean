module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saumya Shah, Patrick Rebentrost, "Efficient
   Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory",
   arXiv:2511.23160, https://arxiv.org/abs/2511.23160. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_23160.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Group Isomorphism and Faithful Representation of Pauli Hamiltonians

Formalizes Propositions 1 and 2 in Section IV.2 of Saumya Shah and Patrick Rebentrost,
*Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory*
(`arXiv:2511.23160`, `main.tex:367–501`).

## Main results

- `symmetryToAutHom`: the group homomorphism `Ψ : G_H →* aut(G)` (`main.tex:382–420`).
- `symmetryToAutHom_injective`, `symmetryToAutHom_surjective`: injectivity and surjectivity of `Ψ`
  (`main.tex:422–445`).
- `symmetryGroupMulEquivAut` (**Proposition 1**, `main.tex:372–377`): the group isomorphism
  `G_H ≃* aut(G)`.
- `graphIsoOfPermEquiv`, `permEquivOfGraphIso`, and `permEquiv_iff_nonempty_graphIso`
  (**Proposition 2**, `main.tex:453–458`): `H₁ ∼_P H₂ ↔ Nonempty (G₁ ≃ G₂)`.
- `hamiltonianGraph_card_vertices`, `hamiltonianGraph_card_edges`,
  `hamiltonianGraph_card_edges_le`: exact vertex/edge counts and polynomial size bounds.
-/

public section

namespace Papers.arxiv_2511_23160

section ForwardConstruction

variable {ι : Type*}

/-- Bijection on term vertices induced by a qubit permutation `σ` satisfying
`permActionHam σ H₁ = H₂`. -/
private def permTermEquiv {H₁ H₂ : PauliHamiltonian ι} (σ : Equiv.Perm ι)
    (hσ : permActionHam σ H₁ = H₂) : H₁.support ≃ H₂.support where
  toFun t :=
    ⟨permAction σ t.1, by
      have hval : permActionHam σ H₁ (permAction σ t.1) = H₂ (permAction σ t.1) :=
        congrArg (fun K : PauliHamiltonian ι ↦ K (permAction σ t.1)) hσ
      rw [permActionHam_apply_permAction] at hval
      rw [Finsupp.mem_support_iff, ← hval]
      exact Finsupp.mem_support_iff.1 t.2⟩
  invFun s :=
    ⟨permAction σ⁻¹ s.1, by
      have hval : permActionHam σ H₁ s.1 = H₂ s.1 :=
        congrArg (fun K : PauliHamiltonian ι ↦ K s.1) hσ
      rw [permActionHam_apply] at hval
      rw [Finsupp.mem_support_iff, hval]
      exact Finsupp.mem_support_iff.1 s.2⟩
  left_inv t := by
    apply Subtype.ext
    simp [← permAction_mul]
  right_inv s := by
    apply Subtype.ext
    simp [← permAction_mul]

/-- Underlying simple-graph isomorphism induced by `σ(H₁) = H₂`. -/
private def permSimpleGraphIso {H₁ H₂ : PauliHamiltonian ι} (σ : Equiv.Perm ι)
    (hσ : permActionHam σ H₁ = H₂) :
    (hamiltonianGraph H₁).graph ≃g (hamiltonianGraph H₂).graph where
  toEquiv := Equiv.sumCongr σ (permTermEquiv σ hσ)
  map_rel_iff' := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j => simp
      | inr t =>
        change (permAction σ t.1) (σ i) ≠ .I ↔ t.1 i ≠ .I
        rw [permAction_apply_self]
    | inr t =>
      cases v with
      | inl i =>
        change (permAction σ t.1) (σ i) ≠ .I ↔ t.1 i ≠ .I
        rw [permAction_apply_self]
      | inr s => simp

/-- Construct a coloured bipartite graph isomorphism `G₁ ≃ G₂` from a qubit permutation `σ`
satisfying `σ(H₁) = H₂` (Sec. IV.2, Prop. 1 Part 1 & Prop. 2 Part 1,
`main.tex:382–409, 462–477`). -/
def graphIsoOfPermActionEq {H₁ H₂ : PauliHamiltonian ι} (σ : Equiv.Perm ι)
    (hσ : permActionHam σ H₁ = H₂) :
    ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂) where
  toIso := permSimpleGraphIso σ hσ
  map_vertexColor v := by
    cases v with
    | inl i =>
      change hamiltonianVertexColor H₂ (Sum.inl (σ i)) = hamiltonianVertexColor H₁ (Sum.inl i)
      simp
    | inr t =>
      have hval : permActionHam σ H₁ (permAction σ t.1) = H₂ (permAction σ t.1) :=
        congrArg (fun K : PauliHamiltonian ι ↦ K (permAction σ t.1)) hσ
      rw [permActionHam_apply_permAction] at hval
      change hamiltonianVertexColor H₂ (Sum.inr (permTermEquiv σ hσ t)) =
        hamiltonianVertexColor H₁ (Sum.inr t)
      simp only [hamiltonianVertexColor_inr]
      exact congrArg HamVertexColor.term hval.symm
  map_edgeColor e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | inl i =>
        cases v with
        | inl j => exact he.elim
        | inr t =>
          have he1 : s(Sum.inl i, Sum.inr t) ∈ (hamiltonianSimpleGraph H₁).edgeSet := he
          have he2 : s(Sum.inl (σ i), Sum.inr (permTermEquiv σ hσ t)) ∈
              (hamiltonianSimpleGraph H₂).edgeSet := by
            change (permAction σ t.1) (σ i) ≠ .I
            rw [permAction_apply_self]
            exact he
          have h1 := hamiltonianEdgeColor_inl_inr H₁ i t he1
          have h2 := hamiltonianEdgeColor_inl_inr H₂ (σ i) (permTermEquiv σ hσ t) he2
          change hamiltonianEdgeColor H₂
              ⟨s(Sum.inl (σ i), Sum.inr (permTermEquiv σ hσ t)), he2⟩ =
            hamiltonianEdgeColor H₁ ⟨s(Sum.inl i, Sum.inr t), he1⟩
          rw [h2, h1]
          exact (NonTrivialPauli.ofNeI_eq_iff _ _).2 (permAction_apply_self σ t.1 i)
      | inr t =>
        cases v with
        | inl i =>
          have he1 : s(Sum.inr t, Sum.inl i) ∈ (hamiltonianSimpleGraph H₁).edgeSet := he
          have he2 : s(Sum.inr (permTermEquiv σ hσ t), Sum.inl (σ i)) ∈
              (hamiltonianSimpleGraph H₂).edgeSet := by
            change (permAction σ t.1) (σ i) ≠ .I
            rw [permAction_apply_self]
            exact he
          have h1 := hamiltonianEdgeColor_inr_inl H₁ t i he1
          have h2 := hamiltonianEdgeColor_inr_inl H₂ (permTermEquiv σ hσ t) (σ i) he2
          change hamiltonianEdgeColor H₂
              ⟨s(Sum.inr (permTermEquiv σ hσ t), Sum.inl (σ i)), he2⟩ =
            hamiltonianEdgeColor H₁ ⟨s(Sum.inr t, Sum.inl i), he1⟩
          rw [h2, h1]
          exact (NonTrivialPauli.ofNeI_eq_iff _ _).2 (permAction_apply_self σ t.1 i)
        | inr s => exact he.elim

@[simp]
theorem graphIsoOfPermActionEq_apply_inl {H₁ H₂ : PauliHamiltonian ι} (σ : Equiv.Perm ι)
    (hσ : permActionHam σ H₁ = H₂) (i : ι) :
    graphIsoOfPermActionEq σ hσ (Sum.inl i) = Sum.inl (σ i) := by rfl

theorem graphIsoOfPermActionEq_apply_inr_val {H₁ H₂ : PauliHamiltonian ι} (σ : Equiv.Perm ι)
    (hσ : permActionHam σ H₁ = H₂) (t : H₁.support) :
    ∃ s : H₂.support,
      graphIsoOfPermActionEq σ hσ (Sum.inr t) = Sum.inr s ∧ s.1 = permAction σ t.1 :=
  ⟨permTermEquiv σ hσ t, rfl, rfl⟩

end ForwardConstruction

section BackwardExtraction

variable {ι : Type*}

/-- Any coloured graph isomorphism between Hamiltonian graphs maps qubit vertices to qubit
vertices (`main.tex:380, 431, 482`). -/
private theorem graphIso_maps_inl {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) (i : ι) :
    ∃ j : ι, φ (Sum.inl i) = Sum.inl j := by
  have hc := φ.map_vertexColor_apply (Sum.inl i)
  cases h : φ (Sum.inl i) with
  | inl j => exact ⟨j, rfl⟩
  | inr s =>
    rw [h] at hc
    simp only [hamiltonianGraph_vertexColor, hamiltonianVertexColor_inl,
      hamiltonianVertexColor_inr] at hc
    exact nomatch hc

/-- Any coloured graph isomorphism between Hamiltonian graphs maps term vertices to term vertices
with identical coefficients (`main.tex:380, 435, 489`). -/
private theorem graphIso_maps_inr {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) (t : H₁.support) :
    ∃ s : H₂.support, φ (Sum.inr t) = Sum.inr s ∧ H₂ s.1 = H₁ t.1 := by
  have hc := φ.map_vertexColor_apply (Sum.inr t)
  cases h : φ (Sum.inr t) with
  | inl j =>
    rw [h] at hc
    simp only [hamiltonianGraph_vertexColor, hamiltonianVertexColor_inl,
      hamiltonianVertexColor_inr] at hc
    exact nomatch hc
  | inr s =>
    rw [h] at hc
    simp only [hamiltonianGraph_vertexColor, hamiltonianVertexColor_inr] at hc
    have hcoeff : H₂ s.1 = H₁ t.1 := by
      injection hc
    exact ⟨s, rfl, hcoeff⟩

/-- The qubit permutation `σ ∈ S_n` extracted from the action of a coloured graph isomorphism `φ`
on `V_Q` (`main.tex:431, 484–486`). -/
noncomputable def qubitPermOfGraphIso {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) : Equiv.Perm ι where
  toFun i := (graphIso_maps_inl φ i).choose
  invFun j := (graphIso_maps_inl φ.symm j).choose
  left_inv i := by
    have h1 : φ (Sum.inl i) = Sum.inl (graphIso_maps_inl φ i).choose :=
      (graphIso_maps_inl φ i).choose_spec
    have h2 : φ.symm (Sum.inl (graphIso_maps_inl φ i).choose) =
        Sum.inl (graphIso_maps_inl φ.symm (graphIso_maps_inl φ i).choose).choose :=
      (graphIso_maps_inl φ.symm _).choose_spec
    have h3 : φ.symm (φ (Sum.inl i)) = Sum.inl i := φ.symm_apply_apply (Sum.inl i)
    rw [h1, h2] at h3
    exact Sum.inl.inj h3
  right_inv j := by
    have h1 : φ.symm (Sum.inl j) = Sum.inl (graphIso_maps_inl φ.symm j).choose :=
      (graphIso_maps_inl φ.symm j).choose_spec
    have h2 : φ (Sum.inl (graphIso_maps_inl φ.symm j).choose) =
        Sum.inl (graphIso_maps_inl φ (graphIso_maps_inl φ.symm j).choose).choose :=
      (graphIso_maps_inl φ _).choose_spec
    have h3 : φ (φ.symm (Sum.inl j)) = Sum.inl j := φ.apply_symm_apply (Sum.inl j)
    rw [h1, h2] at h3
    exact Sum.inl.inj h3

theorem graphIso_apply_inl {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) (i : ι) :
    φ (Sum.inl i) = Sum.inl (qubitPermOfGraphIso φ i) :=
  (graphIso_maps_inl φ i).choose_spec

@[simp]
theorem qubitPermOfGraphIso_symm {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) :
    qubitPermOfGraphIso φ.symm = (qubitPermOfGraphIso φ)⁻¹ := by
  ext j
  have h1 : φ.symm (Sum.inl j) = Sum.inl (qubitPermOfGraphIso φ.symm j) :=
    graphIso_apply_inl φ.symm j
  have h2 : φ (Sum.inl (qubitPermOfGraphIso φ.symm j)) = Sum.inl j := by
    rw [← h1]
    exact φ.apply_symm_apply (Sum.inl j)
  rw [graphIso_apply_inl] at h2
  have h3 := Sum.inl.inj h2
  exact (Equiv.eq_symm_apply (qubitPermOfGraphIso φ)).2 h3

/-- For every term vertex `t_r ↔ (c_r, p_r)` of `G₁`, its image `φ(t_r) = t_s ↔ (c_s, p_s)` in
`G₂` satisfies `c_s = c_r` and `p_s = σ(p_r)` (`main.tex:435–441, 489–497`). -/
private theorem graphIso_apply_inr_eq {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) (t : H₁.support) :
    ∃ s : H₂.support,
      φ (Sum.inr t) = Sum.inr s ∧ H₂ s.1 = H₁ t.1 ∧
        s.1 = permAction (qubitPermOfGraphIso φ) t.1 := by
  rcases graphIso_maps_inr φ t with ⟨s, hs, hcoeff⟩
  refine ⟨s, hs, hcoeff, ?_⟩
  set σ := qubitPermOfGraphIso φ
  funext k
  have hk : s.1 (σ (σ.symm k)) = t.1 (σ.symm k) := by
    set j := σ.symm k
    by_cases hne : t.1 j ≠ .I
    · have hadj1 : s(Sum.inl j, Sum.inr t) ∈ (hamiltonianSimpleGraph H₁).edgeSet := hne
      have hadj2 : s(Sum.inl (σ j), Sum.inr s) ∈ (hamiltonianSimpleGraph H₂).edgeSet := by
        change (hamiltonianGraph H₂).graph.Adj (Sum.inl (σ j)) (Sum.inr s)
        rw [← graphIso_apply_inl φ j, ← hs]
        exact φ.map_adj_iff.2 hadj1
      have hne2 : s.1 (σ j) ≠ .I := hadj2
      have hcol := φ.map_edgeColor ⟨s(Sum.inl j, Sum.inr t), hadj1⟩
      have hmap : φ.toIso.mapEdgeSet ⟨s(Sum.inl j, Sum.inr t), hadj1⟩ =
          ⟨s(Sum.inl (σ j), Sum.inr s), hadj2⟩ := by
        apply Subtype.ext
        change s(φ.toIso (Sum.inl j), φ.toIso (Sum.inr t)) = s(Sum.inl (σ j), Sum.inr s)
        rw [ColoredGraph.Iso.coe_toIso, ColoredGraph.Iso.coe_toIso, graphIso_apply_inl, hs]
      rw [hmap] at hcol
      have hcol' : hamiltonianEdgeColor H₂ ⟨s(Sum.inl (σ j), Sum.inr s), hadj2⟩ =
          hamiltonianEdgeColor H₁ ⟨s(Sum.inl j, Sum.inr t), hadj1⟩ := hcol
      rw [hamiltonianEdgeColor_inl_inr H₂ (σ j) s hadj2,
        hamiltonianEdgeColor_inl_inr H₁ j t hadj1] at hcol'
      exact (NonTrivialPauli.ofNeI_eq_iff hne2 hne).1 hcol'
    · push Not at hne
      have hnadj1 : ¬ (hamiltonianGraph H₁).graph.Adj (Sum.inl j) (Sum.inr t) := by
        simp [hne]
      have hnadj2 : ¬ (hamiltonianGraph H₂).graph.Adj (Sum.inl (σ j)) (Sum.inr s) := by
        rw [← graphIso_apply_inl φ j, ← hs]
        exact fun h ↦ hnadj1 (φ.map_adj_iff.1 h)
      have hI2 : s.1 (σ j) = .I := by
        by_contra hcontra
        exact hnadj2 hcontra
      rw [hI2, hne]
  rw [permAction_apply]
  simpa using hk

/-- The qubit permutation extracted from a coloured graph isomorphism `φ : G₁ ≃ G₂` maps `H₁` to
`H₂` (`main.tex:441, 497`). -/
theorem permActionHam_qubitPermOfGraphIso {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) :
    permActionHam (qubitPermOfGraphIso φ) H₁ = H₂ := by
  set σ := qubitPermOfGraphIso φ
  ext q
  rw [permActionHam_apply]
  set p := permAction σ⁻¹ q
  have hqp : permAction σ p = q := by
    simp [p, ← permAction_mul]
  by_cases hp : p ∈ H₁.support
  · rcases graphIso_apply_inr_eq φ ⟨p, hp⟩ with ⟨s, _, hcoeff, hs_eq⟩
    have hsq : s.1 = q := hs_eq.trans hqp
    rw [← hsq, hcoeff]
  · rw [Finsupp.notMem_support_iff] at hp
    rw [hp]
    by_contra hq
    have hq_mem : q ∈ H₂.support := Finsupp.mem_support_iff.2 (Ne.symm hq)
    rcases graphIso_apply_inr_eq φ.symm ⟨q, hq_mem⟩ with ⟨t, _, hcoeff, ht_eq⟩
    have htp : t.1 = p := by
      simpa [p, qubitPermOfGraphIso_symm] using ht_eq
    have ht_zero : H₁ t.1 = 0 := htp ▸ hp
    have hq_zero : H₂ q = 0 := hcoeff.symm.trans ht_zero
    exact hq hq_zero.symm

end BackwardExtraction

/-! ### Proposition 1: `G_H ≃* aut(G)` -/

section Proposition1

variable {ι : Type*}

/-- The group homomorphism `Ψ : G_H →* aut(G)` mapping each permutation symmetry `σ ∈ G_H` to
the coloured bipartite graph automorphism `φ_σ` (Sec. IV.2, Prop. 1 Parts 1–2,
`main.tex:382–420`). -/
def symmetryToAutHom (H : PauliHamiltonian ι) :
    symmetryGroup H →* ColoredGraph.Aut (hamiltonianGraph H) where
  toFun σ := graphIsoOfPermActionEq σ.1 ((mem_symmetryGroup_iff H σ.1).1 σ.2)
  map_one' := by
    ext v
    cases v with
    | inl i =>
      rw [graphIsoOfPermActionEq_apply_inl, ColoredGraph.Aut.one_apply]
      rfl
    | inr t =>
      rcases graphIsoOfPermActionEq_apply_inr_val (1 : Equiv.Perm ι)
          ((mem_symmetryGroup_iff H 1).1 (1 : symmetryGroup H).2) t with ⟨s, hs, hseq⟩
      rw [ColoredGraph.Aut.one_apply]
      change graphIsoOfPermActionEq (1 : Equiv.Perm ι) _ (Sum.inr t) = Sum.inr t
      rw [hs]
      congr 1
      apply Subtype.ext
      simpa using hseq
  map_mul' σ₁ σ₂ := by
    ext v
    cases v with
    | inl i =>
      rw [ColoredGraph.Aut.mul_apply, graphIsoOfPermActionEq_apply_inl,
        graphIsoOfPermActionEq_apply_inl, graphIsoOfPermActionEq_apply_inl]
      rfl
    | inr t =>
      rw [ColoredGraph.Aut.mul_apply]
      rcases graphIsoOfPermActionEq_apply_inr_val (σ₁ * σ₂).1
          ((mem_symmetryGroup_iff H _).1 (σ₁ * σ₂).2) t with ⟨s₁₂, hs₁₂, hs₁₂_eq⟩
      rcases graphIsoOfPermActionEq_apply_inr_val σ₂.1
          ((mem_symmetryGroup_iff H _).1 σ₂.2) t with ⟨s₂, hs₂, hs₂_eq⟩
      rcases graphIsoOfPermActionEq_apply_inr_val σ₁.1
          ((mem_symmetryGroup_iff H _).1 σ₁.2) s₂ with ⟨s₁, hs₁, hs₁_eq⟩
      rw [hs₁₂, hs₂, hs₁]
      congr 1
      apply Subtype.ext
      rw [hs₁₂_eq, hs₁_eq, hs₂_eq]
      exact permAction_mul σ₁.1 σ₂.1 t.1

@[simp]
theorem symmetryToAutHom_apply_inl (H : PauliHamiltonian ι) (σ : symmetryGroup H) (i : ι) :
    symmetryToAutHom H σ (Sum.inl i) = Sum.inl (σ.1 i) := by rfl

/-- **Proposition 1, Part 3** (`main.tex:422–425`): the homomorphism `Ψ : G_H →* aut(G)` is
injective. -/
theorem symmetryToAutHom_injective (H : PauliHamiltonian ι) :
    Function.Injective (symmetryToAutHom H) := by
  intro σ₁ σ₂ h
  apply Subtype.ext
  ext i
  have hi := congrArg (fun φ : ColoredGraph.Aut (hamiltonianGraph H) ↦ φ (Sum.inl i)) h
  exact Sum.inl.inj hi

/-- **Proposition 1, Part 4** (`main.tex:427–445`): the homomorphism `Ψ : G_H →* aut(G)` is
surjective. -/
theorem symmetryToAutHom_surjective (H : PauliHamiltonian ι) :
    Function.Surjective (symmetryToAutHom H) := by
  intro φ
  refine ⟨⟨qubitPermOfGraphIso φ,
    (mem_symmetryGroup_iff H _).2 (permActionHam_qubitPermOfGraphIso φ)⟩, ?_⟩
  ext v
  cases v with
  | inl i =>
    exact (graphIso_apply_inl φ i).symm
  | inr t =>
    rcases graphIso_apply_inr_eq φ t with ⟨s, hs, _, hs_eq⟩
    rcases graphIsoOfPermActionEq_apply_inr_val (qubitPermOfGraphIso φ)
        (permActionHam_qubitPermOfGraphIso φ) t with ⟨s', hs', hs'_eq⟩
    rw [hs]
    change graphIsoOfPermActionEq (qubitPermOfGraphIso φ)
        (permActionHam_qubitPermOfGraphIso φ) (Sum.inr t) = Sum.inr s
    rw [hs']
    congr 1
    apply Subtype.ext
    exact hs'_eq.trans hs_eq.symm

/-- **Proposition 1** (`main.tex:372–377`): the permutation symmetry group `G_H` of a Pauli
Hamiltonian `H` is isomorphic as a group to the automorphism group `aut(G)` of its constructed
coloured bipartite graph `G`. -/
noncomputable def symmetryGroupMulEquivAut (H : PauliHamiltonian ι) :
    symmetryGroup H ≃* ColoredGraph.Aut (hamiltonianGraph H) :=
  MulEquiv.ofBijective (symmetryToAutHom H)
    ⟨symmetryToAutHom_injective H, symmetryToAutHom_surjective H⟩

@[simp]
theorem symmetryGroupMulEquivAut_apply (H : PauliHamiltonian ι) (σ : symmetryGroup H) :
    symmetryGroupMulEquivAut H σ = symmetryToAutHom H σ := by rfl

@[simp]
theorem symmetryGroupMulEquivAut_symm_val (H : PauliHamiltonian ι)
    (φ : ColoredGraph.Aut (hamiltonianGraph H)) :
    ((symmetryGroupMulEquivAut H).symm φ).1 = qubitPermOfGraphIso φ := by
  apply Equiv.ext
  intro i
  have h := congrArg (fun ψ : ColoredGraph.Aut (hamiltonianGraph H) ↦ ψ (Sum.inl i))
    ((symmetryGroupMulEquivAut H).apply_symm_apply φ)
  rw [symmetryGroupMulEquivAut_apply, symmetryToAutHom_apply_inl, graphIso_apply_inl] at h
  exact Sum.inl.inj h

end Proposition1

/-! ### Proposition 2: Faithful representation `H₁ ∼_P H₂ ↔ G₁ ≃ G₂` -/

section Proposition2

variable {ι : Type*}

/-- **Proposition 2, Part 1** (`main.tex:462–477`): permutation-equivalent Hamiltonians produce
isomorphic coloured bipartite graphs. -/
theorem graphIsoOfPermEquiv {H₁ H₂ : PauliHamiltonian ι} (h : PermEquiv H₁ H₂) :
    Nonempty (ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) := by
  rcases (permEquiv_iff H₁ H₂).1 h with ⟨σ, hσ⟩
  exact ⟨graphIsoOfPermActionEq σ hσ⟩

/-- **Proposition 2, Part 2** (`main.tex:479–498`): isomorphic Hamiltonian graphs come from
permutation-equivalent Hamiltonians. -/
theorem permEquivOfGraphIso {H₁ H₂ : PauliHamiltonian ι}
    (φ : ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) :
    PermEquiv H₁ H₂ :=
  (permEquiv_iff H₁ H₂).2 ⟨qubitPermOfGraphIso φ, permActionHam_qubitPermOfGraphIso φ⟩

/-- **Proposition 2** (`main.tex:453–458`): the constructed coloured bipartite graph is a faithful
representation of permutation equivalence of `ι`-qubit Pauli Hamiltonians:
`H₁ ∼_P H₂ ↔ Nonempty (G₁ ≃ G₂)`. -/
theorem permEquiv_iff_nonempty_graphIso (H₁ H₂ : PauliHamiltonian ι) :
    PermEquiv H₁ H₂ ↔
      Nonempty (ColoredGraph.Iso (hamiltonianGraph H₁) (hamiltonianGraph H₂)) :=
  ⟨graphIsoOfPermEquiv, fun ⟨φ⟩ ↦ permEquivOfGraphIso φ⟩

end Proposition2

/-! ### Exact degree formulas and polynomial graph size bounds -/

section GraphSize

variable {ι : Type*} [Fintype ι]

/-- The constructed Hamiltonian graph has `n + m` vertices, where `n = |ι|` is the number of
qubits and `m = |H.support|` is the number of Pauli terms (`main.tex:335`). -/
theorem hamiltonianGraph_card_vertices (H : PauliHamiltonian ι) :
    Fintype.card (HamVertex H) = Fintype.card ι + H.support.card := by
  simp [Fintype.card_sum]

/-- The neighbours of a term vertex `t_r` are precisely the qubits in `pauliSupport t_r.1`. -/
theorem termVertex_neighborFinset (H : PauliHamiltonian ι) (t : H.support) :
    (hamiltonianSimpleGraph H).neighborFinset (Sum.inr t) =
      (pauliSupport t.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v
  cases v with
  | inl i =>
    simp [SimpleGraph.mem_neighborFinset]
  | inr s =>
    simp [SimpleGraph.mem_neighborFinset]

/-- The degree of a term vertex `t_r` equals the Pauli weight `|supp(p_r)|`. -/
theorem termVertex_degree_eq_pauliWeight (H : PauliHamiltonian ι) (t : H.support) :
    (hamiltonianSimpleGraph H).degree (Sum.inr t) = pauliWeight t.1 := by
  rw [SimpleGraph.degree, termVertex_neighborFinset, Finset.card_map, pauliWeight_eq_card]

/-- The neighbours of a qubit vertex `q_i` are precisely the terms acting non-trivially on `i`. -/
theorem qubitVertex_neighborFinset (H : PauliHamiltonian ι) (i : ι) :
    (hamiltonianSimpleGraph H).neighborFinset (Sum.inl i) =
      (Finset.univ.filter (fun t : H.support ↦ t.1 i ≠ .I)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext v
  cases v with
  | inl j =>
    simp [SimpleGraph.mem_neighborFinset]
  | inr t =>
    simp [SimpleGraph.mem_neighborFinset]

/-- The degree of a qubit vertex `q_i` equals the number of terms in `H.support` acting
non-trivially on qubit `i`. -/
theorem qubitVertex_degree_eq_card (H : PauliHamiltonian ι) (i : ι) :
    (hamiltonianSimpleGraph H).degree (Sum.inl i) =
      (H.support.filter (fun p ↦ p i ≠ .I)).card := by
  rw [SimpleGraph.degree, qubitVertex_neighborFinset, Finset.card_map]
  refine Finset.card_nbij (fun t : H.support ↦ t.1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨t.2, ht⟩
  · intro t₁ _ t₂ _ h
    exact Subtype.ext h
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    exact ⟨⟨p, hp.1⟩, by simp [hp.2], rfl⟩

/-- The number of edges of the constructed Hamiltonian graph equals the sum of Pauli weights
of all terms in `H`. -/
theorem hamiltonianGraph_card_edges (H : PauliHamiltonian ι) :
    (hamiltonianSimpleGraph H).edgeFinset.card = ∑ p ∈ H.support, pauliWeight p := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := hamiltonianSimpleGraph H)
  rw [Fintype.sum_sum_type] at hsum
  have hleft : ∑ i : ι, (hamiltonianSimpleGraph H).degree (Sum.inl i) =
      ∑ p ∈ H.support, pauliWeight p := by
    simp only [qubitVertex_degree_eq_card, pauliWeight_eq_card, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  have hright : ∑ t : H.support, (hamiltonianSimpleGraph H).degree (Sum.inr t) =
      ∑ p ∈ H.support, pauliWeight p := by
    simp only [termVertex_degree_eq_pauliWeight]
    exact Finset.sum_coe_sort H.support pauliWeight
  rw [hleft, hright] at hsum
  omega

/-- The constructed Hamiltonian graph has at most `n * m` edges. -/
theorem hamiltonianGraph_card_edges_le (H : PauliHamiltonian ι) :
    (hamiltonianSimpleGraph H).edgeFinset.card ≤ Fintype.card ι * H.support.card := by
  rw [hamiltonianGraph_card_edges]
  calc ∑ p ∈ H.support, pauliWeight p
      ≤ ∑ _p ∈ H.support, Fintype.card ι := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [pauliWeight_eq_card]
        exact Finset.card_le_univ (pauliSupport p)
    _ = H.support.card * Fintype.card ι := by simp
    _ = Fintype.card ι * H.support.card := Nat.mul_comm _ _

end GraphSize

end Papers.arxiv_2511_23160

end
