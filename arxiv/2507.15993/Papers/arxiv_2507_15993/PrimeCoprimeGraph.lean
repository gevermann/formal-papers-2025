module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan and Shubh N. Singh,
"On prime coprime graphs of certain finite groups", arXiv:2507.15993 (v1),
https://arxiv.org/abs/2507.15993v1 (DOI: 10.22049/cco.2026.30921.2661).
Original paper copyright (c) 2025 Ravi Ranjan and Shubh N. Singh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2507_15993/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Prime Coprime Graphs of Groups and EPO-Groups (`arXiv:2507.15993v1`)

Paper-scoped foundation for the prime coprime graph `Group.primeCoprimeGraph G` of a group `G`,
its dominating-vertex locus `Group.primeCoprimeDomSet G`, EPO-groups `Group.IsEPOGroup G`,
functoriality along group isomorphisms and injective homomorphisms, join decomposition over the
dominating set, exact-order slices, and EPO classifications for cyclic, dihedral, and generalized
quaternion groups.

All declarations live strictly inside `namespace Papers.arxiv_2507_15993`.

## Source correspondence

Corresponds to Section 1–2 definitions and recalled theorems in
`arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`).
-/

@[expose] public section

namespace Papers.arxiv_2507_15993

/-! ### 1. Prime Coprime Graph, Dominating Set, and EPO-Groups -/

namespace Group

section PrimeCoprimeDefs

/-- The *prime coprime graph* of a group `G`: distinct elements `u ≠ v` are adjacent if and only if
`Nat.gcd (orderOf u) (orderOf v)` is either `1` or a prime number. -/
def primeCoprimeGraph (G : Type*) [_root_.Group G] : SimpleGraph G where
  Adj u v := u ≠ v ∧
    (Nat.gcd (orderOf u) (orderOf v) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf v)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.gcd_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `Group.primeCoprimeGraph`. -/
theorem primeCoprimeGraph_def (G : Type*) [_root_.Group G] :
    primeCoprimeGraph G =
      { Adj := fun u v ↦ u ≠ v ∧
          (Nat.gcd (orderOf u) (orderOf v) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf v)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.gcd_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization for `Group.primeCoprimeGraph`. -/
@[simp, grind =]
theorem primeCoprimeGraph_adj {G : Type*} [_root_.Group G] {u v : G} :
    (primeCoprimeGraph G).Adj u v ↔
      u ≠ v ∧ (Nat.gcd (orderOf u) (orderOf v) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf v))) :=
  Iff.rfl

/-- Decidability of adjacency in `Group.primeCoprimeGraph G` given `[DecidableEq G]`. -/
noncomputable instance instDecidableRelPrimeCoprimeGraph (G : Type*) [_root_.Group G]
    [DecidableEq G] :
    DecidableRel (primeCoprimeGraph G).Adj := fun _ _ ↦
  decidable_of_iff' _ primeCoprimeGraph_adj

/-- The *prime coprime dominating set* of a group `G`: the set of elements whose order is `1` or
prime. -/
def primeCoprimeDomSet (G : Type*) [_root_.Group G] : Set G :=
  {g : G | orderOf g = 1 ∨ Nat.Prime (orderOf g)}

/-- Definitional expansion of `Group.primeCoprimeDomSet`. -/
theorem primeCoprimeDomSet_def (G : Type*) [_root_.Group G] :
    primeCoprimeDomSet G = {g : G | orderOf g = 1 ∨ Nat.Prime (orderOf g)} :=
  rfl

/-- Membership characterization for `Group.primeCoprimeDomSet`. -/
@[simp, grind =]
theorem mem_primeCoprimeDomSet_iff {G : Type*} [_root_.Group G] {g : G} :
    g ∈ primeCoprimeDomSet G ↔ orderOf g = 1 ∨ Nat.Prime (orderOf g) :=
  Iff.rfl

/-- The *prime coprime non-dominating set* of a group `G`, defined as the complement of
`Group.primeCoprimeDomSet G`. -/
def primeCoprimeNonDomSet (G : Type*) [_root_.Group G] : Set G :=
  (primeCoprimeDomSet G)ᶜ

/-- Definitional expansion of `Group.primeCoprimeNonDomSet`. -/
theorem primeCoprimeNonDomSet_def (G : Type*) [_root_.Group G] :
    primeCoprimeNonDomSet G = (primeCoprimeDomSet G)ᶜ :=
  rfl

/-- Membership characterization for `Group.primeCoprimeNonDomSet`: `g` has order neither `1` nor
prime. -/
@[grind =]
theorem mem_primeCoprimeNonDomSet_iff {G : Type*} [_root_.Group G] {g : G} :
    g ∈ primeCoprimeNonDomSet G ↔ orderOf g ≠ 1 ∧ ¬ Nat.Prime (orderOf g) := by
  simp [primeCoprimeNonDomSet_def]

/-- Membership in `Group.primeCoprimeNonDomSet G` as non-membership in
`Group.primeCoprimeDomSet G`. -/
theorem mem_primeCoprimeNonDomSet_iff_notMem {G : Type*} [_root_.Group G] {g : G} :
    g ∈ primeCoprimeNonDomSet G ↔ g ∉ primeCoprimeDomSet G :=
  Iff.rfl

/-- A group `G` is an *EPO-group* (every non-identity element has prime order) if `orderOf g` is
prime for every `g ≠ 1` in `G`. -/
def IsEPOGroup (G : Type*) [_root_.Group G] : Prop :=
  ∀ g : G, g ≠ 1 → Nat.Prime (orderOf g)

/-- Definitional expansion of `Group.IsEPOGroup`. -/
theorem isEPOGroup_def (G : Type*) [_root_.Group G] :
    IsEPOGroup G = (∀ g : G, g ≠ 1 → Nat.Prime (orderOf g)) :=
  rfl

/-- Logical characterization of `Group.IsEPOGroup`. -/
@[grind =]
theorem isEPOGroup_iff {G : Type*} [_root_.Group G] :
    IsEPOGroup G ↔ ∀ g : G, g ≠ 1 → Nat.Prime (orderOf g) :=
  Iff.rfl

end PrimeCoprimeDefs

section BasicProperties

/-- The identity `1` is adjacent to `u` in `Group.primeCoprimeGraph G` if and only if `u ≠ 1`. -/
theorem primeCoprimeGraph_adj_one_left {G : Type*} [_root_.Group G] {u : G} :
    (primeCoprimeGraph G).Adj 1 u ↔ u ≠ 1 := by
  simp [ne_comm]

/-- `u` is adjacent to the identity `1` in `Group.primeCoprimeGraph G` if and only if `u ≠ 1`. -/
theorem primeCoprimeGraph_adj_one_right {G : Type*} [_root_.Group G] {u : G} :
    (primeCoprimeGraph G).Adj u 1 ↔ u ≠ 1 := by
  simp

/-- The identity element `1` is universal in `Group.primeCoprimeGraph G`. -/
theorem isUniversal_one_primeCoprimeGraph (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).IsUniversal (1 : G) :=
  fun _ h ↦ primeCoprimeGraph_adj_one_left.mpr h.symm

/-- For every group `G`, `Group.primeCoprimeGraph G` is connected. -/
theorem connected_primeCoprimeGraph (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).Connected :=
  SimpleGraph.Connected.of_isUniversal (isUniversal_one_primeCoprimeGraph G)

/-- The identity element `1` belongs to `Group.primeCoprimeDomSet G`. -/
theorem one_mem_primeCoprimeDomSet (G : Type*) [_root_.Group G] :
    (1 : G) ∈ primeCoprimeDomSet G :=
  Or.inl orderOf_one

/-- Membership in `Group.primeCoprimeDomSet G` is invariant under inversion. -/
theorem inv_mem_primeCoprimeDomSet_iff {G : Type*} [_root_.Group G] {g : G} :
    g⁻¹ ∈ primeCoprimeDomSet G ↔ g ∈ primeCoprimeDomSet G := by
  simp [orderOf_inv]

/-- Membership in `Group.primeCoprimeDomSet G` is invariant under conjugation. -/
theorem conj_mem_primeCoprimeDomSet_iff {G : Type*} [_root_.Group G] {c g : G} :
    c * g * c⁻¹ ∈ primeCoprimeDomSet G ↔ g ∈ primeCoprimeDomSet G := by
  have hord : orderOf (c * g * c⁻¹) = orderOf g := (MulAut.conj c).orderOf_eq g
  simp [hord]

/-- In an EPO-group `G`, every element has order `1` or prime order. -/
theorem IsEPOGroup.orderOf_eq_one_or_prime {G : Type*} [_root_.Group G]
    (hG : IsEPOGroup G) (g : G) :
    orderOf g = 1 ∨ Nat.Prime (orderOf g) := by
  by_cases hg : g = 1
  · exact Or.inl (hg ▸ orderOf_one)
  · exact Or.inr (hG g hg)

/-- Every element of an EPO-group has finite order. -/
theorem IsEPOGroup.isOfFinOrder {G : Type*} [_root_.Group G] (hG : IsEPOGroup G) (g : G) :
    IsOfFinOrder g := by
  rw [← orderOf_pos_iff]
  rcases hG.orderOf_eq_one_or_prime g with h1 | hp
  · exact h1 ▸ Nat.one_pos
  · exact hp.pos

/-- Every subsingleton (trivial) group is an EPO-group. -/
theorem IsEPOGroup.of_subsingleton (G : Type*) [_root_.Group G] [Subsingleton G] :
    IsEPOGroup G := fun g hg ↦
  (hg (Subsingleton.elim g 1)).elim

/-- Every finite group of prime cardinality `p` is an EPO-group. -/
theorem IsEPOGroup.of_prime_card {G : Type*} [_root_.Group G] {p : ℕ} (hcard : Nat.card G = p)
    (hp : p.Prime) : IsEPOGroup G := by
  intro g hg
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have hdvd : orderOf g ∣ p := hcard ▸ orderOf_dvd_natCard g
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hord
  · exact False.elim (hg (orderOf_eq_one_iff.mp h1))
  · exact hord ▸ hp

/-- Any group of prime exponent `p` is an EPO-group. -/
theorem IsEPOGroup.of_exponent_prime {G : Type*} [_root_.Group G] {p : ℕ}
    (hexp : Monoid.exponent G = p) (hp : p.Prime) : IsEPOGroup G := by
  intro g hg
  have : Fact p.Prime := ⟨hp⟩
  have hpow : g ^ p = 1 := hexp ▸ Monoid.pow_exponent_eq_one g
  rwa [orderOf_eq_prime hpow hg]

/-- A group `G` is an EPO-group if and only if `Group.primeCoprimeDomSet G = Set.univ`. -/
theorem isEPOGroup_iff_primeCoprimeDomSet_eq_univ (G : Type*) [_root_.Group G] :
    IsEPOGroup G ↔ primeCoprimeDomSet G = Set.univ := by
  simp only [isEPOGroup_iff, Set.eq_univ_iff_forall, mem_primeCoprimeDomSet_iff,
    orderOf_eq_one_iff]
  refine ⟨fun h g ↦ ?_, fun h g hg ↦ (h g).resolve_left hg⟩
  by_cases hg1 : g = 1
  · exact Or.inl hg1
  · exact Or.inr (h g hg1)

/-- A group `G` is an EPO-group if and only if `Group.primeCoprimeNonDomSet G` is empty. -/
theorem primeCoprimeNonDomSet_eq_empty_iff (G : Type*) [_root_.Group G] :
    primeCoprimeNonDomSet G = ∅ ↔ IsEPOGroup G := by
  rw [primeCoprimeNonDomSet_def, Set.compl_empty_iff,
    isEPOGroup_iff_primeCoprimeDomSet_eq_univ]

/-- The EPO-group property pulls back along any injective monoid homomorphism. -/
theorem IsEPOGroup.of_injective {G H : Type*} [_root_.Group G] [_root_.Group H] {f : G →* H}
    (hf : Function.Injective f) (hH : IsEPOGroup H) : IsEPOGroup G := by
  intro g hg
  have hne : f g ≠ 1 := fun h ↦ hg (hf (h.trans f.map_one.symm))
  simpa [orderOf_injective f hf g] using hH (f g) hne

/-- Every subgroup of an EPO-group is an EPO-group. -/
theorem isEPOGroup_subgroup {G : Type*} [_root_.Group G] (hG : IsEPOGroup G) (K : Subgroup G) :
    IsEPOGroup K :=
  hG.of_injective K.subtype_injective

end BasicProperties

end Group

/-! ### 2. Functoriality, Embeddings, and Subgroups -/

namespace MulEquiv

section GraphIso

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.primeCoprimeGraph G` and `Group.primeCoprimeGraph H`. -/
def primeCoprimeGraphIso {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    Group.primeCoprimeGraph G ≃g Group.primeCoprimeGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp [Group.primeCoprimeGraph_adj, e.injective.eq_iff, e.orderOf_eq]

/-- Definitional expansion of `MulEquiv.primeCoprimeGraphIso`. -/
theorem primeCoprimeGraphIso_def {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    primeCoprimeGraphIso e =
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro u v
          simp [Group.primeCoprimeGraph_adj, e.injective.eq_iff, e.orderOf_eq] } :=
  rfl

/-- Forward evaluation of `MulEquiv.primeCoprimeGraphIso`. -/
@[simp, grind =]
theorem primeCoprimeGraphIso_apply {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (g : G) :
    primeCoprimeGraphIso e g = e g := rfl

/-- Inverse evaluation of `MulEquiv.primeCoprimeGraphIso`. -/
@[simp, grind =]
theorem primeCoprimeGraphIso_symm_apply {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) (h : H) :
    (primeCoprimeGraphIso e).symm h = e.symm h := rfl

/-- The identity group isomorphism induces the identity isomorphism on `Group.primeCoprimeGraph`. -/
@[simp]
theorem primeCoprimeGraphIso_refl (G : Type*) [_root_.Group G] :
    primeCoprimeGraphIso (_root_.MulEquiv.refl G) = SimpleGraph.Iso.refl := rfl

/-- Inverse of `MulEquiv.primeCoprimeGraphIso`. -/
@[simp]
theorem primeCoprimeGraphIso_symm {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    primeCoprimeGraphIso e.symm = (primeCoprimeGraphIso e).symm := rfl

/-- Composition of `MulEquiv.primeCoprimeGraphIso`. -/
@[simp]
theorem primeCoprimeGraphIso_trans {G H K : Type*} [_root_.Group G] [_root_.Group H]
    [_root_.Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) :
    primeCoprimeGraphIso (e₁.trans e₂) =
      (primeCoprimeGraphIso e₁).trans (primeCoprimeGraphIso e₂) := rfl

/-- Group isomorphisms preserve and reflect membership in `Group.primeCoprimeDomSet`. -/
theorem mem_primeCoprimeDomSet_map_iff {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) {g : G} :
    e g ∈ Group.primeCoprimeDomSet H ↔ g ∈ Group.primeCoprimeDomSet G := by
  simp [Group.mem_primeCoprimeDomSet_iff, e.orderOf_eq]

/-- Being an EPO-group is invariant under group isomorphism. -/
theorem isEPOGroup_iff {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H) :
    Group.IsEPOGroup G ↔ Group.IsEPOGroup H :=
  ⟨fun hG ↦ hG.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
    fun hH ↦ hH.of_injective (f := e.toMonoidHom) e.injective⟩

end GraphIso

end MulEquiv

namespace MonoidHom

/-- Any injective group homomorphism `f : G →* H` induces a graph embedding
`Group.primeCoprimeGraph G ↪g Group.primeCoprimeGraph H`. -/
def primeCoprimeGraphEmbedding {G H : Type*} [_root_.Group G] [_root_.Group H] {f : G →* H}
    (hf : Function.Injective f) :
    Group.primeCoprimeGraph G ↪g Group.primeCoprimeGraph H where
  toEmbedding := ⟨f, hf⟩
  map_rel_iff' := by
    intro u v
    simp [Group.primeCoprimeGraph_adj, hf.eq_iff, orderOf_injective f hf]

/-- Evaluation of `MonoidHom.primeCoprimeGraphEmbedding`. -/
@[simp, grind =]
theorem primeCoprimeGraphEmbedding_apply {G H : Type*} [_root_.Group G] [_root_.Group H]
    {f : G →* H} (hf : Function.Injective f) (g : G) :
    primeCoprimeGraphEmbedding hf g = f g := rfl

end MonoidHom

namespace Group

/-- For any subgroup `K ≤ G`, the subgraph of `Group.primeCoprimeGraph G` induced on `K` is
canonically isomorphic to `Group.primeCoprimeGraph K`. -/
def primeCoprimeGraphInduceSubgroup {G : Type*} [_root_.Group G] (K : Subgroup G) :
    (primeCoprimeGraph G).induce (K : Set G) ≃g primeCoprimeGraph K where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, primeCoprimeGraph_adj, id_eq,
      Subtype.coe_ne_coe, Subgroup.orderOf_coe]

/-- Forward evaluation of `Group.primeCoprimeGraphInduceSubgroup`. -/
@[grind =]
theorem primeCoprimeGraphInduceSubgroup_apply {G : Type*} [_root_.Group G]
    (K : Subgroup G) (x : K) :
    primeCoprimeGraphInduceSubgroup K x = x := rfl

/-- Inverse evaluation of `Group.primeCoprimeGraphInduceSubgroup`. -/
@[grind =]
theorem primeCoprimeGraphInduceSubgroup_symm_apply {G : Type*} [_root_.Group G] (K : Subgroup G)
    (x : K) :
    (primeCoprimeGraphInduceSubgroup K).symm x = x := rfl

/-! ### 3. Dominating Vertices and Completeness -/

section UniversalAndComplete

/-- An element `g : G` is universal (dominating) in `Group.primeCoprimeGraph G` if and only if
`g ∈ Group.primeCoprimeDomSet G` (i.e. `orderOf g = 1` or `Nat.Prime (orderOf g)`). -/
theorem isUniversal_primeCoprimeGraph_iff {G : Type*} [_root_.Group G] (g : G) :
    (primeCoprimeGraph G).IsUniversal g ↔ g ∈ primeCoprimeDomSet G := by
  constructor
  · intro huniv
    by_contra hnot
    have hne : g ≠ g⁻¹ := by
      intro heq
      have hsq : g ^ 2 = 1 := by
        calc
          g ^ 2 = g * g := sq g
          _ = g * g⁻¹ := by rw [← heq]
          _ = 1 := mul_inv_cancel g
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
      · exact hnot (Or.inl h1)
      · exact hnot (Or.inr (h2 ▸ Nat.prime_two))
    have hadj := (primeCoprimeGraph_adj).mp (huniv hne)
    rw [orderOf_inv, Nat.gcd_self] at hadj
    exact hnot hadj.2
  · intro hmem w hgw
    rw [primeCoprimeGraph_adj]
    refine ⟨hgw, ?_⟩
    rcases hmem with h1 | hp
    · left; rw [h1, Nat.gcd_one_left]
    · have hdvd : Nat.gcd (orderOf g) (orderOf w) ∣ orderOf g := Nat.gcd_dvd_left _ _
      rcases (Nat.dvd_prime hp).mp hdvd with hg1 | hgp
      · exact Or.inl hg1
      · right; rw [hgp]; exact hp

/-- The dominating set `Group.primeCoprimeDomSet G` coincides with `SimpleGraph.universalVerts`
of `Group.primeCoprimeGraph G`. -/
theorem primeCoprimeDomSet_eq_universalVerts (G : Type*) [_root_.Group G] :
    primeCoprimeDomSet G = (primeCoprimeGraph G).universalVerts := by
  ext g
  exact (isUniversal_primeCoprimeGraph_iff g).symm

/-- For any group `G`, `Group.primeCoprimeGraph G` is complete if and only if `G` is an
EPO-group. -/
theorem primeCoprimeGraph_eq_top_iff_isEPOGroup {G : Type*} [_root_.Group G] :
    primeCoprimeGraph G = ⊤ ↔ IsEPOGroup G := by
  rw [SimpleGraph.eq_top_iff_forall_isUniversal, isEPOGroup_iff_primeCoprimeDomSet_eq_univ,
    Set.eq_univ_iff_forall]
  exact forall_congr' isUniversal_primeCoprimeGraph_iff

/-- A finite group `G` of cardinality `n` is an EPO-group if and only if
`Group.primeCoprimeGraph G` is isomorphic to the complete graph `⊤` on `Fin n`. -/
theorem nonempty_primeCoprimeGraph_iso_top_iff_isEPOGroup {G : Type*} [_root_.Group G] [Finite G]
    {n : ℕ} (hn : Nat.card G = n) :
    Nonempty (primeCoprimeGraph G ≃g (⊤ : SimpleGraph (Fin n))) ↔ IsEPOGroup G := by
  constructor
  · rintro ⟨e⟩
    rw [← primeCoprimeGraph_eq_top_iff_isEPOGroup, SimpleGraph.eq_top_iff_forall_ne_adj]
    intro u v huv
    exact e.map_adj_iff.mp (e.injective.ne huv)
  · intro hEPO
    rw [primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr hEPO]
    exact ⟨SimpleGraph.Iso.completeGraph (Finite.equivFinOfCardEq hn)⟩

end UniversalAndComplete

/-! ### 4. Join Decomposition, Modules, and Order-Slice Structure -/

section StructuralDecomposition

/-- The dominating set `Group.primeCoprimeDomSet G` induces a clique in
`Group.primeCoprimeGraph G`. -/
theorem isClique_primeCoprimeGraph_primeCoprimeDomSet (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).IsClique (primeCoprimeDomSet G) := by
  rw [primeCoprimeDomSet_eq_universalVerts]
  exact SimpleGraph.isClique_universalVerts (primeCoprimeGraph G)

/-- Every vertex of `Group.primeCoprimeDomSet G` is adjacent to every vertex of
`Group.primeCoprimeNonDomSet G` in `Group.primeCoprimeGraph G`. -/
theorem isCompleteBetween_primeCoprimeDomSet (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).IsCompleteBetween (primeCoprimeDomSet G) (primeCoprimeNonDomSet G) := by
  intro u hu v hv
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  exact (isUniversal_primeCoprimeGraph_iff u).mpr hu huv

/-- Join decomposition of the prime coprime graph: `Group.primeCoprimeGraph G` is isomorphic to
the complete join of the complete graph on `Group.primeCoprimeDomSet G` and the subgraph induced on
`Group.primeCoprimeNonDomSet G`. -/
noncomputable def primeCoprimeGraphJoinDomSetIso (G : Type*) [_root_.Group G] :
    primeCoprimeGraph G ≃g
      (⊤ : SimpleGraph (primeCoprimeDomSet G)).join
        ((primeCoprimeGraph G).induce (primeCoprimeNonDomSet G)) where
  toFun g := by
    classical
    exact if hg : g ∈ primeCoprimeDomSet G then Sum.inl ⟨g, hg⟩ else Sum.inr ⟨g, hg⟩
  invFun
    | Sum.inl x => x.1
    | Sum.inr y => y.1
  left_inv g := by
    classical
    dsimp only
    split_ifs <;> rfl
  right_inv x := by
    classical
    rcases x with ⟨g, hg⟩ | ⟨g, hg⟩ <;> dsimp only <;>
      split_ifs <;> first | rfl | exact hg ‹_›
  map_rel_iff' {u v} := by
    classical
    simp only [Equiv.coe_fn_mk]
    split_ifs with hu hv hv
    · rw [SimpleGraph.join_adj_inl, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun huv ↦ (isUniversal_primeCoprimeGraph_iff u).mpr hu huv, fun hadj ↦ hadj.ne⟩
    · have hnot : u ≠ v := fun h ↦ hv (h ▸ hu)
      simpa using (isUniversal_primeCoprimeGraph_iff u).mpr hu hnot
    · have hnot : v ≠ u := fun h ↦ hu (h ▸ hv)
      simpa using ((isUniversal_primeCoprimeGraph_iff v).mpr hv hnot).symm
    · rw [SimpleGraph.join_adj_inr, SimpleGraph.induce_adj]

/-- Inverse evaluation on the left summand of `Group.primeCoprimeGraphJoinDomSetIso`. -/
@[simp]
theorem primeCoprimeGraphJoinDomSetIso_symm_apply_inl (G : Type*) [_root_.Group G]
    (x : primeCoprimeDomSet G) :
    (primeCoprimeGraphJoinDomSetIso G).symm (Sum.inl x) = x.1 := rfl

/-- Inverse evaluation on the right summand of `Group.primeCoprimeGraphJoinDomSetIso`. -/
@[simp]
theorem primeCoprimeGraphJoinDomSetIso_symm_apply_inr (G : Type*) [_root_.Group G]
    (y : primeCoprimeNonDomSet G) :
    (primeCoprimeGraphJoinDomSetIso G).symm (Sum.inr y) = y.1 := rfl

/-- Forward evaluation of `Group.primeCoprimeGraphJoinDomSetIso` on dominating elements. -/
theorem primeCoprimeGraphJoinDomSetIso_apply_of_mem {G : Type*} [_root_.Group G] {g : G}
    (hg : g ∈ primeCoprimeDomSet G) :
    primeCoprimeGraphJoinDomSetIso G g = Sum.inl ⟨g, hg⟩ := by
  have h : (primeCoprimeGraphJoinDomSetIso G).symm (Sum.inl ⟨g, hg⟩) = g := rfl
  conv_lhs => rw [← h]
  exact (primeCoprimeGraphJoinDomSetIso G).apply_symm_apply _

/-- Forward evaluation of `Group.primeCoprimeGraphJoinDomSetIso` on non-dominating elements. -/
theorem primeCoprimeGraphJoinDomSetIso_apply_of_notMem {G : Type*} [_root_.Group G] {g : G}
    (hg : g ∉ primeCoprimeDomSet G) :
    primeCoprimeGraphJoinDomSetIso G g = Sum.inr ⟨g, hg⟩ := by
  have h : (primeCoprimeGraphJoinDomSetIso G).symm (Sum.inr ⟨g, hg⟩) = g := rfl
  conv_lhs => rw [← h]
  exact (primeCoprimeGraphJoinDomSetIso G).apply_symm_apply _

/-- `Group.primeCoprimeDomSet G` is a graph module of `Group.primeCoprimeGraph G`. -/
theorem isModule_primeCoprimeDomSet (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).IsModule (primeCoprimeDomSet G) := by
  intro x hx u v hu hv
  have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
  have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
  have h1 : (primeCoprimeGraph G).Adj x u :=
    ((isUniversal_primeCoprimeGraph_iff u).mpr hu hux).symm
  have h2 : (primeCoprimeGraph G).Adj x v :=
    ((isUniversal_primeCoprimeGraph_iff v).mpr hv hvx).symm
  simp only [h1, h2]

/-- `Group.primeCoprimeNonDomSet G` is a graph module of `Group.primeCoprimeGraph G`. -/
theorem isModule_primeCoprimeNonDomSet (G : Type*) [_root_.Group G] :
    (primeCoprimeGraph G).IsModule (primeCoprimeNonDomSet G) := by
  intro x hx u v hu hv
  have hxdom : x ∈ primeCoprimeDomSet G := by
    by_contra hnot
    exact hx hnot
  have hu' : u ∉ primeCoprimeDomSet G := hu
  have hv' : v ∉ primeCoprimeDomSet G := hv
  have hxu : x ≠ u := fun h ↦ hu' (h ▸ hxdom)
  have hxv : x ≠ v := fun h ↦ hv' (h ▸ hxdom)
  have h1 : (primeCoprimeGraph G).Adj x u :=
    (isUniversal_primeCoprimeGraph_iff x).mpr hxdom hxu
  have h2 : (primeCoprimeGraph G).Adj x v :=
    (isUniversal_primeCoprimeGraph_iff x).mpr hxdom hxv
  simp only [h1, h2]

/-- An exact-order slice `{g : G | orderOf g = d}` forms a clique in `Group.primeCoprimeGraph G`
whenever `d = 1` or `d.Prime`. -/
theorem isClique_primeCoprimeGraph_orderSlice {G : Type*} [_root_.Group G] {d : ℕ}
    (hd : d = 1 ∨ d.Prime) :
    (primeCoprimeGraph G).IsClique {g : G | orderOf g = d} := by
  intro u hu v hv huv
  change orderOf u = d at hu
  change orderOf v = d at hv
  rw [primeCoprimeGraph_adj, hu, hv, Nat.gcd_self]
  exact ⟨huv, hd⟩

/-- An exact-order slice `{g : G | orderOf g = d}` is an independent set in
`Group.primeCoprimeGraph G` whenever `d` is neither `1` nor prime. -/
theorem isIndepSet_primeCoprimeGraph_orderSlice {G : Type*} [_root_.Group G] {d : ℕ}
    (hd : ¬ (d = 1 ∨ d.Prime)) :
    (primeCoprimeGraph G).IsIndepSet {g : G | orderOf g = d} := by
  intro u hu v hv _ hadj
  change orderOf u = d at hu
  change orderOf v = d at hv
  rw [primeCoprimeGraph_adj, hu, hv, Nat.gcd_self] at hadj
  exact hd hadj.2

/-- Two distinct exact-order slices `{g : G | orderOf g = d₁}` and `{g : G | orderOf g = d₂}`
(`d₁ ≠ d₂`) are complete to each other in `Group.primeCoprimeGraph G` whenever `d₁.gcd d₂` is `1`
or prime. Note that `d₁ ≠ d₂` is necessary because `SimpleGraph.IsCompleteBetween` requires
disjoint vertex sets. -/
theorem isCompleteBetween_primeCoprimeGraph_orderSlice {G : Type*} [_root_.Group G] {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) (hg : d₁.gcd d₂ = 1 ∨ (d₁.gcd d₂).Prime) :
    (primeCoprimeGraph G).IsCompleteBetween
      {g : G | orderOf g = d₁} {g : G | orderOf g = d₂} := by
  intro u hu v hv
  change orderOf u = d₁ at hu
  change orderOf v = d₂ at hv
  rw [primeCoprimeGraph_adj, hu, hv]
  exact ⟨fun h ↦ hne (hu.symm.trans ((congrArg orderOf h).trans hv)), hg⟩

/-- Two exact-order slices `{g : G | orderOf g = d₁}` and `{g : G | orderOf g = d₂}` are
anti-complete to each other in `Group.primeCoprimeGraph G` whenever `d₁.gcd d₂` is neither `1` nor
prime. -/
theorem isAntiCompleteBetween_primeCoprimeGraph_orderSlice {G : Type*} [_root_.Group G] {d₁ d₂ : ℕ}
    (hg : ¬ (d₁.gcd d₂ = 1 ∨ (d₁.gcd d₂).Prime)) :
    (primeCoprimeGraph G).IsAntiCompleteBetween
      {g : G | orderOf g = d₁} {g : G | orderOf g = d₂} := by
  intro u hu v hv hadj
  change orderOf u = d₁ at hu
  change orderOf v = d₂ at hv
  rw [primeCoprimeGraph_adj, hu, hv] at hadj
  exact hg hadj.2

/-- For any element `a : G`, the subgraph of `Group.primeCoprimeGraph G` induced on the cyclic
subgroup `Subgroup.zpowers a` is isomorphic to
`Group.primeCoprimeGraph (Multiplicative (ZMod (orderOf a)))`. -/
noncomputable def primeCoprimeGraphZPowersIso {G : Type*} [_root_.Group G] (a : G) :
    (primeCoprimeGraph G).induce (Subgroup.zpowers a : Set G) ≃g
      primeCoprimeGraph (Multiplicative (ZMod (orderOf a))) :=
  (primeCoprimeGraphInduceSubgroup (Subgroup.zpowers a)).trans
    (MulEquiv.primeCoprimeGraphIso
      (zmodMulEquivOfGenerator (G := Subgroup.zpowers a) (g := ⟨a, Subgroup.mem_zpowers a⟩)
        (fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩) (Nat.card_zpowers a)).symm)

/-- Under `Group.primeCoprimeGraphZPowersIso`, the generator `a` maps to
`Multiplicative.ofAdd 1`. -/
theorem primeCoprimeGraphZPowersIso_apply_gen {G : Type*} [_root_.Group G] (a : G) :
    primeCoprimeGraphZPowersIso a ⟨a, Subgroup.mem_zpowers a⟩ =
      Multiplicative.ofAdd 1 := by
  simp only [primeCoprimeGraphZPowersIso, RelIso.trans_apply,
    primeCoprimeGraphInduceSubgroup_apply, MulEquiv.primeCoprimeGraphIso_apply]
  exact zmodMulEquivOfGenerator_symm_apply_generator _ _

/-- Under the inverse of `Group.primeCoprimeGraphZPowersIso`, `Multiplicative.ofAdd k`
maps to `a ^ k`. -/
theorem primeCoprimeGraphZPowersIso_symm_apply_ofAdd {G : Type*} [_root_.Group G] (a : G) (k : ℤ) :
    ((primeCoprimeGraphZPowersIso a).symm (Multiplicative.ofAdd (k : ZMod (orderOf a))) :
        G) =
      a ^ k := by
  have hfwd : primeCoprimeGraphZPowersIso a
      ((⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) ^ k) =
      Multiplicative.ofAdd (k : ZMod (orderOf a)) := by
    simp only [primeCoprimeGraphZPowersIso, RelIso.trans_apply,
      primeCoprimeGraphInduceSubgroup_apply, MulEquiv.primeCoprimeGraphIso_apply]
    exact zmodMulEquivOfGenerator_symm_apply_zpow _ _ k
  have hsymm := (primeCoprimeGraphZPowersIso a).symm_apply_eq.mpr hfwd.symm
  simpa using congrArg Subtype.val hsymm

end StructuralDecomposition

/-! ### 5. Classifications on Cyclic, Dihedral, and Quaternion Groups, and Witnesses -/

section FamiliesAndWitnesses

/-- A cyclic group `G` (finite or infinite) is an EPO-group if and only if `Nat.card G = 1` or
`(Nat.card G).Prime`. -/
theorem isEPOGroup_iff_of_isCyclic {G : Type*} [_root_.Group G] [IsCyclic G] :
    IsEPOGroup G ↔ Nat.card G = 1 ∨ (Nat.card G).Prime := by
  constructor
  · intro hEPO
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    by_cases hg1 : g = 1
    · left
      have : Subsingleton G := ⟨fun x y ↦ by
        obtain ⟨m, rfl⟩ := hg x
        obtain ⟨n, rfl⟩ := hg y
        simp [hg1]⟩
      exact Nat.card_unique
    · right
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact hEPO g hg1
  · rintro (h1 | hp)
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
      exact IsEPOGroup.of_subsingleton G
    · exact IsEPOGroup.of_prime_card rfl hp

/-- `Multiplicative (ZMod n)` is an EPO-group if and only if `n = 1` or `n.Prime`. -/
theorem isEPOGroup_multiplicative_zmod_iff (n : ℕ) :
    IsEPOGroup (Multiplicative (ZMod n)) ↔ n = 1 ∨ n.Prime := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), Nat.card_zmod]
  simpa [hcard] using isEPOGroup_iff_of_isCyclic (G := Multiplicative (ZMod n))

end FamiliesAndWitnesses

end Group

namespace DihedralGroup
open _root_.DihedralGroup

/-- A dihedral group `DihedralGroup n` is an EPO-group if and only if `n = 1` or `n` is prime. -/
theorem isEPOGroup_iff (n : ℕ) : Group.IsEPOGroup (_root_.DihedralGroup n) ↔ n = 1 ∨ n.Prime := by
  constructor
  · intro hEPO
    rcases eq_or_ne n 1 with rfl | hn1
    · exact Or.inl rfl
    · right
      have hne : (r 1 : _root_.DihedralGroup n) ≠ 1 := by
        intro heq
        have h0 : (1 : ZMod n) = 0 := r.inj heq
        exact hn1 (ZMod.one_eq_zero_iff.mp h0)
      simpa [_root_.DihedralGroup.orderOf_r_one] using hEPO (r 1) hne
  · rintro (rfl | hp)
    · refine Group.IsEPOGroup.of_prime_card ?_ Nat.prime_two
      rw [_root_.DihedralGroup.nat_card, mul_one]
    · rintro (i | i) hne
      · have hpow : (r i : _root_.DihedralGroup n) ^ n = 1 := by
          rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
        have : Fact n.Prime := ⟨hp⟩
        rw [orderOf_eq_prime hpow hne]
        exact hp
      · rw [_root_.DihedralGroup.orderOf_sr]
        exact Nat.prime_two

end DihedralGroup

namespace QuaternionGroup
open _root_.QuaternionGroup

/-- No generalized quaternion group `QuaternionGroup n` (`n : ℕ`) is an EPO-group. -/
theorem not_isEPOGroup (n : ℕ) : ¬ Group.IsEPOGroup (_root_.QuaternionGroup n) := by
  intro hEPO
  rcases eq_or_ne n 0 with rfl | hn0
  · have hne : (a 1 : _root_.QuaternionGroup 0) ≠ 1 := by
      intro h
      have h0 : (1 : ZMod (2 * 0)) = 0 := a.inj h
      simp at h0
    have hp := hEPO (a 1) hne
    rw [orderOf_a_one, mul_zero] at hp
    exact Nat.not_prime_zero hp
  · have : NeZero n := ⟨hn0⟩
    have hne : (xa 0 : _root_.QuaternionGroup n) ≠ 1 := by
      intro h
      cases h
    have hp := hEPO (xa 0) hne
    rw [orderOf_xa] at hp
    exact absurd hp (by decide)

end QuaternionGroup

namespace Group

section Witnesses

/-- `DihedralGroup 3` (isomorphic to $S_3$) is an EPO-group. -/
theorem isEPOGroup_dihedralGroup_three : IsEPOGroup (_root_.DihedralGroup 3) :=
  (DihedralGroup.isEPOGroup_iff 3).mpr (Or.inr Nat.prime_three)

/-- The prime coprime graph of `DihedralGroup 3` is complete (`⊤`). -/
theorem primeCoprimeGraph_dihedralGroup_three :
    primeCoprimeGraph (_root_.DihedralGroup 3) = ⊤ :=
  primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr isEPOGroup_dihedralGroup_three

/-- `Multiplicative (ZMod 4)` is not an EPO-group (as it contains elements of order `4`). -/
theorem not_isEPOGroup_multiplicative_zmod_four :
    ¬ IsEPOGroup (Multiplicative (ZMod 4)) := by
  rw [isEPOGroup_multiplicative_zmod_iff]
  decide

private lemma orderOf_multiplicative_zmod {n : ℕ} [NeZero n] (a : ZMod n) :
    orderOf (Multiplicative.ofAdd a) = n / n.gcd a.val := by
  conv_lhs =>
    rw [orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val a,
      ZMod.addOrderOf_coe a.val (NeZero.ne n)]

/-- The prime coprime graph of `Multiplicative (ZMod 4)` is isomorphic to the complete join
$K_2 \vee \overline{K_2}$ (`(⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))`). -/
theorem primeCoprimeGraph_zmod_four_iso :
    Nonempty (primeCoprimeGraph (Multiplicative (ZMod 4)) ≃g
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))) := by
  have hdom_mem (x : Multiplicative (ZMod 4)) :
      x ∈ primeCoprimeDomSet (Multiplicative (ZMod 4)) ↔
        x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2 := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [mem_primeCoprimeDomSet_iff, orderOf_multiplicative_zmod]
    fin_cases a <;> decide
  have hnon_mem (x : Multiplicative (ZMod 4)) :
      x ∈ primeCoprimeNonDomSet (Multiplicative (ZMod 4)) ↔
        x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3 := by
    rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem]
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases a <;> decide
  have hnon_ord (x : Multiplicative (ZMod 4))
      (hx : x ∈ primeCoprimeNonDomSet (Multiplicative (ZMod 4))) : orderOf x = 4 := by
    rcases (hnon_mem x).mp hx with rfl | rfl <;>
      rw [orderOf_multiplicative_zmod] <;> decide
  have hdom_equiv : primeCoprimeDomSet (Multiplicative (ZMod 4)) ≃ Fin 2 :=
    { toFun x := if x.1 = Multiplicative.ofAdd 0 then 0 else 1
      invFun
        | 0 => ⟨Multiplicative.ofAdd 0, (hdom_mem _).mpr (Or.inl rfl)⟩
        | 1 => ⟨Multiplicative.ofAdd 2, (hdom_mem _).mpr (Or.inr rfl)⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases (hdom_mem x).mp hx with rfl | rfl
        · rfl
        · apply Subtype.ext
          dsimp only
          split_ifs with h
          · exact absurd h (by decide)
          · rfl
      right_inv i := by fin_cases i <;> rfl }
  have hnon_equiv : primeCoprimeNonDomSet (Multiplicative (ZMod 4)) ≃ Fin 2 :=
    { toFun x := if x.1 = Multiplicative.ofAdd 1 then 0 else 1
      invFun
        | 0 => ⟨Multiplicative.ofAdd 1, (hnon_mem _).mpr (Or.inl rfl)⟩
        | 1 => ⟨Multiplicative.ofAdd 3, (hnon_mem _).mpr (Or.inr rfl)⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases (hnon_mem x).mp hx with rfl | rfl
        · rfl
        · apply Subtype.ext
          dsimp only
          split_ifs with h
          · exact absurd h (by decide)
          · rfl
      right_inv i := by fin_cases i <;> rfl }
  have hbot : (primeCoprimeGraph (Multiplicative (ZMod 4))).induce
      (primeCoprimeNonDomSet (Multiplicative (ZMod 4))) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    have hind := isIndepSet_primeCoprimeGraph_orderSlice (G := Multiplicative (ZMod 4))
      (d := 4) (by decide)
    intro hadj
    exact hind (hnon_ord u hu) (hnon_ord v hv) hadj.ne hadj
  have hiso_dom : (⊤ : SimpleGraph (primeCoprimeDomSet (Multiplicative (ZMod 4)))) ≃g
      (⊤ : SimpleGraph (Fin 2)) := SimpleGraph.Iso.completeGraph hdom_equiv
  have hiso_non : (primeCoprimeGraph (Multiplicative (ZMod 4))).induce
      (primeCoprimeNonDomSet (Multiplicative (ZMod 4))) ≃g (⊥ : SimpleGraph (Fin 2)) := by
    rw [hbot]
    exact ⟨hnon_equiv, by simp⟩
  exact ⟨(primeCoprimeGraphJoinDomSetIso _).trans (SimpleGraph.Iso.joinCongr hiso_dom hiso_non)⟩

/-- The prime coprime graph of the quaternion group $Q_8$ (`QuaternionGroup 2`) is isomorphic to
the complete join $K_2 \vee \overline{K_6}$
(`(⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 6))`). -/
theorem primeCoprimeGraph_quaternionGroup_two_iso :
    Nonempty (primeCoprimeGraph (_root_.QuaternionGroup 2) ≃g
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 6))) := by
  have hdom_mem (q : _root_.QuaternionGroup 2) :
      q ∈ primeCoprimeDomSet (_root_.QuaternionGroup 2) ↔
        q = _root_.QuaternionGroup.a 0 ∨ q = _root_.QuaternionGroup.a 2 := by
    rw [mem_primeCoprimeDomSet_iff]
    rcases q with i | i
    · rw [_root_.QuaternionGroup.orderOf_a]
      fin_cases i <;> decide
    · rw [_root_.QuaternionGroup.orderOf_xa]
      simp only [show ¬ (4 = 1 ∨ Nat.Prime 4) by decide, false_iff, not_or]
      constructor <;> intro h <;> cases h
  have hnon_ord (q : _root_.QuaternionGroup 2)
      (hq : q ∈ primeCoprimeNonDomSet (_root_.QuaternionGroup 2)) :
      orderOf q = 4 := by
    rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem] at hq
    rcases q with i | i
    · rw [_root_.QuaternionGroup.orderOf_a]
      fin_cases i <;> first | decide | exact absurd (by decide) hq
    · exact _root_.QuaternionGroup.orderOf_xa i
  have hdom_equiv : primeCoprimeDomSet (_root_.QuaternionGroup 2) ≃ Fin 2 :=
    { toFun q := if q.1 = _root_.QuaternionGroup.a 0 then 0 else 1
      invFun
        | 0 => ⟨_root_.QuaternionGroup.a 0, (hdom_mem _).mpr (Or.inl rfl)⟩
        | 1 => ⟨_root_.QuaternionGroup.a 2, (hdom_mem _).mpr (Or.inr rfl)⟩
      left_inv := by
        rintro ⟨q, hq⟩
        rcases (hdom_mem q).mp hq with rfl | rfl
        · rfl
        · apply Subtype.ext; dsimp only; split_ifs with h
          · exact absurd h (by decide)
          · rfl
      right_inv i := by fin_cases i <;> rfl }
  have hxa (i : ZMod 4) :
      _root_.QuaternionGroup.xa i ∈ primeCoprimeNonDomSet (_root_.QuaternionGroup 2) := by
    rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem]
    rintro (h | h) <;> cases h
  have ha1 : _root_.QuaternionGroup.a 1 ∈ primeCoprimeNonDomSet (_root_.QuaternionGroup 2) := by
    rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem]; decide
  have ha3 : _root_.QuaternionGroup.a 3 ∈ primeCoprimeNonDomSet (_root_.QuaternionGroup 2) := by
    rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem]; decide
  have hnon_equiv : primeCoprimeNonDomSet (_root_.QuaternionGroup 2) ≃ Fin 6 :=
    { toFun q := match q.1 with
        | _root_.QuaternionGroup.a 1 => 0
        | _root_.QuaternionGroup.a 3 => 1
        | _root_.QuaternionGroup.xa 0 => 2
        | _root_.QuaternionGroup.xa 1 => 3
        | _root_.QuaternionGroup.xa 2 => 4
        | _root_.QuaternionGroup.xa 3 => 5
        | _root_.QuaternionGroup.a 0 => 0
        | _root_.QuaternionGroup.a 2 => 0
      invFun
        | 0 => ⟨_root_.QuaternionGroup.a 1, ha1⟩
        | 1 => ⟨_root_.QuaternionGroup.a 3, ha3⟩
        | 2 => ⟨_root_.QuaternionGroup.xa 0, hxa 0⟩
        | 3 => ⟨_root_.QuaternionGroup.xa 1, hxa 1⟩
        | 4 => ⟨_root_.QuaternionGroup.xa 2, hxa 2⟩
        | 5 => ⟨_root_.QuaternionGroup.xa 3, hxa 3⟩
      left_inv := by
        rintro ⟨q, hq⟩
        rw [mem_primeCoprimeNonDomSet_iff_notMem, hdom_mem] at hq
        rcases q with i | i <;> fin_cases i <;> first | rfl | exact absurd (by decide) hq
      right_inv i := by fin_cases i <;> rfl }
  have hbot : (primeCoprimeGraph (_root_.QuaternionGroup 2)).induce
      (primeCoprimeNonDomSet (_root_.QuaternionGroup 2)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    have hind := isIndepSet_primeCoprimeGraph_orderSlice (G := _root_.QuaternionGroup 2)
      (d := 4) (by decide)
    intro hadj
    exact hind (hnon_ord u hu) (hnon_ord v hv) hadj.ne hadj
  have hiso_dom : (⊤ : SimpleGraph (primeCoprimeDomSet (_root_.QuaternionGroup 2))) ≃g
      (⊤ : SimpleGraph (Fin 2)) := SimpleGraph.Iso.completeGraph hdom_equiv
  have hiso_non : (primeCoprimeGraph (_root_.QuaternionGroup 2)).induce
      (primeCoprimeNonDomSet (_root_.QuaternionGroup 2)) ≃g (⊥ : SimpleGraph (Fin 6)) := by
    rw [hbot]
    exact ⟨hnon_equiv, by simp⟩
  exact ⟨(primeCoprimeGraphJoinDomSetIso _).trans (SimpleGraph.Iso.joinCongr hiso_dom hiso_non)⟩

/-- Sharpness witness: `Group.primeCoprimeNonDomSet G` need not be an independent set in
`Group.primeCoprimeGraph G`. In `Multiplicative (ZMod 12)`, elements of orders `4` and `6` both
belong to `primeCoprimeNonDomSet`, yet `gcd 4 6 = 2` is prime, so they are adjacent. -/
theorem not_isIndepSet_primeCoprimeNonDomSet_zmod_twelve :
    ¬ (primeCoprimeGraph (Multiplicative (ZMod 12))).IsIndepSet
      (primeCoprimeNonDomSet (Multiplicative (ZMod 12))) := by
  intro hind
  let u : Multiplicative (ZMod 12) := Multiplicative.ofAdd (3 : ZMod 12)
  let v : Multiplicative (ZMod 12) := Multiplicative.ofAdd (2 : ZMod 12)
  have hu_ord : orderOf u = 4 := by rw [orderOf_multiplicative_zmod]; decide
  have hv_ord : orderOf v = 6 := by rw [orderOf_multiplicative_zmod]; decide
  have hu : u ∈ primeCoprimeNonDomSet (Multiplicative (ZMod 12)) := by
    rw [mem_primeCoprimeNonDomSet_iff, hu_ord]; decide
  have hv : v ∈ primeCoprimeNonDomSet (Multiplicative (ZMod 12)) := by
    rw [mem_primeCoprimeNonDomSet_iff, hv_ord]; decide
  have huv : u ≠ v := fun h ↦ absurd (congrArg orderOf h |>.trans hv_ord |>.symm.trans hu_ord)
    (by decide)
  have hadj : (primeCoprimeGraph (Multiplicative (ZMod 12))).Adj u v := by
    rw [primeCoprimeGraph_adj, hu_ord, hv_ord]
    exact ⟨huv, Or.inr (by decide)⟩
  exact hind hu hv huv hadj

end Witnesses

end Group

end Papers.arxiv_2507_15993
