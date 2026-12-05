module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Towers, Ismael Gutierrez, Luis
   Fernandez, "The nilpotent graph of a finite-dimensional Lie algebra", arXiv:2506.19758,
   https://arxiv.org/abs/2506.19758v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Nilpotentizer
public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Nilpotent Graph of a Lie Algebra

This module defines the nilpotent graph `nilpotentGraph` and its complement `nonNilpotentGraph`
for a Lie algebra `L`, establishes graph-theoretic transport, vertex-degree, non-star,
non-Eulerianity, and clique lemmas, and proves structural characterizations for finite-dimensional
nilpotentizers and reductive Lie algebras.

## Main declarations

* `Papers.arxiv_2506_19758.nilpotentizerAt_eq_biUnion_maximal_isNilpotent`,
  `Papers.arxiv_2506_19758.nilpotentizerAt_subalgebra_isNilpotent_tfae`: `nil_L(x)` as the union
  of all maximal nilpotent subalgebras containing `x`, and the three-way equivalence when
  `nil_L(x)` is a nilpotent subalgebra.
* `Papers.arxiv_2506_19758.reductive_prod_isSemisimple`: structural decomposition of a
  finite-dimensional reductive Lie algebra in characteristic zero as the direct product of its
  semisimple derived ideal and its center.
* `Papers.arxiv_2506_19758.nilpotentGraph`, `Papers.arxiv_2506_19758.nonNilpotentGraph`: the
  nilpotent graph $\Gamma_{\mathfrak{N}}(L)$ and non-nilpotent graph $\Gamma_{\mathfrak{N}}(L)^c$
  on $L \setminus \mathrm{nil}(L)$, with equivalence transport (`nilpotentGraphIsoOfEquiv`), minimum
  vertex count `≥ 3` for non-nilpotent algebras, and complement connectivity when `nilpotentGraph`
  is disconnected.
* `Papers.arxiv_2506_19758.degree_nilpotentGraph`,
  `Papers.arxiv_2506_19758.not_isUniversal_nilpotentGraph`,
  `Papers.arxiv_2506_19758.isEmpty_iso_star_nilpotentGraph`: exact degree formula
  $\deg(h) = |\mathrm{nil}_L(h)| - |\mathrm{nil}(L)| - 1$ over finite fields, absence of universal
  vertices, and non-star property.
* `Papers.arxiv_2506_19758.odd_degree_nilpotentGraph`,
  `Papers.arxiv_2506_19758.not_exists_isEulerian_nilpotentGraph`,
  `Papers.arxiv_2506_19758.not_hasCycleDecomposition_nilpotentGraph`,
  `Papers.arxiv_2506_19758.witness_not_isEulerian_affineLine_prod_diagonalCartan`:
  non-Eulerianity criterion under subspace and dimension-divisibility hypotheses, together with a
  concrete `6`-dimensional solvable witness over `ZMod 2`.
* `Papers.arxiv_2506_19758.isClique_nilpotentGraph_of_isNilpotent`: nilpotent subalgebras induce
  cliques in `nilpotentGraph`.

## Source correspondence

From David Towers, Ismael Gutierrez, and Luis Fernandez,
*The nilpotent graph of a finite-dimensional Lie algebra* (`arXiv:2506.19758v1`):
* Section 3 (line 291 remark): `nilpotentizerAt_eq_biUnion_maximal_isNilpotent`.
* Section 3 (Lemma 3.1, repaired): `nilpotentizerAt_subalgebra_isNilpotent_tfae`.
* Section 3 (Remark 3.7): `reductive_prod_isSemisimple`.
* Section 4 (Definition 4.1) and Section 6 (Definition 6.2): `nilpotentGraph`,
  `nonNilpotentGraph`, `nilpotentGraphIsoOfEquiv`,
  `nonNilpotentGraph_connected_of_not_connected`.
* Section 4 (Lemma 4.7): `degree_nilpotentGraph`,
  `not_isUniversal_nilpotentGraph`, `isEmpty_iso_star_nilpotentGraph`.
* Section 4 (Corollary 4.8): `odd_degree_nilpotentGraph`,
  `not_exists_isEulerian_nilpotentGraph`, `not_hasCycleDecomposition_nilpotentGraph`,
  `witness_not_isEulerian_affineLine_prod_diagonalCartan`.
* Section 4 (Lemma 4.9): `isClique_nilpotentGraph_of_isNilpotent`.

## Formalization Notes

Lemma 3.1 is repaired by replacing "`nil_L(x)` is a subspace" with "`nil_L(x)` is a nilpotent
subalgebra" (counterexamples are in `Papers.arxiv_2506_19758.Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2506_19758

open LieAlgebra

/-! ### 1. Maximal nilpotent union and reductive splitting (Section 3) -/

section MaximalNilpotentUnion

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma exists_maximal_isNilpotent_subalgebra [FiniteDimensional K L]
    (S : LieSubalgebra K L) [LieRing.IsNilpotent S] :
    ∃ M : LieSubalgebra K L, S ≤ M ∧ LieRing.IsNilpotent M ∧
      ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M := by
  classical
  let P : ℕ → Prop := fun d ↦ ∃ M : LieSubalgebra K L,
    S ≤ M ∧ LieRing.IsNilpotent M ∧ Module.finrank K L - Module.finrank K M = d
  have hP : ∃ d, P d := ⟨Module.finrank K L - Module.finrank K S, S, le_rfl, inferInstance, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨M, hSM, hMnil, hMd⟩ := Nat.find_spec hP
  refine ⟨M, hSM, hMnil, fun N hMN hNnil ↦ ?_⟩
  by_contra hne
  have hlt : M.toSubmodule < N.toSubmodule :=
    lt_of_le_of_ne ((LieSubalgebra.toSubmodule_le_toSubmodule M N).mpr hMN)
      fun h ↦ hne (LieSubalgebra.toSubmodule_injective h).symm
  have hfin_lt : Module.finrank K M < Module.finrank K N :=
    Submodule.finrank_strictMono hlt
  have hN_le : Module.finrank K N ≤ Module.finrank K L := Submodule.finrank_le N.toSubmodule
  have hlt_d : Module.finrank K L - Module.finrank K N < d₀ := by
    have : Module.finrank K M ≤ Module.finrank K L := Submodule.finrank_le M.toSubmodule
    change Module.finrank K L - Module.finrank K N < Nat.find hP
    rw [← hMd]
    omega
  exact Nat.find_min hP hlt_d ⟨N, hSM.trans hMN, hNnil, rfl⟩

/-- In a finite-dimensional Lie algebra over a field, `nil_L(x)` is the union of all maximal
nilpotent Lie subalgebras of `L` containing `x`. -/
theorem nilpotentizerAt_eq_biUnion_maximal_isNilpotent [FiniteDimensional K L] (x : L) :
    nilpotentizerAt K L x =
      ⋃ M ∈ {M : LieSubalgebra K L | x ∈ M ∧ LieRing.IsNilpotent M ∧
          ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M},
        (M : Set L) := by
  ext y
  simp only [mem_nilpotentizerAt_iff, Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe,
    exists_prop]
  constructor
  · intro hy
    let _ : LieRing.IsNilpotent (LieSubalgebra.lieSpan K L {x, y}) := hy
    obtain ⟨M, hle, hMnil, hMmax⟩ :=
      exists_maximal_isNilpotent_subalgebra (LieSubalgebra.lieSpan K L {x, y})
    exact ⟨M, ⟨hle (LieSubalgebra.subset_lieSpan (Set.mem_insert x {y})), hMnil, hMmax⟩,
      hle (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton y)))⟩
  · rintro ⟨M, ⟨hxM, hMnil, _⟩, hyM⟩
    have hle : LieSubalgebra.lieSpan K L {x, y} ≤ M := by
      rw [LieSubalgebra.lieSpan_le]
      rintro z (rfl | rfl) <;> assumption
    exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent

/-- Sharp three-way characterization for `nil_L(x)` in a finite-dimensional Lie algebra over a
field: `nil_L(x)` is a nilpotent Lie subalgebra if and only if it is a maximal nilpotent Lie
subalgebra, if and only if `x` lies in a unique maximal nilpotent Lie subalgebra. -/
theorem nilpotentizerAt_subalgebra_isNilpotent_tfae [FiniteDimensional K L] (x : L) :
    List.TFAE
      [∃ S : LieSubalgebra K L, (S : Set L) = nilpotentizerAt K L x ∧ LieRing.IsNilpotent S,
       ∃ M : LieSubalgebra K L, (M : Set L) = nilpotentizerAt K L x ∧ LieRing.IsNilpotent M ∧
          ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M,
       ∃! M : LieSubalgebra K L, x ∈ M ∧ LieRing.IsNilpotent M ∧
          ∀ N : LieSubalgebra K L, M ≤ N → LieRing.IsNilpotent N → N = M] := by
  tfae_have 1 → 3 := (exists_nilpotentizerAt_subalgebra_isNilpotent_iff_unique_maximal x).mp
  tfae_have 3 → 2 := by
    rintro ⟨M, ⟨hxM, hMnil, hMmax⟩, huniq⟩
    refine ⟨M, ?_, hMnil, hMmax⟩
    ext y
    change y ∈ M ↔ y ∈ nilpotentizerAt K L x
    refine ⟨fun hyM ↦ ?_, fun hy ↦ ?_⟩
    · rw [mem_nilpotentizerAt_iff]
      have hle : LieSubalgebra.lieSpan K L {x, y} ≤ M := by
        rw [LieSubalgebra.lieSpan_le]
        rintro z (rfl | rfl) <;> assumption
      exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
    · rw [mem_nilpotentizerAt_iff] at hy
      let _ : LieRing.IsNilpotent (LieSubalgebra.lieSpan K L {x, y}) := hy
      obtain ⟨M', hle', hM'nil, hM'max⟩ :=
        exists_maximal_isNilpotent_subalgebra (LieSubalgebra.lieSpan K L {x, y})
      have hxM' : x ∈ M' := hle' (LieSubalgebra.subset_lieSpan (Set.mem_insert x {y}))
      have hyM' : y ∈ M' :=
        hle' (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton y)))
      exact (huniq M' ⟨hxM', hM'nil, hM'max⟩) ▸ hyM'
  tfae_have 2 → 1 := fun ⟨M, hM, hMnil, _⟩ ↦ ⟨M, hM, hMnil⟩
  tfae_finish

end MaximalNilpotentUnion

section ReductiveRemark

/-- Over a field of characteristic zero, a finite-dimensional reductive Lie algebra splits as the
direct product of its semisimple derived ideal and its center. -/
theorem reductive_prod_isSemisimple (K L : Type*) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L] :
    Nonempty (L ≃ₗ⁅K⁆ derivedSeries K L 1 × center K L) ∧
      IsSemisimple K (derivedSeries K L 1) :=
  ⟨⟨reductiveProdEquiv K L⟩,
    have _ : IsKilling K (derivedSeries K L 1) := TauCeti.isKilling_derivedSeries
    inferInstance⟩

end ReductiveRemark

/-! ### 2. The nilpotent and non-nilpotent graphs -/

section GraphDefs

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The **nilpotent graph** $\Gamma_{\mathfrak{N}}(L)$ of a Lie algebra `L`: its vertex set is
`L \ nil(L)` and distinct vertices `x, y` are adjacent iff `⟨x, y⟩` is nilpotent. -/
def nilpotentGraph : SimpleGraph {x : L // x ∉ nilpotentizer R L} where
  Adj x y := x ≠ y ∧ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1})
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `nilpotentGraph`. -/
theorem nilpotentGraph_def :
    nilpotentGraph R L =
      { Adj := fun x y : {x : L // x ∉ nilpotentizer R L} ↦
          x ≠ y ∧ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1})
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency in `nilpotentGraph`. -/
@[simp, grind =]
theorem nilpotentGraph_adj {x y : {x : L // x ∉ nilpotentizer R L}} :
    (nilpotentGraph R L).Adj x y ↔
      x ≠ y ∧ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1}) :=
  Iff.rfl

/-- Adjacency in `nilpotentGraph` in terms of `LieAlgebra.nilpotentizerAt`. -/
theorem nilpotentGraph_adj_iff_mem_nilpotentizerAt {x y : {x : L // x ∉ nilpotentizer R L}} :
    (nilpotentGraph R L).Adj x y ↔ x ≠ y ∧ y.1 ∈ nilpotentizerAt R L x.1 :=
  Iff.rfl

/-- The **non-nilpotent graph** $\Gamma_{\mathfrak{N}}(L)^c$ of a Lie algebra `L`, defined as the
complement of `nilpotentGraph R L`. -/
def nonNilpotentGraph : SimpleGraph {x : L // x ∉ nilpotentizer R L} :=
  (nilpotentGraph R L)ᶜ

/-- Definitional expansion of `nonNilpotentGraph`. -/
theorem nonNilpotentGraph_def :
    nonNilpotentGraph R L = (nilpotentGraph R L)ᶜ :=
  rfl

/-- Adjacency in `nonNilpotentGraph`: distinct vertices `x, y` are adjacent iff `⟨x, y⟩` is
non-nilpotent. -/
@[simp, grind =]
theorem nonNilpotentGraph_adj {x y : {x : L // x ∉ nilpotentizer R L}} :
    (nonNilpotentGraph R L).Adj x y ↔
      x ≠ y ∧ ¬ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1}) := by
  change (x ≠ y ∧ ¬ (x ≠ y ∧ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1}))) ↔ _
  tauto

variable {R L}

/-- In a Noetherian Lie algebra, the vertex set of `nilpotentGraph R L` is nonempty if and only if
`L` is not nilpotent. -/
theorem nonempty_nilpotentGraph_iff [IsNoetherian R L] :
    Nonempty {x : L // x ∉ nilpotentizer R L} ↔ ¬ LieRing.IsNilpotent L := by
  rw [← nilpotentizer_eq_univ_iff_isNilpotent (R := R) (L := L), ← ne_eq,
    Set.ne_univ_iff_exists_notMem]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩⟩

/-- If `x ∉ nil(L)` and `⟨x, y⟩` is not nilpotent, then `y ∉ nil(L)` and `x + y ∉ nil(L)`, giving
three pairwise distinct vertices in `nilpotentGraph R L`. -/
theorem exists_three_distinct_nilpotentGraph_vertices_of_nonempty
    (hV : Nonempty {x : L // x ∉ nilpotentizer R L}) :
    ∃ a b c : {x : L // x ∉ nilpotentizer R L}, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨⟨x, hx⟩⟩ := hV
  have hxy : ∃ y : L, ¬ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, y}) := by
    by_contra h
    push Not at h
    exact hx h
  obtain ⟨y, hy⟩ := hxy
  have hy_not : y ∉ nilpotentizer R L := fun hy_nil ↦
    hy (by rw [Set.pair_comm]; exact hy_nil x)
  have hxy_not : x + y ∉ nilpotentizer R L := fun hxy_nil ↦ by
    have hnil : LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x, x + y}) := by
      rw [Set.pair_comm]; exact hxy_nil x
    have hspan : LieSubalgebra.lieSpan R L {x, y} ≤ LieSubalgebra.lieSpan R L {x, x + y} := by
      rw [LieSubalgebra.lieSpan_le]
      rintro z (hz | hz)
      · rw [hz]; exact LieSubalgebra.subset_lieSpan (Set.mem_insert x _)
      · rw [hz]
        have hxmem : x ∈ LieSubalgebra.lieSpan R L {x, x + y} :=
          LieSubalgebra.subset_lieSpan (Set.mem_insert x _)
        have hxymem : x + y ∈ LieSubalgebra.lieSpan R L {x, x + y} :=
          LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem x (Set.mem_singleton _))
        simpa using (LieSubalgebra.lieSpan R L {x, x + y}).sub_mem hxymem hxmem
    exact hy (LieSubalgebra.inclusion_injective hspan).lieAlgebra_isNilpotent
  have hx0 : x ≠ 0 := fun hx0 ↦ hx (hx0 ▸ zero_mem_nilpotentizer)
  have hy0 : y ≠ 0 := fun hy0 ↦ hy_not (hy0 ▸ zero_mem_nilpotentizer)
  have hne_xy : x ≠ y := fun heq ↦ hy (by
    rw [heq]
    exact self_mem_nilpotentizerAt y)
  refine ⟨⟨x, hx⟩, ⟨y, hy_not⟩, ⟨x + y, hxy_not⟩, ?_, ?_, ?_⟩
  · intro h; exact hne_xy (congrArg Subtype.val h)
  · intro h; exact hy0 (by simpa using congrArg Subtype.val h)
  · intro h; exact hx0 (by
      have h1 := congrArg Subtype.val h
      simpa using h1.symm)

/-- Any finite non-nilpotent Lie algebra has at least `3` vertices in its nilpotent graph. -/
theorem three_le_natCard_nilpotentGraph_of_nonempty [Finite L]
    (hV : Nonempty {x : L // x ∉ nilpotentizer R L}) :
    3 ≤ Nat.card {x : L // x ∉ nilpotentizer R L} := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  obtain ⟨a, b, c, hab, hac, hbc⟩ :=
    exists_three_distinct_nilpotentGraph_vertices_of_nonempty (R := R) (L := L) hV
  have hsub : ({a, b, c} : Finset {x : L // x ∉ nilpotentizer R L}).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  rw [Nat.card_eq_fintype_card, ← hsub]
  exact Finset.card_le_univ _

/-- Whenever `nilpotentGraph R L` is nonempty and disconnected, its complement
`nonNilpotentGraph R L` is connected. -/
theorem nonNilpotentGraph_connected_of_not_connected [IsNoetherian R L]
    (hnonnil : ¬ LieRing.IsNilpotent L) (hdisc : ¬ (nilpotentGraph R L).Connected) :
    (nonNilpotentGraph R L).Connected := by
  have _ : Nonempty {x : L // x ∉ nilpotentizer R L} := nonempty_nilpotentGraph_iff.mpr hnonnil
  exact (SimpleGraph.connected_or_connected_compl (G := nilpotentGraph R L)).resolve_left hdisc

/-- A Lie algebra isomorphism induces a graph isomorphism between nilpotent graphs. -/
def nilpotentGraphIsoOfEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    nilpotentGraph R L ≃g nilpotentGraph R L' where
  toFun x := ⟨e x.1, fun hx ↦ by
    rw [← nilpotentizer_map_equiv e] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact x.2 (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.1, fun hy ↦ by
    have himg : e (e.symm y.1) ∈ e '' nilpotentizer R L := ⟨e.symm y.1, hy, rfl⟩
    rw [nilpotentizer_map_equiv e, e.apply_symm_apply] at himg
    exact y.2 himg⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    rw [nilpotentGraph_adj, nilpotentGraph_adj]
    have hne : (⟨e x.1, fun hx ↦ by
        rw [← nilpotentizer_map_equiv e] at hx
        obtain ⟨z, hz, hzx⟩ := hx
        exact x.2 (e.injective hzx ▸ hz)⟩ : {z : L' // z ∉ nilpotentizer R L'}) ≠
        ⟨e y.1, fun hy ↦ by
          rw [← nilpotentizer_map_equiv e] at hy
          obtain ⟨z, hz, hzy⟩ := hy
          exact y.2 (e.injective hzy ▸ hz)⟩ ↔ x ≠ y := by
      simp [Subtype.ext_iff]
    refine and_congr hne ?_
    change LieRing.IsNilpotent (LieSubalgebra.lieSpan R L' {e x.1, e y.1}) ↔
      LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {x.1, y.1})
    have himg : ({e x.1, e y.1} : Set L') = e.toLieHom '' ({x.1, y.1} : Set L) := by simp
    rw [himg, ← LieSubalgebra.map_lieSpan (s := {x.1, y.1}) e.toLieHom]
    let eqv := LieSubalgebra.equivMapOfInjective e.toLieHom
      (LieSubalgebra.lieSpan R L {x.1, y.1}) e.injective
    exact eqv.nilpotent_iff_equiv_nilpotent.symm

@[simp]
theorem nilpotentGraphIsoOfEquiv_apply_coe {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') (x : {z : L // z ∉ nilpotentizer R L}) :
    (nilpotentGraphIsoOfEquiv e x).1 = e x.1 :=
  rfl

@[simp]
theorem nilpotentGraphIsoOfEquiv_symm_apply_coe {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') (y : {z : L' // z ∉ nilpotentizer R L'}) :
    ((nilpotentGraphIsoOfEquiv e).symm y).1 = e.symm y.1 :=
  rfl

@[simp]
theorem nilpotentGraphIsoOfEquiv_refl :
    nilpotentGraphIsoOfEquiv (LieEquiv.refl : L ≃ₗ⁅R⁆ L) = SimpleGraph.Iso.refl :=
  RelIso.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem nilpotentGraphIsoOfEquiv_trans {L' L'' : Type*} [LieRing L'] [LieAlgebra R L']
    [LieRing L''] [LieAlgebra R L''] (e₁ : L ≃ₗ⁅R⁆ L') (e₂ : L' ≃ₗ⁅R⁆ L'') :
    nilpotentGraphIsoOfEquiv (e₁.trans e₂) =
      (nilpotentGraphIsoOfEquiv e₁).trans (nilpotentGraphIsoOfEquiv e₂) :=
  RelIso.ext fun _ ↦ Subtype.ext rfl

end GraphDefs

/-! ### 3. Degree formula, non-star property, non-Eulerianity, and cliques (Section 4) -/

section DegreeAndStar

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- In any finite Lie algebra, `Nat.card (nilpotentizer R L) + 1 ≤ Nat.card (nilpotentizerAt R L h)`
for every vertex `h ∉ nil(L)`. -/
theorem natCard_nilpotentizer_add_one_le_nilpotentizerAt [Finite L]
    (h : {x : L // x ∉ nilpotentizer R L}) :
    Nat.card (nilpotentizer R L) + 1 ≤ Nat.card (nilpotentizerAt R L h.1) := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  have hsub : insert h.1 (nilpotentizer R L).toFinset ⊆ (nilpotentizerAt R L h.1).toFinset := by
    intro y hy
    rw [Set.mem_toFinset]
    rw [Finset.mem_insert, Set.mem_toFinset] at hy
    rcases hy with rfl | hy
    · exact self_mem_nilpotentizerAt h.1
    · exact nilpotentizer_subset_nilpotentizerAt h.1 hy
  have hnot : h.1 ∉ (nilpotentizer R L).toFinset := Set.mem_toFinset.not.mpr h.2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Set.toFinset_card (nilpotentizer R L), ← Set.toFinset_card (nilpotentizerAt R L h.1),
    ← Finset.card_insert_of_notMem hnot]
  exact Finset.card_le_card hsub

/-- **Degree formula in the nilpotent graph**: for a finite Lie algebra `L` and any vertex
`h : {x : L // x ∉ nil(L)}`, `deg(h) = |nil_L(h)| - |nil(L)| - 1`. -/
theorem degree_nilpotentGraph [Finite L]
    (h : {x : L // x ∉ nilpotentizer R L})
    [Fintype ((nilpotentGraph R L).neighborSet h)] :
    (nilpotentGraph R L).degree h =
      Nat.card (nilpotentizerAt R L h.1) - Nat.card (nilpotentizer R L) - 1 := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let sAt := (nilpotentizerAt R L h.1).toFinset
  let sNil := (nilpotentizer R L).toFinset
  have hsub : insert h.1 sNil ⊆ sAt := by
    intro y hy
    dsimp only [sAt, sNil] at hy ⊢
    rw [Set.mem_toFinset]
    rw [Finset.mem_insert, Set.mem_toFinset] at hy
    rcases hy with rfl | hy
    · exact self_mem_nilpotentizerAt h.1
    · exact nilpotentizer_subset_nilpotentizerAt h.1 hy
  have hnot : h.1 ∉ sNil := by dsimp only [sNil]; exact Set.mem_toFinset.not.mpr h.2
  have hbij : ((nilpotentGraph R L).neighborFinset h).card = (sAt \ insert h.1 sNil).card := by
    refine Finset.card_nbij' (fun v ↦ v.1)
      (fun y ↦ if hy : y ∈ nilpotentizer R L then h else ⟨y, hy⟩) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset,
        nilpotentGraph_adj_iff_mem_nilpotentizerAt] at hv
      dsimp only [sAt, sNil]
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Set.mem_toFinset, Set.mem_toFinset]
      exact ⟨hv.2, fun h' ↦ h'.elim (fun h1 ↦ hv.1.symm (Subtype.ext h1)) v.2⟩
    · intro y hy
      dsimp only [sAt, sNil] at hy
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Set.mem_toFinset,
        Set.mem_toFinset] at hy
      have hy_not : y ∉ nilpotentizer R L := fun h1 ↦ hy.2 (Or.inr h1)
      have hy_ne : y ≠ h.1 := fun h1 ↦ hy.2 (Or.inl h1)
      change (if hy : y ∈ nilpotentizer R L then h else ⟨y, hy⟩) ∈
        ((nilpotentGraph R L).neighborFinset h : Set _)
      rw [dite_eq_right hy_not, Finset.mem_coe, SimpleGraph.mem_neighborFinset,
        nilpotentGraph_adj_iff_mem_nilpotentizerAt]
      exact ⟨fun heq ↦ hy_ne (congrArg Subtype.val heq).symm, hy.1⟩
    · intro v _
      simp only [dite_eq_right v.2, Subtype.coe_eta]
    · intro y hy
      dsimp only [sAt, sNil] at hy
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Set.mem_toFinset] at hy
      have hy_not : y ∉ nilpotentizer R L := fun h1 ↦ hy.2 (Or.inr (Set.mem_toFinset.mpr h1))
      change (if hy : y ∈ nilpotentizer R L then h else ⟨y, hy⟩).1 = y
      rw [dite_eq_right hy_not]
  rw [hbij, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hnot,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Set.toFinset_card (nilpotentizerAt R L h.1), ← Set.toFinset_card (nilpotentizer R L)]
  change sAt.card - (sNil.card + 1) = sAt.card - sNil.card - 1
  omega

/-- No vertex of `nilpotentGraph R L` is adjacent to all other vertices. -/
theorem not_isUniversal_nilpotentGraph (h : {x : L // x ∉ nilpotentizer R L}) :
    ¬ (nilpotentGraph R L).IsUniversal h := by
  intro huniv
  have hxy : ∃ y : L, ¬ LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {h.1, y}) := by
    by_contra hc
    push Not at hc
    exact h.2 hc
  obtain ⟨y, hy⟩ := hxy
  have hy_not : y ∉ nilpotentizer R L := fun hnil ↦
    hy (by rw [Set.pair_comm]; exact hnil h.1)
  have hne : h ≠ ⟨y, hy_not⟩ := fun heq ↦ hy (by
    rw [congrArg Subtype.val heq]
    exact self_mem_nilpotentizerAt y)
  exact hy ((huniv hne).2)

/-- In a finite Lie algebra, every vertex of `nilpotentGraph R L` has degree strictly less than
`card V - 1`. -/
theorem degree_nilpotentGraph_lt_card_sub_one
    (h : {x : L // x ∉ nilpotentizer R L})
    [Fintype {x : L // x ∉ nilpotentizer R L}]
    [Fintype ((nilpotentGraph R L).neighborSet h)] :
    (nilpotentGraph R L).degree h <
      Fintype.card {x : L // x ∉ nilpotentizer R L} - 1 := by
  classical
  convert (SimpleGraph.degree_lt_card_sub_one (nilpotentGraph R L) h).mpr
    (not_isUniversal_nilpotentGraph h)

/-- The nilpotent graph of a Lie algebra is never isomorphic to a star graph `K_{1, ι}`. -/
theorem isEmpty_iso_star_nilpotentGraph (ι : Type*) :
    IsEmpty (nilpotentGraph R L ≃g completeBipartiteGraph Unit ι) := by
  refine ⟨fun e ↦ ?_⟩
  let u := e.symm (Sum.inl ())
  refine not_isUniversal_nilpotentGraph u fun v huv ↦ ?_
  have hev : e v ≠ Sum.inl () := fun h ↦ huv (e.injective (by simp [u, h]))
  cases h : e v with
  | inl a => exact (hev (h.trans (congrArg Sum.inl (Subsingleton.elim a ())))).elim
  | inr i => exact (e.map_rel_iff).mp (by simp [u, h])

end DegreeAndStar

section EulerianAndWitness

/-- If `nil(L)` and every `nil_L(x)` are subspaces of a finite-dimensional Lie algebra `L` over
a finite field `F` such that `dim nil(L)` divides `dim nil_L(x)` for all `x : L`, then every
vertex of `nilpotentGraph F L` has odd degree. -/
theorem odd_degree_nilpotentGraph {F L : Type*} [Field F] [Finite F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L]
    (N : Submodule F L) (hN : (N : Set L) = nilpotentizer F L)
    (S : L → Submodule F L) (hS : ∀ x : L, (S x : Set L) = nilpotentizerAt F L x)
    (hdvd : ∀ x : L, Module.finrank F N ∣ Module.finrank F (S x))
    (h : {x : L // x ∉ nilpotentizer F L})
    [Fintype ((nilpotentGraph F L).neighborSet h)] :
    Odd ((nilpotentGraph F L).degree h) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Finite L := Module.finite_of_finite F
  have _ : Fintype L := Fintype.ofFinite L
  have hdeg := degree_nilpotentGraph (R := F) (L := L) h
  have hle := natCard_nilpotentizer_add_one_le_nilpotentizerAt (R := F) (L := L) h
  set q := Fintype.card F
  have hcardN : Nat.card (nilpotentizer F L) = q ^ Module.finrank F N := by
    have heq : Nat.card (nilpotentizer F L) = Nat.card N := by
      rw [← hN]
      rfl
    rw [heq, Nat.card_eq_fintype_card]
    convert Module.card_eq_pow_finrank (K := F) (V := N)
  have hcardS : Nat.card (nilpotentizerAt F L h.1) = q ^ Module.finrank F (S h.1) := by
    have heq : Nat.card (nilpotentizerAt F L h.1) = Nat.card (S h.1) := by
      rw [← hS h.1]
      rfl
    rw [heq, Nat.card_eq_fintype_card]
    convert Module.card_eq_pow_finrank (K := F) (V := S h.1)
  have hh0 : h.1 ≠ 0 := fun h0 ↦ h.2 (h0 ▸ zero_mem_nilpotentizer)
  have hhS : h.1 ∈ S h.1 := by rw [← SetLike.mem_coe, hS h.1]; exact self_mem_nilpotentizerAt h.1
  have _ : Nontrivial (S h.1) := ⟨⟨⟨h.1, hhS⟩, 0, fun heq ↦ hh0 (congrArg Subtype.val heq)⟩⟩
  have hb_pos : 0 < Module.finrank F (S h.1) := Module.finrank_pos
  have ha_pos : 0 < Module.finrank F N := by
    by_contra ha0
    have ha : Module.finrank F N = 0 := Nat.eq_zero_of_le_zero (not_lt.mp ha0)
    have h0dvd := hdvd h.1
    rw [ha, zero_dvd_iff] at h0dvd
    omega
  rw [hcardN, hcardS] at hdeg hle
  have hpar : (q ^ Module.finrank F (S h.1) - q ^ Module.finrank F N) % 2 = 0 := by
    have hq_mod : ∀ k : ℕ, 0 < k → q ^ k % 2 = q % 2 := fun k hk ↦ by
      rcases Nat.even_or_odd q with hqev | hqod
      · obtain ⟨m, hm⟩ := hqev
        have hqk : 2 ∣ q ^ k := dvd_pow (⟨m, by omega⟩) hk.ne'
        omega
      · rw [Nat.odd_iff.mp (hqod.pow), Nat.odd_iff.mp hqod]
    have hm1 := hq_mod _ hb_pos
    have hm2 := hq_mod _ ha_pos
    omega
  rw [hdeg, Nat.odd_iff]
  omega

/-- For a non-nilpotent finite-dimensional Lie algebra `L` over a finite field `F` whose global
and pointwise nilpotentizers are subspaces satisfying `dim nil(L) ∣ dim nil_L(x)` for all `x : L`,
`nilpotentGraph F L` admits no Eulerian trail (closed or open). -/
theorem not_exists_isEulerian_nilpotentGraph {F L : Type*} [Field F] [Finite F] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L]
    (hnonnil : ¬ LieRing.IsNilpotent L)
    (N : Submodule F L) (hN : (N : Set L) = nilpotentizer F L)
    (S : L → Submodule F L) (hS : ∀ x : L, (S x : Set L) = nilpotentizerAt F L x)
    (hdvd : ∀ x : L, Module.finrank F N ∣ Module.finrank F (S x))
    [DecidableEq {x : L // x ∉ nilpotentizer F L}] :
    ¬ ∃ (u v : {x : L // x ∉ nilpotentizer F L})
        (p : (nilpotentGraph F L).Walk u v), p.IsEulerian := by
  classical
  have _ : Finite L := Module.finite_of_finite F
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype {x : L // x ∉ nilpotentizer F L} := Fintype.ofFinite _
  intro ⟨u, v, p, hp⟩
  have hodd : ∀ w : {x : L // x ∉ nilpotentizer F L}, Odd ((nilpotentGraph F L).degree w) :=
    fun w ↦ odd_degree_nilpotentGraph N hN S hS hdvd w
  have hcard : Fintype.card {w : {x : L // x ∉ nilpotentizer F L} |
      Odd ((nilpotentGraph F L).degree w)} = Fintype.card {x : L // x ∉ nilpotentizer F L} :=
    Fintype.card_of_bijective (f := Subtype.val)
      ⟨Subtype.val_injective, fun w ↦ ⟨⟨w, hodd w⟩, rfl⟩⟩
  have hge3 : 3 ≤ Fintype.card {x : L // x ∉ nilpotentizer F L} := by
    rw [← Nat.card_eq_fintype_card]
    exact three_le_natCard_nilpotentGraph_of_nonempty
      ((nonempty_nilpotentGraph_iff (R := F) (L := L)).mpr hnonnil)
  have heul := (SimpleGraph.exists_isEulerian_iff (G := nilpotentGraph F L)).mp ⟨u, v, p, hp⟩
  omega

/-- For a non-nilpotent finite-dimensional Lie algebra `L` over a finite field `F` whose global
and pointwise nilpotentizers are subspaces satisfying `dim nil(L) ∣ dim nil_L(x)` for all `x : L`,
`nilpotentGraph F L` admits no cycle decomposition (and in particular no closed Eulerian
circuit). -/
theorem not_hasCycleDecomposition_nilpotentGraph {F L : Type*} [Field F] [Finite F] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L]
    (hnonnil : ¬ LieRing.IsNilpotent L)
    (N : Submodule F L) (hN : (N : Set L) = nilpotentizer F L)
    (S : L → Submodule F L) (hS : ∀ x : L, (S x : Set L) = nilpotentizerAt F L x)
    (hdvd : ∀ x : L, Module.finrank F N ∣ Module.finrank F (S x)) :
    ¬ (nilpotentGraph F L).HasCycleDecomposition := by
  classical
  have _ : Finite L := Module.finite_of_finite F
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype {x : L // x ∉ nilpotentizer F L} := Fintype.ofFinite _
  intro hcyc
  obtain ⟨u⟩ := (nonempty_nilpotentGraph_iff (R := F) (L := L)).mpr hnonnil
  have heven := hcyc.even_degree u
  have hodd := odd_degree_nilpotentGraph N hN S hS hdvd u
  exact Nat.not_even_iff_odd.mpr hodd heven

private lemma restrictScalars_affineLine_isNilpotent_pair_iff
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    (a b : RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan F _ {a, b}) ↔
      ⁅RestrictScalars.addEquiv F E _ a, RestrictScalars.addEquiv F E _ b⁆ = 0 := by
  let equivA := RestrictScalars.addEquiv F E (TauCeti.LieAlgebra.AffineLine E)
  have hlie_br (u v : RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)) :
      equivA ⁅u, v⁆ = ⁅equivA u, equivA v⁆ := rfl
  constructor
  · intro hnil
    by_contra hbr
    let _ : LieRing.IsNilpotent (LieSubalgebra.lieSpan F _ {a, b}) := hnil
    let S := LieSubalgebra.lieSpan F (RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)) {a, b}
    have haS : a ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert a {b})
    have hbS : b ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem a (Set.mem_singleton b))
    obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra (R := F) (L := S)
    have hpow_A : ∀ (z w : S) (m : ℕ),
        (equivA ((((LieAlgebra.ad F S z) ^ m) w : S) : _)) =
          ((LieAlgebra.ad E (TauCeti.LieAlgebra.AffineLine E) (equivA z.1)) ^ m) (equivA w.1) := by
      intro z w m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, pow_succ', mul_apply_eq_comp,
          LieAlgebra.ad_apply]
        change equivA ⁅z.1, ((((LieAlgebra.ad F S z) ^ m) w : S) : _)⁆ = _
        rw [hlie_br, ih]
    have hk_a : (((LieAlgebra.ad F S ⟨a, haS⟩) ^ (k + 1)) ⟨b, hbS⟩) = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hk ⟨a, haS⟩, LinearMap.zero_apply, map_zero]
    have hk_b : (((LieAlgebra.ad F S ⟨b, hbS⟩) ^ (k + 1)) ⟨a, haS⟩) = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hk ⟨b, hbS⟩, LinearMap.zero_apply, map_zero]
    have ha_pow : ((LieAlgebra.ad E (TauCeti.LieAlgebra.AffineLine E) (equivA a)) ^ (k + 1))
        (equivA b) = 0 := by
      simpa [hpow_A] using congrArg (fun u : S ↦ equivA u.1) hk_a
    have hb_pow : ((LieAlgebra.ad E (TauCeti.LieAlgebra.AffineLine E) (equivA b)) ^ (k + 1))
        (equivA a) = 0 := by
      simpa [hpow_A] using congrArg (fun u : S ↦ equivA u.1) hk_b
    rw [TauCeti.LieAlgebra.AffineLine.ad_pow (equivA a) (Nat.succ_ne_zero k),
      LinearMap.smul_apply, LieAlgebra.ad_apply, Nat.succ_sub_one] at ha_pow
    rw [TauCeti.LieAlgebra.AffineLine.ad_pow (equivA b) (Nat.succ_ne_zero k),
      LinearMap.smul_apply, LieAlgebra.ad_apply, Nat.succ_sub_one] at hb_pow
    have h2_a : ((equivA a).1) ^ k * ⁅equivA a, equivA b⁆.2 = 0 := congrArg Prod.snd ha_pow
    have h2_b : ((equivA b).1) ^ k * ⁅equivA b, equivA a⁆.2 = 0 := congrArg Prod.snd hb_pow
    have hbr2 : ⁅equivA a, equivA b⁆.2 ≠ 0 := fun h0 ↦ hbr (by ext; exacts [rfl, h0])
    have ha1 : (equivA a).1 = 0 :=
      IsNilpotent.eq_zero ⟨k, (mul_eq_zero.mp h2_a).resolve_right hbr2⟩
    have hb1 : (equivA b).1 = 0 := by
      have hba2 : ⁅equivA b, equivA a⁆.2 ≠ 0 := by
        rw [← lie_skew, Prod.snd_neg, neg_ne_zero]; exact hbr2
      exact IsNilpotent.eq_zero ⟨k, (mul_eq_zero.mp h2_b).resolve_right hba2⟩
    exact hbr2 (by simp [ha1, hb1])
  · intro hbr
    have hbrA : ⁅a, b⁆ = 0 := equivA.injective (by simpa [hlie_br] using hbr)
    have : IsLieAbelian (LieSubalgebra.lieSpan F
        (RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)) {a, b}) := by
      have hzero : ∀ u ∈ ({a, b} : Set _), ∀ v ∈ ({a, b} : Set _), ⁅u, v⁆ = 0 := by
        rintro u (rfl | rfl) v (rfl | rfl)
        · exact lie_self _
        · exact hbrA
        · rw [← lie_skew, hbrA, neg_zero]
        · exact lie_self _
      have hsp := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (R := F) hzero
      have hall_right : ∀ p ∈ ({a, b} : Set _), ∀ v ∈ Submodule.span F ({a, b} : Set _),
          ⁅p, v⁆ = 0 := by
        intro p hp v hv
        induction hv using Submodule.span_induction with
        | mem q hq => exact hzero p hp q hq
        | zero => exact lie_zero p
        | add _ _ _ _ ih1 ih2 => rw [lie_add, ih1, ih2, add_zero]
        | smul c _ _ ih => rw [lie_smul, ih, smul_zero]
      have hall : ∀ u ∈ Submodule.span F ({a, b} : Set _),
          ∀ v ∈ Submodule.span F ({a, b} : Set _), ⁅u, v⁆ = 0 := by
        intro u hu v hv
        induction hu using Submodule.span_induction with
        | mem p hp => exact hall_right p hp v hv
        | zero => exact zero_lie v
        | add _ _ _ _ ih1 ih2 => rw [add_lie, ih1, ih2, zero_add]
        | smul c _ _ ih => rw [smul_lie, ih, smul_zero]
      constructor
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      exact Subtype.ext (hall u (hsp ▸ hu) v (hsp ▸ hv))
    infer_instance

private lemma restrictScalars_affineLine_isSolvable
    (F E : Type*) [Field F] [Field E] [Algebra F E] :
    LieAlgebra.IsSolvable (RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)) := by
  let A := RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)
  let equivA := RestrictScalars.addEquiv F E (TauCeti.LieAlgebra.AffineLine E)
  have h1 : ∀ u ∈ derivedSeries F A 1, (equivA u).1 = 0 := by
    intro u hu
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    induction hu using Submodule.span_induction with
    | mem _ hmem => obtain ⟨p, -, q, -, rfl⟩ := hmem; exact rfl
    | zero => rfl
    | add _ _ _ _ ih1 ih2 => change (equivA _).1 + (equivA _).1 = 0; simp [ih1, ih2]
    | smul c u _ ih =>
      have hs : (equivA (c • u)).1 = (algebraMap F E c) * (equivA u).1 := rfl
      rw [hs, ih, mul_zero]
  refine LieAlgebra.IsSolvable.mk (R := F) (k := 2) (eq_bot_iff.mpr fun a ha ↦ ?_)
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
  induction ha using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hmem
    have h0 : ⁅p, q⁆ = 0 := equivA.injective (by
      ext
      · exact rfl
      · change ⁅equivA p, equivA q⁆.2 = 0
        simp [TauCeti.LieAlgebra.AffineLine.snd_lie, h1 p hp, h1 q hq])
    rw [h0]
    exact zero_mem _
  | zero => exact zero_mem _
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | smul c _ _ ih => exact SMulMemClass.smul_mem c ih

private lemma lie_derivedSeries_antitone {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    {a b : ℕ} (hab : a ≤ b) : derivedSeries R M b ≤ derivedSeries R M a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hle : derivedSeries R M (m + 1) ≤ derivedSeries R M m := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_le_right _ _
    exact hle.trans ih

private lemma isSolvable_prod_of_isSolvable {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    [LieAlgebra.IsSolvable L₁] [LieAlgebra.IsSolvable L₂] :
    LieAlgebra.IsSolvable (L₁ × L₂) := by
  obtain ⟨k₁, hk₁⟩ := LieAlgebra.IsSolvable.solvable ℤ L₁
  obtain ⟨k₂, hk₂⟩ := LieAlgebra.IsSolvable.solvable ℤ L₂
  have hmem : ∀ m : ℕ, ∀ z ∈ derivedSeries ℤ (L₁ × L₂) m,
      z.1 ∈ derivedSeries ℤ L₁ m ∧ z.2 ∈ derivedSeries ℤ L₂ m := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨LieSubmodule.mem_top _, LieSubmodule.mem_top _⟩
    | succ m ih =>
      intro z hz
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      induction hz using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        simp_rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
        exact ⟨LieSubmodule.lie_mem_lie (ih a ha).1 (ih b hb).1,
          LieSubmodule.lie_mem_lie (ih a ha).2 (ih b hb).2⟩
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add _ _ _ _ hu hv => exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
      | smul c _ _ hu => exact ⟨SMulMemClass.smul_mem c hu.1, SMulMemClass.smul_mem c hu.2⟩
  refine LieAlgebra.IsSolvable.mk (R := ℤ) (k := max k₁ k₂) (eq_bot_iff.mpr fun z hz ↦ ?_)
  have hz1 : z.1 = 0 := by
    have hle := lie_derivedSeries_antitone (R := ℤ) (M := L₁) (le_max_left k₁ k₂) (hmem _ z hz).1
    rwa [hk₁, LieSubmodule.mem_bot] at hle
  have hz2 : z.2 = 0 := by
    have hle := lie_derivedSeries_antitone (R := ℤ) (M := L₂) (le_max_right k₁ k₂) (hmem _ z hz).2
    rwa [hk₂, LieSubmodule.mem_bot] at hle
  exact (LieSubmodule.mem_bot z).mpr (Prod.ext hz1 hz2)

/-- Concrete `6`-dimensional solvable non-nilpotent Lie algebra over `ZMod 2`,
`(RestrictScalars (ZMod 2) (GaloisField 2 2) (AffineLine _)) × diagonalCartan (ZMod 2) (Fin 2)`,
whose global nilpotentizer `nil(L)` is a `2`-dimensional subspace and whose pointwise nilpotentizers
`nil_L(x)` are subspaces of dimension `4` or `6`, yielding a non-Eulerian nilpotent graph. -/
theorem witness_not_isEulerian_affineLine_prod_diagonalCartan :
    let F := ZMod 2
    let E := GaloisField 2 2
    let A := RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)
    let D := TauCeti.diagonalCartan F (Fin 2)
    let L := A × D
    LieAlgebra.IsSolvable L ∧ ¬ LieRing.IsNilpotent L ∧
      ∃ (N : Submodule F L) (S : L → Submodule F L),
        (N : Set L) = nilpotentizer F L ∧
        (∀ x : L, (S x : Set L) = nilpotentizerAt F L x) ∧
        Even (Module.finrank F N) ∧
        (∀ x : L, Module.finrank F N ∣ Module.finrank F (S x)) ∧
        ∀ [DecidableEq {x : L // x ∉ nilpotentizer F L}],
          ¬ ∃ (u v : {x : L // x ∉ nilpotentizer F L})
              (p : (nilpotentGraph F L).Walk u v), p.IsEulerian := by
  classical
  dsimp only
  let F := ZMod 2
  let E := GaloisField 2 2
  let A := RestrictScalars F E (TauCeti.LieAlgebra.AffineLine E)
  let D := TauCeti.diagonalCartan F (Fin 2)
  let L := A × D
  let equivA := RestrictScalars.addEquiv F E (TauCeti.LieAlgebra.AffineLine E)
  have _ : Finite F := inferInstance
  have _ : Module.Finite F E := inferInstance
  have _ : Module.Finite F A := by
    have eAE : A ≃ₗ[F] E × E :=
      { toFun := fun u ↦ ((equivA u).1, (equivA u).2)
        invFun := fun p ↦ equivA.symm (p.1, p.2)
        left_inv := fun u ↦ equivA.symm_apply_apply u
        right_inv := fun _ ↦ Prod.ext rfl rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c u ↦ by
          refine Prod.ext ?_ ?_ <;> exact (Algebra.smul_def c _).symm }
    exact Module.Finite.equiv eAE.symm
  have _ : Module.Finite F L := inferInstance
  have _ : IsNoetherian F L := inferInstance
  have hspan_nil_iff (a b : A) :
      LieRing.IsNilpotent (LieSubalgebra.lieSpan F A {a, b}) ↔ ⁅equivA a, equivA b⁆ = 0 :=
    restrictScalars_affineLine_isNilpotent_pair_iff F E a b
  have hnilA : nilpotentizer F A = {0} := by
    ext a
    simp only [mem_nilpotentizer_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      have h1 : ⁅equivA a, TauCeti.LieAlgebra.AffineLine.translation E⁆ = 0 := by
        simpa [AddEquiv.apply_symm_apply] using (hspan_nil_iff a
          (equivA.symm (TauCeti.LieAlgebra.AffineLine.translation E))).mp
            (ha (equivA.symm (TauCeti.LieAlgebra.AffineLine.translation E)))
      have h2 : ⁅equivA a, TauCeti.LieAlgebra.AffineLine.dilation E⁆ = 0 := by
        simpa [AddEquiv.apply_symm_apply] using (hspan_nil_iff a
          (equivA.symm (TauCeti.LieAlgebra.AffineLine.dilation E))).mp
            (ha (equivA.symm (TauCeti.LieAlgebra.AffineLine.dilation E)))
      have h1' := congrArg Prod.snd h1
      have h2' := congrArg Prod.snd h2
      simp only [TauCeti.LieAlgebra.AffineLine.snd_lie,
        TauCeti.LieAlgebra.AffineLine.fst_translation,
        TauCeti.LieAlgebra.AffineLine.snd_translation,
        mul_one, mul_zero, sub_zero, Prod.snd_zero, TauCeti.LieAlgebra.AffineLine.fst_dilation,
        TauCeti.LieAlgebra.AffineLine.snd_dilation, zero_sub, neg_eq_zero] at h1' h2'
      exact equivA.injective (by ext <;> simp [h1', h2'])
    · rintro rfl b
      rw [hspan_nil_iff, show equivA (0 : A) = 0 from equivA.map_zero, zero_lie]
  have hnilD : nilpotentizer F D = Set.univ :=
    (nilpotentizer_eq_univ_iff_isNilpotent (R := F) (L := D)).mpr inferInstance
  have hnilL : ((0 : Submodule F A).prod (⊤ : Submodule F D) : Set L) = nilpotentizer F L := by
    rw [nilpotentizer_prod, hnilA, hnilD]
    ext ⟨a, d⟩
    change (a, d) ∈ (⊥ : Submodule F A).prod (⊤ : Submodule F D) ↔
      a ∈ ({0} : Set A) ∧ d ∈ Set.univ
    rw [Submodule.mem_prod, Submodule.mem_bot]
    simp
  have _ : LieAlgebra.IsSolvable A := restrictScalars_affineLine_isSolvable F E
  have hsolvL : LieAlgebra.IsSolvable L := isSolvable_prod_of_isSolvable
  have hnonnilL : ¬ LieRing.IsNilpotent L := by
    intro hnil
    have huniv := (nilpotentizer_eq_univ_iff_isNilpotent (R := F) (L := L)).mpr hnil
    have hmem : (equivA.symm (TauCeti.LieAlgebra.AffineLine.dilation E), (0 : D)) ∈
        nilpotentizer F L := huniv ▸ Set.mem_univ _
    rw [nilpotentizer_prod, hnilA] at hmem
    have h0 := congrArg (fun u : A ↦ (equivA u).1) hmem.1
    simp [equivA] at h0
  let N : Submodule F L := (0 : Submodule F A).prod (⊤ : Submodule F D)
  let SA (a : A) : Submodule F A :=
    if a = 0 then ⊤
    else
      { carrier := {b : A | equivA b ∈ Submodule.span E {equivA a}}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦ by
          change equivA (u + v) ∈ _
          rw [map_add]
          exact Submodule.add_mem _ hu hv
        smul_mem' := fun c u hu ↦ by
          change equivA (c • u) ∈ _
          have hsm : equivA (c • u) = algebraMap F E c • equivA u := rfl
          rw [hsm]
          exact Submodule.smul_mem _ (algebraMap F E c) hu }
  have hSA : ∀ a : A, (SA a : Set A) = nilpotentizerAt F A a := by
    intro a
    ext b
    rw [SetLike.mem_coe, mem_nilpotentizerAt_iff, hspan_nil_iff]
    by_cases ha0 : a = 0
    · have h0 : equivA (0 : A) = 0 := equivA.map_zero
      simp [SA, ha0, h0]
    · have hmem : b ∈ SA a ↔ ∃ c : E, c • equivA a = equivA b := by
        change b ∈ (if a = 0 then ⊤ else _) ↔ _
        rw [ite_eq_right ha0]
        change equivA b ∈ Submodule.span E {equivA a} ↔ ∃ c : E, c • equivA a = equivA b
        exact Submodule.mem_span_singleton
      rw [hmem]
      constructor
      · rintro ⟨c, hc⟩
        rw [← hc, lie_smul, lie_self, smul_zero]
      · intro hbr
        have heq : (equivA a).1 * (equivA b).2 = (equivA a).2 * (equivA b).1 := by
          have h2 := congrArg Prod.snd hbr
          simp only [TauCeti.LieAlgebra.AffineLine.snd_lie, Prod.snd_zero, sub_eq_zero] at h2
          exact h2
        by_cases ha1 : (equivA a).1 = 0
        · have ha2 : (equivA a).2 ≠ 0 :=
            fun h2 ↦ ha0 (equivA.injective (by ext <;> simp [ha1, h2]))
          have hb1 : (equivA b).1 = 0 := by
            rw [ha1, zero_mul, zero_eq_mul] at heq
            exact heq.resolve_left ha2
          refine ⟨(equivA b).2 * ((equivA a).2)⁻¹, ?_⟩
          ext
          · simp [ha1, hb1]
          · change ((equivA b).2 * ((equivA a).2)⁻¹) * (equivA a).2 = (equivA b).2
            rw [mul_assoc, inv_mul_cancel₀ ha2, mul_one]
        · refine ⟨(equivA b).1 * ((equivA a).1)⁻¹, ?_⟩
          ext
          · change ((equivA b).1 * ((equivA a).1)⁻¹) * (equivA a).1 = (equivA b).1
            rw [mul_assoc, inv_mul_cancel₀ ha1, mul_one]
          · calc (((equivA b).1 * ((equivA a).1)⁻¹) • equivA a).2
                = ((equivA b).1 * ((equivA a).1)⁻¹) * (equivA a).2 := rfl
              _ = ((equivA a).1)⁻¹ * ((equivA b).1 * (equivA a).2) := by ring
              _ = ((equivA a).1)⁻¹ * ((equivA a).1 * (equivA b).2) := by
                rw [mul_comm (equivA b).1 (equivA a).2, heq]
              _ = (equivA b).2 := by rw [← mul_assoc, inv_mul_cancel₀ ha1, one_mul]
  let S (x : L) : Submodule F L := (SA x.1).prod (⊤ : Submodule F D)
  have hS : ∀ x : L, (S x : Set L) = nilpotentizerAt F L x := by
    intro x
    rw [nilpotentizerAt_prod]
    ext ⟨b, d⟩
    change (b, d) ∈ (SA x.1).prod (⊤ : Submodule F D) ↔
      b ∈ nilpotentizerAt F A x.1 ∧ d ∈ nilpotentizerAt F D x.2
    rw [Submodule.mem_prod, ← SetLike.mem_coe, hSA x.1]
    have hx2 : x.2 ∈ nilpotentizer F D := hnilD ▸ Set.mem_univ _
    exact and_congr Iff.rfl (iff_of_true Submodule.mem_top (hx2 d))
  have hfinD : Module.finrank F D = 2 := by
    simpa [D] using TauCeti.finrank_diagonalCartan (R := F) (n := Fin 2)
  have hfinN : Module.finrank F N = 2 := by
    have he : N ≃ₗ[F] D :=
      { toFun := fun p ↦ p.1.2
        invFun := fun d ↦ ⟨(0, d), Submodule.mem_prod.mpr ⟨zero_mem _, Submodule.mem_top⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ha, _⟩ ↦
          Subtype.ext (Prod.ext ((Submodule.mem_bot F).mp ha).symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [he.finrank_eq, hfinD]
  have hdvd : ∀ x : L, Module.finrank F N ∣ Module.finrank F (S x) := by
    intro x
    rw [hfinN]
    have hfin_and_free :
        Module.Free F (SA x.1) ∧ Module.Finite F (SA x.1) ∧ 2 ∣ Module.finrank F (SA x.1) := by
      by_cases hx1 : x.1 = 0
      · have htop : SA x.1 = ⊤ := by simp [SA, hx1]
        have heA : SA x.1 ≃ₗ[F] E × E :=
          (LinearEquiv.ofTop (SA x.1) htop).trans
            { toFun := fun u ↦ ((equivA u).1, (equivA u).2)
              invFun := fun p ↦ equivA.symm (p.1, p.2)
              left_inv := fun u ↦ equivA.symm_apply_apply u
              right_inv := fun _ ↦ Prod.ext rfl rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun c u ↦ Prod.ext
                (Algebra.smul_def c (equivA u).1).symm
                (Algebra.smul_def c (equivA u).2).symm }
        have _ : Module.Free F (SA x.1) := Module.Free.of_equiv heA.symm
        have _ : Module.Finite F (SA x.1) := Module.Finite.equiv heA.symm
        have hdim : Module.finrank F (SA x.1) = 4 := by
          rw [heA.finrank_eq, Module.finrank_prod, GaloisField.finrank 2 (by omega)]
        exact ⟨inferInstance, inferInstance, by rw [hdim]; exact ⟨2, rfl⟩⟩
      · have hspanE : Module.finrank E (Submodule.span E {equivA x.1}) = 1 :=
          finrank_span_singleton (fun h0 ↦ hx1 (equivA.injective (h0.trans equivA.map_zero.symm)))
        have he1 : SA x.1 ≃ₗ[F] ((Submodule.span E {equivA x.1}).restrictScalars F) :=
          { toFun := fun u ↦ ⟨equivA u.1, by
              have hu := u.2
              change u.1 ∈ (if x.1 = 0 then ⊤ else _) at hu
              rw [ite_eq_right hx1] at hu
              exact hu⟩
            invFun := fun w ↦ ⟨equivA.symm w.1, by
              change equivA.symm w.1 ∈ (if x.1 = 0 then ⊤ else _)
              rw [ite_eq_right hx1]
              change equivA (equivA.symm w.1) ∈ Submodule.span E {equivA x.1}
              rw [equivA.apply_symm_apply]
              exact w.2⟩
            left_inv := fun u ↦ Subtype.ext (equivA.symm_apply_apply u.1)
            right_inv := fun w ↦ Subtype.ext (equivA.apply_symm_apply w.1)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun c u ↦ Subtype.ext (Prod.ext
              (Algebra.smul_def c (equivA u.1).1).symm
              (Algebra.smul_def c (equivA u.1).2).symm) }
        have _ : Module.Free F (SA x.1) := Module.Free.of_equiv he1.symm
        have _ : Module.Finite F (SA x.1) := Module.Finite.equiv he1.symm
        have hdim : Module.finrank F (SA x.1) = 2 := by
          rw [he1.finrank_eq, ← Module.finrank_mul_finrank F E
            ((Submodule.span E {equivA x.1}).restrictScalars F)]
          change Module.finrank F E * Module.finrank E (Submodule.span E {equivA x.1}) = 2
          rw [hspanE, mul_one, GaloisField.finrank 2 (by omega)]
        exact ⟨inferInstance, inferInstance, by rw [hdim]⟩
    have _ : Module.Free F (SA x.1) := hfin_and_free.1
    have _ : Module.Finite F (SA x.1) := hfin_and_free.2.1
    have hfinS : Module.finrank F (S x) = Module.finrank F (SA x.1) + 2 := by
      have he : S x ≃ₗ[F] SA x.1 × D :=
        { toFun := fun p ↦ (⟨p.1.1, (Submodule.mem_prod.mp p.2).1⟩, p.1.2)
          invFun := fun q ↦ ⟨(q.1.1, q.2), Submodule.mem_prod.mpr ⟨q.1.2, Submodule.mem_top⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [he.finrank_eq, Module.finrank_prod, hfinD]
    rw [hfinS]
    exact Nat.dvd_add hfin_and_free.2.2 dvd_rfl
  exact ⟨hsolvL, hnonnilL, N, S, hnilL, hS, by rw [hfinN]; exact even_two, hdvd, fun {_} ↦
    not_exists_isEulerian_nilpotentGraph hnonnilL N hnilL S hS hdvd⟩

end EulerianAndWitness

section CliqueLemma

/-- Every nilpotent Lie subalgebra `U` of `L` determines a clique `U \ (U ∩ nil(L))` in
`nilpotentGraph R L`, which is nonempty whenever `U ⊈ nil(L)`. -/
theorem isClique_nilpotentGraph_of_isNilpotent {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (U : LieSubalgebra R L) [LieRing.IsNilpotent U] :
    (nilpotentGraph R L).IsClique {v : {x : L // x ∉ nilpotentizer R L} | v.1 ∈ U} ∧
      (¬ (U : Set L) ⊆ nilpotentizer R L →
        ({v : {x : L // x ∉ nilpotentizer R L} | v.1 ∈ U}).Nonempty) := by
  refine ⟨fun u hu v hv huv ↦ ?_, fun hnsub ↦ ?_⟩
  · refine ⟨huv, ?_⟩
    have hle : LieSubalgebra.lieSpan R L {u.1, v.1} ≤ U := by
      rw [LieSubalgebra.lieSpan_le]
      rintro w (rfl | rfl) <;> assumption
    exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
  · obtain ⟨x, hxU, hxnil⟩ := Set.not_subset.mp hnsub
    exact ⟨⟨x, hxnil⟩, hxU⟩

end CliqueLemma

end Papers.arxiv_2506_19758
