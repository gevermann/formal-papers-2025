module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.InformationBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Ordered Information Basis and Two-Vertex Counterexample

Formalization of Proposition 3.12 (`main.tex:522–527`) in Section 3.2 of Mark Van Raamsdonk,
*Finite entropy sums in quantum field theory* (`arXiv:2508.21276v1`): extraction of an explicit
linearly independent basis of `𝒯_G` of cardinality `2^{|V|} - |E|` from any linear ordering of `V`
whenever `|V| ≠ 2`, together with the `|V| = 2` counterexample and necessary-and-sufficient
condition `Fintype.card V ≠ 2`.

## Main declarations

* `Papers.arxiv_2508_21276.OrderedInfoIdx` and `Papers.arxiv_2508_21276.orderedInfoVec`: index
  type of cardinality `2^{|V|} - |E|` and candidate ordered basis vectors.
* `Papers.arxiv_2508_21276.orderedInfoBasis`: `Module.Basis` of `safeSubspace G` when
  `Fintype.card V ≠ 2`.
* `Papers.arxiv_2508_21276.orderedInfoVec_singleton_one_eq_neg_zero`,
  `Papers.arxiv_2508_21276.not_linearIndependent_orderedInfoVec_fin2`,
  `Papers.arxiv_2508_21276.span_orderedInfoVec_ne_top_fin2`, and
  `Papers.arxiv_2508_21276.linearIndependent_orderedInfoVec_iff`: `|V| = 2` counterexample
  (`T_{{1}} = -T_{{0}}`) and sharpness (`LinearIndependent ℝ (orderedInfoVec G) ↔ |V| ≠ 2`).

## Source correspondence

* Section 3.2, Proposition (`main.tex:522–527`): `OrderedInfoIdx`, `orderedInfoVec`,
  `orderedInfoBasis`, `not_linearIndependent_orderedInfoVec_fin2`,
  `span_orderedInfoVec_ne_top_fin2`, `linearIndependent_orderedInfoVec_iff`.

## Formalization Notes

* In Proposition 3.12 (`main.tex:522–527`), when `|V| = 2` (`V = {0, 1}`), `{1} = {0}ᶜ` gives
  `T_{{1}} = -T_{{0}}`, so the `2² - |E|` candidate vectors are linearly dependent and fail to span
  `𝒯_G` (`not_linearIndependent_orderedInfoVec_fin2`, `span_orderedInfoVec_ne_top_fin2`). In the
  proof (`main.tex:526–527`), summing the singleton equations yields `(|V| - 2) C = 0`, which
  forces `C = 0` iff `|V| ≠ 2`; `orderedInfoBasis` proves the basis theorem for `|V| ≠ 2`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_21276

open Module

section OrderedBasis

/-- The finset of 2-element vertex subsets of `V` that do not form an edge of `G`. -/
noncomputable def nonEdgePairFinsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun p ↦ p.card = 2 ∧ p ∉ edgeVertexFinsets G

/-- Definitional expansion of `nonEdgePairFinsets`. -/
theorem nonEdgePairFinsets_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    nonEdgePairFinsets G =
      Finset.univ.filter fun p ↦ p.card = 2 ∧ p ∉ edgeVertexFinsets G := by
  unfold nonEdgePairFinsets
  convert rfl

@[simp]
theorem mem_nonEdgePairFinsets_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : Finset V) :
    p ∈ nonEdgePairFinsets G ↔ p.card = 2 ∧ p ∉ edgeVertexFinsets G := by
  classical
  rw [nonEdgePairFinsets_def, Finset.mem_filter]
  simp

/-- The finset of vertex subsets of `V` of cardinality at least `3`. -/
def largeSubsetFinsets (V : Type*) [Fintype V] : Finset (Finset V) :=
  Finset.univ.filter fun σ ↦ 3 ≤ σ.card

/-- Definitional expansion of `largeSubsetFinsets`. -/
theorem largeSubsetFinsets_def (V : Type*) [Fintype V] :
    largeSubsetFinsets V = Finset.univ.filter fun σ ↦ 3 ≤ σ.card := by
  rfl

@[simp]
theorem mem_largeSubsetFinsets_iff {V : Type*} [Fintype V] (σ : Finset V) :
    σ ∈ largeSubsetFinsets V ↔ 3 ≤ σ.card := by
  rw [largeSubsetFinsets_def, Finset.mem_filter]
  simp

/-- For a subset `σ : Finset V` with `3 ≤ σ.card` under a linear order on `V`, the ordered
tripartite-information vector `T_{{s₁}, {s₂}, σ \ ({s₁} ∪ {s₂})}` where `s₁` and `s₂` are the
smallest and second-smallest elements of `σ`. -/
noncomputable def orderedTripartiteVec {V : Type*} [LinearOrder V]
    (σ : Finset V) (hσ : 3 ≤ σ.card) : EuclideanSpace ℝ (Finset V) :=
  let h1 : σ.Nonempty := Finset.card_pos.mp (by omega)
  let s₁ : V := σ.min' h1
  let h2 : (σ.erase s₁).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.min'_mem σ h1)]
    omega)
  let s₂ : V := (σ.erase s₁).min' h2
  tripartiteInfoVec {s₁} {s₂} (σ \ ({s₁} ∪ {s₂}))

/-- Definitional expansion of `orderedTripartiteVec`. -/
theorem orderedTripartiteVec_def {V : Type*} [LinearOrder V]
    (σ : Finset V) (hσ : 3 ≤ σ.card) :
    orderedTripartiteVec σ hσ =
      let h1 : σ.Nonempty := Finset.card_pos.mp (by omega)
      let s₁ : V := σ.min' h1
      let h2 : (σ.erase s₁).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem σ h1)]
        omega)
      let s₂ : V := (σ.erase s₁).min' h2
      tripartiteInfoVec {s₁} {s₂} (σ \ ({s₁} ∪ {s₂})) := by
  rfl

/-- `orderedTripartiteVec σ hσ` belongs to `safeSubspace G`. -/
theorem orderedTripartiteVec_mem_safeSubspace {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (σ : Finset V) (hσ : 3 ≤ σ.card) :
    orderedTripartiteVec σ hσ ∈ safeSubspace G := by
  rw [orderedTripartiteVec_def]
  dsimp only
  set h1 : σ.Nonempty := Finset.card_pos.mp (by omega)
  set s₁ : V := σ.min' h1
  set h2 : (σ.erase s₁).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.min'_mem σ h1)]
    omega)
  set s₂ : V := (σ.erase s₁).min' h2
  have hs₂ : s₂ ∈ σ.erase s₁ := Finset.min'_mem _ h2
  have hne : s₁ ≠ s₂ := (Finset.ne_of_mem_erase hs₂).symm
  refine tripartiteInfoVec_mem_safeSubspace G (Finset.disjoint_singleton.mpr hne) ?_ ?_
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hx)

universe u

/-- Index type for the ordered information family of `G`: `zero` (`T₀`), `singleton i` (`T_{{i}}`),
`nonEdge p` (`T_{{p₁}, {p₂}}` for non-edge pairs `p`), and `large σ` (`orderedTripartiteVec` for
`3 ≤ |σ|`). -/
inductive OrderedInfoIdx {V : Type u} [Fintype V] (G : SimpleGraph V) : Type u
  | zero : OrderedInfoIdx G
  | singleton : V → OrderedInfoIdx G
  | nonEdge : nonEdgePairFinsets G → OrderedInfoIdx G
  | large : largeSubsetFinsets V → OrderedInfoIdx G

/-- Equivalence decomposing `OrderedInfoIdx G` into the four disjoint index components. -/
def orderedInfoIdxEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    OrderedInfoIdx G ≃ Unit ⊕ V ⊕ nonEdgePairFinsets G ⊕ largeSubsetFinsets V where
  toFun
    | .zero => Sum.inl ()
    | .singleton i => Sum.inr (Sum.inl i)
    | .nonEdge p => Sum.inr (Sum.inr (Sum.inl p))
    | .large σ => Sum.inr (Sum.inr (Sum.inr σ))
  invFun
    | Sum.inl () => .zero
    | Sum.inr (Sum.inl i) => .singleton i
    | Sum.inr (Sum.inr (Sum.inl p)) => .nonEdge p
    | Sum.inr (Sum.inr (Sum.inr σ)) => .large σ
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | i | p | σ <;> rfl

/-- Canonical `Fintype` instance on `OrderedInfoIdx G`. -/
noncomputable instance instFintypeOrderedInfoIdx {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (OrderedInfoIdx G) :=
  Fintype.ofEquiv _ (orderedInfoIdxEquiv G).symm

private lemma pair_eq_min'_max' {V : Type*} [LinearOrder V] {p : Finset V}
    (hp : p.card = 2) (hpne : p.Nonempty) :
    p.min' hpne ≠ p.max' hpne ∧ ({p.min' hpne, p.max' hpne} : Finset V) = p := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hmin : ({a, b} : Finset V).min' hpne = a :=
      le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · exact (Finset.mem_singleton.mp hx') ▸ hlt.le)
    have hmax : ({a, b} : Finset V).max' hpne = b :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hlt.le
        · exact (Finset.mem_singleton.mp hx') ▸ le_rfl) (Finset.le_max' _ b (by simp))
    rw [hmin, hmax]; exact ⟨hab, rfl⟩
  · exact False.elim (hab rfl)
  · have hmin : ({a, b} : Finset V).min' hpne = b :=
      le_antisymm (Finset.min'_le _ b (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hgt.le
        · exact (Finset.mem_singleton.mp hx') ▸ le_rfl)
    have hmax : ({a, b} : Finset V).max' hpne = a :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · exact (Finset.mem_singleton.mp hx') ▸ hgt.le) (Finset.le_max' _ a (by simp))
    rw [hmin, hmax]; exact ⟨hab.symm, Finset.pair_comm b a⟩

/-- The ordered information family in `safeSubspace G` indexed by `OrderedInfoIdx G`. -/
noncomputable def orderedInfoVec {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    OrderedInfoIdx G → safeSubspace G
  | .zero => ⟨emptyInfoVec, emptyInfoVec_mem_safeSubspace G⟩
  | .singleton i => ⟨complDiffVec {i}, complDiffVec_mem_safeSubspace G {i}⟩
  | .nonEdge p =>
    let hp := (mem_nonEdgePairFinsets_iff G p.1).mp p.2
    let hpne : p.1.Nonempty := Finset.card_pos.mp (by omega)
    ⟨mutualInfoVec {p.1.min' hpne} {p.1.max' hpne}, by
      obtain ⟨hne, hpair⟩ := pair_eq_min'_max' hp.1 hpne
      refine mutualInfoVec_mem_safeSubspace G (Finset.disjoint_singleton.mpr hne) ?_
      intro u hu v hv hadj
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact hp.2 ((mem_edgeVertexFinsets_iff G p.1).mpr
        ⟨s(p.1.min' hpne, p.1.max' hpne), hadj, by rw [edgeVertices_sym2, hpair]⟩)⟩
  | .large σ =>
    let hσ := (mem_largeSubsetFinsets_iff σ.1).mp σ.2
    ⟨orderedTripartiteVec σ.1 hσ, orderedTripartiteVec_mem_safeSubspace G σ.1 hσ⟩

/-- Cardinality of `OrderedInfoIdx G`:
`|OrderedInfoIdx G| = 2^{|V|} - |E| = dim(safeSubspace G)`. -/
theorem card_orderedInfoIdx {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (OrderedInfoIdx G) = 2 ^ Fintype.card V - G.edgeFinset.card := by
  classical
  rw [Fintype.card_congr (orderedInfoIdxEquiv G)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe]
  let S₁ : Finset (Finset V) := Finset.univ.image (fun i : V ↦ ({i} : Finset V))
  have hS₁card : S₁.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have h0notS₁ : (∅ : Finset V) ∉ S₁ := by simp [S₁, eq_comm]
  let S₀₁ : Finset (Finset V) := insert ∅ S₁
  have hS₀₁card : S₀₁.card = 1 + Fintype.card V := by
    rw [Finset.card_insert_of_notMem h0notS₁, hS₁card, add_comm]
  have hcard_S₀₁ : ∀ σ ∈ S₀₁, σ.card ≤ 1 := by
    intro σ hσ; rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · simp
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hσ'; simp
  have hcard_edge : ∀ σ ∈ edgeVertexFinsets G, σ.card = 2 := by
    intro σ hσ; obtain ⟨e, he, rfl⟩ := (mem_edgeVertexFinsets_iff G σ).mp hσ
    induction e using Sym2.ind with
    | _ u v => rw [edgeVertices_sym2, Finset.card_pair (G.ne_of_adj he)]
  have hd1 : Disjoint S₀₁ (edgeVertexFinsets G) :=
    Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      have := hcard_S₀₁ σ h1; have := hcard_edge σ h2; omega
  have hd2 : Disjoint (S₀₁ ∪ edgeVertexFinsets G) (nonEdgePairFinsets G) :=
    Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      obtain ⟨hc2, hne⟩ := (mem_nonEdgePairFinsets_iff G σ).mp h2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have := hcard_S₀₁ σ h1'; omega
      · exact hne h1'
  have hd3 : Disjoint (S₀₁ ∪ edgeVertexFinsets G ∪ nonEdgePairFinsets G) (largeSubsetFinsets V) :=
    Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
      have hc3 := (mem_largeSubsetFinsets_iff σ).mp h2
      simp only [Finset.mem_union] at h1
      rcases h1 with (h1' | h1') | h1'
      · have := hcard_S₀₁ σ h1'; omega
      · have := hcard_edge σ h1'; omega
      · have := ((mem_nonEdgePairFinsets_iff G σ).mp h1').1; omega
  have huniv : S₀₁ ∪ edgeVertexFinsets G ∪ nonEdgePairFinsets G ∪ largeSubsetFinsets V =
      Finset.univ := by
    ext σ; refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
    by_cases h3 : 3 ≤ σ.card
    · exact Finset.mem_union_right _ ((mem_largeSubsetFinsets_iff σ).mpr h3)
    · refine Finset.mem_union_left _ ?_
      by_cases h2 : σ.card = 2
      · by_cases he : σ ∈ edgeVertexFinsets G
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
        · exact Finset.mem_union_right _ ((mem_nonEdgePairFinsets_iff G σ).mpr ⟨h2, he⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        by_cases h0 : σ.card = 0
        · rw [Finset.card_eq_zero.mp h0]; exact Finset.mem_insert_self _ _
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have htot : (S₀₁ ∪ edgeVertexFinsets G ∪ nonEdgePairFinsets G ∪ largeSubsetFinsets V).card =
      2 ^ Fintype.card V := by rw [huniv, Finset.card_univ, Fintype.card_finset]
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hS₀₁card, card_edgeVertexFinsets] at htot
  omega

/-- On a 2-vertex graph (`Fin 2`), `{1} = {0}ᶜ`, so the singleton generators satisfy
`orderedInfoVec G (.singleton 1) = -orderedInfoVec G (.singleton 0)`. -/
theorem orderedInfoVec_singleton_one_eq_neg_zero (G : SimpleGraph (Fin 2)) :
    orderedInfoVec G (.singleton 1) = -orderedInfoVec G (.singleton 0) := by
  apply Subtype.ext
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  change complDiffVec ({1} : Finset (Fin 2)) = -complDiffVec ({0} : Finset (Fin 2))
  rw [← hc, complDiffVec_compl]

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `orderedInfoVec` is not linearly
independent over `ℝ`. -/
theorem not_linearIndependent_orderedInfoVec_fin2 :
    ¬LinearIndependent ℝ (orderedInfoVec (⊤ : SimpleGraph (Fin 2))) := by
  classical
  intro hli
  let z0 : OrderedInfoIdx (⊤ : SimpleGraph (Fin 2)) := .singleton 0
  let z1 : OrderedInfoIdx (⊤ : SimpleGraph (Fin 2)) := .singleton 1
  have hne : z0 ≠ z1 := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := OrderedInfoIdx.singleton.inj h
    exact Fin.zero_ne_one h01
  have hsum : ∑ x ∈ ({z0, z1} : Finset (OrderedInfoIdx (⊤ : SimpleGraph (Fin 2)))),
      (1 : ℝ) • orderedInfoVec (⊤ : SimpleGraph (Fin 2)) x = 0 := by
    rw [Finset.sum_pair hne, one_smul, one_smul]
    change orderedInfoVec (⊤ : SimpleGraph (Fin 2)) (.singleton 0) +
      orderedInfoVec (⊤ : SimpleGraph (Fin 2)) (.singleton 1) = 0
    rw [orderedInfoVec_singleton_one_eq_neg_zero, add_neg_cancel]
  exact one_ne_zero (linearIndependent_iff'.mp hli {z0, z1} (fun _ ↦ 1) hsum z0 (by simp))

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`): the span of `orderedInfoVec` is a strictly
proper submodule of `safeSubspace K₂`. -/
theorem span_orderedInfoVec_ne_top_fin2 :
    Submodule.span ℝ (Set.range (orderedInfoVec (⊤ : SimpleGraph (Fin 2)))) < ⊤ := by
  classical
  rw [lt_top_iff_ne_top]
  intro htop
  have hcard : Fintype.card (OrderedInfoIdx (⊤ : SimpleGraph (Fin 2))) =
      Module.finrank ℝ (safeSubspace (⊤ : SimpleGraph (Fin 2))) := by
    rw [card_orderedInfoIdx, finrank_safeSubspace]
  exact not_linearIndependent_orderedInfoVec_fin2
    (linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard)

private lemma sum_vertex_adj_moebiusCoeff_eq_two_mul_sum_edge {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : EuclideanSpace ℝ (Finset V)) :
    ∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j} =
      2 * ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) := by
  simp_rw [sum_filter_adj_moebiusCoeff_eq, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  have hfilt : (∑ i : V, if i ∈ edgeVertices e then moebiusCoeff T (edgeVertices e) else 0) =
      ∑ i ∈ edgeVertices e, moebiusCoeff T (edgeVertices e) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  induction e using Sym2.ind with
  | _ u v => rw [edgeVertices_sym2, Finset.card_pair (G.ne_of_adj he)]; norm_num

/-- Whenever `Fintype.card V ≠ 2`, the orthogonal complement of the ambient span of
`orderedInfoVec G` lies in `(safeSubspace G)ᗮ`. -/
theorem orthogonal_span_orderedInfoVec_le_orthogonal_safeSubspace {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (hcard : Fintype.card V ≠ 2) :
    (Submodule.span ℝ (Set.range fun idx ↦ (orderedInfoVec G idx : EuclideanSpace ℝ (Finset V))))ᗮ
      ≤ (safeSubspace G)ᗮ := by
  classical
  intro T hT
  have horth : ∀ idx : OrderedInfoIdx G,
      inner ℝ (orderedInfoVec G idx : EuclideanSpace ℝ (Finset V)) T = 0 := fun idx ↦
    (Submodule.mem_orthogonal _ T).mp hT _ (Submodule.subset_span ⟨idx, rfl⟩)
  have h0 : moebiusCoeff T ∅ = 0 :=
    moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec (horth .zero)
  have hge3 : ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0 := by
    refine moebiusCoeff_eq_zero_of_three_le_card_of_split h0 fun σ hσ ↦ ?_
    let h1 : σ.Nonempty := Finset.card_pos.mp (by omega)
    let s₁ : V := σ.min' h1
    let h2 : (σ.erase s₁).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem σ h1)]; omega)
    let s₂ : V := (σ.erase s₁).min' h2
    exact ⟨s₁, Finset.min'_mem σ h1, s₂, Finset.min'_mem _ h2,
      horth (.large ⟨σ, (mem_largeSubsetFinsets_iff σ).mpr hσ⟩)⟩
  have hnoadj : ∀ u v : V, u ≠ v → ¬G.Adj u v → moebiusCoeff T {u, v} = 0 := by
    intro u v huv hnadj
    have hpcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have hpnot : ({u, v} : Finset V) ∉ edgeVertexFinsets G := by
      rw [mem_edgeVertexFinsets_iff]; rintro ⟨e, he, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgeVertices_sym2] at heq
        have hu : u ∈ ({a, b} : Finset V) := heq ▸ Finset.mem_insert_self u {v}
        have hv : v ∈ ({a, b} : Finset V) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hnadj he
        · exact hnadj he.symm
        · exact huv rfl
    let p : nonEdgePairFinsets G := ⟨{u, v}, (mem_nonEdgePairFinsets_iff G _).mpr ⟨hpcard, hpnot⟩⟩
    have hpne : p.1.Nonempty := Finset.card_pos.mp (by change 0 < ({u, v} : Finset V).card; omega)
    have hvec : mutualInfoVec {p.1.min' hpne} {p.1.max' hpne} = mutualInfoVec {u} {v} := by
      have hmin_mem : p.1.min' hpne ∈ ({u, v} : Finset V) := Finset.min'_mem _ hpne
      have hmax_mem : p.1.max' hpne ∈ ({u, v} : Finset V) := Finset.max'_mem _ hpne
      have hne' := (pair_eq_min'_max' hpcard hpne).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmin_mem hmax_mem
      rcases hmin_mem with hmin | hmin <;> rcases hmax_mem with hmax | hmax
      · exact False.elim (hne' (hmin.trans hmax.symm))
      · rw [hmin, hmax]
      · rw [hmin, hmax, mutualInfoVec_comm]
      · exact False.elim (hne' (hmin.trans hmax.symm))
    exact moebiusCoeff_pair_eq_zero_of_inner_mutualInfoVec h0 huv
      (hvec ▸ horth (.nonEdge p))
  have hexp := eq_sum_singleton_add_sum_edge_moebiusBasis G h0 hge3 hnoadj
  obtain ⟨_, hidiff⟩ := compl_sub_apply_of_singleton_edge_expansion G hexp
  let S : ℝ := ∑ k : V, moebiusCoeff T {k}
  let W : ℝ := ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1)
  let d : V → ℝ := fun i ↦
    2 * moebiusCoeff T {i} + ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j}
  have hd_eq : ∀ i : V, d i = S + W := fun i ↦ by
    have heqi := apply_eq_compl_of_inner_complDiffVec (horth (.singleton i))
    have hi := hidiff i; dsimp only [S, W, d]; linarith
  have hsum_d : ∑ i : V, d i = 2 * (S + W) := by
    dsimp only [d, S, W]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_vertex_adj_moebiusCoeff_eq_two_mul_sum_edge]
    ring
  have hsum_d' : ∑ i : V, d i = (Fintype.card V : ℝ) * (S + W) := by
    simp_rw [hd_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSW0 : S + W = 0 :=
    (mul_eq_zero.mp (by linarith : ((Fintype.card V : ℝ) - 2) * (S + W) = 0)).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hcard))
  have hbal : ∀ i : V,
      2 * moebiusCoeff T {i} + ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j} = 0 :=
    fun i ↦ (hd_eq i).trans hSW0
  rw [← span_edgeFourierDiff_eq_orthogonal,
    eq_sum_half_moebiusCoeff_smul_edgeFourierDiff G hexp hbal]
  exact Submodule.sum_smul_mem _ _ fun e _ ↦ Submodule.subset_span ⟨e, rfl⟩

/-- Whenever `Fintype.card V ≠ 2`, `orderedInfoVec G` spans `safeSubspace G`. -/
theorem span_orderedInfoVec_eq_top {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≠ 2) :
    Submodule.span ℝ (Set.range (orderedInfoVec G)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨T, hT⟩ _
  have hle : safeSubspace G ≤
      Submodule.span ℝ
        (Set.range fun idx ↦ (orderedInfoVec G idx : EuclideanSpace ℝ (Finset V))) := by
    have horth := Submodule.orthogonal_le
      (orthogonal_span_orderedInfoVec_le_orthogonal_safeSubspace G hcard)
    simpa only [Submodule.orthogonal_orthogonal] using horth
  have hmem := hle hT
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem ⊢
  rcases hmem with ⟨c, hc⟩
  refine ⟨c, Subtype.ext ?_⟩
  rw [Finsupp.sum, Submodule.coe_sum]; simpa [Finsupp.sum] using hc

/-- Explicit ordered information basis of `safeSubspace G` for any simple graph `G` on a linearly
ordered finite vertex set `V` with `Fintype.card V ≠ 2`. -/
noncomputable def orderedInfoBasis {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≠ 2) :
    Basis (OrderedInfoIdx G) ℝ (safeSubspace G) := by
  classical
  exact basisOfTopLeSpanOfCardEqFinrank (orderedInfoVec G)
    (span_orderedInfoVec_eq_top G hcard).ge
    (by rw [card_orderedInfoIdx, finrank_safeSubspace])

@[simp]
theorem orderedInfoBasis_apply {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≠ 2) (idx : OrderedInfoIdx G) :
    orderedInfoBasis G hcard idx = orderedInfoVec G idx := by
  classical unfold orderedInfoBasis; rw [coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Sharpness characterization: `orderedInfoVec G` is linearly independent over `ℝ` if and only if
`Fintype.card V ≠ 2`. -/
theorem linearIndependent_orderedInfoVec_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    LinearIndependent ℝ (orderedInfoVec G) ↔ Fintype.card V ≠ 2 := by
  constructor
  · intro hli hcard2
    classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard2
    let v0 : V := e.symm 0
    let v1 : V := e.symm 1
    have hv01 : v0 ≠ v1 := fun h ↦ by have h' := congrArg e h; simp [v0, v1] at h'
    have hcompl : ({v0} : Finset V)ᶜ = {v1} := by
      ext x; simp only [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, by rintro rfl; exact hv01.symm⟩
      rcases (by omega : e x = 0 ∨ e x = 1) with h0 | h1
      · exact False.elim (hx (by simpa [v0] using congrArg e.symm h0))
      · simpa [v1] using congrArg e.symm h1
    have hneg : orderedInfoVec G (.singleton v1) = -orderedInfoVec G (.singleton v0) := by
      apply Subtype.ext
      change complDiffVec ({v1} : Finset V) = -complDiffVec ({v0} : Finset V)
      rw [← hcompl, complDiffVec_compl]
    let z0 : OrderedInfoIdx G := .singleton v0
    let z1 : OrderedInfoIdx G := .singleton v1
    have hne : z0 ≠ z1 := fun h ↦ hv01 (OrderedInfoIdx.singleton.inj h)
    have hsum : ∑ x ∈ ({z0, z1} : Finset (OrderedInfoIdx G)),
        (1 : ℝ) • orderedInfoVec G x = 0 := by
      rw [Finset.sum_pair hne, one_smul, one_smul]
      change orderedInfoVec G (.singleton v0) + orderedInfoVec G (.singleton v1) = 0
      rw [hneg, add_neg_cancel]
    exact one_ne_zero (linearIndependent_iff'.mp hli {z0, z1} (fun _ ↦ 1) hsum z0 (by simp))
  · intro hcard
    have heq : orderedInfoVec G = ⇑(orderedInfoBasis G hcard) :=
      funext fun idx ↦ (orderedInfoBasis_apply G hcard idx).symm
    rw [heq]; exact (orderedInfoBasis G hcard).linearIndependent

end OrderedBasis

end Papers.arxiv_2508_21276
