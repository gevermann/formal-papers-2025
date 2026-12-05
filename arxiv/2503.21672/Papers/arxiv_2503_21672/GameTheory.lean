module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.HypergraphOps

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Positional Game Predicates, Determinacy, Transversal Duality, and Isomorphism Transport

Core Avoider–Enforcer positional game semantics for `arXiv:2503.21672`:

- Multi-vertex deletion `deleteSet` ($H^{-X}$), parity transport under vertex contraction/deletion
  and hypergraph isomorphism, and isomorphism liftings `contractVertexIso`, `deleteVertexIso`.
- Turn-indexed winning predicates `EnforcerWins` / `AvoiderWins` (indexed by `Bool`, `true` when
  the named player moves next), together with abbreviations `EnforcerWinsFirst`,
  `EnforcerWinsSecond`, `AvoiderWinsFirst`, `AvoiderWinsSecond`.
- Finite determinacy (`avoiderWins_iff_not_enforcerWins`, `enforcerWins_iff_not_avoiderWins`),
  edge-monotonicity (`EnforcerWins.mono_edges`, `AvoiderWins.mono_edges`), transversal duality
  (`obs_dual_avoiderWins_iff`: Observation `\ref{obs_dual}`), and isomorphism invariance
  (`iso_enforcerWins_iff`, `iso_avoiderWins_iff`).

## Main declarations

- `Papers.arxiv_2503_21672.deleteSet`
- `Papers.arxiv_2503_21672.contractVertexIso`, `Papers.arxiv_2503_21672.deleteVertexIso`
- `Papers.arxiv_2503_21672.EnforcerWins`, `Papers.arxiv_2503_21672.AvoiderWins`
- `Papers.arxiv_2503_21672.EnforcerWinsFirst`, `Papers.arxiv_2503_21672.EnforcerWinsSecond`,
  `Papers.arxiv_2503_21672.AvoiderWinsFirst`, `Papers.arxiv_2503_21672.AvoiderWinsSecond`
- `Papers.arxiv_2503_21672.avoiderWins_iff_not_enforcerWins`
- `Papers.arxiv_2503_21672.obs_dual_avoiderWins_iff`
- `Papers.arxiv_2503_21672.iso_enforcerWins_iff`,
  `Papers.arxiv_2503_21672.iso_avoiderWins_iff`

## Source correspondence

- `main.tex` (`arXiv:2503.21672`, Section `\ref{sec:general}`,
  lines 155–171): Avoider–Enforcer game definition, recursive winning semantics, and
  Observation `\ref{obs_dual}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section DeleteSetAndTransport

variable {V W : Type*}

/-- Deleting a vertex set `X` as Enforcer's picks: $H^{-X}$ keeps vertices `V(H) \ X` and
hyperedges of `H` disjoint from `X`. -/
def deleteSet (H : Hypergraph V) (X : Set V) : Hypergraph V :=
  H.induce (V(H) \ X)

/-- Definitional unfolding of `deleteSet`. -/
lemma deleteSet_def (H : Hypergraph V) (X : Set V) :
    deleteSet H X = H.induce (V(H) \ X) := by
  rfl

@[simp]
theorem deleteSet_vertexSet (H : Hypergraph V) (X : Set V) :
    V(deleteSet H X) = V(H) \ X := by
  simp [deleteSet_def]

@[simp, grind =]
theorem mem_deleteSet_edgeSet_iff {H : Hypergraph V} {X e : Set V} :
    e ∈ E(deleteSet H X) ↔ e ∈ E(H) ∧ Disjoint e X := by
  simp only [deleteSet_def, Hypergraph.mem_induce_edgeSet_iff, Set.subset_sdiff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, H.subset_vertexSet_of_mem_edgeSet h.1, h.2⟩⟩

@[simp]
theorem deleteSet_empty (H : Hypergraph V) : deleteSet H ∅ = H := by
  ext <;> simp

theorem deleteSet_singleton (H : Hypergraph V) (y : V) :
    deleteSet H {y} = deleteVertex H y := by
  rw [deleteSet_def, deleteVertex_def]

theorem finite_vertexSet_deleteSet {H : Hypergraph V} (hV : V(H).Finite) (X : Set V) :
    V(deleteSet H X).Finite := by
  rw [deleteSet_vertexSet]
  exact hV.sdiff

theorem deleteSet_deleteSet (H : Hypergraph V) (X Y : Set V) :
    deleteSet (deleteSet H X) Y = deleteSet H (X ∪ Y) := by
  ext v
  · simp [Set.sdiff_sdiff]
  · simp [and_assoc]

theorem contractSet_insert (H : Hypergraph V) (x : V) (X : Set V) :
    contractSet H (insert x X) = contractSet (contractVertex H x) X := by
  rw [contractVertex_def, contractSet_contractSet, Set.singleton_union]

theorem contractSet_insert_comm (H : Hypergraph V) (x : V) (X : Set V) :
    contractSet H (insert x X) = contractVertex (contractSet H X) x := by
  rw [contractVertex_def, contractSet_contractSet, Set.union_singleton]

theorem deleteSet_insert (H : Hypergraph V) (y : V) (X : Set V) :
    deleteSet H (insert y X) = deleteSet (deleteVertex H y) X := by
  rw [← deleteSet_singleton, deleteSet_deleteSet, Set.singleton_union]

theorem deleteSet_insert_comm (H : Hypergraph V) (y : V) (X : Set V) :
    deleteSet H (insert y X) = deleteVertex (deleteSet H X) y := by
  rw [← deleteSet_singleton, deleteSet_deleteSet, Set.union_singleton]

theorem contractSet_deleteVertex_comm {H : Hypergraph V} {X : Set V} {y : V} (hy : y ∉ X) :
    deleteVertex (contractSet H X) y = contractSet (deleteVertex H y) X := by
  ext v
  · simp [Set.mem_sdiff, and_comm, and_left_comm]
  · simp only [mem_deleteVertex_edgeSet_iff, mem_contractSet_edgeSet_iff]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hny⟩
      exact ⟨e₀, ⟨he₀, fun hy0 ↦ hny ⟨hy0, hy⟩⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀, hny⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, fun hy0 ↦ hny hy0.1⟩

theorem deleteSet_contractVertex_comm {H : Hypergraph V} {X : Set V} {x : V} (hx : x ∉ X) :
    contractVertex (deleteSet H X) x = deleteSet (contractVertex H x) X := by
  ext v
  · simp [Set.mem_sdiff, and_comm, and_left_comm]
  · simp only [mem_contractVertex_edgeSet_iff, mem_deleteSet_edgeSet_iff]
    constructor
    · rintro ⟨e₀, ⟨he₀, hdisj⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, hdisj.mono_left Set.sdiff_subset⟩
    · rintro ⟨⟨e₀, he₀, rfl⟩, hdisj⟩
      refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
      rw [Set.disjoint_left] at hdisj ⊢
      intro z hze₀ hzX
      have hzx : z ≠ x := fun h ↦ hx (h ▸ hzX)
      exact hdisj ⟨hze₀, hzx⟩ hzX

/-- Duality commutes with multi-vertex sets: `(H^T)^{+X} = (H^{-X})^T`. -/
theorem contractSet_hypergraphDual (H : Hypergraph V) (X : Set V) :
    contractSet (hypergraphDual H) X = hypergraphDual (deleteSet H X) := by
  ext T
  · simp
  · simp only [mem_contractSet_edgeSet_iff, mem_hypergraphDual_edgeSet_iff, deleteSet_vertexSet,
      Hypergraph.isVertexCover_iff, mem_deleteSet_edgeSet_iff]
    constructor
    · rintro ⟨T₀, ⟨hT₀V, hT₀cov⟩, rfl⟩
      refine ⟨Set.sdiff_subset_sdiff_left hT₀V, fun e ⟨he, hdisj⟩ ↦ ?_⟩
      obtain ⟨w, hwe, hwT₀⟩ := hT₀cov e he
      exact ⟨w, hwe, hwT₀, Set.disjoint_left.mp hdisj hwe⟩
    · rintro ⟨hTV, hTcov⟩
      refine ⟨(V(H) ∩ X) ∪ T,
        ⟨Set.union_subset Set.inter_subset_left (hTV.trans Set.sdiff_subset), fun e he ↦ ?_⟩, ?_⟩
      · by_cases hdisj : Disjoint e X
        · obtain ⟨w, hwe, hwT⟩ := hTcov e ⟨he, hdisj⟩
          exact ⟨w, hwe, Or.inr hwT⟩
        · rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨w, hwe, hwX⟩ := hdisj
          exact ⟨w, hwe, Or.inl ⟨H.mem_vertexSet_of_mem_edgeSet he hwe, hwX⟩⟩
      · ext z
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨_, hzX⟩ | hzT, hnzX⟩
          · exact False.elim (hnzX hzX)
          · exact hzT
        · intro hzT
          exact ⟨Or.inr hzT, (hTV hzT).2⟩

/-- Duality commutes with multi-vertex sets: `(H^T)^{-X} = (H^{+X})^T`. -/
theorem deleteSet_hypergraphDual (H : Hypergraph V) (X : Set V) :
    deleteSet (hypergraphDual H) X = hypergraphDual (contractSet H X) := by
  ext T
  · simp
  · simp only [mem_deleteSet_edgeSet_iff, mem_hypergraphDual_edgeSet_iff, contractSet_vertexSet,
      Hypergraph.isVertexCover_iff, mem_contractSet_edgeSet_iff]
    constructor
    · rintro ⟨⟨hTV, hTcov⟩, hdisj⟩
      refine ⟨Set.subset_sdiff.mpr ⟨hTV, hdisj⟩, ?_⟩
      rintro _ ⟨e₀, he₀, rfl⟩
      obtain ⟨w, hwe₀, hwT⟩ := hTcov e₀ he₀
      exact ⟨w, ⟨hwe₀, Set.disjoint_left.mp hdisj hwT⟩, hwT⟩
    · rintro ⟨hTV, hTcov⟩
      refine ⟨⟨hTV.trans Set.sdiff_subset, fun e₀ he₀ ↦ ?_⟩, (Set.subset_sdiff.mp hTV).2⟩
      obtain ⟨w, hw, hwT⟩ := hTcov (e₀ \ X) ⟨e₀, he₀, rfl⟩
      exact ⟨w, hw.1, hwT⟩

theorem order_hypergraphDual (H : Hypergraph V) : (hypergraphDual H).order = H.order := by
  simp [Hypergraph.order_def]

theorem isEven_hypergraphDual_iff (H : Hypergraph V) : IsEven (hypergraphDual H) ↔ IsEven H := by
  simp [isEven_def, order_hypergraphDual]

theorem isOdd_hypergraphDual_iff (H : Hypergraph V) : IsOdd (hypergraphDual H) ↔ IsOdd H := by
  simp [isOdd_def, order_hypergraphDual]

theorem isEven_contractVertex_iff {H : Hypergraph V} (hV : V(H).Finite) {x : V}
    (hx : x ∈ V(H)) : IsEven (contractVertex H x) ↔ IsOdd H := by
  have hord := order_contractVertex_of_mem hV hx
  simp only [isEven_def, isOdd_def, finite_vertexSet_contractVertex hV x, true_and, hV]
  rw [← hord, Nat.odd_add_one, Nat.not_odd_iff_even]

theorem isOdd_contractVertex_iff {H : Hypergraph V} (hV : V(H).Finite) {x : V}
    (hx : x ∈ V(H)) : IsOdd (contractVertex H x) ↔ IsEven H := by
  have hord := order_contractVertex_of_mem hV hx
  simp only [isEven_def, isOdd_def, finite_vertexSet_contractVertex hV x, true_and, hV]
  rw [← hord, Nat.even_add_one, Nat.not_even_iff_odd]

theorem isEven_deleteVertex_iff {H : Hypergraph V} (hV : V(H).Finite) {y : V}
    (hy : y ∈ V(H)) : IsEven (deleteVertex H y) ↔ IsOdd H := by
  have hord := order_deleteVertex_of_mem hV hy
  simp only [isEven_def, isOdd_def, finite_vertexSet_deleteVertex hV y, true_and, hV]
  rw [← hord, Nat.odd_add_one, Nat.not_odd_iff_even]

theorem isOdd_deleteVertex_iff {H : Hypergraph V} (hV : V(H).Finite) {y : V}
    (hy : y ∈ V(H)) : IsOdd (deleteVertex H y) ↔ IsEven H := by
  have hord := order_deleteVertex_of_mem hV hy
  simp only [isEven_def, isOdd_def, finite_vertexSet_deleteVertex hV y, true_and, hV]
  rw [← hord, Nat.even_add_one, Nat.not_even_iff_odd]

theorem iso_finite_vertexSet_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    V(H₁).Finite ↔ V(H₂).Finite := by
  constructor <;> intro h
  · have hV1 : Finite V(H₁) := h.to_subtype
    have hV2 : Finite V(H₂) := Finite.of_equiv V(H₁) φ.toEquiv
    exact Set.toFinite V(H₂)
  · have hV2 : Finite V(H₂) := h.to_subtype
    have hV1 : Finite V(H₁) := Finite.of_equiv V(H₂) φ.toEquiv.symm
    exact Set.toFinite V(H₁)

theorem iso_order_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    H₁.order = H₂.order := by
  simp only [Hypergraph.order_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.toEquiv

theorem iso_isEven_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    IsEven H₁ ↔ IsEven H₂ := by
  simp [isEven_def, iso_finite_vertexSet_iff φ, iso_order_eq φ]

theorem iso_isOdd_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    IsOdd H₁ ↔ IsOdd H₂ := by
  simp [isOdd_def, iso_finite_vertexSet_iff φ, iso_order_eq φ]

private def contractVertexIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {x : V} (hx : x ∈ V(H₁)) :
    V(contractVertex H₁ x) ≃ V(contractVertex H₂ (φ.toEquiv ⟨x, hx⟩).1) where
  toFun v :=
    let hv : v.1 ∈ V(H₁) \ {x} := contractVertex_vertexSet H₁ x ▸ v.2
    ⟨(φ.toEquiv ⟨v.1, hv.1⟩ : W), (contractVertex_vertexSet H₂ _).symm ▸
      ⟨(φ.toEquiv ⟨v.1, hv.1⟩).2, fun heq ↦
        hv.2 (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext heq)))⟩⟩
  invFun w :=
    let hw : w.1 ∈ V(H₂) \ {(φ.toEquiv ⟨x, hx⟩ : W)} := contractVertex_vertexSet H₂ _ ▸ w.2
    ⟨(φ.toEquiv.symm ⟨w.1, hw.1⟩ : V), (contractVertex_vertexSet H₁ x).symm ▸
      ⟨(φ.toEquiv.symm ⟨w.1, hw.1⟩).2, fun heq ↦ by
        have h1 : φ.toEquiv.symm ⟨w.1, hw.1⟩ = ⟨x, hx⟩ := Subtype.ext heq
        have h2 := congrArg (fun t ↦ (φ.toEquiv t : W)) h1
        simp only [Equiv.apply_symm_apply] at h2
        exact hw.2 h2⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private lemma mapSet_contractVertexIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {x : V} (hx : x ∈ V(H₁)) (s : Set V) :
    Hypergraph.mapSet (contractVertexIsoEquiv φ hx) (s \ {x}) =
      φ.mapSet s \ {(φ.toEquiv ⟨x, hx⟩ : W)} := by
  ext w
  rw [Hypergraph.mem_mapSet_iff, Set.mem_sdiff, Set.mem_singleton_iff, φ.mem_mapSet_iff]
  constructor
  · rintro ⟨v, ⟨has, _⟩, haw⟩
    have hv : v.1 ∈ V(H₁) \ {x} := contractVertex_vertexSet H₁ x ▸ v.2
    have hw₂ : w ∈ V(H₂) := haw ▸ (φ.toEquiv ⟨v.1, hv.1⟩).2
    refine ⟨⟨hw₂, ?_⟩, fun hwy ↦ hv.2 (congrArg Subtype.val
      (φ.toEquiv.injective (Subtype.ext (haw.trans hwy))))⟩
    have heq : φ.toEquiv.symm ⟨w, hw₂⟩ = ⟨v.1, hv.1⟩ :=
      φ.toEquiv.symm_apply_eq.mpr (Subtype.ext haw.symm)
    simpa [heq] using has
  · rintro ⟨⟨hw₂, hmem⟩, hwy⟩
    have hne : (φ.toEquiv.symm ⟨w, hw₂⟩ : V) ≠ x := by
      intro h
      have h1 : ⟨x, hx⟩ = φ.toEquiv.symm ⟨w, hw₂⟩ := Subtype.ext h.symm
      have h2 := (φ.toEquiv.eq_symm_apply).mp h1
      exact hwy (congrArg Subtype.val h2.symm)
    refine ⟨⟨_, (contractVertex_vertexSet H₁ x).symm ▸ ⟨(φ.toEquiv.symm ⟨w, hw₂⟩).2, hne⟩⟩,
      ⟨hmem, hne⟩, ?_⟩
    simp [contractVertexIsoEquiv]

private lemma mapSet_contractVertexIsoEquiv_symm {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {x : V} (hx : x ∈ V(H₁)) (t : Set W) :
    Hypergraph.mapSet (contractVertexIsoEquiv φ hx).symm (t \ {(φ.toEquiv ⟨x, hx⟩ : W)}) =
      φ.symm.mapSet t \ {x} := by
  ext v
  rw [Hypergraph.mem_mapSet_iff, Set.mem_sdiff, Set.mem_singleton_iff, φ.symm.mem_mapSet_iff]
  constructor
  · rintro ⟨w, ⟨hbt, _⟩, hbv⟩
    have hw : w.1 ∈ V(H₂) \ {(φ.toEquiv ⟨x, hx⟩ : W)} := contractVertex_vertexSet H₂ _ ▸ w.2
    have hbv' : (φ.toEquiv.symm ⟨w.1, hw.1⟩ : V) = v := hbv
    have hv₁ : v ∈ V(H₁) := hbv' ▸ (φ.toEquiv.symm ⟨w.1, hw.1⟩).2
    have heq : φ.toEquiv ⟨v, hv₁⟩ = ⟨w.1, hw.1⟩ := by
      have hsub : (⟨v, hv₁⟩ : V(H₁)) = φ.toEquiv.symm ⟨w.1, hw.1⟩ := Subtype.ext hbv'.symm
      rw [hsub, φ.toEquiv.apply_symm_apply]
    refine ⟨⟨hv₁, ?_⟩, fun hvx ↦ hw.2 ?_⟩
    · have hval : (φ.symm.toEquiv.symm ⟨v, hv₁⟩ : W) = w.1 := by
        simpa using congrArg Subtype.val heq
      rwa [hval]
    · subst hvx
      exact (congrArg Subtype.val heq).symm
  · rintro ⟨⟨hv₁, hmem⟩, hvx⟩
    have hne : (φ.toEquiv ⟨v, hv₁⟩ : W) ≠ (φ.toEquiv ⟨x, hx⟩ : W) := fun h ↦
      hvx (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h)))
    refine ⟨⟨_, (contractVertex_vertexSet H₂ _).symm ▸ ⟨(φ.toEquiv ⟨v, hv₁⟩).2, hne⟩⟩,
      ⟨hmem, hne⟩, ?_⟩
    simp [contractVertexIsoEquiv]

/-- Vertex contraction commutes with hypergraph isomorphism. -/
def contractVertexIso {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) {x : V}
    (hx : x ∈ V(H₁)) :
    (contractVertex H₁ x).Iso (contractVertex H₂ (φ.toEquiv ⟨x, hx⟩).1) :=
  Hypergraph.Iso.ofBijectiveEdges (contractVertexIsoEquiv φ hx)
    (fun s hs ↦ by
      rw [mem_contractVertex_edgeSet_iff] at hs ⊢
      rcases hs with ⟨e₀, he₀, rfl⟩
      rw [mapSet_contractVertexIsoEquiv]
      exact ⟨φ.mapSet e₀, φ.mapSet_mem_edgeSet he₀, rfl⟩)
    (fun t ht ↦ by
      rw [mem_contractVertex_edgeSet_iff] at ht ⊢
      rcases ht with ⟨f₀, hf₀, rfl⟩
      rw [mapSet_contractVertexIsoEquiv_symm]
      exact ⟨φ.symm.mapSet f₀, φ.symm_mapSet_mem_edgeSet hf₀, rfl⟩)

private def deleteVertexIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    {y : V} (hy : y ∈ V(H₁)) :
    V(deleteVertex H₁ y) ≃ V(deleteVertex H₂ (φ.toEquiv ⟨y, hy⟩).1) where
  toFun v :=
    let hv : v.1 ∈ V(contractVertex H₁ y) :=
      (contractVertex_vertexSet H₁ y).symm ▸ (deleteVertex_vertexSet H₁ y ▸ v.2)
    let w := contractVertexIsoEquiv φ hy ⟨v.1, hv⟩
    ⟨w.1, (deleteVertex_vertexSet H₂ _).symm ▸ (contractVertex_vertexSet H₂ _ ▸ w.2)⟩
  invFun w :=
    let hw : w.1 ∈ V(contractVertex H₂ (φ.toEquiv ⟨y, hy⟩).1) :=
      (contractVertex_vertexSet H₂ _).symm ▸ (deleteVertex_vertexSet H₂ _ ▸ w.2)
    let v := (contractVertexIsoEquiv φ hy).symm ⟨w.1, hw⟩
    ⟨v.1, (deleteVertex_vertexSet H₁ y).symm ▸ (contractVertex_vertexSet H₁ y ▸ v.2)⟩
  left_inv _ := Subtype.ext (by simp [contractVertexIsoEquiv])
  right_inv _ := Subtype.ext (by simp [contractVertexIsoEquiv])

private lemma mapSet_deleteVertexIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {y : V} (hy : y ∈ V(H₁)) (s : Set V) :
    Hypergraph.mapSet (deleteVertexIsoEquiv φ hy) s =
      Hypergraph.mapSet (contractVertexIsoEquiv φ hy) s := by
  ext w
  rw [Hypergraph.mem_mapSet_iff, Hypergraph.mem_mapSet_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, has, haw⟩
    have ha' : a ∈ V(contractVertex H₁ y) :=
      (contractVertex_vertexSet H₁ y).symm ▸ (deleteVertex_vertexSet H₁ y ▸ ha)
    exact ⟨⟨a, ha'⟩, has, haw⟩
  · rintro ⟨⟨a, ha⟩, has, haw⟩
    have ha' : a ∈ V(deleteVertex H₁ y) :=
      (deleteVertex_vertexSet H₁ y).symm ▸ (contractVertex_vertexSet H₁ y ▸ ha)
    exact ⟨⟨a, ha'⟩, has, haw⟩

private lemma mapSet_deleteVertexIsoEquiv_symm {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {y : V} (hy : y ∈ V(H₁)) (t : Set W) :
    Hypergraph.mapSet (deleteVertexIsoEquiv φ hy).symm t =
      Hypergraph.mapSet (contractVertexIsoEquiv φ hy).symm t := by
  ext v
  rw [Hypergraph.mem_mapSet_iff, Hypergraph.mem_mapSet_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, hbt, hbv⟩
    have hb' : b ∈ V(contractVertex H₂ (φ.toEquiv ⟨y, hy⟩).1) :=
      (contractVertex_vertexSet H₂ _).symm ▸ (deleteVertex_vertexSet H₂ _ ▸ hb)
    exact ⟨⟨b, hb'⟩, hbt, hbv⟩
  · rintro ⟨⟨b, hb⟩, hbt, hbv⟩
    have hb' : b ∈ V(deleteVertex H₂ (φ.toEquiv ⟨y, hy⟩).1) :=
      (deleteVertex_vertexSet H₂ _).symm ▸ (contractVertex_vertexSet H₂ _ ▸ hb)
    exact ⟨⟨b, hb'⟩, hbt, hbv⟩

/-- Vertex deletion commutes with hypergraph isomorphism. -/
def deleteVertexIso {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) {y : V}
    (hy : y ∈ V(H₁)) :
    (deleteVertex H₁ y).Iso (deleteVertex H₂ (φ.toEquiv ⟨y, hy⟩).1) :=
  let y₂ := (φ.toEquiv ⟨y, hy⟩ : W)
  Hypergraph.Iso.ofBijectiveEdges (deleteVertexIsoEquiv φ hy)
    (fun s hs ↦ by
      rw [mem_deleteVertex_edgeSet_iff] at hs ⊢
      rcases hs with ⟨hsE, hny⟩
      have hs' : s \ {y} = s := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hz rfl
        exact hny hz
      rw [mapSet_deleteVertexIsoEquiv, ← hs', mapSet_contractVertexIsoEquiv]
      have hy₂ : y₂ ∉ φ.mapSet s := by
        intro hmem
        rw [φ.mem_mapSet_iff] at hmem
        have : φ.toEquiv.symm ⟨y₂, (φ.toEquiv ⟨y, hy⟩).2⟩ = ⟨y, hy⟩ :=
          φ.toEquiv.symm_apply_apply ⟨y, hy⟩
        exact hny (by simpa [this] using hmem.2)
      have hsd : φ.mapSet s \ {y₂} = φ.mapSet s := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hz rfl
        exact hy₂ hz
      rw [hsd]
      exact ⟨φ.mapSet_mem_edgeSet hsE, hy₂⟩)
    (fun t ht ↦ by
      rw [mem_deleteVertex_edgeSet_iff] at ht ⊢
      rcases ht with ⟨htE, hny₂⟩
      have ht' : t \ {y₂} = t := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hw rfl
        exact hny₂ hw
      rw [mapSet_deleteVertexIsoEquiv_symm, ← ht', mapSet_contractVertexIsoEquiv_symm]
      have hy₁ : y ∉ φ.symm.mapSet t := by
        intro hmem
        rw [φ.symm.mem_mapSet_iff] at hmem
        have : φ.symm.toEquiv.symm ⟨y, hy⟩ = ⟨y₂, (φ.toEquiv ⟨y, hy⟩).2⟩ := by
          simp [y₂]
        exact hny₂ (by simpa [this] using hmem.2)
      have htd : φ.symm.mapSet t \ {y} = φ.symm.mapSet t := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hz rfl
        exact hy₁ hz
      rw [htd]
      exact ⟨φ.symm_mapSet_mem_edgeSet htE, hy₁⟩)

end DeleteSetAndTransport

section GamePredicates

variable {V W : Type*}

/-- Winning predicate for Enforcer on `H`: `enfTurn = true` means Enforcer plays next (first),
`enfTurn = false` means Avoider plays next (Enforcer plays second). -/
inductive EnforcerWins : Bool → Hypergraph V → Prop
  | base (enfTurn : Bool) {H : Hypergraph V} :
      V(H) = ∅ → ∅ ∈ E(H) → EnforcerWins enfTurn H
  | enfStep {H : Hypergraph V} (y : V) :
      y ∈ V(H) → EnforcerWins false (deleteVertex H y) → EnforcerWins true H
  | avoStep {H : Hypergraph V} :
      V(H).Nonempty → (∀ x ∈ V(H), EnforcerWins true (contractVertex H x)) →
      EnforcerWins false H

/-- Winning predicate for Avoider on `H`: `avoTurn = true` means Avoider plays next (first),
`avoTurn = false` means Enforcer plays next (Avoider plays second). -/
inductive AvoiderWins : Bool → Hypergraph V → Prop
  | base (avoTurn : Bool) {H : Hypergraph V} :
      V(H) = ∅ → ∅ ∉ E(H) → AvoiderWins avoTurn H
  | avoStep {H : Hypergraph V} (x : V) :
      x ∈ V(H) → AvoiderWins false (contractVertex H x) → AvoiderWins true H
  | enfStep {H : Hypergraph V} :
      V(H).Nonempty → (∀ y ∈ V(H), AvoiderWins true (deleteVertex H y)) →
      AvoiderWins false H

/-- Enforcer has a winning strategy as first player on `H`. -/
abbrev EnforcerWinsFirst (H : Hypergraph V) : Prop := EnforcerWins true H

/-- Enforcer has a winning strategy as second player on `H`. -/
abbrev EnforcerWinsSecond (H : Hypergraph V) : Prop := EnforcerWins false H

/-- Avoider has a winning strategy as first player on `H`. -/
abbrev AvoiderWinsFirst (H : Hypergraph V) : Prop := AvoiderWins true H

/-- Avoider has a winning strategy as second player on `H`. -/
abbrev AvoiderWinsSecond (H : Hypergraph V) : Prop := AvoiderWins false H

theorem enforcerWins_true_iff (H : Hypergraph V) :
    EnforcerWins true H ↔
      (V(H) = ∅ ∧ ∅ ∈ E(H)) ∨ (∃ y ∈ V(H), EnforcerWins false (deleteVertex H y)) := by
  constructor
  · intro h
    cases h with
    | base _ hV hE => exact Or.inl ⟨hV, hE⟩
    | enfStep y hy hs => exact Or.inr ⟨y, hy, hs⟩
  · rintro (⟨hV, hE⟩ | ⟨y, hy, hs⟩)
    · exact .base true hV hE
    · exact .enfStep y hy hs

theorem enforcerWins_false_iff (H : Hypergraph V) :
    EnforcerWins false H ↔
      (V(H) = ∅ ∧ ∅ ∈ E(H)) ∨
        (V(H).Nonempty ∧ ∀ x ∈ V(H), EnforcerWins true (contractVertex H x)) := by
  constructor
  · intro h
    cases h with
    | base _ hV hE => exact Or.inl ⟨hV, hE⟩
    | avoStep hne hnext => exact Or.inr ⟨hne, hnext⟩
  · rintro (⟨hV, hE⟩ | ⟨hne, hnext⟩)
    · exact .base false hV hE
    · exact .avoStep hne hnext

theorem avoiderWins_true_iff (H : Hypergraph V) :
    AvoiderWins true H ↔
      (V(H) = ∅ ∧ ∅ ∉ E(H)) ∨ (∃ x ∈ V(H), AvoiderWins false (contractVertex H x)) := by
  constructor
  · intro h
    cases h with
    | base _ hV hE => exact Or.inl ⟨hV, hE⟩
    | avoStep x hx hs => exact Or.inr ⟨x, hx, hs⟩
  · rintro (⟨hV, hE⟩ | ⟨x, hx, hs⟩)
    · exact .base true hV hE
    · exact .avoStep x hx hs

theorem avoiderWins_false_iff (H : Hypergraph V) :
    AvoiderWins false H ↔
      (V(H) = ∅ ∧ ∅ ∉ E(H)) ∨
        (V(H).Nonempty ∧ ∀ y ∈ V(H), AvoiderWins true (deleteVertex H y)) := by
  constructor
  · intro h
    cases h with
    | base _ hV hE => exact Or.inl ⟨hV, hE⟩
    | enfStep hne hnext => exact Or.inr ⟨hne, hnext⟩
  · rintro (⟨hV, hE⟩ | ⟨hne, hnext⟩)
    · exact .base false hV hE
    · exact .enfStep hne hnext

theorem EnforcerWins.nonempty_edgeSet {b : Bool} {H : Hypergraph V} (h : EnforcerWins b H) :
    E(H).Nonempty := by
  induction h with
  | base _ _ hE => exact ⟨∅, hE⟩
  | enfStep _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e, (mem_deleteVertex_edgeSet_iff.mp he).1⟩
  | avoStep hne _ ih =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, he⟩ := ih x hx
    obtain ⟨e₀, he₀, _⟩ := mem_contractVertex_edgeSet_iff.mp he
    exact ⟨e₀, he₀⟩

theorem enforcerWins_of_empty_mem {H : Hypergraph V} (hV : V(H).Finite) (hemp : ∅ ∈ E(H))
    (b : Bool) : EnforcerWins b H := by
  induction hn : H.order using Nat.strong_induction_on generalizing H b with
  | _ n ih =>
    rcases Set.eq_empty_or_nonempty V(H) with h0 | hne
    · exact .base b h0 hemp
    · cases b with
      | true =>
        obtain ⟨y, hy⟩ := hne
        have hlt : (deleteVertex H y).order < n := by
          have := order_deleteVertex_of_mem hV hy
          omega
        exact .enfStep y hy (ih _ hlt (finite_vertexSet_deleteVertex hV y)
          (mem_deleteVertex_edgeSet_iff.mpr ⟨hemp, Set.notMem_empty y⟩) false rfl)
      | false =>
        refine .avoStep hne fun x hx ↦ ?_
        have hlt : (contractVertex H x).order < n := by
          have := order_contractVertex_of_mem hV hx
          omega
        exact ih _ hlt (finite_vertexSet_contractVertex hV x)
          (mem_contractVertex_edgeSet_iff.mpr ⟨∅, hemp, Set.empty_sdiff _⟩) true rfl

theorem EnforcerWins.mono_edges {b : Bool} {H₁ H₂ : Hypergraph V}
    (hV : V(H₁) = V(H₂)) (hE : E(H₁) ⊆ E(H₂)) (hwin : EnforcerWins b H₁) :
    EnforcerWins b H₂ := by
  induction hwin generalizing H₂ with
  | base b' hV0 hemp =>
    exact .base b' (hV ▸ hV0) (hE hemp)
  | enfStep y hy _ ih =>
    refine .enfStep y (hV ▸ hy) (ih ?_ ?_)
    · simp [hV]
    · intro e he
      rw [mem_deleteVertex_edgeSet_iff] at he ⊢
      exact ⟨hE he.1, he.2⟩
  | avoStep hne _ ih =>
    refine .avoStep (hV ▸ hne) fun x hx ↦ ih x (hV ▸ hx) ?_ ?_
    · simp [hV]
    · intro f hf
      rw [mem_contractVertex_edgeSet_iff] at hf ⊢
      rcases hf with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, hE he₀, rfl⟩

theorem avoiderWins_of_edgeSet_empty {H : Hypergraph V} (hV : V(H).Finite) (hE : E(H) = ∅)
    (b : Bool) : AvoiderWins b H := by
  induction hn : H.order using Nat.strong_induction_on generalizing H b with
  | _ n ih =>
    rcases Set.eq_empty_or_nonempty V(H) with h0 | hne
    · exact .base b h0 (by simp [hE])
    · cases b with
      | true =>
        obtain ⟨x, hx⟩ := hne
        have hlt : (contractVertex H x).order < n := by
          have := order_contractVertex_of_mem hV hx
          omega
        exact .avoStep x hx (ih _ hlt (finite_vertexSet_contractVertex hV x)
          (by simp [mem_contractVertex_edgeSet_iff, Set.eq_empty_iff_forall_notMem, hE]) false rfl)
      | false =>
        refine .enfStep hne fun y hy ↦ ?_
        have hlt : (deleteVertex H y).order < n := by
          have := order_deleteVertex_of_mem hV hy
          omega
        exact ih _ hlt (finite_vertexSet_deleteVertex hV y)
          (by simp [mem_deleteVertex_edgeSet_iff, Set.eq_empty_iff_forall_notMem, hE]) true rfl

/-- Finite determinacy of the Avoider–Enforcer game: on any finite hypergraph, Avoider wins as
player `b` if and only if Enforcer does not win as player `!b`. -/
theorem avoiderWins_iff_not_enforcerWins {H : Hypergraph V} (hV : V(H).Finite) (b : Bool) :
    AvoiderWins b H ↔ ¬ EnforcerWins (!b) H := by
  induction hn : H.order using Nat.strong_induction_on generalizing H b with
  | _ n ih =>
    rcases Set.eq_empty_or_nonempty V(H) with h0 | hne
    · cases b
      · simp [avoiderWins_false_iff, enforcerWins_true_iff, h0]
      · simp [avoiderWins_true_iff, enforcerWins_false_iff, h0]
    · have hne' : ¬ V(H) = ∅ := hne.ne_empty
      cases b with
      | true =>
        rw [avoiderWins_true_iff, Bool.not_true, enforcerWins_false_iff]
        simp only [hne', false_and, false_or, hne, true_and, not_forall]
        constructor
        · rintro ⟨x, hx, hA⟩
          have hlt : (contractVertex H x).order < n := by
            have := order_contractVertex_of_mem hV hx
            omega
          exact ⟨x, hx, (ih _ hlt (finite_vertexSet_contractVertex hV x) false rfl).mp hA⟩
        · rintro ⟨x, hx, hne⟩
          have hlt : (contractVertex H x).order < n := by
            have := order_contractVertex_of_mem hV hx
            omega
          exact ⟨x, hx, (ih _ hlt (finite_vertexSet_contractVertex hV x) false rfl).mpr hne⟩
      | false =>
        rw [avoiderWins_false_iff, Bool.not_false, enforcerWins_true_iff]
        simp only [hne', false_and, false_or, hne, true_and, not_exists, not_and]
        constructor
        · intro hfor y hy hE
          have hlt : (deleteVertex H y).order < n := by
            have := order_deleteVertex_of_mem hV hy
            omega
          exact (ih _ hlt (finite_vertexSet_deleteVertex hV y) true rfl).mp (hfor y hy) hE
        · intro hno y hy
          have hlt : (deleteVertex H y).order < n := by
            have := order_deleteVertex_of_mem hV hy
            omega
          exact (ih _ hlt (finite_vertexSet_deleteVertex hV y) true rfl).mpr (hno y hy)

theorem enforcerWins_iff_not_avoiderWins {H : Hypergraph V} (hV : V(H).Finite) (b : Bool) :
    EnforcerWins b H ↔ ¬ AvoiderWins (!b) H := by
  have h := avoiderWins_iff_not_enforcerWins hV (!b)
  simp only [Bool.not_not] at h
  exact ⟨fun he ha ↦ h.mp ha he, fun hna ↦ Classical.byContradiction fun hne ↦ hna (h.mpr hne)⟩

theorem AvoiderWins.mono_edges {b : Bool} {H₁ H₂ : Hypergraph V}
    (hV₁ : V(H₁).Finite) (hV : V(H₁) = V(H₂)) (hE : E(H₁) ⊆ E(H₂))
    (hwin : AvoiderWins b H₂) : AvoiderWins b H₁ := by
  have hV₂ : V(H₂).Finite := hV ▸ hV₁
  rw [avoiderWins_iff_not_enforcerWins hV₁]
  intro he₁
  exact (avoiderWins_iff_not_enforcerWins hV₂ b).mp hwin (he₁.mono_edges hV hE)

/-- Transversal duality (`Observation \ref{obs_dual}`): Avoider wins on `H` iff Enforcer wins on
$H^T$ with the same turn assignment. -/
theorem obs_dual_avoiderWins_iff (H : Hypergraph V) (b : Bool) :
    AvoiderWins b H ↔ EnforcerWins b (hypergraphDual H) := by
  constructor
  · intro h
    induction h with
    | @base b' G hV hne =>
      refine .base b' (by simpa [hypergraphDual_vertexSet] using hV) ?_
      rw [empty_mem_hypergraphDual_edgeSet_iff, Set.eq_empty_iff_forall_notMem]
      intro e he
      have hsub : e ⊆ ∅ := hV ▸ G.subset_vertexSet_of_mem_edgeSet he
      exact hne (Set.eq_empty_of_subset hsub rfl ▸ he)
    | avoStep x hx _ ih =>
      refine .enfStep x (by simpa [hypergraphDual_vertexSet] using hx) ?_
      rwa [deleteVertex_hypergraphDual]
    | enfStep hne _ ih =>
      refine .avoStep (by simpa [hypergraphDual_vertexSet] using hne) fun x hx ↦ ?_
      rw [hypergraphDual_vertexSet] at hx
      rw [contractVertex_hypergraphDual]
      exact ih x hx
  · intro h
    have aux : ∀ (b' : Bool) (K : Hypergraph V), EnforcerWins b' K →
        ∀ G : Hypergraph V, K = hypergraphDual G → AvoiderWins b' G := by
      intro b' K hK
      induction hK with
      | base b'' hV hemp =>
        intro G hG
        subst hG
        refine .base b'' (by simpa [hypergraphDual_vertexSet] using hV) fun h0 ↦ ?_
        have hE := (empty_mem_hypergraphDual_edgeSet_iff G).mp hemp
        simp [hE] at h0
      | enfStep y hy _ ih =>
        intro G hG
        subst hG
        rw [hypergraphDual_vertexSet] at hy
        exact .avoStep y hy (ih (contractVertex G y) (deleteVertex_hypergraphDual G y))
      | avoStep hne _ ih =>
        intro G hG
        subst hG
        rw [hypergraphDual_vertexSet] at hne
        refine .enfStep hne fun x hx ↦
          ih x (by simpa [hypergraphDual_vertexSet] using hx)
            (deleteVertex G x) (contractVertex_hypergraphDual G x)
    exact aux b (hypergraphDual H) h H rfl

private theorem enforcerWins_of_iso {V W : Type*} {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) (b : Bool) (h : EnforcerWins b H₁) : EnforcerWins b H₂ := by
  induction h generalizing W H₂ with
  | @base b'' G₁ hV hemp =>
    refine .base b'' ?_ ?_
    · ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have h1 := (φ.toEquiv.symm ⟨w, hw⟩).2
      simp [hV] at h1
    · have hmap : φ.mapSet ∅ = ∅ := by
        ext w
        simp [φ.mem_mapSet_iff]
      exact hmap ▸ φ.mapSet_mem_edgeSet hemp
  | @enfStep G₁ y hy _ ih =>
    refine .enfStep (φ.toEquiv ⟨y, hy⟩).1 (φ.toEquiv ⟨y, hy⟩).2 ?_
    exact ih (deleteVertexIso φ hy)
  | @avoStep G₁ hne _ ih =>
    obtain ⟨x₀, hx₀⟩ := hne
    refine .avoStep ⟨(φ.toEquiv ⟨x₀, hx₀⟩).1, (φ.toEquiv ⟨x₀, hx₀⟩).2⟩ fun w hw ↦ ?_
    let x := (φ.toEquiv.symm ⟨w, hw⟩ : V)
    have hx : x ∈ V(G₁) := (φ.toEquiv.symm ⟨w, hw⟩).2
    have hwx : (φ.toEquiv ⟨x, hx⟩ : W) = w := by simp [x]
    rw [← hwx]
    exact ih x hx (contractVertexIso φ hx)

theorem iso_enforcerWins_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) (b : Bool) :
    EnforcerWins b H₁ ↔ EnforcerWins b H₂ :=
  ⟨enforcerWins_of_iso φ b, enforcerWins_of_iso φ.symm b⟩

private def dualIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    V(hypergraphDual H₁) ≃ V(hypergraphDual H₂) where
  toFun v :=
    let w := φ.toEquiv ⟨v.1, hypergraphDual_vertexSet H₁ ▸ v.2⟩
    ⟨w.1, (hypergraphDual_vertexSet H₂).symm ▸ w.2⟩
  invFun w :=
    let v := φ.toEquiv.symm ⟨w.1, hypergraphDual_vertexSet H₂ ▸ w.2⟩
    ⟨v.1, (hypergraphDual_vertexSet H₁).symm ▸ v.2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private lemma mapSet_dualIsoEquiv {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    (T : Set V) : Hypergraph.mapSet (dualIsoEquiv φ) T = φ.mapSet T := by
  ext w
  rw [Hypergraph.mem_mapSet_iff, φ.mapSet_def, Hypergraph.mem_mapSet_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, haT, haw⟩
    exact ⟨⟨a, hypergraphDual_vertexSet H₁ ▸ ha⟩, haT, haw⟩
  · rintro ⟨⟨a, ha⟩, haT, haw⟩
    exact ⟨⟨a, (hypergraphDual_vertexSet H₁).symm ▸ ha⟩, haT, haw⟩

private lemma mapSet_dualIsoEquiv_symm {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    (T : Set W) : Hypergraph.mapSet (dualIsoEquiv φ).symm T = φ.symm.mapSet T := by
  ext v
  rw [Hypergraph.mem_mapSet_iff, φ.symm.mapSet_def, Hypergraph.mem_mapSet_iff]
  constructor
  · rintro ⟨⟨b, hb⟩, hbT, hbv⟩
    exact ⟨⟨b, hypergraphDual_vertexSet H₂ ▸ hb⟩, hbT, hbv⟩
  · rintro ⟨⟨b, hb⟩, hbT, hbv⟩
    exact ⟨⟨b, (hypergraphDual_vertexSet H₂).symm ▸ hb⟩, hbT, hbv⟩

theorem iso_avoiderWins_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) (b : Bool) :
    AvoiderWins b H₁ ↔ AvoiderWins b H₂ := by
  have hdual : (hypergraphDual H₁).Iso (hypergraphDual H₂) :=
    Hypergraph.Iso.ofBijectiveEdges (dualIsoEquiv φ)
      (fun T hT ↦ by
        rw [mem_hypergraphDual_edgeSet_iff] at hT ⊢
        rw [mapSet_dualIsoEquiv]
        refine ⟨φ.mapSet_subset_vertexSet T, ?_⟩
        rw [Hypergraph.isVertexCover_iff]
        intro f hf
        have hf₁ := φ.symm_mapSet_mem_edgeSet hf
        obtain ⟨u, hu₁, huT⟩ := hT.2 _ hf₁
        have huV := H₁.mem_vertexSet_of_mem_edgeSet hf₁ hu₁
        have hfsub := H₂.subset_vertexSet_of_mem_edgeSet hf
        refine ⟨(φ.toEquiv ⟨u, huV⟩ : W), ?_, ?_⟩
        · have := φ.mapSet_symm_mapSet hfsub
          rw [← this, φ.apply_mem_mapSet_iff]
          exact hu₁
        · exact φ.apply_mem_mapSet_iff.mpr huT)
      (fun T hT ↦ by
        rw [mem_hypergraphDual_edgeSet_iff] at hT ⊢
        rw [mapSet_dualIsoEquiv_symm]
        refine ⟨φ.symm.mapSet_subset_vertexSet T, ?_⟩
        rw [Hypergraph.isVertexCover_iff]
        intro e he
        have he₂ := φ.mapSet_mem_edgeSet he
        obtain ⟨v, hv₂, hvT⟩ := hT.2 _ he₂
        have hvV := H₂.mem_vertexSet_of_mem_edgeSet he₂ hv₂
        have hesub := H₁.subset_vertexSet_of_mem_edgeSet he
        refine ⟨(φ.symm.toEquiv ⟨v, hvV⟩ : V), ?_, ?_⟩
        · have := φ.symm_mapSet_mapSet hesub
          rw [← this, φ.symm.apply_mem_mapSet_iff]
          exact hv₂
        · exact φ.symm.apply_mem_mapSet_iff.mpr hvT)
  rw [obs_dual_avoiderWins_iff, obs_dual_avoiderWins_iff]
  exact iso_enforcerWins_iff hdual b

end GamePredicates

end Papers.arxiv_2503_21672
