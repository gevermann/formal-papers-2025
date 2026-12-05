module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import Papers.arxiv_2510_22308.Noncrossing
public import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching

import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Ribbon Graphs, Combinatorial Maps, and Cellular Surface Realizations

Formalization of the Section 2 preamble of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`,
2025-10-25): combinatorial maps (Definition 6), half-edge/edge/vertex/face quotients, Example 2,
canonical involutions `\eqref{tau0}` and `\eqref{tau2}`, orientable (`a_g(n)`) and non-orientable
(`b_k(n)`) ribbon graphs (Definition 7), the Catalan enumeration at genus `0` (Remark 2), and
the cellular surface realization via `TauCeti.SurfaceModel` (Lemma 1).

Section 3 (bipartite ribbon graphs, combinatorial hypermaps, and Lemma 3) continues in
`Papers/arxiv_2510_22308/Hypermaps.lean`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `IsCombinatorialMap`, `MapHalfEdge`, `PairOrbit`, `MapEdge`, `MapVertex`, `MapFace`:
  combinatorial maps and their half-edges, edges, vertices, and faces.
- `example2Tau1`, `example2Map`: concrete 4-half-edge planar combinatorial map example.
- `tau2`, `tau2_mul_tau0_eq_tildeOne`, `isCombinatorialMap_of_tau1`: canonical involution `τ₂` and
  one-vertex map construction.
- `orientableRibbonGraphs`, `nonorientableRibbonGraphs`,
  `card_orientableRibbonGraphs_zero_eq_catalan`: orientable (`a_g(n)`) and non-orientable (`b_k(n)`)
  ribbon graphs and Catalan enumeration at genus `0`.
- `IsLocallyOrientableRibbonGraph`, `LocallyOrientableRibbonGraph`, `embedOrientable`,
  `ribbonSurfaceModel`, `isClosed_ribbonSurfaceModel`, `isOrientable_ribbonSurfaceModel_iff`,
  `genus_ribbonSurfaceModel_orientable`, `genus_ribbonSurfaceModel_nonorientable`: closed
  `TauCeti.SurfaceModel` associated to any locally orientable ribbon graph, orientability, and
  genus matching.

## Source correspondence

- `AnnularPairings.tex` (`\label{s2}` preamble, lines 346–428):
  - `\label{def6}`: `IsCombinatorialMap`, `MapHalfEdge`, `MapEdge`, `MapVertex`, `MapFace`.
  - Example 2 (lines 361–366): `example2Tau1`, `example2Map`.
  - `\eqref{tau0}`, `\eqref{tau2}`: `tau0`, `tau2`, `tau2_mul_tau0_eq_tildeOne`.
  - `\label{def7}`: `orientableRibbonGraphs`, `nonorientableRibbonGraphs`.
  - Remark 2 (lines 194–196): `card_orientableRibbonGraphs_zero_eq_catalan`.
  - `\label{lemma1}`: `ribbonSurfaceModel`, `isClosed_ribbonSurfaceModel`,
    `isOrientable_ribbonSurfaceModel_iff`, `genus_ribbonSurfaceModel_orientable`,
    `genus_ribbonSurfaceModel_nonorientable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Definition 6: Combinatorial Maps, Orbits, and Example 2 -/

section CombinatorialMaps

/-- **Definition 6 (Combinatorial map)**: a triple of permutations `(τ₀, τ₁, τ₂)` on
`Fin n × Bool` (`±[n]`) such that `n` is even, `τ₀, τ₁, τ₂` are perfect matchings, `τ₀` and
`τ₁` commute with fixed-point-free product `τ₀ * τ₁`, and `⟨τ₀, τ₁, τ₂⟩` acts transitively on
`Fin n × Bool`. -/
@[expose] def IsCombinatorialMap {n : ℕ} (τ₀ τ₁ τ₂ : Equiv.Perm (Fin n × Bool)) : Prop :=
  Even n ∧ TauCeti.IsPerfectMatching τ₀ ∧ TauCeti.IsPerfectMatching τ₁ ∧
    TauCeti.IsPerfectMatching τ₂ ∧ τ₀ * τ₁ = τ₁ * τ₀ ∧
    TauCeti.IsPerfectMatching (τ₀ * τ₁) ∧
    MulAction.IsPretransitive (Subgroup.closure {τ₀, τ₁, τ₂}) (Fin n × Bool)

/-- Definitional equality for `IsCombinatorialMap`. -/
theorem isCombinatorialMap_def {n : ℕ} (τ₀ τ₁ τ₂ : Equiv.Perm (Fin n × Bool)) :
    IsCombinatorialMap τ₀ τ₁ τ₂ =
      (Even n ∧ TauCeti.IsPerfectMatching τ₀ ∧ TauCeti.IsPerfectMatching τ₁ ∧
        TauCeti.IsPerfectMatching τ₂ ∧ τ₀ * τ₁ = τ₁ * τ₀ ∧
        TauCeti.IsPerfectMatching (τ₀ * τ₁) ∧
        MulAction.IsPretransitive (Subgroup.closure {τ₀, τ₁, τ₂}) (Fin n × Bool)) := rfl

/-- Characterization of `IsCombinatorialMap`. -/
@[simp, grind =] theorem isCombinatorialMap_iff {n : ℕ} (τ₀ τ₁ τ₂ : Equiv.Perm (Fin n × Bool)) :
    IsCombinatorialMap τ₀ τ₁ τ₂ ↔
      Even n ∧ TauCeti.IsPerfectMatching τ₀ ∧ TauCeti.IsPerfectMatching τ₁ ∧
        TauCeti.IsPerfectMatching τ₂ ∧ τ₀ * τ₁ = τ₁ * τ₀ ∧
        TauCeti.IsPerfectMatching (τ₀ * τ₁) ∧
        MulAction.IsPretransitive (Subgroup.closure {τ₀, τ₁, τ₂}) (Fin n × Bool) := Iff.rfl

/-- Decidability of `IsCombinatorialMap`. -/
instance instDecidableIsCombinatorialMap {n : ℕ} (τ₀ τ₁ τ₂ : Equiv.Perm (Fin n × Bool)) :
    Decidable (IsCombinatorialMap τ₀ τ₁ τ₂) :=
  decidable_of_iff (Even n ∧ TauCeti.IsPerfectMatching τ₀ ∧ TauCeti.IsPerfectMatching τ₁ ∧
      TauCeti.IsPerfectMatching τ₂ ∧ τ₀ * τ₁ = τ₁ * τ₀ ∧ TauCeti.IsPerfectMatching (τ₀ * τ₁) ∧
      ∀ x : Fin n × Bool, Finset.orbitFinset {τ₀, τ₁, τ₂} x = Finset.univ) (by
    rw [isCombinatorialMap_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have htri : (({τ₀, τ₁, τ₂} : Finset (Equiv.Perm (Fin n × Bool))) :
        Set (Equiv.Perm (Fin n × Bool))) = {τ₀, τ₁, τ₂} := by ext; simp
    rw [← htri]
    exact (Finset.isPretransitive_closure_iff_forall_orbitFinset_eq_univ {τ₀, τ₁, τ₂}).symm)

/-- Orbits of the subgroup `⟨σ, τ⟩` acting on `Fin n × Bool`. -/
@[expose] def PairOrbit {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) : Type :=
  MulAction.orbitRel.Quotient (Subgroup.closure {σ, τ}) (Fin n × Bool)

namespace PairOrbit

/-- Projection from quarter-edges `Fin n × Bool` to `PairOrbit σ τ`. -/
@[expose] def mk {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) (x : Fin n × Bool) : PairOrbit σ τ :=
  Quotient.mk (MulAction.orbitRel (Subgroup.closure {σ, τ}) (Fin n × Bool)) x

/-- Quotient induction principle for `PairOrbit σ τ`. -/
theorem ind {n : ℕ} {σ τ : Equiv.Perm (Fin n × Bool)}
    {motive : PairOrbit σ τ → Prop} (h : ∀ x, motive (mk σ τ x)) (q : PairOrbit σ τ) :
    motive q := Quotient.ind h q

/-- Surjectivity of `PairOrbit.mk σ τ`. -/
theorem mk_surjective {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) :
    Function.Surjective (mk σ τ) := Quotient.mk_surjective

/-- Equivalence between `PairOrbit σ τ` and `MulAction.orbitRel.Quotient`. -/
@[expose] def equivQuotient {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) :
    PairOrbit σ τ ≃ MulAction.orbitRel.Quotient (Subgroup.closure {σ, τ}) (Fin n × Bool) :=
  Equiv.refl _

/-- Two quarter-edges give the same `PairOrbit σ τ` iff they lie in the same `⟨σ, τ⟩`-orbit. -/
theorem mk_eq_mk_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n × Bool)} {x y : Fin n × Bool} :
    mk σ τ x = mk σ τ y ↔
      (MulAction.orbitRel (Subgroup.closure {σ, τ}) (Fin n × Bool)).r x y := Quotient.eq

/-- Applying `σ` leaves `PairOrbit.mk σ τ` unchanged. -/
@[simp] theorem mk_apply_left {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) (x : Fin n × Bool) :
    mk σ τ (σ x) = mk σ τ x :=
  mk_eq_mk_iff.2 (MulAction.orbitRel_apply.2 ⟨⟨σ, Subgroup.subset_closure (by simp)⟩, rfl⟩)

/-- Applying `τ` leaves `PairOrbit.mk σ τ` unchanged. -/
@[simp] theorem mk_apply_right {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) (x : Fin n × Bool) :
    mk σ τ (τ x) = mk σ τ x :=
  mk_eq_mk_iff.2 (MulAction.orbitRel_apply.2 ⟨⟨τ, Subgroup.subset_closure (by simp)⟩, rfl⟩)

/-- `PairOrbit σ τ` has decidable equality. -/
instance instDecidableEq {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) :
    DecidableEq (PairOrbit σ τ) :=
  let _ : DecidableRel
      (MulAction.orbitRel (Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin n × Bool))))
        (Fin n × Bool)).r :=
    fun x y ↦ decidable_of_iff (x ∈ Finset.orbitFinset {σ, τ} y) (by
      have hpair : (({σ, τ} : Finset (Equiv.Perm (Fin n × Bool))) :
          Set (Equiv.Perm (Fin n × Bool))) = {σ, τ} := Finset.coe_pair
      rw [MulAction.orbitRel_apply, ← hpair, Finset.mem_orbitFinset])
  Quotient.decidableEq

/-- `PairOrbit σ τ` is finite. -/
instance instFintype {n : ℕ} (σ τ : Equiv.Perm (Fin n × Bool)) : Fintype (PairOrbit σ τ) :=
  let _ : DecidableRel
      (MulAction.orbitRel (Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin n × Bool))))
        (Fin n × Bool)).r :=
    fun x y ↦ decidable_of_iff (x ∈ Finset.orbitFinset {σ, τ} y) (by
      have hpair : (({σ, τ} : Finset (Equiv.Perm (Fin n × Bool))) :
          Set (Equiv.Perm (Fin n × Bool))) = {σ, τ} := Finset.coe_pair
      rw [MulAction.orbitRel_apply, ← hpair, Finset.mem_orbitFinset])
  Quotient.fintype (MulAction.orbitRel (Subgroup.closure {σ, τ}) (Fin n × Bool))

/-- `PairOrbit σ τ` is nonempty when `0 < n`. -/
instance instNonempty {n : ℕ} [NeZero n] (σ τ : Equiv.Perm (Fin n × Bool)) :
    Nonempty (PairOrbit σ τ) := ⟨mk σ τ (0, true)⟩

/-- When `σ` and `τ` are involutions, the `⟨σ, τ⟩`-orbit relation coincides with `EqvGen`. -/
theorem mk_eq_mk_iff_eqvGen {n : ℕ} {σ τ : Equiv.Perm (Fin n × Bool)}
    (hσ : Function.Involutive σ) (hτ : Function.Involutive τ) {x y : Fin n × Bool} :
    mk σ τ x = mk σ τ y ↔ Relation.EqvGen (fun a b ↦ b = σ a ∨ b = τ a) x y := by
  rw [mk_eq_mk_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have hstep : ∀ f ∈ Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin n × Bool))),
        ∀ z : Fin n × Bool, Relation.EqvGen (fun a b ↦ b = σ a ∨ b = τ a) (f z) z := fun f hf ↦ by
      induction hf using Subgroup.closure_induction with
      | mem f hf =>
        intro z; rcases hf with hf | hf
        · rw [hf]; exact (Relation.EqvGen.rel z (σ z) (Or.inl rfl)).symm
        · rw [hf]; exact (Relation.EqvGen.rel z (τ z) (Or.inr rfl)).symm
      | one => intro z; exact Relation.EqvGen.refl z
      | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans _ _ _ (ih₂ z)
      | inv f _ ih => intro z; simpa using (ih (f⁻¹ z)).symm
    exact hstep g hg y
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      exacts [⟨⟨σ, Subgroup.subset_closure (by simp)⟩, hσ a⟩,
        ⟨⟨τ, Subgroup.subset_closure (by simp)⟩, hτ a⟩]
    | refl _ => exact ⟨1, rfl⟩
    | symm _ _ _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g⁻¹, by simp [← hg]⟩
    | trans _ _ _ _ _ ihab ihbc =>
      obtain ⟨g₁, hg₁⟩ := ihab; obtain ⟨g₂, hg₂⟩ := ihbc
      exact ⟨g₁ * g₂, by simp [mul_smul, hg₂, hg₁]⟩

/-- When `σ` and `τ` are perfect matchings, `2 * |PairOrbit σ τ| = orbitCount (τ * σ)`. -/
theorem two_mul_card_of_isPerfectMatching {n : ℕ} {σ τ : Equiv.Perm (Fin n × Bool)}
    (hσ : TauCeti.IsPerfectMatching σ) (hτ : TauCeti.IsPerfectMatching τ) :
    2 * Fintype.card (PairOrbit σ τ) = TauCeti.orbitCount (τ * σ) := by
  have heqv : PairOrbit σ τ ≃
      Quotient (Relation.EqvGen.setoid fun a b : Fin n × Bool ↦ b = σ a ∨ b = τ a) :=
    Quotient.congr (Equiv.refl _) fun x y ↦ by
      rw [← mk_eq_mk_iff, mk_eq_mk_iff_eqvGen hσ.involutive hτ.involutive]; rfl
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heqv]
  exact hτ.two_mul_card_quotient_eqvGen hσ

end PairOrbit

/-- Half-edges of a combinatorial map: the orbits of `τ₀` on `Fin n × Bool`. -/
@[expose] def MapHalfEdge {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid τ₀)

namespace MapHalfEdge

/-- Projection from quarter-edges to half-edges. -/
@[expose] def mk {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) (x : Fin n × Bool) : MapHalfEdge τ₀ :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid τ₀) x

/-- Quotient induction principle for `MapHalfEdge`. -/
theorem ind {n : ℕ} {τ₀ : Equiv.Perm (Fin n × Bool)}
    {motive : MapHalfEdge τ₀ → Prop} (h : ∀ x, motive (mk τ₀ x)) (q : MapHalfEdge τ₀) :
    motive q := Quotient.ind h q

/-- Equivalence with `Quotient (Equiv.Perm.SameCycle.setoid τ₀)`. -/
@[expose] def equivQuotient {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) :
    MapHalfEdge τ₀ ≃ Quotient (Equiv.Perm.SameCycle.setoid τ₀) := Equiv.refl _

/-- Two quarter-edges lie in the same half-edge iff they lie in the same cycle of `τ₀`. -/
theorem mk_eq_mk_iff {n : ℕ} {τ₀ : Equiv.Perm (Fin n × Bool)} {x y : Fin n × Bool} :
    mk τ₀ x = mk τ₀ y ↔ τ₀.SameCycle x y := Quotient.eq

/-- Applying `τ₀` preserves the half-edge. -/
@[simp] theorem mk_apply {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) (x : Fin n × Bool) :
    mk τ₀ (τ₀ x) = mk τ₀ x := mk_eq_mk_iff.2 ⟨-1, by simp⟩

/-- `MapHalfEdge τ₀` has decidable equality. -/
instance instDecidableEq {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) :
    DecidableEq (MapHalfEdge τ₀) :=
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid τ₀).r :=
    inferInstanceAs (DecidableRel τ₀.SameCycle)
  Quotient.decidableEq

/-- `MapHalfEdge τ₀` is finite. -/
instance instFintype {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) : Fintype (MapHalfEdge τ₀) :=
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid τ₀).r :=
    inferInstanceAs (DecidableRel τ₀.SameCycle)
  Quotient.fintype (Equiv.Perm.SameCycle.setoid τ₀)

/-- The number of half-edges equals `TauCeti.orbitCount τ₀`. -/
@[simp] theorem card_eq_orbitCount {n : ℕ} (τ₀ : Equiv.Perm (Fin n × Bool)) :
    Fintype.card (MapHalfEdge τ₀) = TauCeti.orbitCount τ₀ := by
  rw [← Nat.card_eq_fintype_card, TauCeti.orbitCount_def]
  exact Nat.card_congr (equivQuotient τ₀)

/-- If `τ₀` is a perfect matching, there are `n` half-edges. -/
theorem card_eq_of_isPerfectMatching {n : ℕ} {τ₀ : Equiv.Perm (Fin n × Bool)}
    (hτ₀ : TauCeti.IsPerfectMatching τ₀) : Fintype.card (MapHalfEdge τ₀) = n := by
  have h := hτ₀.two_mul_orbitCount
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [card_eq_orbitCount]; omega

end MapHalfEdge

/-- Edges of a combinatorial map: the orbits of `⟨τ₀, τ₁⟩` on `Fin n × Bool`. -/
abbrev MapEdge {n : ℕ} (τ₀ τ₁ : Equiv.Perm (Fin n × Bool)) : Type := PairOrbit τ₀ τ₁

/-- Vertices of a combinatorial map: the orbits of `⟨τ₀, τ₂⟩` on `Fin n × Bool`. -/
abbrev MapVertex {n : ℕ} (τ₀ τ₂ : Equiv.Perm (Fin n × Bool)) : Type := PairOrbit τ₀ τ₂

/-- Faces of a combinatorial map: the orbits of `⟨τ₁, τ₂⟩` on `Fin n × Bool`. -/
abbrev MapFace {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n × Bool)) : Type := PairOrbit τ₁ τ₂

/-- When `τ₀` and `τ₁` are commuting perfect matchings with `τ₀ * τ₁` fixed-point-free,
`2 * |MapEdge τ₀ τ₁| = n`. -/
theorem two_mul_card_mapEdge {n : ℕ} {τ₀ τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₀ : TauCeti.IsPerfectMatching τ₀) (hτ₁ : TauCeti.IsPerfectMatching τ₁)
    (hcomm : τ₀ * τ₁ = τ₁ * τ₀) (hprod : TauCeti.IsPerfectMatching (τ₀ * τ₁)) :
    2 * Fintype.card (MapEdge τ₀ τ₁) = n := by
  have h := hprod.two_mul_orbitCount
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [PairOrbit.two_mul_card_of_isPerfectMatching hτ₀ hτ₁, ← hcomm]; omega

/-- When `⟨τ₀, τ₂⟩` acts transitively on nonempty `Fin n × Bool`, there is a single vertex. -/
theorem card_mapVertex_eq_one_of_isPretransitive {n : ℕ} (hn : 0 < n)
    {τ₀ τ₂ : Equiv.Perm (Fin n × Bool)}
    (htrans : MulAction.IsPretransitive (Subgroup.closure {τ₀, τ₂}) (Fin n × Bool)) :
    Fintype.card (MapVertex τ₀ τ₂) = 1 := by
  have _ : NeZero n := ⟨hn.ne'⟩
  refine Fintype.card_eq_one_iff.2 ⟨PairOrbit.mk τ₀ τ₂ (0, true), fun q ↦ ?_⟩
  induction q using PairOrbit.ind with | _ x =>
  rw [PairOrbit.mk_eq_mk_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact htrans.exists_smul_eq (0, true) x

end CombinatorialMaps

/-! ### Canonical `τ₂`, Example 2, and Definition 7 -/

section CanonicalMapsAndDefinition7

/-- Canonical involution `τ₂ = (-1, 2)(-2, 3)⋯(-n, 1)` on `Fin n × Bool`. -/
@[expose] def tau2 (n : ℕ) : Equiv.Perm (Fin n × Bool) where
  toFun p := (cond p.2 ((finRotate n).symm p.1) (finRotate n p.1), !p.2)
  invFun p := (cond p.2 ((finRotate n).symm p.1) (finRotate n p.1), !p.2)
  left_inv p := by
    rcases p with ⟨i, (_ | _)⟩ <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true,
      Bool.not_false, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i, (_ | _)⟩ <;> simp only [Bool.cond_true, Bool.cond_false, Bool.not_true,
      Bool.not_false, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Definitional formula for `tau2`. -/
theorem tau2_def (n : ℕ) (p : Fin n × Bool) :
    tau2 n p = (cond p.2 ((finRotate n).symm p.1) (finRotate n p.1), !p.2) := rfl

/-- `tau2 n` maps `(i, true)` to `((finRotate n).symm i, false)`. -/
@[simp, grind =] theorem tau2_apply_true (n : ℕ) (i : Fin n) :
    tau2 n (i, true) = ((finRotate n).symm i, false) := rfl

/-- `tau2 n` maps `(i, false)` to `(finRotate n i, true)`. -/
@[simp, grind =] theorem tau2_apply_false (n : ℕ) (i : Fin n) :
    tau2 n (i, false) = (finRotate n i, true) := rfl

/-- `tau2 n` is its own inverse equivalence. -/
@[simp, grind =] theorem tau2_symm (n : ℕ) : (tau2 n).symm = tau2 n := rfl

/-- `tau2 n` is its own group inverse. -/
@[simp, grind =] theorem tau2_inv (n : ℕ) : (tau2 n)⁻¹ = tau2 n := rfl

/-- `tau2 n` squares to the identity. -/
@[simp, grind =] theorem tau2_mul_self (n : ℕ) : tau2 n * tau2 n = 1 := by
  ext ⟨i, (_ | _)⟩ <;> simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, tau2_apply_true,
    tau2_apply_false, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- `tau2 n` is an involution. -/
theorem tau2_involutive (n : ℕ) : Function.Involutive (tau2 n) := fun ⟨i, b⟩ ↦ by
  cases b <;> simp only [tau2_apply_true, tau2_apply_false, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

/-- `tau2 n` has no fixed points. -/
theorem tau2_apply_ne (n : ℕ) (p : Fin n × Bool) : tau2 n p ≠ p := by
  rcases p with ⟨i, (_ | _)⟩ <;> simp [Prod.ext_iff]

/-- `tau2 n` is a perfect matching on `Fin n × Bool`. -/
@[simp] theorem isPerfectMatching_tau2 (n : ℕ) : TauCeti.IsPerfectMatching (tau2 n) :=
  TauCeti.isPerfectMatching_iff.2 ⟨tau2_involutive n, tau2_apply_ne n⟩

/-- Multiplying `tau2 n` by `tau0 n` recovers `tildeOne n`. -/
theorem tau2_mul_tau0_eq_tildeOne (n : ℕ) : tau2 n * tau0 n = tildeOne n := by
  ext ⟨i, (_ | _)⟩ <;> simp [Equiv.Perm.mul_apply]

/-- Multiplying `tau0 n` by `tau2 n` gives `(tildeOne n)⁻¹`. -/
theorem tau0_mul_tau2_eq_inv_tildeOne (n : ℕ) : tau0 n * tau2 n = (tildeOne n)⁻¹ := by
  rw [← tau2_mul_tau0_eq_tildeOne, mul_inv_rev, tau0_inv, tau2_inv]

/-- The subgroup `⟨tau0 n, tau2 n⟩` acts transitively on `Fin n × Bool`. -/
theorem isPretransitive_closure_tau0_tau2 (n : ℕ) :
    MulAction.IsPretransitive (Subgroup.closure {tau0 n, tau2 n}) (Fin n × Bool) := by
  refine ⟨fun x y ↦ ?_⟩
  have hmem_t : tildeOne n ∈ Subgroup.closure {tau0 n, tau2 n} := by
    rw [← tau2_mul_tau0_eq_tildeOne]
    exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  by_cases hb : x.2 = y.2
  · obtain ⟨k, hk⟩ := sameCycle_tildeOne_iff.2 hb; exact ⟨⟨(tildeOne n) ^ k, zpow_mem hmem_t k⟩, hk⟩
  · have hb' : (tau0 n x).2 = y.2 := by
      rcases x with ⟨i, (_ | _)⟩ <;> rcases y with ⟨j, (_ | _)⟩ <;> simp_all
    obtain ⟨k, hk⟩ := sameCycle_tildeOne_iff.2 hb'
    exact ⟨⟨(tildeOne n) ^ k * tau0 n,
      mul_mem (zpow_mem hmem_t k) (Subgroup.subset_closure (by simp))⟩, hk⟩

/-- When `0 < n`, `(tau0 n, tau2 n)` has a unique vertex orbit. -/
theorem card_mapVertex_tau0_tau2 {n : ℕ} (hn : 0 < n) :
    Fintype.card (MapVertex (tau0 n) (tau2 n)) = 1 :=
  card_mapVertex_eq_one_of_isPretransitive hn (isPretransitive_closure_tau0_tau2 n)

/-- Any commuting perfect matching `τ₁` with `tau0 n * τ₁` fixed-point-free (`0 < n`, `Even n`)
defines a one-vertex combinatorial map `(tau0 n, τ₁, tau2 n)`. -/
theorem isCombinatorialMap_of_tau1 {n : ℕ} (hn : 0 < n) (heven : Even n)
    {τ₁ : Equiv.Perm (Fin n × Bool)} (hτ₁ : TauCeti.IsPerfectMatching τ₁)
    (hcomm : tau0 n * τ₁ = τ₁ * tau0 n) (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) :
    IsCombinatorialMap (tau0 n) τ₁ (tau2 n) ∧
      Fintype.card (MapVertex (tau0 n) (tau2 n)) = 1 := by
  refine ⟨⟨heven, isPerfectMatching_tau0 n, hτ₁, isPerfectMatching_tau2 n, hcomm, hprod, ?_⟩,
    card_mapVertex_tau0_tau2 hn⟩
  refine ⟨fun x y ↦ ?_⟩
  have hsub : Subgroup.closure {tau0 n, tau2 n} ≤ Subgroup.closure {tau0 n, τ₁, tau2 n} :=
    Subgroup.closure_mono (by rintro g (rfl | rfl) <;> simp)
  obtain ⟨⟨g, hg⟩, rfl⟩ := (isPretransitive_closure_tau0_tau2 n).exists_smul_eq x y
  exact ⟨⟨g, hsub hg⟩, rfl⟩

/-- Example 2 permutation `τ₁ = (1, -2)(-1, 2)(3, -4)(-3, 4)` on `±[4]`. -/
@[expose] def example2Tau1 : Equiv.Perm (Fin 4 × Bool) :=
  Equiv.swap (0, true) (1, false) * Equiv.swap (0, false) (1, true) *
    Equiv.swap (2, true) (3, false) * Equiv.swap (2, false) (3, true)

/-- Example 2: `(tau0 4, example2Tau1, tau2 4)` is a combinatorial map. -/
theorem example2Map : IsCombinatorialMap (tau0 4) example2Tau1 (tau2 4) := by decide

/-- **Definition 7 (`a_g(n)`, orientable ribbon graphs)**: perfect matchings `π` on `Fin n` such
that `#(π⁻¹ * finRotate n) + 2 * g = n / 2 + 1`. -/
@[expose] def orientableRibbonGraphs (g n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) | TauCeti.IsPerfectMatching π ∧
    TauCeti.orbitCount (π⁻¹ * finRotate n) + 2 * g = n / 2 + 1}

/-- Membership characterization for `orientableRibbonGraphs`. -/
@[simp, grind =] theorem mem_orientableRibbonGraphs_iff {g n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ orientableRibbonGraphs g n ↔
      TauCeti.IsPerfectMatching π ∧
        TauCeti.orbitCount (π⁻¹ * finRotate n) + 2 * g = n / 2 + 1 := Iff.rfl

/-- Decidability of membership in `orientableRibbonGraphs g n`. -/
instance instDecidablePredMemOrientableRibbonGraphs (g n : ℕ) :
    DecidablePred (· ∈ orientableRibbonGraphs g n) := fun π ↦
  decidable_of_iff
    (TauCeti.IsPerfectMatching π ∧ computedOrbitCount (π⁻¹ * finRotate n) + 2 * g = n / 2 + 1)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Subtraction form of membership in `orientableRibbonGraphs` when `2 * g ≤ n / 2 + 1`. -/
theorem mem_orientableRibbonGraphs_iff_sub {g n : ℕ} (hg : 2 * g ≤ n / 2 + 1)
    {π : Equiv.Perm (Fin n)} :
    π ∈ orientableRibbonGraphs g n ↔
      TauCeti.IsPerfectMatching π ∧
        TauCeti.orbitCount (π⁻¹ * finRotate n) = n / 2 + 1 - 2 * g := by
  rw [mem_orientableRibbonGraphs_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Every orientable ribbon graph on `n` half-edges has `0 < n` and `Even n`. -/
theorem pos_and_even_of_mem_orientableRibbonGraphs {g n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ orientableRibbonGraphs g n) : 0 < n ∧ Even n := by
  have heven : Even n := by
    have hc := hπ.1.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc; exact ⟨TauCeti.orbitCount π, by omega⟩
  have hpos : 0 < n := by
    by_contra hle
    have hn0 : n = 0 := by omega
    subst hn0
    have hc : TauCeti.orbitCount (π⁻¹ * finRotate 0) = 0 := by
      rw [TauCeti.orbitCount_def, Nat.card_of_isEmpty]
    have h2 := hπ.2
    rw [hc] at h2
    omega
  exact ⟨hpos, heven⟩

/-- Any genus-`g` orientable ribbon graph on `n` half-edges satisfies `2 * g ≤ n / 2`. -/
theorem two_mul_le_div_two_of_mem_orientableRibbonGraphs {g n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ orientableRibbonGraphs g n) : 2 * g ≤ n / 2 := by
  have hpos := (pos_and_even_of_mem_orientableRibbonGraphs hπ).1
  have _ : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have h1 := (π⁻¹ * finRotate n).orbitCount_pos; have h2 := hπ.2; omega

/-- **Remark 2 (Catalan count for planar orientable ribbon graphs)**: for `m > 0`,
`|a_0(2 * m)| = catalan m`. -/
theorem card_orientableRibbonGraphs_zero_eq_catalan {m : ℕ} (hm : 0 < m) :
    Fintype.card (orientableRibbonGraphs 0 (2 * m)) = catalan m := by
  have hn : 2 * m ≠ 0 := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have heq : ∀ π : Equiv.Perm (Fin (2 * m)), π ∈ orientableRibbonGraphs 0 (2 * m) ↔
      TauCeti.IsPerfectMatching π ∧ π.IsNoncrossingMatching := fun π ↦ by
    rw [mem_orientableRibbonGraphs_iff, mul_zero, add_zero, Nat.mul_div_right _ two_pos]
    refine and_congr_right fun hπ ↦ ?_
    rw [← isNoncrossingWrt_finRotate_iff_isNoncrossingMatching hn hπ, isNoncrossingWrt_iff]
    have hinv : π⁻¹ = π := inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hπ.apply_apply x])
    have hcomm : TauCeti.orbitCount (π⁻¹ * finRotate (2 * m)) =
        TauCeti.orbitCount (finRotate (2 * m) * π) := by rw [hinv, TauCeti.orbitCount_mul_comm]
    have hpm : TauCeti.orbitCount π = m := by
      have hc := hπ.two_mul_orbitCount; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc; omega
    have hrot : TauCeti.orbitCount (finRotate (2 * m)) = 1 := by
      simp [TauCeti.orbitCount_finRotate, hn]
    have hne : (Finset.univ : Finset (Fin (2 * m))) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.1 ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have htop : permToFinpartition (finRotate (2 * m)) = ⊤ :=
      (Finpartition.card_parts_eq_one_iff hne).1 (by rw [card_parts_permToFinpartition, hrot])
    rw [htop, sup_top_eq, eq_self, true_and, hpm, hrot, Fintype.card_fin, hcomm]; omega
  let e : orientableRibbonGraphs 0 (2 * m) ≃
      {D : TauCeti.PerfectMatching (Fin (2 * m)) // D.val.IsNoncrossingMatching} :=
    ⟨fun ⟨π, hπ⟩ ↦ ⟨⟨π, (heq π).1 hπ |>.1⟩, ((heq π).1 hπ).2⟩,
     fun ⟨D, hD⟩ ↦ ⟨D.val, (heq D.val).2 ⟨D.prop, hD⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact TauCeti.PerfectMatching.card_isNoncrossingMatching_eq_catalan (Fintype.card_fin (2 * m))

/-- **Definition 7 (`b_k(n)`, non-orientable ribbon graphs)**: perfect matchings `τ₁` on
`Fin n × Bool` commuting with `tau0 n` such that `tau0 n * τ₁` is a perfect matching, at least
one positive label maps to a positive label, and `orbitCount (tau2 n * τ₁) + 2 * k = n + 2`. -/
@[expose] def nonorientableRibbonGraphs (k n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {τ₁ : Equiv.Perm (Fin n × Bool) | TauCeti.IsPerfectMatching τ₁ ∧
    tau0 n * τ₁ = τ₁ * tau0 n ∧ TauCeti.IsPerfectMatching (tau0 n * τ₁) ∧
    (∃ a : Fin n, (τ₁ (a, true)).2 = true) ∧
    TauCeti.orbitCount (tau2 n * τ₁) + 2 * k = n + 2}

/-- Membership characterization for `nonorientableRibbonGraphs`. -/
@[simp, grind =] theorem mem_nonorientableRibbonGraphs_iff {k n : ℕ}
    {τ₁ : Equiv.Perm (Fin n × Bool)} :
    τ₁ ∈ nonorientableRibbonGraphs k n ↔
      TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
        TauCeti.IsPerfectMatching (tau0 n * τ₁) ∧ (∃ a : Fin n, (τ₁ (a, true)).2 = true) ∧
        TauCeti.orbitCount (tau2 n * τ₁) + 2 * k = n + 2 := Iff.rfl

/-- Decidability of membership in `nonorientableRibbonGraphs k n`. -/
instance instDecidablePredMemNonorientableRibbonGraphs (k n : ℕ) :
    DecidablePred (· ∈ nonorientableRibbonGraphs k n) := fun τ₁ ↦
  decidable_of_iff (TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
      TauCeti.IsPerfectMatching (tau0 n * τ₁) ∧ (∃ a : Fin n, (τ₁ (a, true)).2 = true) ∧
      computedOrbitCount (tau2 n * τ₁) + 2 * k = n + 2)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Subtraction form of membership in `nonorientableRibbonGraphs` when `2 * k ≤ n + 2`. -/
theorem mem_nonorientableRibbonGraphs_iff_sub {k n : ℕ} (hk : 2 * k ≤ n + 2)
    {τ₁ : Equiv.Perm (Fin n × Bool)} :
    τ₁ ∈ nonorientableRibbonGraphs k n ↔
      TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
        TauCeti.IsPerfectMatching (tau0 n * τ₁) ∧ (∃ a : Fin n, (τ₁ (a, true)).2 = true) ∧
        TauCeti.orbitCount (tau2 n * τ₁) = n + 2 - 2 * k := by
  rw [mem_nonorientableRibbonGraphs_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private def partnerHalfEdge {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool)) (i : Fin n) : Fin n :=
  (τ₁ (i, true)).1

private theorem fst_tau1_eq_partnerHalfEdge {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hcomm : tau0 n * τ₁ = τ₁ * tau0 n) (x : Fin n × Bool) :
    (τ₁ x).1 = partnerHalfEdge τ₁ x.1 := by
  rcases x with ⟨i, (_ | _)⟩
  · have h := congrArg Prod.fst (DFunLike.congr_fun hcomm (i, true))
    simpa [Equiv.Perm.mul_apply, partnerHalfEdge] using h.symm
  · rfl

private theorem partnerHalfEdge_involutive {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n) :
    Function.Involutive (partnerHalfEdge τ₁) := fun i ↦ by
  have h : (τ₁ (τ₁ (i, true))).1 = i := by simp [hτ₁.apply_apply]
  rwa [fst_tau1_eq_partnerHalfEdge hcomm] at h

private theorem partnerHalfEdge_ne {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : TauCeti.IsPerfectMatching τ₁) (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁))
    (i : Fin n) : partnerHalfEdge τ₁ i ≠ i := fun hi ↦ by
  rcases hx : τ₁ (i, true) with ⟨j, (_ | _)⟩
  · have hj : j = i := by simpa [partnerHalfEdge, hx] using hi
    rw [hj] at hx; exact hprod.apply_ne (i, true) (by simp [Equiv.Perm.mul_apply, hx])
  · have hj : j = i := by simpa [partnerHalfEdge, hx] using hi
    rw [hj] at hx; exact hτ₁.apply_ne (i, true) hx

/-- Any perfect matching `τ₁` on `Fin n × Bool` commuting with `tau0 n` such that `tau0 n * τ₁`
is fixed-point-free forces `Even n`. -/
theorem even_of_comm_tau0_isPerfectMatching {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) : Even n := by
  have hmatch : Nonempty (TauCeti.PerfectMatching (Fin n)) :=
    ⟨TauCeti.PerfectMatching.ofInvolutive (partnerHalfEdge_involutive hτ₁ hcomm)
      (partnerHalfEdge_ne hτ₁ hprod)⟩
  simpa using TauCeti.even_card_of_nonempty_perfectMatching (Fin n) hmatch

/-- Every non-orientable ribbon graph `τ₁ ∈ nonorientableRibbonGraphs k n` satisfies `0 < n` and
`Even n`. -/
theorem pos_and_even_of_mem_nonorientableRibbonGraphs {k n : ℕ}
    {τ₁ : Equiv.Perm (Fin n × Bool)} (hτ₁ : τ₁ ∈ nonorientableRibbonGraphs k n) :
    0 < n ∧ Even n := by
  obtain ⟨hpm, hcomm, hprod, ⟨a, _⟩, _⟩ := (mem_nonorientableRibbonGraphs_iff).1 hτ₁
  exact ⟨a.pos, even_of_comm_tau0_isPerfectMatching hpm hcomm hprod⟩

/-- Every `τ₁ ∈ nonorientableRibbonGraphs k n` defines a combinatorial map
`(tau0 n, τ₁, tau2 n)`. -/
theorem isCombinatorialMap_of_mem_nonorientableRibbonGraphs {k n : ℕ}
    {τ₁ : Equiv.Perm (Fin n × Bool)} (hτ₁ : τ₁ ∈ nonorientableRibbonGraphs k n) :
    IsCombinatorialMap (tau0 n) τ₁ (tau2 n) := by
  have ⟨hpos, heven⟩ := pos_and_even_of_mem_nonorientableRibbonGraphs hτ₁
  obtain ⟨hpm, hcomm, hprod, _, _⟩ := (mem_nonorientableRibbonGraphs_iff).1 hτ₁
  exact (isCombinatorialMap_of_tau1 hpos heven hpm hcomm hprod).1

end CanonicalMapsAndDefinition7

/-! ### Lemma 1: Ribbon Graphs and Cellular Surfaces (`TauCeti.SurfaceModel`) -/

section Lemma1

private theorem orbitCount_subtype_add {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (P : α → Prop) (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.orbitCount (σ.subtypePerm hP) +
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x)) =
      TauCeti.orbitCount σ := by
  classical
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ α := Equiv.sumCompl P
  have hσe : e.permCongr (Equiv.Perm.sumCongr (σ.subtypePerm hP)
      (σ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hP x))) = σ := by
    ext x; by_cases hx : P x <;> simp [e, Equiv.permCongr_apply, hx]
  rw [← Equiv.Perm.orbitCount_sumCongr, ← Equiv.orbitCount_permCongr e, hσe]

/-- A permutation `τ₁` on `Fin n × Bool` defines a locally orientable one-vertex ribbon graph when
`0 < n`, `n` is even, `τ₁` is a perfect matching commuting with `tau0 n`, and `tau0 n * τ₁` is a
perfect matching. -/
@[expose] def IsLocallyOrientableRibbonGraph {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool)) : Prop :=
  0 < n ∧ Even n ∧ TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
    TauCeti.IsPerfectMatching (tau0 n * τ₁)

/-- Definitional equality for `IsLocallyOrientableRibbonGraph`. -/
theorem isLocallyOrientableRibbonGraph_def {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool)) :
    IsLocallyOrientableRibbonGraph τ₁ =
      (0 < n ∧ Even n ∧ TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
        TauCeti.IsPerfectMatching (tau0 n * τ₁)) := rfl

/-- Characterization of `IsLocallyOrientableRibbonGraph`. -/
@[simp, grind =] theorem isLocallyOrientableRibbonGraph_iff {n : ℕ}
    (τ₁ : Equiv.Perm (Fin n × Bool)) :
    IsLocallyOrientableRibbonGraph τ₁ ↔
      0 < n ∧ Even n ∧ TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
        TauCeti.IsPerfectMatching (tau0 n * τ₁) := Iff.rfl

/-- Locally orientable one-vertex ribbon graphs on `n` half-edges. -/
abbrev LocallyOrientableRibbonGraph (n : ℕ) : Type :=
  {τ₁ : Equiv.Perm (Fin n × Bool) // IsLocallyOrientableRibbonGraph τ₁}

/-- Constructor for `IsLocallyOrientableRibbonGraph` deriving `Even n` automatically. -/
theorem isLocallyOrientableRibbonGraph_of_comm {n : ℕ} (hn : 0 < n)
    {τ₁ : Equiv.Perm (Fin n × Bool)} (hτ₁ : TauCeti.IsPerfectMatching τ₁)
    (hcomm : tau0 n * τ₁ = τ₁ * tau0 n) (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) :
    IsLocallyOrientableRibbonGraph τ₁ :=
  ⟨hn, even_of_comm_tau0_isPerfectMatching hτ₁ hcomm hprod, hτ₁, hcomm, hprod⟩

/-- Every `τ₁ ∈ nonorientableRibbonGraphs k n` satisfies `IsLocallyOrientableRibbonGraph τ₁`. -/
theorem isLocallyOrientableRibbonGraph_of_mem_nonorientable {k n : ℕ}
    {τ₁ : Equiv.Perm (Fin n × Bool)} (hτ₁ : τ₁ ∈ nonorientableRibbonGraphs k n) :
    IsLocallyOrientableRibbonGraph τ₁ := by
  have ⟨hpos, heven⟩ := pos_and_even_of_mem_nonorientableRibbonGraphs hτ₁
  obtain ⟨hpm, hcomm, hprod, _, _⟩ := (mem_nonorientableRibbonGraphs_iff).1 hτ₁
  exact ⟨hpos, heven, hpm, hcomm, hprod⟩

/-- Embedding a permutation `π` of `Fin n` into `Equiv.Perm (Fin n × Bool)` as an untwisted
ribbon pairing sending `(i, b) ↦ (π i, !b)`. -/
@[expose] def embedOrientable {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Bool) where
  toFun p := (π p.1, !p.2)
  invFun p := (π⁻¹ p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Definitional formula for `embedOrientable`. -/
theorem embedOrientable_def {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Bool) :
    embedOrientable π p = (π p.1, !p.2) := rfl

/-- Evaluation of `embedOrientable π`. -/
@[simp, grind =] theorem embedOrientable_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Bool) :
    embedOrientable π p = (π p.1, !p.2) := rfl

/-- Inverse of `embedOrientable π`. -/
@[simp, grind =] theorem embedOrientable_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (embedOrientable π).symm = embedOrientable π⁻¹ := rfl

/-- Group inverse of `embedOrientable π`. -/
@[simp, grind =] theorem embedOrientable_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (embedOrientable π)⁻¹ = embedOrientable π⁻¹ := rfl

/-- `tau0 n * embedOrientable π` acts on `Fin n × Bool` by `π` on the first coordinate. -/
@[simp] theorem tau0_mul_embedOrientable_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Bool) :
    (tau0 n * embedOrientable π) p = (π p.1, p.2) := by simp [Equiv.Perm.mul_apply]

/-- `embedOrientable π` always commutes with `tau0 n`. -/
theorem tau0_comm_embedOrientable {n : ℕ} (π : Equiv.Perm (Fin n)) :
    tau0 n * embedOrientable π = embedOrientable π * tau0 n := by
  ext ⟨i, (_ | _)⟩ <;> simp [Equiv.Perm.mul_apply]

/-- `embedOrientable π` is a perfect matching iff `π` is involutive. -/
theorem isPerfectMatching_embedOrientable_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    TauCeti.IsPerfectMatching (embedOrientable π) ↔ Function.Involutive π := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun ⟨hinv, _⟩ i ↦ by simpa using congrArg Prod.fst (hinv (i, true)), fun hinv ↦ ?_⟩
  refine ⟨fun ⟨i, b⟩ ↦ by simp [hinv i], fun ⟨i, b⟩ h ↦ ?_⟩
  have hsnd := congrArg Prod.snd h; cases b <;> simp at hsnd

/-- `tau0 n * embedOrientable π` is a perfect matching iff `π` is a perfect matching. -/
theorem isPerfectMatching_tau0_mul_embedOrientable_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    TauCeti.IsPerfectMatching (tau0 n * embedOrientable π) ↔ TauCeti.IsPerfectMatching π := by
  rw [TauCeti.isPerfectMatching_iff, TauCeti.isPerfectMatching_iff]
  exact ⟨fun ⟨hinv, hne⟩ ↦ ⟨fun i ↦ by simpa using congrArg Prod.fst (hinv (i, true)),
      fun i hi ↦ hne (i, true) (by simp [hi])⟩,
    fun ⟨hinv, hne⟩ ↦ ⟨fun ⟨i, b⟩ ↦ by simp [hinv i],
      fun ⟨i, b⟩ h ↦ hne i (by simpa using congrArg Prod.fst h)⟩⟩

/-- Any perfect matching `π` on nonempty `Fin n` embeds as a locally orientable ribbon graph. -/
theorem isLocallyOrientableRibbonGraph_embedOrientable {n : ℕ} (hn : 0 < n)
    {π : Equiv.Perm (Fin n)} (hπ : TauCeti.IsPerfectMatching π) :
    IsLocallyOrientableRibbonGraph (embedOrientable π) :=
  isLocallyOrientableRibbonGraph_of_comm hn
    ((isPerfectMatching_embedOrientable_iff π).2 hπ.involutive) (tau0_comm_embedOrientable π)
    ((isPerfectMatching_tau0_mul_embedOrientable_iff π).2 hπ)

/-- On `embedOrientable π`, `tau2 n * embedOrientable π` has `2 * orbitCount (π⁻¹ * finRotate n)`
orbits. -/
theorem orbitCount_tau2_mul_embedOrientable {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : TauCeti.IsPerfectMatching π) :
    TauCeti.orbitCount (tau2 n * embedOrientable π) =
      2 * TauCeti.orbitCount (π⁻¹ * finRotate n) := by
  set σ := tau2 n * embedOrientable π
  have hP : ∀ x : Fin n × Bool, (σ x).2 = true ↔ x.2 = true := by
    rintro ⟨i, (_ | _)⟩ <;> simp [σ, Equiv.Perm.mul_apply]
  have hsplit := orbitCount_subtype_add σ (fun x ↦ x.2 = true) hP
  let eT : Fin n ≃ {x : Fin n × Bool // x.2 = true} :=
    ⟨fun i ↦ ⟨(i, true), rfl⟩, fun x ↦ x.1.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩
  let eF : Fin n ≃ {x : Fin n × Bool // ¬ x.2 = true} :=
    ⟨fun i ↦ ⟨(i, false), Bool.false_ne_true⟩, fun x ↦ x.1.1, fun _ ↦ rfl,
      fun ⟨⟨_, b⟩, hb⟩ ↦ by cases b with | false => rfl | true => exact (hb rfl).elim⟩
  have hconjT : eT.symm.permCongr (σ.subtypePerm (p := fun x ↦ x.2 = true) hP) =
      finRotate n * π := by
    ext i; simp [eT, σ, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  have hconjF : eF.symm.permCongr
      (σ.subtypePerm (p := fun x ↦ ¬ x.2 = true) fun x ↦ not_congr (hP x)) =
      (finRotate n)⁻¹ * π := by
    ext i; simp [eF, σ, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  have hinvπ : π⁻¹ = π := inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hπ.apply_apply x])
  have hcT : TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ x.2 = true) hP) =
      TauCeti.orbitCount (π⁻¹ * finRotate n) := by
    rw [← Equiv.orbitCount_permCongr eT.symm, hconjT, hinvπ, TauCeti.orbitCount_mul_comm]
  have hcF : TauCeti.orbitCount
      (σ.subtypePerm (p := fun x ↦ ¬ x.2 = true) fun x ↦ not_congr (hP x)) =
      TauCeti.orbitCount (π⁻¹ * finRotate n) := by
    rw [← Equiv.orbitCount_permCongr eF.symm, hconjF, ← Equiv.Perm.orbitCount_inv, mul_inv_rev,
      inv_inv, hinvπ]
  rw [← hsplit, hcT, hcF]; omega

private theorem mapEdge_mk_eq_iff {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (x y : Fin n × Bool) :
    PairOrbit.mk (tau0 n) τ₁ x = PairOrbit.mk (tau0 n) τ₁ y ↔
      y.1 = x.1 ∨ y.1 = partnerHalfEdge τ₁ x.1 := by
  have hmk_true (z : Fin n × Bool) :
      PairOrbit.mk (tau0 n) τ₁ z = PairOrbit.mk (tau0 n) τ₁ (z.1, true) := by
    rcases z with ⟨i, (_ | _)⟩
    · exact PairOrbit.mk_apply_left (tau0 n) τ₁ (i, true)
    · rfl
  constructor
  · intro h
    let f : Fin n × Bool → Finset (Fin n) := fun z ↦ {z.1, partnerHalfEdge τ₁ z.1}
    have hinv : ∀ g ∈ Subgroup.closure ({tau0 n, τ₁} : Set (Equiv.Perm (Fin n × Bool))),
        ∀ z, f (g z) = f z := fun g hg ↦ by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        intro z; rcases hg with hg | hg
        · rw [hg]; simp [f]
        · rw [hg]; dsimp only [f]
          rw [fst_tau1_eq_partnerHalfEdge hcomm, partnerHalfEdge_involutive hτ₁ hcomm]
          exact Finset.pair_comm _ _
      | one => intro z; rfl
      | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
      | inv g _ ih => intro z; simpa using (ih (g⁻¹ z)).symm
    obtain ⟨⟨g, hg⟩, hgx⟩ := PairOrbit.mk_eq_mk_iff.1 h
    have hfeq : f x = f y := (hgx : g y = x) ▸ hinv g hg y
    have hmem : y.1 ∈ f x := by rw [hfeq]; exact Finset.mem_insert_self _ _
    simpa [f] using hmem
  · rintro (hy | hy)
    · rw [hmk_true x, hmk_true y, hy]
    · have hxt : PairOrbit.mk (tau0 n) τ₁ (τ₁ (x.1, true)) = PairOrbit.mk (tau0 n) τ₁ x := by
        rw [PairOrbit.mk_apply_right]; exact (hmk_true x).symm
      rw [hmk_true y, hy, ← hxt, hmk_true (τ₁ (x.1, true)), fst_tau1_eq_partnerHalfEdge hcomm]

private def edgeRep {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (_hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (e : MapEdge (tau0 n) τ₁) : Fin n :=
  let s := (Finset.univ : Finset (Fin n)).filter fun i ↦ PairOrbit.mk (tau0 n) τ₁ (i, true) = e
  s.min' (by
    obtain ⟨x, hx⟩ := PairOrbit.mk_surjective (tau0 n) τ₁ e
    refine ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rcases x with ⟨i, (_ | _)⟩
    · rw [← hx]; exact (PairOrbit.mk_apply_left (tau0 n) τ₁ (i, true)).symm
    · exact hx)

private theorem mapEdge_mk_edgeRep {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (e : MapEdge (tau0 n) τ₁) :
    PairOrbit.mk (tau0 n) τ₁ (edgeRep hτ₁ e, true) = e := by
  let s := (Finset.univ : Finset (Fin n)).filter fun i ↦ PairOrbit.mk (tau0 n) τ₁ (i, true) = e
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := PairOrbit.mk_surjective (tau0 n) τ₁ e
    refine ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rcases x with ⟨i, (_ | _)⟩
    · rw [← hx]; exact (PairOrbit.mk_apply_left (tau0 n) τ₁ (i, true)).symm
    · exact hx
  exact (Finset.mem_filter.1 (Finset.min'_mem s hs)).2

private def ribbonDart {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (i : Fin n) :
    (SerreGraph.rose (MapEdge (tau0 n) τ₁)).E :=
  let e := PairOrbit.mk (tau0 n) τ₁ (i, true); (e, decide (i = edgeRep hτ₁ e))

private theorem ribbonDart_bijective {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) : Function.Bijective (ribbonDart hτ₁) := by
  have hpair_eq := mapEdge_mk_eq_iff hτ₁.2.2.1 hτ₁.2.2.2.1
  have hpart := partnerHalfEdge_ne hτ₁.2.2.1 hτ₁.2.2.2.2
  refine ⟨fun i₁ i₂ h ↦ ?_, fun ⟨e, b⟩ ↦ ?_⟩
  · have he : PairOrbit.mk (tau0 n) τ₁ (i₁, true) = PairOrbit.mk (tau0 n) τ₁ (i₂, true) :=
      congrArg Prod.fst h
    have hb := congrArg Prod.snd h; set e₁ := PairOrbit.mk (tau0 n) τ₁ (i₁, true)
    have h1 := (hpair_eq (edgeRep hτ₁ e₁, true) (i₁, true)).1 (mapEdge_mk_edgeRep hτ₁ e₁)
    have h2 := (hpair_eq (edgeRep hτ₁ e₁, true) (i₂, true)).1 ((mapEdge_mk_edgeRep hτ₁ e₁).trans he)
    change decide (i₁ = edgeRep hτ₁ e₁) = decide (i₂ = edgeRep hτ₁ (PairOrbit.mk (tau0 n) τ₁
      (i₂, true))) at hb
    rw [← he] at hb
    by_cases hi₁ : i₁ = edgeRep hτ₁ e₁
    · have hi₂ : i₂ = edgeRep hτ₁ e₁ := by by_contra hne; simp [hi₁, hne] at hb
      exact hi₁.trans hi₂.symm
    · have hi₂ : i₂ ≠ edgeRep hτ₁ e₁ := fun heq ↦ by rw [heq] at hb; simp [hi₁] at hb
      exact (h1.resolve_left hi₁).trans (h2.resolve_left hi₂).symm
  · cases b
    · refine ⟨partnerHalfEdge τ₁ (edgeRep hτ₁ e), ?_⟩
      have hme : PairOrbit.mk (tau0 n) τ₁ (partnerHalfEdge τ₁ (edgeRep hτ₁ e), true) = e := by
        have h1 : PairOrbit.mk (tau0 n) τ₁ (partnerHalfEdge τ₁ (edgeRep hτ₁ e), true) =
            PairOrbit.mk (tau0 n) τ₁ (edgeRep hτ₁ e, true) :=
          ((hpair_eq (edgeRep hτ₁ e, true) (partnerHalfEdge τ₁ (edgeRep hτ₁ e), true)).2
            (Or.inr rfl)).symm
        exact h1.trans (mapEdge_mk_edgeRep hτ₁ e)
      have hne : partnerHalfEdge τ₁ (edgeRep hτ₁ e) ≠ edgeRep hτ₁ e := hpart _
      simp [ribbonDart, hme, hne]; rfl
    · refine ⟨edgeRep hτ₁ e, ?_⟩
      simp [ribbonDart, mapEdge_mk_edgeRep hτ₁ e]; rfl

private theorem ribbonDart_partner {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (i : Fin n) :
    ribbonDart hτ₁ (partnerHalfEdge τ₁ i) =
      (SerreGraph.rose (MapEdge (tau0 n) τ₁)).rev (ribbonDart hτ₁ i) := by
  have hpair_eq := mapEdge_mk_eq_iff hτ₁.2.2.1 hτ₁.2.2.2.1
  have hpart := partnerHalfEdge_ne hτ₁.2.2.1 hτ₁.2.2.2.2
  have hinv := partnerHalfEdge_involutive hτ₁.2.2.1 hτ₁.2.2.2.1
  set e := PairOrbit.mk (tau0 n) τ₁ (i, true)
  have he : PairOrbit.mk (tau0 n) τ₁ (partnerHalfEdge τ₁ i, true) = e :=
    ((hpair_eq (i, true) (partnerHalfEdge τ₁ i, true)).2 (Or.inr rfl)).symm
  have hmem := (hpair_eq (edgeRep hτ₁ e, true) (i, true)).1 (mapEdge_mk_edgeRep hτ₁ e)
  simp only [ribbonDart, he, SerreGraph.rose_rev]
  apply congrArg (Prod.mk e)
  rcases hmem with h1 | h1
  · have h1' : i = edgeRep hτ₁ e := h1
    change decide (partnerHalfEdge τ₁ i = edgeRep hτ₁ e) = !decide (i = edgeRep hτ₁ e)
    rw [h1', decide_eq_true rfl, Bool.not_true, decide_eq_false (hpart (edgeRep hτ₁ e))]
  · have h1' : i = partnerHalfEdge τ₁ (edgeRep hτ₁ e) := h1
    change decide (partnerHalfEdge τ₁ i = edgeRep hτ₁ e) = !decide (i = edgeRep hτ₁ e)
    rw [h1', hinv (edgeRep hτ₁ e), decide_eq_true rfl,
      decide_eq_false (hpart (edgeRep hτ₁ e)), Bool.not_false]

private theorem ribbonDart_fst_tau1 {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (x : Fin n × Bool) :
    ribbonDart hτ₁ (τ₁ x).1 = (SerreGraph.rose (MapEdge (tau0 n) τ₁)).rev (ribbonDart hτ₁ x.1) := by
  rw [fst_tau1_eq_partnerHalfEdge hτ₁.2.2.2.1]; exact ribbonDart_partner hτ₁ x.1

private noncomputable def faceRep {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool))
    (f : MapFace τ₁ (tau2 n)) : Fin n × Bool :=
  Quotient.out (PairOrbit.equivQuotient τ₁ (tau2 n) f)

private theorem mapFace_mk_faceRep {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool))
    (f : MapFace τ₁ (tau2 n)) : PairOrbit.mk τ₁ (tau2 n) (faceRep τ₁ f) = f :=
  Quotient.out_eq (PairOrbit.equivQuotient τ₁ (tau2 n) f)

private noncomputable def faceSides {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool))
    (f : MapFace τ₁ (tau2 n)) : ℕ := Function.minimalPeriod (tau2 n * τ₁) (faceRep τ₁ f)

private theorem faceSides_pos {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool))
    (f : MapFace τ₁ (tau2 n)) : 0 < faceSides τ₁ f :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((tau2 n * τ₁).injective.mem_periodicPts _)

private noncomputable def ribbonComplex {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) : TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := SerreGraph.rose (MapEdge (tau0 n) τ₁)
  Face := MapFace τ₁ (tau2 n)
  sides := faceSides τ₁
  sides_pos := faceSides_pos τ₁
  side f k := ribbonDart hτ₁ (((tau2 n * τ₁) ^ (k : ℕ)) (faceRep τ₁ f)).1
  tgt_side _ _ := rfl

private noncomputable def cornerQuarterEdge {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (c : (ribbonComplex hτ₁).Corner) : Fin n × Bool :=
  ((tau2 n * τ₁) ^ (c.2 : ℕ)) (faceRep τ₁ c.1)

private theorem mapFace_mk_pow_tau2_mul_tau1 {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool))
    (k : ℕ) (x : Fin n × Bool) :
    PairOrbit.mk τ₁ (tau2 n) (((tau2 n * τ₁) ^ k) x) = PairOrbit.mk τ₁ (tau2 n) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      PairOrbit.mk_apply_right, PairOrbit.mk_apply_left, ih]

private theorem cornerQuarterEdge_injective {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) : Function.Injective (cornerQuarterEdge hτ₁) := by
  rintro ⟨(f₁ : MapFace τ₁ (tau2 n)), i₁⟩ ⟨(f₂ : MapFace τ₁ (tau2 n)), i₂⟩ h
  dsimp only [cornerQuarterEdge] at h
  have hf : f₁ = f₂ := by
    have hmk := congrArg (PairOrbit.mk τ₁ (tau2 n)) h
    rwa [mapFace_mk_pow_tau2_mul_tau1, mapFace_mk_pow_tau2_mul_tau1,
      mapFace_mk_faceRep, mapFace_mk_faceRep] at hmk
  subst hf
  have hcoe : (tau2 n * τ₁ : Equiv.Perm (Fin n × Bool))^[i₁] (faceRep τ₁ f₁) =
      (tau2 n * τ₁ : Equiv.Perm (Fin n × Bool))^[i₂] (faceRep τ₁ f₁) := by
    simpa [Equiv.Perm.coe_pow] using h
  exact Sigma.ext rfl (heq_of_eq (Fin.ext
    ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i₁.isLt i₂.isLt).1 hcoe)))

private theorem mem_range_cornerQuarterEdge_iff {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (x : Fin n × Bool) :
    x ∈ Set.range (cornerQuarterEdge hτ₁) ↔
      (tau2 n * τ₁).SameCycle (faceRep τ₁ (PairOrbit.mk τ₁ (tau2 n) x)) x := by
  constructor
  · rintro ⟨⟨(f : MapFace τ₁ (tau2 n)), k⟩, rfl⟩
    have hf : PairOrbit.mk τ₁ (tau2 n) (cornerQuarterEdge hτ₁ ⟨f, k⟩) = f := by
      change PairOrbit.mk τ₁ (tau2 n) (((tau2 n * τ₁) ^ (k : ℕ)) (faceRep τ₁ f)) = f
      rw [mapFace_mk_pow_tau2_mul_tau1, mapFace_mk_faceRep]
    rw [hf]; exact ⟨(k : ℤ), by simp [cornerQuarterEdge]⟩
  · intro hsc; obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq; set f := PairOrbit.mk τ₁ (tau2 n) x
    refine ⟨⟨f, ⟨k % faceSides τ₁ f, Nat.mod_lt k (faceSides_pos τ₁ f)⟩⟩, ?_⟩
    dsimp only [cornerQuarterEdge, faceSides]
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hk]

private theorem mem_range_cornerQuarterEdge_xor_tau1 {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (x : Fin n × Bool) :
    x ∈ Set.range (cornerQuarterEdge hτ₁) ↔ τ₁ x ∉ Set.range (cornerQuarterEdge hτ₁) := by
  set f := PairOrbit.mk τ₁ (tau2 n) x
  have hrep : PairOrbit.mk τ₁ (tau2 n) (faceRep τ₁ f) = PairOrbit.mk τ₁ (tau2 n) x :=
    mapFace_mk_faceRep τ₁ f
  rw [PairOrbit.mk_eq_mk_iff_eqvGen hτ₁.2.2.1.involutive (tau2_involutive n)] at hrep
  have hor := ((tau2_involutive n).eqvGen_iff_sameCycle hτ₁.2.2.1.involutive).1 hrep
  have hrev : (tau2 n * τ₁).SameCycle (τ₁ (faceRep τ₁ f)) x ↔
      (tau2 n * τ₁).SameCycle (faceRep τ₁ f) (τ₁ x) := by
    have h := (tau2_involutive n).sameCycle_apply_apply_iff hτ₁.2.2.1.involutive
      (x := faceRep τ₁ f) (y := τ₁ x)
    rwa [hτ₁.2.2.1.apply_apply x] at h
  rw [hrev] at hor
  rw [mem_range_cornerQuarterEdge_iff hτ₁ x, mem_range_cornerQuarterEdge_iff hτ₁ (τ₁ x),
    PairOrbit.mk_apply_left]
  exact ⟨fun hx hτx ↦ (isPerfectMatching_tau2 n).not_sameCycle_self_apply hτ₁.2.2.1 x
      (hx.symm.trans hτx), fun hnot ↦ hor.resolve_right hnot⟩

private theorem mem_range_cornerQuarterEdge_xor_tau2 {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (x : Fin n × Bool) :
    x ∈ Set.range (cornerQuarterEdge hτ₁) ↔ tau2 n x ∉ Set.range (cornerQuarterEdge hτ₁) := by
  have hsc : (tau2 n * τ₁).SameCycle (τ₁ x) (tau2 n x) :=
    ⟨1, by simp [Equiv.Perm.mul_apply, hτ₁.2.2.1.apply_apply]⟩
  have hiff : tau2 n x ∈ Set.range (cornerQuarterEdge hτ₁) ↔
      τ₁ x ∈ Set.range (cornerQuarterEdge hτ₁) := by
    rw [mem_range_cornerQuarterEdge_iff, mem_range_cornerQuarterEdge_iff,
      show PairOrbit.mk τ₁ (tau2 n) (tau2 n x) = PairOrbit.mk τ₁ (tau2 n) (τ₁ x) from by simp]
    exact ⟨fun h ↦ h.trans hsc.symm, fun h ↦ h.trans hsc⟩
  rw [hiff]; exact mem_range_cornerQuarterEdge_xor_tau1 hτ₁ x

private theorem val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · have hl : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hl, finRotate_last]; simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]; simp; omega

private theorem cornerQuarterEdge_next {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (c : (ribbonComplex hτ₁).Corner) :
    cornerQuarterEdge hτ₁ ((ribbonComplex hτ₁).nextCorner c) =
      (tau2 n * τ₁) (cornerQuarterEdge hτ₁ c) := by
  rcases c with ⟨(f : MapFace τ₁ (tau2 n)), (i : Fin (faceSides τ₁ f))⟩
  rw [(ribbonComplex hτ₁).nextCorner_def]
  dsimp only [ribbonComplex]
  change (⇑(tau2 n * τ₁))^[((finRotate (faceSides τ₁ f) i : ℕ))] (faceRep τ₁ f) =
    (tau2 n * τ₁) ((⇑(tau2 n * τ₁))^[i.1] (faceRep τ₁ f))
  rw [val_finRotate_eq_ite]
  split_ifs with h
  · rw [Function.iterate_zero_apply,
      ← Function.iterate_succ_apply' (⇑(tau2 n * τ₁)) i.1 (faceRep τ₁ f), Nat.succ_eq_add_one, h]
    exact (Function.isPeriodicPt_minimalPeriod (tau2 n * τ₁) (faceRep τ₁ f)).eq.symm
  · exact Function.iterate_succ_apply' _ _ _

private theorem cornerQuarterEdge_prev {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (c : (ribbonComplex hτ₁).Corner) :
    cornerQuarterEdge hτ₁ ((ribbonComplex hτ₁).prevCorner c) =
      τ₁ (tau2 n (cornerQuarterEdge hτ₁ c)) := by
  have hnext := cornerQuarterEdge_next hτ₁ ((ribbonComplex hτ₁).prevCorner c)
  rw [(ribbonComplex hτ₁).nextCorner_prevCorner] at hnext
  have h1 := congrArg (τ₁ * tau2 n) hnext
  have hinv : (τ₁ * tau2 n) * (tau2 n * τ₁) = 1 := by
    calc (τ₁ * tau2 n) * (tau2 n * τ₁) = τ₁ * (tau2 n * tau2 n) * τ₁ := by group
      _ = τ₁ * τ₁ := by rw [tau2_mul_self, mul_one]
      _ = 1 := Equiv.ext hτ₁.2.2.1.apply_apply
  have hleft :
      (τ₁ * tau2 n) ((tau2 n * τ₁) (cornerQuarterEdge hτ₁ ((ribbonComplex hτ₁).prevCorner c))) =
      cornerQuarterEdge hτ₁ ((ribbonComplex hτ₁).prevCorner c) := by
    rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
  rw [hleft, Equiv.Perm.mul_apply] at h1; exact h1.symm

private theorem ribbonComplex_outgoing {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (c : (ribbonComplex hτ₁).Corner) :
    (ribbonComplex hτ₁).outgoing c = ribbonDart hτ₁ (cornerQuarterEdge hτ₁ c).1 :=
  (ribbonComplex hτ₁).outgoing_def c

private theorem ribbonComplex_rev_incoming {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (c : (ribbonComplex hτ₁).Corner) :
    (ribbonComplex hτ₁).graph.rev ((ribbonComplex hτ₁).incoming c) =
      ribbonDart hτ₁ (tau2 n (cornerQuarterEdge hτ₁ c)).1 := by
  rw [(ribbonComplex hτ₁).incoming_eq_outgoing_prevCorner, ribbonComplex_outgoing,
    cornerQuarterEdge_prev, ribbonDart_fst_tau1 hτ₁]
  exact (ribbonComplex hτ₁).graph.rev_rev _

private theorem ribbonComplex_sideCount_rev_add_sideCount {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (d : (ribbonComplex hτ₁).graph.E) :
    (ribbonComplex hτ₁).sideCount ((ribbonComplex hτ₁).graph.rev d) +
      (ribbonComplex hτ₁).sideCount d = 2 := by
  classical
  let C := ribbonComplex hτ₁
  let dart (j : Fin n) : C.graph.E := ribbonDart hτ₁ j
  have hrev (j : Fin n) : C.graph.rev (dart j) = dart (partnerHalfEdge τ₁ j) := by
    dsimp only [dart, C, ribbonComplex]; exact (ribbonDart_partner hτ₁ j).symm
  obtain ⟨i, hi⟩ := (ribbonDart_bijective hτ₁).2 d
  have hdi : d = dart i := hi.symm
  rw [hdi, hrev i]
  let S_F := Set.range (cornerQuarterEdge hτ₁)
  have hcorner : ∀ (j : Fin n),
      {c : C.Corner // C.outgoing c = dart j} ≃
        {x : Fin n × Bool // x ∈ S_F ∧ x.1 = j} := fun j ↦
    { toFun := fun ⟨c, hc⟩ ↦ ⟨cornerQuarterEdge hτ₁ c, ⟨c, rfl⟩,
        (ribbonDart_bijective hτ₁).1 (by rw [← ribbonComplex_outgoing, hc])⟩
      invFun := fun ⟨_, hxS, hxj⟩ ↦ ⟨Classical.choose hxS, by
        change (ribbonComplex hτ₁).outgoing (Classical.choose hxS) = ribbonDart hτ₁ j
        rw [ribbonComplex_outgoing, Classical.choose_spec hxS, hxj]⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (cornerQuarterEdge_injective hτ₁
        (Classical.choose_spec (⟨c, rfl⟩ : cornerQuarterEdge hτ₁ c ∈ S_F)))
      right_inv := fun ⟨_, hxS, _⟩ ↦ Subtype.ext (Classical.choose_spec hxS) }
  have h1 : C.sideCount (dart (partnerHalfEdge τ₁ i)) =
      Nat.card {x : Fin n × Bool // x ∈ S_F ∧ x.1 = partnerHalfEdge τ₁ i} := by
    rw [C.sideCount_def]; exact Nat.card_congr (hcorner _)
  have h2 : C.sideCount (dart i) = Nat.card {x : Fin n × Bool // x ∈ S_F ∧ x.1 = i} := by
    rw [C.sideCount_def]; exact Nat.card_congr (hcorner _)
  have hsum : {x : Fin n × Bool // x ∈ S_F ∧ x.1 = partnerHalfEdge τ₁ i} ⊕
      {x : Fin n × Bool // x ∈ S_F ∧ x.1 = i} ≃ Bool :=
    { toFun := Sum.elim (fun x ↦ (τ₁ x.1).2) (fun x ↦ x.1.2)
      invFun := fun b ↦
        if hb : (i, b) ∈ S_F then .inr ⟨(i, b), hb, rfl⟩
        else .inl ⟨τ₁ (i, b), (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ (τ₁ (i, b))).2
          (by rwa [hτ₁.2.2.1.apply_apply]), fst_tau1_eq_partnerHalfEdge hτ₁.2.2.2.1 (i, b)⟩
      left_inv := by
        rintro (⟨⟨j, b⟩, hxS, hjp⟩ | ⟨⟨j, b⟩, hxS, hji⟩)
        · have hτx : (τ₁ (j, b)).1 = i := by
            rw [fst_tau1_eq_partnerHalfEdge hτ₁.2.2.2.1, hjp,
              partnerHalfEdge_involutive hτ₁.2.2.1 hτ₁.2.2.2.1]
          have hmk : (i, (τ₁ (j, b)).2) = τ₁ (j, b) := Prod.ext hτx.symm rfl
          have hnot : (i, (τ₁ (j, b)).2) ∉ S_F := by
            rw [hmk]; exact (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ (j, b)).1 hxS
          change (if hb : (i, (τ₁ (j, b)).2) ∈ S_F then _ else _) = _
          rw [dite_eq_right hnot]; apply congrArg Sum.inl; apply Subtype.ext
          simp [hmk, hτ₁.2.2.1.apply_apply]
        · subst hji; change (if hb : (j, b) ∈ S_F then _ else _) = _
          rw [dite_eq_left hxS]; rfl
      right_inv := fun b ↦ by by_cases hb : (i, b) ∈ S_F <;> simp [hb, hτ₁.2.2.1.apply_apply] }
  rw [h1, h2, ← Nat.card_sum, Nat.card_congr hsum, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem ribbonComplex_hasSurfaceLink {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (v : (ribbonComplex hτ₁).graph.V) :
    (ribbonComplex hτ₁).HasSurfaceLink v := by
  let C := ribbonComplex hτ₁
  let _ : Finite C.Face := inferInstanceAs (Finite (MapFace τ₁ (tau2 n)))
  let _ : Finite C.Corner := inferInstance
  have hdeg : ∀ d : C.graph.E, C.linkDegree d = 2 := fun d ↦ by
    rw [C.linkDegree_eq_sideCount_rev_add_sideCount]
    exact ribbonComplex_sideCount_rev_add_sideCount hτ₁ d
  have hstep : ∀ a : Fin n, Nonempty ((C.vertexLink PUnit.unit).Path
      ⟨ribbonDart hτ₁ a, rfl⟩ ⟨ribbonDart hτ₁ (finRotate n a), rfl⟩) := fun a ↦ by
    by_cases ha : (a, false) ∈ Set.range (cornerQuarterEdge hτ₁)
    · obtain ⟨c, hc⟩ := ha
      have hinc : ribbonDart hτ₁ (finRotate n a) = C.graph.rev (C.incoming c) := by
        have h := ribbonComplex_rev_incoming hτ₁ c; rw [hc, tau2_apply_false] at h; exact h.symm
      have hout : ribbonDart hτ₁ a = C.outgoing c := by rw [ribbonComplex_outgoing, hc]
      exact C.nonempty_vertexLink_path ⟨c, rfl⟩ hout hinc
    · have ha' : (finRotate n a, true) ∈ Set.range (cornerQuarterEdge hτ₁) := by
        have h := (mem_range_cornerQuarterEdge_xor_tau2 hτ₁ (a, false)).not_left.1 ha
        simpa [tau2_apply_false] using h
      obtain ⟨c, hc⟩ := ha'
      have hinc : ribbonDart hτ₁ a = C.graph.rev (C.incoming c) := by
        have h := ribbonComplex_rev_incoming hτ₁ c
        rw [hc, tau2_apply_true, Equiv.symm_apply_apply] at h; exact h.symm
      have hout : ribbonDart hτ₁ (finRotate n a) = C.outgoing c := by
        rw [ribbonComplex_outgoing, hc]
      have hp : Nonempty ((C.vertexLink PUnit.unit).Path
          ⟨ribbonDart hτ₁ (finRotate n a), rfl⟩ ⟨ribbonDart hτ₁ a, rfl⟩) :=
        C.nonempty_vertexLink_path ⟨c, rfl⟩ hout hinc
      exact ⟨hp.some.reverse⟩
  have hpow : ∀ (k : ℕ) (a : Fin n), Nonempty ((C.vertexLink PUnit.unit).Path
      ⟨ribbonDart hτ₁ a, rfl⟩ ⟨ribbonDart hτ₁ (((finRotate n) ^ k) a), rfl⟩) := fun k ↦ by
    induction k with
    | zero => intro a; exact ⟨.nil⟩
    | succ k ih =>
      intro a; obtain ⟨p⟩ := ih a; obtain ⟨q⟩ := hstep (((finRotate n) ^ k) a)
      exact ⟨p.comp (by simpa [pow_succ', Equiv.Perm.mul_apply] using q)⟩
  let i0 : Fin n := ⟨0, hτ₁.1⟩
  have hconn : (C.vertexLink PUnit.unit).Connected := by
    rw [(C.vertexLink PUnit.unit).connected_iff]
    refine ⟨⟨⟨ribbonDart hτ₁ i0, rfl⟩⟩,
      SerreGraph.preconnected_of_forall_nonempty_path _ ⟨ribbonDart hτ₁ i0, rfl⟩ fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := (ribbonDart_bijective hτ₁).2 b.1
    have hrot : (finRotate n).SameCycle i0 a := TauCeti.orbitCount_le_one_iff.1
      (by rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega) i0 a
    obtain ⟨k, hk⟩ := hrot.exists_nat_pow_eq; obtain ⟨p⟩ := hpow k i0
    have hbeq : b = ⟨ribbonDart hτ₁ (((finRotate n) ^ k) i0), rfl⟩ := Subtype.ext (by rw [hk, ha])
    exact hbeq ▸ ⟨p⟩
  cases v
  have _ : Finite (C.vertexLink PUnit.unit).E :=
    inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = PUnit.unit} × Bool))
  exact (C.hasSurfaceLink_iff PUnit.unit).2 ⟨inferInstance, hconn, .inl fun e _ ↦ hdeg e⟩

/-- **Lemma 1 (Cellular surface model of a ribbon graph)**: the closed `TauCeti.SurfaceModel`
associated to a locally orientable one-vertex ribbon graph `τ₁` on `Fin n × Bool`. -/
noncomputable def ribbonSurfaceModel {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) : TauCeti.SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := ribbonComplex hτ₁
  finite_face := inferInstanceAs (Finite (MapFace τ₁ (tau2 n)))
  connected := SerreGraph.rose_connected (MapEdge (tau0 n) τ₁)
  hasSurfaceLink := ribbonComplex_hasSurfaceLink hτ₁

/-- **Lemma 1 (Closedness)**: `ribbonSurfaceModel hτ₁` is a closed polygonal surface model. -/
theorem isClosed_ribbonSurfaceModel {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) : (ribbonSurfaceModel hτ₁).IsClosed :=
  TauCeti.SurfaceModel.isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two.2
    fun d ↦ ribbonComplex_sideCount_rev_add_sideCount hτ₁ d

/-- Face count of `ribbonSurfaceModel hτ₁`: `2 * |Face| = orbitCount (tau2 n * τ₁)`. -/
theorem two_mul_natCard_face_ribbonSurfaceModel {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) :
    2 * Nat.card (ribbonSurfaceModel hτ₁).Face = TauCeti.orbitCount (tau2 n * τ₁) := by
  dsimp only [ribbonSurfaceModel, ribbonComplex]; rw [Nat.card_eq_fintype_card]
  exact PairOrbit.two_mul_card_of_isPerfectMatching hτ₁.2.2.1 (isPerfectMatching_tau2 n)

/-- Twice the Euler characteristic of `ribbonSurfaceModel hτ₁` is
`2 - n + orbitCount (tau2 n * τ₁)`. -/
theorem two_mul_eulerChar_ribbonSurfaceModel {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) :
    2 * (ribbonSurfaceModel hτ₁).eulerChar = 2 - (n : ℤ) + TauCeti.orbitCount (tau2 n * τ₁) := by
  rw [(ribbonSurfaceModel hτ₁).eulerChar_def]
  have hV : Nat.card (ribbonSurfaceModel hτ₁).graph.V = 1 := by
    dsimp only [ribbonSurfaceModel, ribbonComplex]; exact Nat.card_unique
  have hE : 2 * Nat.card (ribbonSurfaceModel hτ₁).graph.GeomEdge = n := by
    dsimp only [ribbonSurfaceModel, ribbonComplex]
    rw [Nat.card_congr (SerreGraph.roseGeomEdgeEquiv (MapEdge (tau0 n) τ₁)),
      Nat.card_eq_fintype_card]
    exact two_mul_card_mapEdge (isPerfectMatching_tau0 n) hτ₁.2.2.1 hτ₁.2.2.2.1 hτ₁.2.2.2.2
  have hF := two_mul_natCard_face_ribbonSurfaceModel hτ₁; omega

/-- **Lemma 1 (Orientability criterion)**: `ribbonSurfaceModel hτ₁` is orientable if and only if
no ribbon is twisted (`∀ a : Fin n, (τ₁ (a, true)).2 = false`). -/
theorem isOrientable_ribbonSurfaceModel_iff {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) :
    (ribbonSurfaceModel hτ₁).IsOrientable ↔ ∀ a : Fin n, (τ₁ (a, true)).2 = false := by
  classical
  let C := ribbonComplex hτ₁
  have hrev_dart (j : Fin n) :
      C.graph.rev (ribbonDart hτ₁ j) = ribbonDart hτ₁ (partnerHalfEdge τ₁ j) := by
    dsimp only [C, ribbonComplex]; exact (ribbonDart_partner hτ₁ j).symm
  have htoG : ∀ i j : Fin n,
      C.graph.toGeomEdge (ribbonDart hτ₁ i) = C.graph.toGeomEdge (ribbonDart hτ₁ j) ↔
        j = i ∨ j = partnerHalfEdge τ₁ i := fun i j ↦ by
    dsimp only [C, ribbonComplex]
    rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff, ← ribbonDart_partner hτ₁ i]
    exact or_congr ⟨fun h ↦ (ribbonDart_bijective hτ₁).1 h, fun h ↦ congrArg _ h⟩
      ⟨fun h ↦ (ribbonDart_bijective hτ₁).1 h, fun h ↦ congrArg _ h⟩
  constructor
  · intro ho
    obtain ⟨σ, hσ⟩ := (PolygonalComplex.isOrientable_iff C).1 ho
    let S_F := Set.range (cornerQuarterEdge hτ₁)
    have huniq : ∀ x ∈ S_F, ∃! c : C.Corner, cornerQuarterEdge hτ₁ c = x := fun x ⟨c, hc⟩ ↦
      ⟨c, hc, fun c' hc' ↦ cornerQuarterEdge_injective hτ₁ (hc'.trans hc.symm)⟩
    let cOf : ∀ x, x ∈ S_F → C.Corner := fun x hx ↦ (huniq x hx).choose
    have hcOf : ∀ x (hx : x ∈ S_F), cornerQuarterEdge hτ₁ (cOf x hx) = x :=
      fun x hx ↦ (huniq x hx).choose_spec.1
    let cBool : Fin n × Bool → Bool := fun x ↦
      if hx : x ∈ S_F then σ (cOf x hx).1
      else !(σ (cOf (τ₁ x) ((mem_range_cornerQuarterEdge_xor_tau1 hτ₁ (τ₁ x)).2
        (by rwa [hτ₁.2.2.1.apply_apply x]))).1)
    have hcBool_in : ∀ (c : C.Corner), cBool (cornerQuarterEdge hτ₁ c) = σ c.1 := fun c ↦ by
      have hx : cornerQuarterEdge hτ₁ c ∈ S_F := ⟨c, rfl⟩
      calc cBool (cornerQuarterEdge hτ₁ c) = σ (cOf (cornerQuarterEdge hτ₁ c) hx).1 :=
            dite_eq_left hx
        _ = σ c.1 := by rw [cornerQuarterEdge_injective hτ₁ (hcOf _ hx)]
    have hcBool_tau1 : ∀ x, cBool (τ₁ x) = !(cBool x) := fun x ↦ by
      by_cases hx : x ∈ S_F
      · have hτx : τ₁ x ∉ S_F := (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ x).1 hx
        have hτx2 : τ₁ (τ₁ x) ∈ S_F := by rwa [hτ₁.2.2.1.apply_apply x]
        have h1 : cBool (τ₁ x) = !(σ (cOf (τ₁ (τ₁ x)) hτx2).1) := dite_eq_right hτx
        have h2 : cBool x = σ (cOf x hx).1 := dite_eq_left hx
        have hceq : cOf (τ₁ (τ₁ x)) hτx2 = cOf x hx :=
          cornerQuarterEdge_injective hτ₁ (by rw [hcOf _ hτx2, hcOf _ hx, hτ₁.2.2.1.apply_apply x])
        rw [h1, h2, hceq]
      · have hτx : τ₁ x ∈ S_F := (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ x).not_left.1 hx
        have h1 : cBool (τ₁ x) = σ (cOf (τ₁ x) hτx).1 := dite_eq_left hτx
        have h2 : cBool x = !(σ (cOf (τ₁ x) hτx).1) := dite_eq_right hx
        rw [h1, h2, Bool.not_not]
    have hcBool_rho : ∀ x, cBool ((tau2 n * τ₁) x) = cBool x := fun x ↦ by
      by_cases hx : x ∈ S_F
      · obtain ⟨c, rfl⟩ := hx
        have hn1 : cBool (cornerQuarterEdge hτ₁ (C.nextCorner c)) = σ (C.nextCorner c).1 :=
          hcBool_in (C.nextCorner c)
        rw [cornerQuarterEdge_next, C.nextCorner_fst] at hn1
        rw [hn1, hcBool_in]
      · obtain ⟨c, hc⟩ := (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ x).not_left.1 hx
        have h1 := cornerQuarterEdge_prev hτ₁ c
        change cornerQuarterEdge hτ₁ (C.prevCorner c) = τ₁ (tau2 n (cornerQuarterEdge hτ₁ c)) at h1
        rw [hc] at h1
        have hp : cBool (τ₁ ((tau2 n * τ₁) x)) = cBool (τ₁ x) := by
          rw [Equiv.Perm.mul_apply, ← h1, ← hc, hcBool_in (C.prevCorner c), hcBool_in c,
            C.prevCorner_fst]
        rw [hcBool_tau1, hcBool_tau1] at hp; exact Bool.not_inj hp
    have hcBool_tau2 : ∀ x, cBool (tau2 n x) = !(cBool x) := fun x ↦ by
      have h := hcBool_rho (τ₁ x)
      rwa [Equiv.Perm.mul_apply, hτ₁.2.2.1.apply_apply, hcBool_tau1] at h
    have hcBool_tau0 : ∀ x, cBool (tau0 n x) = !(cBool x) := by
      intro ⟨i, b⟩; suffices h : cBool (i, false) = !(cBool (i, true)) by cases b <;> simp [h]
      have hpick : ∀ s : Bool, ∃ c : C.Corner,
          (cornerQuarterEdge hτ₁ c = (i, s) ∨ cornerQuarterEdge hτ₁ c = τ₁ (i, s)) ∧
          C.orientedSide σ c =
            cond (cBool (i, s)) (ribbonDart hτ₁ i) (C.graph.rev (ribbonDart hτ₁ i)) ∧
          C.graph.toGeomEdge (C.outgoing c) = C.graph.toGeomEdge (ribbonDart hτ₁ i) := fun s ↦ by
        by_cases hs : (i, s) ∈ S_F
        · let c := cOf (i, s) hs
          have hσc : σ c.1 = cBool (i, s) := by rw [← hcBool_in c, hcOf _ hs]
          have ho1 : C.outgoing c = ribbonDart hτ₁ i := by rw [ribbonComplex_outgoing, hcOf _ hs]
          refine ⟨c, Or.inl (hcOf _ hs), ?_, by rw [ho1]⟩
          cases hcb : cBool (i, s)
          · rw [C.orientedSide_of_eq_false (hσc.trans hcb), ho1]; rfl
          · rw [C.orientedSide_of_eq_true (hσc.trans hcb), ho1]; rfl
        · have hs' := (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ (i, s)).not_left.1 hs
          let c := cOf (τ₁ (i, s)) hs'
          have hσc : σ c.1 = !(cBool (i, s)) := by rw [← hcBool_in c, hcOf _ hs', hcBool_tau1]
          have ho1 : C.outgoing c = C.graph.rev (ribbonDart hτ₁ i) := by
            rw [ribbonComplex_outgoing, hcOf _ hs', fst_tau1_eq_partnerHalfEdge hτ₁.2.2.2.1,
              hrev_dart]
          have hgeom1 :
              C.graph.toGeomEdge (C.outgoing c) = C.graph.toGeomEdge (ribbonDart hτ₁ i) := by
            rw [ho1]; dsimp only [C, ribbonComplex]; exact SerreGraph.toGeomEdge_rev _ _
          refine ⟨c, Or.inr (hcOf _ hs'), ?_, hgeom1⟩
          cases hcb : cBool (i, s)
          · rw [C.orientedSide_of_eq_true (by simp [hσc, hcb]), ho1]; rfl
          · rw [C.orientedSide_of_eq_false (by simp [hσc, hcb]), ho1]
            dsimp only [C, ribbonComplex]; rw [SerreGraph.rev_rev]; rfl
      obtain ⟨c₁, hx₁, hout₁, hg₁⟩ := hpick true; obtain ⟨c₂, hx₂, hout₂, hg₂⟩ := hpick false
      have hne_c : c₁ ≠ c₂ := fun heq ↦ by
        have hx : cornerQuarterEdge hτ₁ c₁ = cornerQuarterEdge hτ₁ c₂ := congrArg _ heq
        rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
        · have h12 := h1.symm.trans (hx.trans h2); simp at h12
        · apply hτ₁.2.2.2.2.apply_ne (i, false); rw [Equiv.Perm.mul_apply, ← h2, ← hx, h1]; rfl
        · apply hτ₁.2.2.2.2.apply_ne (i, true); rw [Equiv.Perm.mul_apply, ← h1, hx, h2]; rfl
        · have h12 := τ₁.injective (h1.symm.trans (hx.trans h2)); simp at h12
      have hrev := hσ c₁ c₂ hne_c (hg₁.trans hg₂.symm); rw [hout₁, hout₂] at hrev
      have hrev_ne : C.graph.rev (ribbonDart hτ₁ i) ≠ ribbonDart hτ₁ i := by
        dsimp only [C, ribbonComplex]; exact SerreGraph.rev_ne _ _
      cases h1 : cBool (i, true) <;> cases h2 : cBool (i, false)
      · rw [h1, h2] at hrev
        have hc1 : cond false (ribbonDart hτ₁ i) (C.graph.rev (ribbonDart hτ₁ i)) =
            C.graph.rev (ribbonDart hτ₁ i) := rfl
        rw [hc1] at hrev
        have hrr : C.graph.rev (C.graph.rev (ribbonDart hτ₁ i)) = ribbonDart hτ₁ i := by
          dsimp only [C, ribbonComplex]; exact SerreGraph.rev_rev _ _
        rw [hrr] at hrev; exact absurd hrev hrev_ne
      · rfl
      · rfl
      · rw [h1, h2] at hrev
        have hc1 : cond true (ribbonDart hτ₁ i) (C.graph.rev (ribbonDart hτ₁ i)) =
            ribbonDart hτ₁ i := rfl
        rw [hc1] at hrev; exact absurd hrev.symm hrev_ne
    have hcBool_tilde : ∀ x, cBool (tildeOne n x) = cBool x := fun x ↦ by
      rw [← tau2_mul_tau0_eq_tildeOne, Equiv.Perm.mul_apply, hcBool_tau2, hcBool_tau0, Bool.not_not]
    have hcBool_const : ∀ i j : Fin n, cBool (i, true) = cBool (j, true) := fun i j ↦ by
      have hsc : (tildeOne n).SameCycle (i, true) (j, true) :=
        (sameCycle_tildeOne_iff (p := (i, true)) (q := (j, true))).2 rfl
      obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
      have hpow : ∀ (r : ℕ) (x : Fin n × Bool), cBool (((tildeOne n) ^ r) x) = cBool x := fun r ↦ by
        induction r with
        | zero => intro x; simp
        | succ r ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hcBool_tilde, ih]
      rw [← hm, hpow m (i, true)]
    intro a; rcases hx : τ₁ (a, true) with ⟨b, (_ | _)⟩
    · rfl
    · have h1 : cBool (τ₁ (a, true)) = !(cBool (a, true)) := hcBool_tau1 (a, true)
      rw [hx, hcBool_const b a] at h1; cases hcb : cBool (a, true) <;> simp [hcb] at h1
  · intro hno
    have hflip : ∀ x : Fin n × Bool, (τ₁ x).2 = !x.2 := by
      rintro ⟨a, (_ | _)⟩
      · have h := congrArg Prod.snd (DFunLike.congr_fun hτ₁.2.2.2.1 (a, true))
        simp only [Equiv.Perm.mul_apply, tau0_apply, Bool.not_true, hno a, Bool.not_false] at h
        exact h.symm
      · exact hno a
    have hpres : ∀ x : Fin n × Bool, ((tau2 n * τ₁) x).2 = x.2 := fun x ↦ by
      rw [Equiv.Perm.mul_apply]; have hs := hflip x
      rcases hx : τ₁ x with ⟨b, (_ | _)⟩ <;> rw [hx] at hs
      · cases hb : x.2 <;> simp_all
      · cases hb : x.2 <;> simp_all
    have hcorner_snd : ∀ c : C.Corner, (cornerQuarterEdge hτ₁ c).2 = (faceRep τ₁ c.1).2 := by
      rintro ⟨f, k⟩; change (((tau2 n * τ₁) ^ (k : ℕ)) (faceRep τ₁ f)).2 = _
      induction k.1 with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hpres, ih]
    refine (PolygonalComplex.isOrientable_iff C).2
      ⟨fun f ↦ (faceRep τ₁ f).2, fun c₁ c₂ hne hgeom ↦ ?_⟩
    let x₁ := cornerQuarterEdge hτ₁ c₁; let x₂ := cornerQuarterEdge hτ₁ c₂
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (cornerQuarterEdge_injective hτ₁ h)
    have hfst_or : x₂.1 = x₁.1 ∨ x₂.1 = partnerHalfEdge τ₁ x₁.1 := by
      rw [← htoG]
      have ho1 : C.outgoing c₁ = ribbonDart hτ₁ x₁.1 := ribbonComplex_outgoing hτ₁ c₁
      have ho2 : C.outgoing c₂ = ribbonDart hτ₁ x₂.1 := ribbonComplex_outgoing hτ₁ c₂
      rw [← ho1, ← ho2]; exact hgeom
    have hside (c : C.Corner) : C.orientedSide (fun f ↦ (faceRep τ₁ f).2) c =
        cond (cornerQuarterEdge hτ₁ c).2 (ribbonDart hτ₁ (cornerQuarterEdge hτ₁ c).1)
          (C.graph.rev (ribbonDart hτ₁ (cornerQuarterEdge hτ₁ c).1)) := by
      have hc : (faceRep τ₁ c.1).2 = (cornerQuarterEdge hτ₁ c).2 := (hcorner_snd c).symm
      cases hx : (cornerQuarterEdge hτ₁ c).2
      · rw [C.orientedSide_of_eq_false (hc.trans hx), ribbonComplex_outgoing]; rfl
      · rw [C.orientedSide_of_eq_true (hc.trans hx), ribbonComplex_outgoing]; rfl
    rw [hside c₁, hside c₂]
    rcases hfst_or with hfst | hfst
    · have hsnd : x₂.2 = !x₁.2 := by
        by_contra h; apply hxne; refine Prod.ext hfst.symm ?_
        cases hx1b : x₁.2 <;> cases hx2b : x₂.2 <;> simp_all
      change cond x₂.2 (ribbonDart hτ₁ x₂.1) (C.graph.rev (ribbonDart hτ₁ x₂.1)) =
        C.graph.rev (cond x₁.2 (ribbonDart hτ₁ x₁.1) (C.graph.rev (ribbonDart hτ₁ x₁.1)))
      rw [hfst, hsnd]; cases x₁.2 <;> dsimp [C, ribbonComplex] <;> simp
    · have hτx1_not : τ₁ x₁ ∉ Set.range (cornerQuarterEdge hτ₁) :=
        (mem_range_cornerQuarterEdge_xor_tau1 hτ₁ x₁).1 ⟨c₁, rfl⟩
      have hsnd : x₂.2 = x₁.2 := by
        by_contra h; exfalso; apply hτx1_not; refine ⟨c₂, ?_⟩
        refine Prod.ext (by rw [fst_tau1_eq_partnerHalfEdge hτ₁.2.2.2.1, hfst]) ?_
        have hfx := hflip x₁; cases hx1b : x₁.2 <;> cases hx2b : x₂.2 <;> simp_all
      change cond x₂.2 (ribbonDart hτ₁ x₂.1) (C.graph.rev (ribbonDart hτ₁ x₂.1)) =
        C.graph.rev (cond x₁.2 (ribbonDart hτ₁ x₁.1) (C.graph.rev (ribbonDart hτ₁ x₁.1)))
      rw [hfst, hsnd, ← hrev_dart x₁.1]
      cases x₁.2 <;> dsimp [C, ribbonComplex] <;> simp

/-- **Lemma 1 (Orientable genus matching)**: for an orientable ribbon graph `π` (`0 < n`,
`IsPerfectMatching π`), `ribbonSurfaceModel` of `embedOrientable π` is closed and orientable,
has Euler characteristic `2 - 2 * g` iff `π ∈ orientableRibbonGraphs g n`, and has genus `g` iff
`π ∈ orientableRibbonGraphs g n`. -/
theorem genus_ribbonSurfaceModel_orientable {g n : ℕ} (hn : 0 < n) {π : Equiv.Perm (Fin n)}
    (hπ : TauCeti.IsPerfectMatching π) :
    let hτ₁ := isLocallyOrientableRibbonGraph_embedOrientable hn hπ
    let S := ribbonSurfaceModel hτ₁
    S.IsOrientable ∧ S.IsClosed ∧
      (S.eulerChar = 2 - 2 * (g : ℤ) ↔ π ∈ orientableRibbonGraphs g n) ∧
      (S.genus = g ↔ π ∈ orientableRibbonGraphs g n) := by
  intro hτ₁ S
  have hclosed := isClosed_ribbonSurfaceModel hτ₁
  have ho : S.IsOrientable := (isOrientable_ribbonSurfaceModel_iff hτ₁).2 fun _ ↦ by simp
  have heul : S.eulerChar = 2 - 2 * (g : ℤ) ↔ π ∈ orientableRibbonGraphs g n := by
    have h2 := two_mul_eulerChar_ribbonSurfaceModel hτ₁
    change 2 * S.eulerChar = _ at h2
    rw [orbitCount_tau2_mul_embedOrientable hπ] at h2
    obtain ⟨m, rfl⟩ := hτ₁.2.1
    rw [mem_orientableRibbonGraphs_iff, and_iff_right hπ, show (m + m) / 2 = m by omega]
    have hm : ((m + m : ℕ) : ℤ) = (m : ℤ) + (m : ℤ) := by push_cast; rfl
    rw [hm] at h2
    constructor
    · intro h
      have hz : (TauCeti.orbitCount (π⁻¹ * finRotate (m + m)) : ℤ) + 2 * (g : ℤ) =
          (m : ℤ) + 1 := by omega
      exact_mod_cast hz
    · intro h
      have hz : (TauCeti.orbitCount (π⁻¹ * finRotate (m + m)) : ℤ) + 2 * (g : ℤ) =
          (m : ℤ) + 1 := by exact_mod_cast h
      omega
  have hgen : S.genus = g ↔ π ∈ orientableRibbonGraphs g n := by
    have h2g : S.eulerChar = 2 - 2 * (S.genus : ℤ) :=
      TauCeti.SurfaceModel.eulerChar_eq_two_sub_two_mul_genus hclosed ho
    rw [← heul, h2g]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
  exact ⟨ho, hclosed, heul, hgen⟩

/-- **Lemma 1 (Non-orientable genus matching)**: for a twisted locally orientable ribbon graph `τ₁`
(`∃ a, (τ₁ (a, true)).2 = true`), `ribbonSurfaceModel hτ₁` is closed and non-orientable, has
Euler characteristic `2 - k` iff `τ₁ ∈ nonorientableRibbonGraphs k n`, and has Euler genus `k` iff
`τ₁ ∈ nonorientableRibbonGraphs k n`. -/
theorem genus_ribbonSurfaceModel_nonorientable {k n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : IsLocallyOrientableRibbonGraph τ₁) (htw : ∃ a : Fin n, (τ₁ (a, true)).2 = true) :
    let S := ribbonSurfaceModel hτ₁
    ¬ S.IsOrientable ∧ S.IsClosed ∧
      (S.eulerChar = 2 - (k : ℤ) ↔ τ₁ ∈ nonorientableRibbonGraphs k n) ∧
      (S.genus = k ↔ τ₁ ∈ nonorientableRibbonGraphs k n) := by
  intro S
  have hclosed := isClosed_ribbonSurfaceModel hτ₁
  have hno : ¬ S.IsOrientable := by
    rw [isOrientable_ribbonSurfaceModel_iff hτ₁]; push Not
    rcases htw with ⟨a, ha⟩; exact ⟨a, by simp [ha]⟩
  have heul : S.eulerChar = 2 - (k : ℤ) ↔ τ₁ ∈ nonorientableRibbonGraphs k n := by
    have h2 := two_mul_eulerChar_ribbonSurfaceModel hτ₁
    change 2 * S.eulerChar = _ at h2
    rw [mem_nonorientableRibbonGraphs_iff]
    refine ⟨fun h ↦ ⟨hτ₁.2.2.1, hτ₁.2.2.2.1, hτ₁.2.2.2.2, htw, by
      have hz : (TauCeti.orbitCount (tau2 n * τ₁) : ℤ) + 2 * (k : ℤ) = (n : ℤ) + 2 := by omega
      exact_mod_cast hz⟩, ?_⟩
    rintro ⟨_, _, _, _, hk⟩
    have hz : (TauCeti.orbitCount (tau2 n * τ₁) : ℤ) + 2 * (k : ℤ) = (n : ℤ) + 2 := by
      exact_mod_cast hk
    omega
  have hgen : S.genus = k ↔ τ₁ ∈ nonorientableRibbonGraphs k n := by
    have h1g : S.eulerChar = 2 - (S.genus : ℤ) :=
      TauCeti.SurfaceModel.eulerChar_eq_two_sub_genus hclosed hno
    rw [← heul, h1g]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by omega⟩
  exact ⟨hno, hclosed, heul, hgen⟩

/-- There are no non-orientable ribbon graphs of Euler genus `0`. -/
theorem nonorientableRibbonGraphs_zero_eq_empty (n : ℕ) :
    nonorientableRibbonGraphs 0 n = ∅ := by
  ext τ₁; simp only [Set.mem_empty_iff_false, iff_false]; intro hmem
  have hτ₁ := isLocallyOrientableRibbonGraph_of_mem_nonorientable hmem
  have htw : ∃ a : Fin n, (τ₁ (a, true)).2 = true :=
    ((mem_nonorientableRibbonGraphs_iff).1 hmem).2.2.2.1
  have ⟨hno, hclosed, _, hgen⟩ := genus_ribbonSurfaceModel_nonorientable (k := 0) hτ₁ htw
  have h1 := TauCeti.SurfaceModel.one_le_genus_of_not_isOrientable hclosed hno
  have h0 := hgen.2 hmem; omega

end Lemma1

end Papers.arxiv_2510_22308
