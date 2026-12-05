module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.TychonoffDirectSum
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Topology.Separation.Regular

/-!
# Core Definitions and Embedding Bridges for Topologically Independent Sets

This module defines the fundamental notions and proves embedding invariance and
multiplicative/additive bridges from Jan Spěvák's preprint *"Topologically independent sets in
topological groups and vector spaces"* (`arXiv:2503.17062v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TopologicallyIndependent` and `TopologicallyAddIndependent`: topologically independent subsets
  in multiplicative and additive commutative topological groups, with
  `topologicallyAddIndependent_iff_multiplicative` and embedding invariance.
* `TopologicallyLinearlyIndependent`: topologically linearly independent subsets in real
  topological vector spaces, with embedding invariance.
* `MinimalSet`: minimal subsets in real topological vector spaces.
* `AbsolutelyCauchySummable` and `AbsolutelyCauchyAddSummable`: absolutely Cauchy summable subsets,
  with `absolutelyCauchyAddSummable_iff_multiplicative`.
* `IsKaltonDirectSum`, `IsAddKaltonDirectSum`, `kaltonContinuousMulEquiv`, and
  `kaltonContinuousAddEquiv`: topological embedding of the Kalton map
  $\mathcal{K}_A \colon \bigoplus_{a \in A} \langle a \rangle \to G$ and the induced canonical
  topological group isomorphism $\bigoplus_{a \in A} \langle a \rangle \simeq \langle A \rangle$.

## Source correspondence

* Kalton map and direct sum setup (`main.tex` lines 91–98 of `arXiv:2503.17062v1`):
  `IsKaltonDirectSum`, `IsAddKaltonDirectSum`, `kaltonContinuousMulEquiv`,
  `kaltonContinuousAddEquiv`.
* Definition 1.1 (`main.tex` lines 108–110): `TopologicallyIndependent`,
  `TopologicallyAddIndependent`.
* Definition 1.2 (`\label{def:top:lin:ind}`, `main.tex` lines 113–115):
  `TopologicallyLinearlyIndependent`.
* Absolute Cauchy summability (`\label{eq5}`, `main.tex` lines 153–156):
  `AbsolutelyCauchySummable`, `AbsolutelyCauchyAddSummable`.
* Definition 3.1 (`\label{eq:sembasic}`, `main.tex` lines 345–352): `MinimalSet`.

## Formalization Notes

* In Definition 1.2 (`\label{def:top:lin:ind}`, `main.tex` lines 113–115) of `arXiv:2503.17062v1`,
  `TopologicallyLinearlyIndependent` explicitly includes `(0 : E) ∉ A` (matching Definition 1.1
  and the proof of Proposition 4.7 at `main.tex` line 559); see
  `counterexample_zero_singleton_topologicallyLinearlyIndependent` in
  `Papers/arxiv_2503_17062/FreeBasis.lean`.
-/

@[expose] public section

open Filter Function Set Topology PaperLib
open scoped BigOperators Pointwise

namespace Papers.arxiv_2503_17062

private noncomputable def finsetImageEquiv {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) :
    s ≃ ↥(s.image g) where
  toFun a := ⟨g a.1, Finset.mem_image_of_mem g a.2⟩
  invFun y :=
    ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
  left_inv a :=
    Subtype.ext (hg (Finset.mem_image.mp (Finset.mem_image_of_mem g a.2)).choose_spec.2)
  right_inv y := Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2

@[simp]
private theorem finsetImageEquiv_apply {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) (a : s) :
    ((finsetImageEquiv s g hg a : ↥(s.image g)) : β) = g a.1 :=
  rfl

/-! ### 1. Topologically Independent Sets (Multiplicative and Additive) -/

section TopologicallyIndependent

/-- A subset `A` of a commutative topological group `G` is **topologically independent** if
`1 ∉ A` and for every neighborhood `W` of `1`, there exists a neighborhood `U` of `1` (a
`W`-witness) such that whenever a finite integer-power product `∏ b : B, b ^ z b` lies in `U`, each
individual factor `b ^ z b` lies in `W`. -/
def TopologicallyIndependent (G : Type*) [CommGroup G] [TopologicalSpace G] (A : Set G) : Prop :=
  (1 : G) ∉ A ∧
    ∀ W ∈ 𝓝 (1 : G), ∃ U ∈ 𝓝 (1 : G),
      ∀ (B : Finset A) (z : B → ℤ),
        (∏ b : B, (b.1 : G) ^ z b) ∈ U → ∀ b : B, (b.1 : G) ^ z b ∈ W

theorem topologicallyIndependent_def (G : Type*) [CommGroup G] [TopologicalSpace G]
    (A : Set G) :
    TopologicallyIndependent G A =
      ((1 : G) ∉ A ∧
        ∀ W ∈ 𝓝 (1 : G), ∃ U ∈ 𝓝 (1 : G),
          ∀ (B : Finset A) (z : B → ℤ),
            (∏ b : B, (b.1 : G) ^ z b) ∈ U → ∀ b : B, (b.1 : G) ^ z b ∈ W) :=
  rfl

theorem TopologicallyIndependent.not_one_mem {G : Type*} [CommGroup G] [TopologicalSpace G]
    {A : Set G} (hA : TopologicallyIndependent G A) : (1 : G) ∉ A :=
  hA.1

theorem TopologicallyIndependent.witness {G : Type*} [CommGroup G] [TopologicalSpace G]
    {A : Set G} (hA : TopologicallyIndependent G A) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : G),
      ∀ (B : Finset A) (z : B → ℤ),
        (∏ b : B, (b.1 : G) ^ z b) ∈ U → ∀ b : B, (b.1 : G) ^ z b ∈ W :=
  hA.2 W hW

/-- Additive formulation of topological independence in a commutative additive topological group. -/
def TopologicallyAddIndependent (E : Type*) [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) : Prop :=
  (0 : E) ∉ A ∧
    ∀ W ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E),
      ∀ (B : Finset A) (z : B → ℤ),
        (∑ b : B, z b • (b.1 : E)) ∈ U → ∀ b : B, z b • (b.1 : E) ∈ W

theorem topologicallyAddIndependent_def (E : Type*) [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) :
    TopologicallyAddIndependent E A =
      ((0 : E) ∉ A ∧
        ∀ W ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E),
          ∀ (B : Finset A) (z : B → ℤ),
            (∑ b : B, z b • (b.1 : E)) ∈ U → ∀ b : B, z b • (b.1 : E) ∈ W) :=
  rfl

theorem TopologicallyAddIndependent.not_zero_mem {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {A : Set E} (hA : TopologicallyAddIndependent E A) : (0 : E) ∉ A :=
  hA.1

theorem TopologicallyAddIndependent.witness {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {A : Set E} (hA : TopologicallyAddIndependent E A) {W : Set E} (hW : W ∈ 𝓝 (0 : E)) :
    ∃ U ∈ 𝓝 (0 : E),
      ∀ (B : Finset A) (z : B → ℤ),
        (∑ b : B, z b • (b.1 : E)) ∈ U → ∀ b : B, z b • (b.1 : E) ∈ W :=
  hA.2 W hW

/-- Bridge between additive topological independence in `E` and multiplicative topological
independence in `Multiplicative E`. -/
theorem topologicallyAddIndependent_iff_multiplicative {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] (A : Set E) :
    TopologicallyAddIndependent E A ↔
      TopologicallyIndependent (Multiplicative E) (Multiplicative.ofAdd '' A) := by
  classical
  refine and_congr ?_ ?_
  · constructor
    · rintro h0 ⟨a, ha, ha1⟩
      exact h0 (ha1 ▸ ha)
    · intro h1 h0
      exact h1 ⟨0, h0, rfl⟩
  · constructor
    · intro h W hW
      have hW' : Multiplicative.ofAdd ⁻¹' W ∈ 𝓝 (0 : E) :=
        continuous_ofAdd.continuousAt.preimage_mem_nhds hW
      obtain ⟨U, hU, hUw⟩ := h _ hW'
      refine ⟨Multiplicative.toAdd ⁻¹' U,
        continuous_toAdd.continuousAt.preimage_mem_nhds hU, fun B z hz b ↦ ?_⟩
      let g : ↥(Multiplicative.ofAdd '' A) → A := fun y ↦
        ⟨Multiplicative.toAdd y.1, by obtain ⟨a, ha, rfl⟩ := y.2; exact ha⟩
      have hg_inj : Function.Injective g := fun y₁ y₂ hxy ↦
        Subtype.ext (Multiplicative.toAdd.injective
          (congrArg (Subtype.val : A → E) hxy))
      let e := finsetImageEquiv B g hg_inj
      let z' : ↥(B.image g) → ℤ := fun a ↦ z (e.symm a)
      have hsum : (∑ a : ↥(B.image g), z' a • (a.1 : E)) =
          Multiplicative.toAdd (∏ y : B, (y.1 : Multiplicative E) ^ z y) := by
        rw [← Fintype.sum_equiv e (fun y : B ↦ z y • (g y : E))
          (fun a : ↥(B.image g) ↦ z' a • (a.1 : E)) (fun y ↦ by simp [z', e]),
          toAdd_prod]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [toAdd_zpow]
      have hw := hUw (B.image g) z' (hsum ▸ hz) (e b)
      have hterm : z' (e b) • ((e b : A) : E) =
          Multiplicative.toAdd ((b.1 : Multiplicative E) ^ z b) := by
        simp only [z', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, toAdd_zpow]
        rfl
      rw [hterm] at hw
      exact hw
    · intro h W hW
      have hW' : Multiplicative.toAdd ⁻¹' W ∈ 𝓝 (1 : Multiplicative E) :=
        continuous_toAdd.continuousAt.preimage_mem_nhds hW
      obtain ⟨U, hU, hUw⟩ := h _ hW'
      refine ⟨Multiplicative.ofAdd ⁻¹' U,
        continuous_ofAdd.continuousAt.preimage_mem_nhds hU, fun B z hz b ↦ ?_⟩
      let g : A → ↥(Multiplicative.ofAdd '' A) := fun a ↦
        ⟨Multiplicative.ofAdd a.1, ⟨a.1, a.2, rfl⟩⟩
      have hg_inj : Function.Injective g := fun a₁ a₂ hab ↦
        Subtype.ext (Multiplicative.ofAdd.injective
          (congrArg (Subtype.val : ↥(Multiplicative.ofAdd '' A) → Multiplicative E) hab))
      let e := finsetImageEquiv B g hg_inj
      let z' : ↥(B.image g) → ℤ := fun y ↦ z (e.symm y)
      have hprod : (∏ y : ↥(B.image g), (y.1 : Multiplicative E) ^ z' y) =
          Multiplicative.ofAdd (∑ a : B, z a • (a.1 : E)) := by
        rw [← Fintype.prod_equiv e (fun a : B ↦ (g a : Multiplicative E) ^ z a)
          (fun y : ↥(B.image g) ↦ (y.1 : Multiplicative E) ^ z' y) (fun a ↦ by simp [z', e]),
          ofAdd_sum]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [ofAdd_zsmul]
      have hw := hUw (B.image g) z' (hprod ▸ hz) (e b)
      have hterm : ((e b : ↥(Multiplicative.ofAdd '' A)) : Multiplicative E) ^ z' (e b) =
          Multiplicative.ofAdd (z b • (b.1 : E)) := by
        simp only [z', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, ofAdd_zsmul]
        rfl
      rw [hterm] at hw
      exact hw

/-- Topological independence is inherited backward along any topological group embedding. -/
theorem TopologicallyIndependent.of_isEmbedding {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ) {A : Set G}
    (hA : TopologicallyIndependent H (φ '' A)) : TopologicallyIndependent G A := by
  classical
  refine ⟨fun h1 ↦ hA.1 ⟨1, h1, map_one φ⟩, fun W hW ↦ ?_⟩
  rw [hφ.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at hW
  obtain ⟨W', hW', hW'sub⟩ := hW
  obtain ⟨U', hU', hU'w⟩ := hA.witness hW'
  refine ⟨φ ⁻¹' U', hφ.continuous.continuousAt.preimage_mem_nhds (by simpa using hU'),
    fun B z hz b ↦ hW'sub ?_⟩
  let g : A → ↥(φ '' A) := fun a ↦ ⟨φ a.1, ⟨a.1, a.2, rfl⟩⟩
  have hg_inj : Function.Injective g := fun a₁ a₂ hab ↦
    Subtype.ext (hφ.injective (congrArg (Subtype.val : ↥(φ '' A) → H) hab))
  let e := finsetImageEquiv B g hg_inj
  let z' : ↥(B.image g) → ℤ := fun y ↦ z (e.symm y)
  have hprod : (∏ y : ↥(B.image g), (y.1 : H) ^ z' y) =
      φ (∏ a : B, (a.1 : G) ^ z a) := by
    rw [← Fintype.prod_equiv e (fun a : B ↦ (g a : H) ^ z a)
      (fun y : ↥(B.image g) ↦ (y.1 : H) ^ z' y) (fun a ↦ by simp [z', e]),
      map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [map_zpow]
  have hw := hU'w (B.image g) z' (hprod ▸ hz) (e b)
  have hterm : ((e b : ↥(φ '' A)) : H) ^ z' (e b) = φ ((b.1 : G) ^ z b) := by
    simp only [z', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, map_zpow]
    rfl
  rw [hterm] at hw
  exact hw

/-- Topological independence is preserved forward along any topological group embedding. -/
theorem TopologicallyIndependent.comp_isEmbedding {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] (φ : G →* H) (hφ : IsEmbedding φ) {A : Set G}
    (hA : TopologicallyIndependent G A) : TopologicallyIndependent H (φ '' A) := by
  classical
  refine ⟨fun ⟨g, hg, hg1⟩ ↦ hA.1 (hφ.injective (hg1.trans (map_one φ).symm) ▸ hg),
    fun W hW ↦ ?_⟩
  have hW' : φ ⁻¹' W ∈ 𝓝 (1 : G) :=
    hφ.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨U', hU', hU'w⟩ := hA.witness hW'
  rw [hφ.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at hU'
  obtain ⟨U, hU, hUsub⟩ := hU'
  refine ⟨U, hU, fun B z hz b ↦ ?_⟩
  let g : ↥(φ '' A) → A := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ hab ↦ Subtype.ext <| by
    have h1 := (Classical.choose_spec y₁.2).2
    have h2 := (Classical.choose_spec y₂.2).2
    exact h1.symm.trans ((congrArg (fun u : A ↦ φ u.1) hab).trans h2)
  let e := finsetImageEquiv B g hg_inj
  let z' : ↥(B.image g) → ℤ := fun a ↦ z (e.symm a)
  have hprod : φ (∏ a : ↥(B.image g), (a.1 : G) ^ z' a) =
      ∏ y : B, (y.1 : H) ^ z y := by
    rw [← Fintype.prod_equiv e (fun y : B ↦ (g y : G) ^ z y)
      (fun a : ↥(B.image g) ↦ (a.1 : G) ^ z' a) (fun y ↦ by simp [z', e]),
      map_prod]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [map_zpow]
    exact congrArg (· ^ z y) (Classical.choose_spec y.1.2).2
  have hUmem : (∏ a : ↥(B.image g), (a.1 : G) ^ z' a) ∈ U' :=
    hUsub (by rw [mem_preimage, hprod]; exact hz)
  have hw := hU'w (B.image g) z' hUmem (e b)
  have hterm : φ (((e b : A) : G) ^ z' (e b)) = (b.1 : H) ^ z b := by
    simp only [z', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, map_zpow]
    exact congrArg (· ^ z b) (Classical.choose_spec b.1.2).2
  rwa [mem_preimage, hterm] at hw

/-- Additive topological independence is inherited backward along an additive topological
embedding. -/
theorem TopologicallyAddIndependent.of_isEmbedding {E F : Type*} [AddCommGroup E]
    [TopologicalSpace E] [AddCommGroup F] [TopologicalSpace F] (φ : E →+ F)
    (hφ : IsEmbedding φ) {A : Set E} (hA : TopologicallyAddIndependent F (φ '' A)) :
    TopologicallyAddIndependent E A := by
  rw [topologicallyAddIndependent_iff_multiplicative] at hA ⊢
  let φM : Multiplicative E →* Multiplicative F :=
    { toFun := fun x ↦ Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
      map_one' := map_zero φ
      map_mul' := fun x y ↦ map_add φ (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  have himg : φM '' (Multiplicative.ofAdd '' A) = Multiplicative.ofAdd '' (φ '' A) := by
    ext x
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd u, ⟨u, hu, rfl⟩, rfl⟩
  exact TopologicallyIndependent.of_isEmbedding φM hφ (himg ▸ hA)

/-- Additive topological independence is preserved forward along an additive topological
embedding. -/
theorem TopologicallyAddIndependent.comp_isEmbedding {E F : Type*} [AddCommGroup E]
    [TopologicalSpace E] [AddCommGroup F] [TopologicalSpace F] (φ : E →+ F)
    (hφ : IsEmbedding φ) {A : Set E} (hA : TopologicallyAddIndependent E A) :
    TopologicallyAddIndependent F (φ '' A) := by
  rw [topologicallyAddIndependent_iff_multiplicative] at hA ⊢
  let φM : Multiplicative E →* Multiplicative F :=
    { toFun := fun x ↦ Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
      map_one' := map_zero φ
      map_mul' := fun x y ↦ map_add φ (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  have himg : φM '' (Multiplicative.ofAdd '' A) = Multiplicative.ofAdd '' (φ '' A) := by
    ext x
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd u, ⟨u, hu, rfl⟩, rfl⟩
  exact himg ▸ TopologicallyIndependent.comp_isEmbedding φM hφ hA

end TopologicallyIndependent

/-! ### 2. Topologically Linearly Independent and Minimal Sets -/

section TopologicallyLinearlyIndependent

/-- A subset `A` of a real topological vector space `E` is **topologically linearly independent**
if `0 ∉ A` and for every neighborhood `W` of `0`, there exists a neighborhood `U` of `0` (a
`W`-witness) such that whenever a finite real linear combination `∑ a : F, r a • a` lies in `U`,
each individual term `r a • a` lies in `W`. -/
def TopologicallyLinearlyIndependent (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (A : Set E) : Prop :=
  (0 : E) ∉ A ∧
    ∀ W ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E),
      ∀ (F : Finset A) (r : F → ℝ),
        (∑ a : F, r a • (a.1 : E)) ∈ U → ∀ a : F, r a • (a.1 : E) ∈ W

theorem topologicallyLinearlyIndependent_def (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (A : Set E) :
    TopologicallyLinearlyIndependent E A =
      ((0 : E) ∉ A ∧
        ∀ W ∈ 𝓝 (0 : E), ∃ U ∈ 𝓝 (0 : E),
          ∀ (F : Finset A) (r : F → ℝ),
            (∑ a : F, r a • (a.1 : E)) ∈ U → ∀ a : F, r a • (a.1 : E) ∈ W) :=
  rfl

theorem TopologicallyLinearlyIndependent.not_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} (hA : TopologicallyLinearlyIndependent E A) :
    (0 : E) ∉ A :=
  hA.1

theorem TopologicallyLinearlyIndependent.witness {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} (hA : TopologicallyLinearlyIndependent E A)
    {W : Set E} (hW : W ∈ 𝓝 (0 : E)) :
    ∃ U ∈ 𝓝 (0 : E),
      ∀ (F : Finset A) (r : F → ℝ),
        (∑ a : F, r a • (a.1 : E)) ∈ U → ∀ a : F, r a • (a.1 : E) ∈ W :=
  hA.2 W hW

/-- Topological linear independence is inherited backward along any continuous linear
embedding. -/
theorem TopologicallyLinearlyIndependent.of_isEmbedding {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (φ : E →ₗ[ℝ] F) (hφ : IsEmbedding φ) {A : Set E}
    (hA : TopologicallyLinearlyIndependent F (φ '' A)) :
    TopologicallyLinearlyIndependent E A := by
  classical
  refine ⟨fun h0 ↦ hA.1 ⟨0, h0, map_zero φ⟩, fun W hW ↦ ?_⟩
  rw [hφ.isInducing.nhds_eq_comap, map_zero, Filter.mem_comap] at hW
  obtain ⟨W', hW', hW'sub⟩ := hW
  obtain ⟨U', hU', hU'w⟩ := hA.witness hW'
  refine ⟨φ ⁻¹' U', hφ.continuous.continuousAt.preimage_mem_nhds (by simpa using hU'),
    fun G r hr b ↦ hW'sub ?_⟩
  let g : A → ↥(φ '' A) := fun a ↦ ⟨φ a.1, ⟨a.1, a.2, rfl⟩⟩
  have hg_inj : Function.Injective g := fun a₁ a₂ hab ↦
    Subtype.ext (hφ.injective (congrArg (Subtype.val : ↥(φ '' A) → F) hab))
  let e := finsetImageEquiv G g hg_inj
  let r' : ↥(G.image g) → ℝ := fun y ↦ r (e.symm y)
  have hsum : (∑ y : ↥(G.image g), r' y • (y.1 : F)) =
      φ (∑ a : G, r a • (a.1 : E)) := by
    rw [← Fintype.sum_equiv e (fun a : G ↦ r a • (g a : F))
      (fun y : ↥(G.image g) ↦ r' y • (y.1 : F)) (fun a ↦ by simp [r', e]),
      map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
  have hw := hU'w (G.image g) r' (hsum ▸ hr) (e b)
  have hterm : r' (e b) • ((e b : ↥(φ '' A)) : F) = φ (r b • (b.1 : E)) := by
    simp only [r', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, map_smul]
    rfl
  rw [hterm] at hw
  exact hw

/-- Topological linear independence is preserved forward along any continuous linear
embedding. -/
theorem TopologicallyLinearlyIndependent.comp_isEmbedding {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (φ : E →ₗ[ℝ] F) (hφ : IsEmbedding φ) {A : Set E}
    (hA : TopologicallyLinearlyIndependent E A) :
    TopologicallyLinearlyIndependent F (φ '' A) := by
  classical
  refine ⟨fun ⟨e, he, he0⟩ ↦ hA.1 (hφ.injective (he0.trans (map_zero φ).symm) ▸ he),
    fun W hW ↦ ?_⟩
  have hW' : φ ⁻¹' W ∈ 𝓝 (0 : E) :=
    hφ.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨U', hU', hU'w⟩ := hA.witness hW'
  rw [hφ.isInducing.nhds_eq_comap, map_zero, Filter.mem_comap] at hU'
  obtain ⟨U, hU, hUsub⟩ := hU'
  refine ⟨U, hU, fun G r hr b ↦ ?_⟩
  let g : ↥(φ '' A) → A := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ hab ↦ Subtype.ext <| by
    have h1 := (Classical.choose_spec y₁.2).2
    have h2 := (Classical.choose_spec y₂.2).2
    exact h1.symm.trans ((congrArg (fun u : A ↦ φ u.1) hab).trans h2)
  let e := finsetImageEquiv G g hg_inj
  let r' : ↥(G.image g) → ℝ := fun a ↦ r (e.symm a)
  have hsum : φ (∑ a : ↥(G.image g), r' a • (a.1 : E)) =
      ∑ y : G, r y • (y.1 : F) := by
    rw [← Fintype.sum_equiv e (fun y : G ↦ r y • (g y : E))
      (fun a : ↥(G.image g) ↦ r' a • (a.1 : E)) (fun y ↦ by simp [r', e]),
      map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, (Classical.choose_spec y.1.2).2]
  have hUmem : (∑ a : ↥(G.image g), r' a • (a.1 : E)) ∈ U' :=
    hUsub (by rw [mem_preimage, hsum]; exact hr)
  have hw := hU'w (G.image g) r' hUmem (e b)
  have hterm : φ (r' (e b) • ((e b : A) : E)) = r b • (b.1 : F) := by
    simp only [r', e, Equiv.symm_apply_apply, finsetImageEquiv_apply, map_smul]
    exact congrArg (r b • ·) (Classical.choose_spec b.1.2).2
  rwa [mem_preimage, hterm] at hw

/-- A subset `A` of a real topological vector space `E` is **minimal** if for every `a ∈ A`,
`a ∉ closure (Submodule.span ℝ (A \ {a}))`. -/
def MinimalSet (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (A : Set E) : Prop :=
  ∀ a ∈ A, a ∉ closure (Submodule.span ℝ (A \ {a}) : Set E)

theorem minimalSet_def (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (A : Set E) :
    MinimalSet E A = (∀ a ∈ A, a ∉ closure (Submodule.span ℝ (A \ {a}) : Set E)) :=
  rfl

theorem MinimalSet.not_mem_closure_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} (hA : MinimalSet E A) {a : E} (ha : a ∈ A) :
    a ∉ closure (Submodule.span ℝ (A \ {a}) : Set E) :=
  hA a ha

end TopologicallyLinearlyIndependent

/-! ### 3. Absolutely Cauchy Summable Sets and Kalton Direct Sums -/

section AbsolutelyCauchyAndKalton

/-- A subset `A` of a commutative topological group `G` is **absolutely Cauchy summable** if for
every neighborhood `V` of `1`, there exists a finite subset `F ⊆ A` such that
`Subgroup.closure (A \ F) ⊆ V`. -/
def AbsolutelyCauchySummable (G : Type*) [CommGroup G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) ⊆ A ∧
    (Subgroup.closure (A \ (F : Set G)) : Set G) ⊆ V

theorem absolutelyCauchySummable_def (G : Type*) [CommGroup G] [TopologicalSpace G]
    (A : Set G) :
    AbsolutelyCauchySummable G A =
      (∀ V ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) ⊆ A ∧
        (Subgroup.closure (A \ (F : Set G)) : Set G) ⊆ V) :=
  rfl

/-- Additive formulation of absolute Cauchy summability in a commutative additive topological
group. -/
def AbsolutelyCauchyAddSummable (E : Type*) [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) : Prop :=
  ∀ V ∈ 𝓝 (0 : E), ∃ F : Finset E, (F : Set E) ⊆ A ∧
    (AddSubgroup.closure (A \ (F : Set E)) : Set E) ⊆ V

theorem absolutelyCauchyAddSummable_def (E : Type*) [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) :
    AbsolutelyCauchyAddSummable E A =
      (∀ V ∈ 𝓝 (0 : E), ∃ F : Finset E, (F : Set E) ⊆ A ∧
        (AddSubgroup.closure (A \ (F : Set E)) : Set E) ⊆ V) :=
  rfl

private theorem ofAdd_mem_subgroup_closure {E : Type*} [AddCommGroup E] (S : Set E) (x : E) :
    Multiplicative.ofAdd x ∈ Subgroup.closure (Multiplicative.ofAdd '' S) ↔
      x ∈ AddSubgroup.closure S := by
  constructor
  · intro hx
    suffices ∀ y ∈ Subgroup.closure (Multiplicative.ofAdd '' S),
        Multiplicative.toAdd y ∈ AddSubgroup.closure S from
      this (Multiplicative.ofAdd x) hx
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨a, ha, rfl⟩ := h
      exact AddSubgroup.subset_closure ha
    | one => exact zero_mem _
    | mul u v _ _ hu hv => exact add_mem hu hv
    | inv u _ hu => exact neg_mem hu
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem a ha => exact Subgroup.subset_closure ⟨a, ha, rfl⟩
    | zero => exact one_mem _
    | add a b _ _ ha hb => exact mul_mem ha hb
    | neg a _ ha => exact inv_mem ha

/-- Bridge between additive and multiplicative absolute Cauchy summability. -/
theorem absolutelyCauchyAddSummable_iff_multiplicative {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] (A : Set E) :
    AbsolutelyCauchyAddSummable E A ↔
      AbsolutelyCauchySummable (Multiplicative E) (Multiplicative.ofAdd '' A) := by
  classical
  constructor
  · intro h V hV
    obtain ⟨F, hFA, hFV⟩ := h (Multiplicative.ofAdd ⁻¹' V)
      (continuous_ofAdd.continuousAt.preimage_mem_nhds hV)
    refine ⟨F.image Multiplicative.ofAdd, ?_, ?_⟩
    · rw [Finset.coe_image]
      exact Set.image_mono hFA
    · intro x hx
      obtain ⟨e, rfl⟩ := Multiplicative.ofAdd.surjective x
      have himg : (Multiplicative.ofAdd '' A) \ ((F.image Multiplicative.ofAdd : Finset _) :
          Set (Multiplicative E)) = Multiplicative.ofAdd '' (A \ (F : Set E)) := by
        ext y
        simp only [Finset.coe_image, Set.mem_sdiff, mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
          exact ⟨a, ⟨ha, fun haF ↦ hnot ⟨a, haF, rfl⟩⟩, rfl⟩
        · rintro ⟨a, ⟨ha, haF⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩,
            fun ⟨a', ha'F, ha'a⟩ ↦ haF (Multiplicative.ofAdd.injective ha'a ▸ ha'F)⟩
      rw [himg, SetLike.mem_coe, ofAdd_mem_subgroup_closure] at hx
      exact hFV hx
  · intro h V hV
    obtain ⟨F, hFA, hFV⟩ := h (Multiplicative.toAdd ⁻¹' V)
      (continuous_toAdd.continuousAt.preimage_mem_nhds hV)
    refine ⟨F.image Multiplicative.toAdd, ?_, ?_⟩
    · rw [Finset.coe_image]
      intro a ha
      obtain ⟨y, hyF, rfl⟩ := ha
      obtain ⟨a', ha', ha'y⟩ := hFA hyF
      exact ha'y ▸ ha'
    · intro x hx
      have himg : (Multiplicative.ofAdd '' A) \ (F : Set (Multiplicative E)) =
          Multiplicative.ofAdd '' (A \ ((F.image Multiplicative.toAdd : Finset E) : Set E)) := by
        ext y
        simp only [Finset.coe_image, Set.mem_sdiff, mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
          exact ⟨a, ⟨ha,
            fun ⟨y', hy'F, hy'a⟩ ↦ hnot (Multiplicative.ofAdd.injective hy'a ▸ hy'F)⟩, rfl⟩
        · rintro ⟨a, ⟨ha, haF⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, fun hyF ↦ haF ⟨Multiplicative.ofAdd a, hyF, rfl⟩⟩
      have hx' : Multiplicative.ofAdd x ∈
          Subgroup.closure ((Multiplicative.ofAdd '' A) \ (F : Set (Multiplicative E))) := by
        rw [himg]
        exact (ofAdd_mem_subgroup_closure _ x).mpr hx
      exact hFV hx'

/-- `IsKaltonDirectSum G A` asserts that the multiplicative Kalton homomorphism
$\mathcal{K}_A \colon \bigoplus_{a \in A} \langle a \rangle \to G$ is a topological embedding. -/
def IsKaltonDirectSum (G : Type*) [CommGroup G] [TopologicalSpace G] (A : Set G) : Prop :=
  IsEmbedding (TychonoffMulDirectSum.kaltonHom G A)

theorem isKaltonDirectSum_def (G : Type*) [CommGroup G] [TopologicalSpace G] (A : Set G) :
    IsKaltonDirectSum G A = IsEmbedding (TychonoffMulDirectSum.kaltonHom G A) :=
  rfl

/-- `IsAddKaltonDirectSum E A` asserts that the additive Kalton homomorphism
$\mathcal{K}_A \colon \bigoplus_{a \in A} \langle a \rangle \to E$ is a topological embedding. -/
def IsAddKaltonDirectSum (E : Type*) [AddCommGroup E] [TopologicalSpace E] (A : Set E) : Prop :=
  IsEmbedding (TychonoffDirectSum.kaltonHom E A)

theorem isAddKaltonDirectSum_def (E : Type*) [AddCommGroup E] [TopologicalSpace E] (A : Set E) :
    IsAddKaltonDirectSum E A = IsEmbedding (TychonoffDirectSum.kaltonHom E A) :=
  rfl

/-- Canonical topological group isomorphism
`TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure {(a : G)}) ≃ₜ* Subgroup.closure A`
induced by the Kalton map when `IsKaltonDirectSum G A` holds. -/
noncomputable def kaltonContinuousMulEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    (A : Set G) (hK : IsKaltonDirectSum G A) :
    TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) ≃ₜ*
      Subgroup.closure A :=
  let K := TychonoffMulDirectSum.kaltonHom G A
  let Kcore : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) →*
      Subgroup.closure A :=
    K.codRestrict (Subgroup.closure A) fun x ↦
      TychonoffMulDirectSum.range_kaltonHom G A ▸ ⟨x, rfl⟩
  let eAlg : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) ≃*
      Subgroup.closure A :=
    MulEquiv.ofBijective Kcore
      ⟨fun x y h ↦ hK.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := (TychonoffMulDirectSum.range_kaltonHom G A).symm ▸ hy
        exact ⟨x, Subtype.ext hx⟩⟩
  have hcoe : ∀ x, ((eAlg x : Subgroup.closure A) : G) = K x := fun _ ↦ rfl
  have hcont_to : Continuous eAlg :=
    Continuous.subtype_mk hK.continuous _
  have hcont_inv : Continuous eAlg.symm :=
    hK.isInducing.continuous_iff.mpr (by
      have hcomp : K ∘ eAlg.symm = (Subtype.val : Subgroup.closure A → G) :=
        funext fun y ↦
          (hcoe (eAlg.symm y)).symm.trans (congrArg Subtype.val (eAlg.apply_symm_apply y))
      rw [hcomp]
      exact continuous_subtype_val)
  { toMulEquiv := eAlg
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp]
theorem kaltonContinuousMulEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (A : Set G) (hK : IsKaltonDirectSum G A)
    (x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) :
    ((kaltonContinuousMulEquiv A hK x : Subgroup.closure A) : G) =
      TychonoffMulDirectSum.kaltonHom G A x :=
  rfl

/-- Canonical additive topological group isomorphism
`TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure {(a : E)}) ≃ₜ+ AddSubgroup.closure A`
induced by the additive Kalton map when `IsAddKaltonDirectSum E A` holds. -/
noncomputable def kaltonContinuousAddEquiv {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) (hK : IsAddKaltonDirectSum E A) :
    TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) ≃ₜ+
      AddSubgroup.closure A :=
  let K := TychonoffDirectSum.kaltonHom E A
  let Kcore : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) →+
      AddSubgroup.closure A :=
    K.codRestrict (AddSubgroup.closure A) fun x ↦
      TychonoffDirectSum.range_kaltonHom E A ▸ ⟨x, rfl⟩
  let eAlg : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) ≃+
      AddSubgroup.closure A :=
    AddEquiv.ofBijective Kcore
      ⟨fun x y h ↦ hK.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := (TychonoffDirectSum.range_kaltonHom E A).symm ▸ hy
        exact ⟨x, Subtype.ext hx⟩⟩
  have hcoe : ∀ x, ((eAlg x : AddSubgroup.closure A) : E) = K x := fun _ ↦ rfl
  have hcont_to : Continuous eAlg :=
    Continuous.subtype_mk hK.continuous _
  have hcont_inv : Continuous eAlg.symm :=
    hK.isInducing.continuous_iff.mpr (by
      have hcomp : K ∘ eAlg.symm = (Subtype.val : AddSubgroup.closure A → E) :=
        funext fun y ↦
          (hcoe (eAlg.symm y)).symm.trans (congrArg Subtype.val (eAlg.apply_symm_apply y))
      rw [hcomp]
      exact continuous_subtype_val)
  { toAddEquiv := eAlg
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp]
theorem kaltonContinuousAddEquiv_apply {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (A : Set E) (hK : IsAddKaltonDirectSum E A)
    (x : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))) :
    ((kaltonContinuousAddEquiv A hK x : AddSubgroup.closure A) : E) =
      TychonoffDirectSum.kaltonHom E A x :=
  rfl

end AbsolutelyCauchyAndKalton

end Papers.arxiv_2503_17062
