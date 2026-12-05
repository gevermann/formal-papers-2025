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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graph Cut Formulation for Finite Entropy Sums

Formalization of Section 2 of Mark Van Raamsdonk, *Finite entropy sums in quantum field theory*
(`arXiv:2508.21276v1`). For a finite vertex set `V` and simple graph `G` representing
codimension-one adjacencies among `|V|` spatial regions, real linear combinations of subsystem
entropies are modeled by `EuclideanSpace ℝ (Finset V)` equipped with the standard `ℓ²` inner
product.

## Main declarations

* `Papers.arxiv_2508_21276.inner_eq_sum`: explicit inner-product formula
  `(T₁, T₂) = ∑ σ, T₁(σ) T₂(σ)` on `EuclideanSpace ℝ (Finset V)`.
* `Papers.arxiv_2508_21276.indicatorBasis` and
  `Papers.arxiv_2508_21276.indicatorOrthonormalBasis`: the orthonormal indicator basis `{[σ]}`
  of `EuclideanSpace ℝ (Finset V)` indexed by vertex subsets `σ : Finset V`.
* `Papers.arxiv_2508_21276.cutMap`: the graph cut map `δ : Finset V → Finset (Sym2 V)` sending
  `σ` to the edges of `G` with a single endpoint in `σ`.
* `Papers.arxiv_2508_21276.edgeIndicator` and `Papers.arxiv_2508_21276.safeSubspace`: the edge
  cut indicator functional `g_e` and the orthogonal complement subspace `𝒯_G`.
* `Papers.arxiv_2508_21276.charVec`: the characteristic vector `x_σ : S → ℝ` of `σ : Finset S`.
* `Papers.arxiv_2508_21276.cutLinearMap` and
  `Papers.arxiv_2508_21276.safeSubspace_eq_ker_cutLinearMap`: the linear boundary operator `ℰ`
  characterized by `[σ] ↦ x_{δσ}` and the kernel characterization `𝒯_G = ker ℰ`.

## Source correspondence

* Section 2 (`main.tex:208–211`): `inner_eq_sum`.
* Definition (`\label{def:indicator}`, `main.tex:213–216`) and Proposition (`main.tex:217–226`):
  `indicatorBasis`, `orthonormal_indicatorBasis`, `eq_sum_indicatorBasis`,
  `indicatorOrthonormalBasis`.
* Definition (`main.tex:228–230`): `cutMap`, `sym2_mem_cutMap_iff`, `mem_cutMap_iff`.
* Proposition (`\label{inner}`, `main.tex:232–247`): `edgeIndicator`, `inner_edgeIndicator_left`,
  `safeSubspace`, `safeSubspace_eq_orthogonal_span`.
* Definition (`main.tex:249–251`): `charVec`, `dotProduct_charVec`.
* Definition (`main.tex:253–259`) and Proposition (`main.tex:261–275`): `cutLinearMap`,
  `cutLinearMap_indicatorBasis`, `cutLinearMap_eq_of_indicatorBasis`,
  `safeSubspace_eq_ker_cutLinearMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

section InnerAndIndicator

/-- The standard `ℓ²` inner product on `EuclideanSpace ℝ (Finset V)` written as a finite sum over
subsets `σ : Finset V`. -/
theorem inner_eq_sum {V : Type*} [Fintype V] (T₁ T₂ : EuclideanSpace ℝ (Finset V)) :
    inner ℝ T₁ T₂ = ∑ σ : Finset V, T₁ σ * T₂ σ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Indicator basis element `[σ]` assigning `1` to the vertex subset `σ` and `0` to all other
subsets. -/
noncomputable def indicatorBasis {V : Type*} (σ : Finset V) :
    EuclideanSpace ℝ (Finset V) := by
  classical
  exact EuclideanSpace.single σ (1 : ℝ)

/-- Definitional expansion of `indicatorBasis` in terms of `EuclideanSpace.single`. -/
theorem indicatorBasis_def {V : Type*} [DecidableEq V] (σ : Finset V) :
    indicatorBasis σ = EuclideanSpace.single σ (1 : ℝ) := by
  ext τ
  by_cases h : τ = σ <;> simp [indicatorBasis, h]

@[simp]
theorem indicatorBasis_apply {V : Type*} [DecidableEq V] (σ τ : Finset V) :
    indicatorBasis σ τ = if τ = σ then 1 else 0 := by
  rw [indicatorBasis_def, PiLp.single_apply]

@[simp]
theorem indicatorBasis_apply_self {V : Type*} (σ : Finset V) :
    indicatorBasis σ σ = 1 := by
  classical
  simp

/-- Pointwise vanishing of `indicatorBasis σ` away from `σ`. -/
theorem indicatorBasis_apply_of_ne {V : Type*} {σ τ : Finset V} (h : τ ≠ σ) :
    indicatorBasis σ τ = 0 := by
  classical
  simp [h]

@[simp]
theorem inner_indicatorBasis_left {V : Type*} [Fintype V]
    (σ : Finset V) (T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ (indicatorBasis σ) T = T σ := by
  classical
  simp [indicatorBasis_def, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_indicatorBasis_right {V : Type*} [Fintype V]
    (σ : Finset V) (T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ T (indicatorBasis σ) = T σ := by
  classical
  simp [indicatorBasis_def, EuclideanSpace.inner_single_right]

/-- The indicator family `{[σ]}` is orthonormal in `EuclideanSpace ℝ (Finset V)`. -/
theorem orthonormal_indicatorBasis {V : Type*} [Fintype V] :
    Orthonormal ℝ (indicatorBasis (V := V)) := by
  classical
  have h : (indicatorBasis (V := V)) = fun σ ↦ EuclideanSpace.single σ (1 : ℝ) :=
    funext indicatorBasis_def
  rw [h]
  exact EuclideanSpace.orthonormal_single

/-- Orthonormality relation `([σ], [τ]) = δ_{σ, τ}` for indicator basis vectors. -/
theorem inner_indicatorBasis {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    inner ℝ (indicatorBasis σ) (indicatorBasis τ) = if σ = τ then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_indicatorBasis σ τ

/-- Expansion of any vector `T : EuclideanSpace ℝ (Finset V)` in the indicator basis:
`T = ∑ σ, T σ • [σ]`. -/
theorem eq_sum_indicatorBasis {V : Type*} [Fintype V]
    (T : EuclideanSpace ℝ (Finset V)) :
    T = ∑ σ : Finset V, T σ • indicatorBasis σ := by
  classical
  ext τ
  simp [Finset.sum_apply]

/-- Bundled orthonormal basis `{[σ]}` of `EuclideanSpace ℝ (Finset V)`. -/
noncomputable def indicatorOrthonormalBasis (V : Type*) [Fintype V] :
    OrthonormalBasis (Finset V) ℝ (EuclideanSpace ℝ (Finset V)) := by
  classical
  exact EuclideanSpace.basisFun (Finset V) ℝ

@[simp]
theorem indicatorOrthonormalBasis_apply {V : Type*} [Fintype V] (σ : Finset V) :
    indicatorOrthonormalBasis V σ = indicatorBasis σ := by
  classical
  simp [indicatorOrthonormalBasis, indicatorBasis_def]

end InnerAndIndicator

section GraphCutAndSafeSubspace

/-- The cut map `δ : Finset V → Finset (Sym2 V)` of a simple graph `G`, mapping a vertex subset `σ`
to the finset of edges of `G` having a single endpoint in `σ`. -/
noncomputable def cutMap {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ (e.toFinset ∩ σ).card = 1

/-- Definitional expansion of `cutMap` as a filtered `edgeFinset`. -/
theorem cutMap_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Finset V) :
    cutMap G σ = G.edgeFinset.filter fun e ↦ (e.toFinset ∩ σ).card = 1 := by
  unfold cutMap
  convert rfl

/-- Every edge in `cutMap G σ` belongs to `G.edgeFinset`. -/
theorem cutMap_subset_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Finset V) :
    cutMap G σ ⊆ G.edgeFinset := by
  classical
  rw [cutMap_def]
  exact Finset.filter_subset _ _

@[simp]
theorem sym2_mem_cutMap_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) (u v : V) :
    s(u, v) ∈ cutMap G σ ↔ G.Adj u v ∧ (u ∈ σ ↔ v ∉ σ) := by
  classical
  rw [cutMap_def, Finset.mem_filter, G.mem_edgeFinset]
  refine and_congr_right fun hadj ↦ ?_
  have huv : u ≠ v := G.ne_of_adj hadj
  have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := by
    ext x
    simp [Sym2.mem_toFinset]
  rw [hto]
  by_cases hu : u ∈ σ <;> by_cases hv : v ∈ σ
  · have hinter : ({u, v} ∩ σ : Finset V) = {u, v} := by
      ext x
      simp [hu, hv]
    simp [hinter, Finset.card_pair huv, hu, hv]
  · have hinter : ({u, v} ∩ σ : Finset V) = {u} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact False.elim (hv hx)
      · rintro rfl
        exact ⟨Or.inl rfl, hu⟩
    simp [hinter, hu, hv]
  · have hinter : ({u, v} ∩ σ : Finset V) = {v} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact False.elim (hu hx)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hv⟩
    simp [hinter, hu, hv]
  · have hinter : ({u, v} ∩ σ : Finset V) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    simp [hinter, hu, hv]

/-- Membership of an element `e : Sym2 V` in `cutMap G σ`. -/
theorem mem_cutMap_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Finset V) (e : Sym2 V) :
    e ∈ cutMap G σ ↔ ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ (u ∈ σ ↔ v ∉ σ) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2_mem_cutMap_iff]
    constructor
    · intro h
      exact ⟨u, v, rfl, h⟩
    · rintro ⟨u', v', heq, hadj, hiff⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, hiff⟩
      · exact ⟨hadj.symm, by tauto⟩

@[simp]
theorem cutMap_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cutMap G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp

@[simp]
theorem cutMap_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cutMap G Finset.univ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp

@[simp]
theorem cutMap_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Finset V) :
    cutMap G σᶜ = cutMap G σ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [sym2_mem_cutMap_iff, Finset.mem_compl]
    tauto

/-- For disjoint vertex subsets `σ` and `τ` not joined by any edge of `G`, an edge lies in the cut
of `σ ∪ τ` if and only if it lies in the cut of `σ` or the cut of `τ`, and never in both. -/
theorem mem_cutMap_union_of_disjoint_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {σ τ : Finset V} (hdisj : Disjoint σ τ)
    (hnoadj : ∀ u ∈ σ, ∀ v ∈ τ, ¬G.Adj u v) (e : Sym2 V) :
    (e ∈ cutMap G (σ ∪ τ) ↔ e ∈ cutMap G σ ∨ e ∈ cutMap G τ) ∧
      ¬(e ∈ cutMap G σ ∧ e ∈ cutMap G τ) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [sym2_mem_cutMap_iff, Finset.mem_union]
    have h1 : G.Adj u v → u ∈ σ → v ∈ τ → False := fun a b c ↦ hnoadj u b v c a
    have h2 : G.Adj u v → v ∈ σ → u ∈ τ → False := fun a b c ↦ hnoadj v b u c a.symm
    have h3 : u ∈ σ → u ∈ τ → False := fun a b ↦ Finset.disjoint_left.mp hdisj a b
    have h4 : v ∈ σ → v ∈ τ → False := fun a b ↦ Finset.disjoint_left.mp hdisj a b
    tauto

/-- Edge cut indicator vector `g_e ∈ EuclideanSpace ℝ (Finset V)` taking value `1` on subsets `σ`
with `e ∈ cutMap G σ` and `0` otherwise. -/
noncomputable def edgeIndicator {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) : EuclideanSpace ℝ (Finset V) := by
  classical
  exact WithLp.toLp 2 fun σ ↦ if e ∈ cutMap G σ then 1 else 0

/-- Definitional expansion of `edgeIndicator`. -/
theorem edgeIndicator_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) :
    edgeIndicator G e =
      WithLp.toLp 2 fun σ ↦ @ite ℝ (e ∈ cutMap G σ) (Classical.propDecidable _) 1 0 := by
  unfold edgeIndicator
  convert rfl

@[simp]
theorem edgeIndicator_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (σ : Finset V) :
    edgeIndicator G e σ = if e ∈ cutMap G σ then 1 else 0 := by
  rw [edgeIndicator_def]
  change (@ite ℝ (e ∈ cutMap G σ) (Classical.propDecidable _) 1 0) = _
  split_ifs <;> rfl

/-- Inner product with `edgeIndicator G e` sums `T σ` over all subsets `σ` whose cut contains
`e`. -/
theorem inner_edgeIndicator_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) (T : EuclideanSpace ℝ (Finset V)) :
    inner ℝ (edgeIndicator G e) T =
      ∑ σ : Finset V, by classical exact if e ∈ cutMap G σ then T σ else 0 := by
  classical
  rw [inner_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [edgeIndicator_apply]
  split_ifs <;> simp

/-- The codimension-one safe subspace `𝒯_G` of real functions on vertex subsets whose coefficient
sum over all subsets `σ` with `e ∈ cutMap G σ` vanishes for every edge `e ∈ G.edgeSet`. -/
noncomputable def safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule ℝ (EuclideanSpace ℝ (Finset V)) where
  carrier := {T | ∀ e ∈ G.edgeSet,
    (∑ σ ∈ @Finset.filter (Finset V) (fun σ ↦ e ∈ cutMap G σ)
      (Classical.decPred _) Finset.univ, T σ) = 0}
  add_mem' {T₁ T₂} h₁ h₂ e he := by
    simp only [WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib, h₁ e he, h₂ e he, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c {T} h e he := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h e he, mul_zero]

/-- Characterization of `safeSubspace G` directly by the vanishing cut-sum condition across every
edge `e ∈ G.edgeSet`. -/
theorem mem_safeSubspace_iff_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ safeSubspace G ↔
      ∀ e ∈ G.edgeSet, ∑ σ ∈ Finset.univ.filter (fun σ ↦ e ∈ cutMap G σ), T σ = 0 := by
  change (∀ e ∈ G.edgeSet, _) ↔ _
  refine forall₂_congr fun e _ ↦ ?_
  have hf : @Finset.filter (Finset V) (fun σ ↦ e ∈ cutMap G σ) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun σ ↦ e ∈ cutMap G σ) := by
    ext σ; simp
  rw [hf]

/-- Inner-product characterization of `safeSubspace G`: `T ∈ 𝒯_G` if and only if `(g_e, T) = 0`
for every edge `e ∈ G.edgeSet`. -/
theorem safeSubspace_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ safeSubspace G ↔ ∀ e ∈ G.edgeSet, inner ℝ (edgeIndicator G e) T = 0 := by
  classical
  rw [mem_safeSubspace_iff_sum_eq_zero]
  refine forall₂_congr fun e _ ↦ ?_
  rw [inner_edgeIndicator_left, Finset.sum_filter]

@[simp]
theorem mem_safeSubspace_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : EuclideanSpace ℝ (Finset V)) :
    T ∈ safeSubspace G ↔ ∀ e ∈ G.edgeSet, inner ℝ (edgeIndicator G e) T = 0 :=
  safeSubspace_def G T

/-- `safeSubspace G` equals the orthogonal complement of the span of `{g_e | e ∈ G.edgeSet}`. -/
theorem safeSubspace_eq_orthogonal_span {V : Type*} [Fintype V] (G : SimpleGraph V) :
    safeSubspace G =
      (Submodule.span ℝ (Set.range (fun e : G.edgeSet ↦ edgeIndicator G e.1)))ᗮ := by
  ext T
  rw [mem_safeSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · intro hT x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨e, he⟩, rfl⟩
      exact hT e he
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  · intro hT e he
    exact hT (edgeIndicator G e) (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)

/-- Characteristic vector `x_σ : S → ℝ` assigning `1` to elements of `σ` and `0` outside `σ`. -/
noncomputable def charVec {S : Type*} (σ : Finset S) : S → ℝ := by
  classical
  exact fun i ↦ if i ∈ σ then 1 else 0

/-- Definitional expansion of `charVec`. -/
theorem charVec_def {S : Type*} [DecidableEq S] (σ : Finset S) :
    charVec σ = fun i ↦ if i ∈ σ then 1 else 0 := by
  unfold charVec
  funext i
  by_cases hi : i ∈ σ <;> simp [hi]

@[simp]
theorem charVec_apply {S : Type*} [DecidableEq S] (σ : Finset S) (i : S) :
    charVec σ i = if i ∈ σ then 1 else 0 := by
  rw [charVec_def]

/-- Dot product of characteristic vectors equals the cardinality of the intersection:
`x_σ ⬝ᵥ x_τ = |σ ∩ τ|`. -/
theorem dotProduct_charVec {S : Type*} [Fintype S] [DecidableEq S] (σ τ : Finset S) :
    charVec σ ⬝ᵥ charVec τ = ((σ ∩ τ).card : ℝ) := by
  have hmul : ∀ i : S, charVec σ i * charVec τ i = if i ∈ σ ∩ τ then (1 : ℝ) else 0 := by
    intro i
    by_cases h1 : i ∈ σ <;> by_cases h2 : i ∈ τ <;> simp [h1, h2]
  simp_rw [dotProduct, hmul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- The linear boundary operator `ℰ : EuclideanSpace ℝ (Finset V) →ₗ[ℝ] (G.edgeSet → ℝ)` sending
each indicator basis element `[σ]` to the characteristic vector `x_{δσ}`. -/
noncomputable def cutLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    EuclideanSpace ℝ (Finset V) →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun T e := ∑ σ : Finset V, T σ * charVec (cutMap G σ) e.1
  map_add' T₁ T₂ := by
    ext e
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    ext e
    simp [mul_assoc, Finset.mul_sum]

/-- Definitional expansion of `cutLinearMap` as a linear combination of cut characteristic
vectors `x_{δσ}`. -/
theorem cutLinearMap_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : EuclideanSpace ℝ (Finset V)) (e : G.edgeSet) :
    cutLinearMap G T e = ∑ σ : Finset V, T σ * charVec (cutMap G σ) e.1 := by
  rfl

@[simp]
theorem cutLinearMap_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : EuclideanSpace ℝ (Finset V)) (e : G.edgeSet) :
    cutLinearMap G T e = inner ℝ (edgeIndicator G e.1) T := by
  classical
  rw [cutLinearMap_def, inner_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [charVec_apply, edgeIndicator_apply, mul_comm]

@[simp]
theorem cutLinearMap_indicatorBasis {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Finset V) :
    cutLinearMap G (indicatorBasis σ) = fun e : G.edgeSet ↦ charVec (cutMap G σ) e.1 := by
  classical
  ext e
  rw [cutLinearMap_apply, real_inner_comm, inner_indicatorBasis_left, edgeIndicator_apply,
    charVec_apply]

/-- Uniqueness of `cutLinearMap G` as the `ℝ`-linear map determined on the indicator basis by
`[σ] ↦ x_{δσ}`. -/
theorem cutLinearMap_eq_of_indicatorBasis {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : EuclideanSpace ℝ (Finset V) →ₗ[ℝ] (G.edgeSet → ℝ))
    (hL : ∀ σ : Finset V, L (indicatorBasis σ) = fun e : G.edgeSet ↦ charVec (cutMap G σ) e.1) :
    L = cutLinearMap G := by
  ext T e
  rw [eq_sum_indicatorBasis T, map_sum, map_sum]
  simp_rw [map_smul, hL, cutLinearMap_indicatorBasis]

/-- The codimension-one safe subspace `𝒯_G` is the kernel of the boundary operator `ℰ`. -/
theorem safeSubspace_eq_ker_cutLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    safeSubspace G = LinearMap.ker (cutLinearMap G) := by
  ext T
  rw [mem_safeSubspace_iff, LinearMap.mem_ker, funext_iff]
  simp only [cutLinearMap_apply, Pi.zero_apply, Subtype.forall]

end GraphCutAndSafeSubspace

end Papers.arxiv_2508_21276
