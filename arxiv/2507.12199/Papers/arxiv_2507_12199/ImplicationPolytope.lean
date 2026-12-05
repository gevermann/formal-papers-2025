module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# The Bipartite Implication Polytope and General $n$-Block Facets

This module formalizes the bipartite implication polytope $BIP(M)$, its vertex and bilinear
representations, $n$-block inequalities, and the general facet, implicit-equality, and linear
inequality descriptions of $BIP(M)$ from Appendix B.2 of `arXiv:2507.12199v1`.

Given finite index types `α`, `β`, `γ` and a map `M : α × β → γ`, we establish:
- the `{0, 1}` implication generator set `bipGenerators M`, its convex hull
  `bipartiteImplicationPolytope M`, the vertex map `bipVertex M`, and the vertex and bilinear sum
  characterizations of `BIP(M)`,
- $n$-block inequality data `NBlockData M`, validity of $n$-block inequalities on `BIP(M)`,
  induced exposed faces `nBlockFace`, and the combinatorial realization turning tight integer
  inequalities into $n$-blocks,
- the general facet classification, integer implicit-equality realization, and full linear
  inequality description of `BIP(M)` via $n$-block inequalities for surjective `M`.

## Main declarations

- `Papers.arxiv_2507_12199.bipGenerators`, `bipartiteImplicationPolytope`, `bipVertex`,
  `bipBilinearGenerators`: Definition of $BIP(M)$ and its vertex and bilinear descriptions.
- `Papers.arxiv_2507_12199.NBlockData`, `nBlockLHS`, `nBlockRHS`, `nBlockFace`: $n$-block
  inequality data and induced exposed faces.
- `Papers.arxiv_2507_12199.isFacet_bipartiteImplicationPolytope`,
  `exists_nBlockData_of_int_valid_eq`, `mem_bipartiteImplicationPolytope_iff_nBlock`: general
  facet, implicit-equality, and H-description theorems for $BIP(M)$.

## Source correspondence

- Definition of $BIP(M)$, vertex representation, and bilinear representation (`content.tex`
  lines 1441–1459): `bipGenerators`, `bipartiteImplicationPolytope`, `bipVertex`,
  `bipGenerators_eq_range_bipVertex`, `bipartiteImplicationPolytope_eq_convexHull_bilinear`.
- `ifthen:facets` and `eq:nblockieq` (`content.tex` lines 1466–1477): `NBlockData`,
  `isFacet_bipartiteImplicationPolytope`, `exists_nBlockData_of_int_valid_eq`,
  `mem_bipartiteImplicationPolytope_iff_nBlock`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open scoped Matrix

section BipartiteImplicationPolytope

variable {α β γ : Type*}

section VertexAPI

/-- The canonical `{0, 1}` vertex `(e_i, e_j, e_{M(i, j)})` of $BIP(M)$ associated with an index
pair `ij = (i, j) : α × β`. -/
noncomputable def bipVertex (M : α × β → γ) (ij : α × β) :
    (α → ℝ) × (β → ℝ) × (γ → ℝ) :=
  (fun i ↦ @ite ℝ (i = ij.1) (Classical.propDecidable _) 1 0,
   fun j ↦ @ite ℝ (j = ij.2) (Classical.propDecidable _) 1 0,
   fun l ↦ @ite ℝ (l = M ij) (Classical.propDecidable _) 1 0)

theorem bipVertex_def [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : α × β → γ) (ij : α × β) :
    bipVertex M ij =
      (fun i ↦ if i = ij.1 then 1 else 0,
       fun j ↦ if j = ij.2 then 1 else 0,
       fun l ↦ if l = M ij then 1 else 0) := by
  ext i <;> simp only [bipVertex] <;> congr 1

@[simp, grind =]
theorem bipVertex_fst_apply [DecidableEq α] (M : α × β → γ) (ij : α × β) (i : α) :
    (bipVertex M ij).1 i = if i = ij.1 then 1 else 0 := by
  simp only [bipVertex]
  congr 1

@[simp, grind =]
theorem bipVertex_snd_fst_apply [DecidableEq β] (M : α × β → γ) (ij : α × β) (j : β) :
    (bipVertex M ij).2.1 j = if j = ij.2 then 1 else 0 := by
  simp only [bipVertex]
  congr 1

@[simp, grind =]
theorem bipVertex_snd_snd_apply [DecidableEq γ] (M : α × β → γ) (ij : α × β) (l : γ) :
    (bipVertex M ij).2.2 l = if l = M ij then 1 else 0 := by
  simp only [bipVertex]
  congr 1

end VertexAPI

section BilinearAPI

variable [Fintype α] [Fintype β]

/-- Bilinear generator set of $BIP(M)$, consisting of binary points `(x, y, z)` with unit sums
`∑ x_i = 1`, `∑ y_j = 1`, and exact fiberwise bilinear equations
`z_l = ∑_{(i, j) ∈ M⁻¹(l)} x_i * y_j`. -/
def bipBilinearGenerators (M : α × β → γ) : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
    (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
    (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
    (∑ i, p.1 i = 1) ∧
    (∑ j, p.2.1 j = 1) ∧
    (∀ l, p.2.2 l =
      ∑ ij ∈ @Finset.filter (α × β) (fun ij ↦ M ij = l) (Classical.decPred _) Finset.univ,
        p.1 ij.1 * p.2.1 ij.2)}

theorem bipBilinearGenerators_def [DecidableEq γ] (M : α × β → γ) :
    bipBilinearGenerators M =
      {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
        (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
        (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
        (∑ i, p.1 i = 1) ∧
        (∑ j, p.2.1 j = 1) ∧
        (∀ l, p.2.2 l =
          ∑ ij ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l), p.1 ij.1 * p.2.1 ij.2)} := by
  have hflt : ∀ l : γ,
      @Finset.filter (α × β) (fun ij ↦ M ij = l) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun ij : α × β ↦ M ij = l) := fun l ↦ by
    ext ij
    simp
  simp_rw [bipBilinearGenerators, hflt]

@[simp, grind =]
theorem mem_bipBilinearGenerators_iff [DecidableEq γ]
    {M : α × β → γ} {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ bipBilinearGenerators M ↔
      (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
        (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
        (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
        (∑ i, p.1 i = 1) ∧
        (∑ j, p.2.1 j = 1) ∧
        (∀ l, p.2.2 l =
          ∑ ij ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l), p.1 ij.1 * p.2.1 ij.2) := by
  rw [bipBilinearGenerators_def]
  rfl

end BilinearAPI

variable [Fintype α] [Fintype β] [Fintype γ]

/-- Binary generator points `(x, y, z)` of the bipartite implication polytope $BIP(M)$, defined by
`x_i, y_j, z_l ∈ {0, 1}`, the implication constraints `x_i * y_j ≤ z_{M(i, j)}`, and the unit
simplex constraints `∑ x_i = 1`, `∑ y_j = 1`, `∑ z_l = 1`. -/
def bipGenerators (M : α × β → γ) : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
    (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
    (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
    (∀ i j, p.1 i * p.2.1 j ≤ p.2.2 (M (i, j))) ∧
    (∑ i, p.1 i = 1) ∧
    (∑ j, p.2.1 j = 1) ∧
    (∑ l, p.2.2 l = 1)}

theorem bipGenerators_def (M : α × β → γ) :
    bipGenerators M =
      {p | (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
        (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
        (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
        (∀ i j, p.1 i * p.2.1 j ≤ p.2.2 (M (i, j))) ∧
        (∑ i, p.1 i = 1) ∧
        (∑ j, p.2.1 j = 1) ∧
        (∑ l, p.2.2 l = 1)} := by
  rfl

@[simp, grind =]
theorem mem_bipGenerators_iff {M : α × β → γ} {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ bipGenerators M ↔
      (∀ i, p.1 i ∈ ({0, 1} : Set ℝ)) ∧
        (∀ j, p.2.1 j ∈ ({0, 1} : Set ℝ)) ∧
        (∀ l, p.2.2 l ∈ ({0, 1} : Set ℝ)) ∧
        (∀ i j, p.1 i * p.2.1 j ≤ p.2.2 (M (i, j))) ∧
        (∑ i, p.1 i = 1) ∧
        (∑ j, p.2.1 j = 1) ∧
        (∑ l, p.2.2 l = 1) := by
  rfl

/-- The **bipartite implication polytope** $BIP(M)$, defined as the real convex hull of
`bipGenerators M` in `(α → ℝ) × (β → ℝ) × (γ → ℝ)`. -/
def bipartiteImplicationPolytope (M : α × β → γ) :
    Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  convexHull ℝ (bipGenerators M)

theorem bipartiteImplicationPolytope_def (M : α × β → γ) :
    bipartiteImplicationPolytope M = convexHull ℝ (bipGenerators M) := by
  rfl

theorem convex_bipartiteImplicationPolytope (M : α × β → γ) :
    Convex ℝ (bipartiteImplicationPolytope M) :=
  convex_convexHull ℝ (bipGenerators M)

private lemma exists_eq_ite_of_binary_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ}
    (hv : ∀ i, v i ∈ ({0, 1} : Set ℝ)) (hsum : ∑ i, v i = 1) :
    ∃ i₀ : ι, v = fun i ↦ if i = i₀ then 1 else 0 := by
  have hnonneg : ∀ i, 0 ≤ v i := fun i ↦ by
    rcases Set.mem_insert_iff.mp (hv i) with h0 | h1
    · simp [h0]
    · rw [Set.mem_singleton_iff] at h1
      simp [h1]
  have hex : ∃ i₀ : ι, v i₀ = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i, v i = 0 := fun i ↦ by
      rcases Set.mem_insert_iff.mp (hv i) with h0 | h1
      · exact h0
      · rw [Set.mem_singleton_iff] at h1
        exact False.elim (hall i h1)
    simp [hzero] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, funext fun i ↦ ?_⟩
  by_cases h : i = i₀
  · simp [h, hi₀]
  · simp only [h, ↓reduceIte]
    have herase : ∑ k ∈ Finset.univ.erase i₀, v k = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀)
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp herase i
      (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)

theorem bipVertex_mem_bipGenerators (M : α × β → γ) (ij : α × β) :
    bipVertex M ij ∈ bipGenerators M := by
  classical
  rw [mem_bipGenerators_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, fun i j ↦ ?_, by simp, by simp, by simp⟩
  · by_cases h : i = ij.1 <;> simp [h]
  · by_cases h : j = ij.2 <;> simp [h]
  · by_cases h : l = M ij <;> simp [h]
  · simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply]
    split_ifs with hi hj hm
    · linarith
    · exfalso
      apply hm
      rcases ij with ⟨i', j'⟩
      subst hi hj
      rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

theorem bipVertex_mem_bipartiteImplicationPolytope (M : α × β → γ) (ij : α × β) :
    bipVertex M ij ∈ bipartiteImplicationPolytope M :=
  subset_convexHull ℝ (bipGenerators M) (bipVertex_mem_bipGenerators M ij)

/-- The binary implication generators of $BIP(M)$ coincide with the vertex set
`{bipVertex M ij | ij : α × β}`. -/
theorem bipGenerators_eq_range_bipVertex (M : α × β → γ) :
    bipGenerators M = Set.range (bipVertex M) := by
  classical
  ext p
  constructor
  · intro hp
    rcases p with ⟨x, y, z⟩
    rw [mem_bipGenerators_iff] at hp
    rcases hp with ⟨hx01, hy01, hz01, himp, hxsum, hysum, hzsum⟩
    obtain ⟨i₀, hpx⟩ := exists_eq_ite_of_binary_sum_one hx01 hxsum
    obtain ⟨j₀, hpy⟩ := exists_eq_ite_of_binary_sum_one hy01 hysum
    obtain ⟨l₀, hpz⟩ := exists_eq_ite_of_binary_sum_one hz01 hzsum
    change x = _ at hpx
    change y = _ at hpy
    change z = _ at hpz
    have hMij : l₀ = M (i₀, j₀) := by
      have hle : x i₀ * y j₀ ≤ z (M (i₀, j₀)) := himp i₀ j₀
      rw [hpx, hpy, hpz] at hle
      simp only [↓reduceIte, mul_one] at hle
      by_contra hne
      have : (1 : ℝ) ≤ 0 := by simpa [Ne.symm hne] using hle
      linarith
    refine ⟨(i₀, j₀), ?_⟩
    simp only [bipVertex_def, Prod.mk.injEq]
    exact ⟨hpx.symm, hpy.symm, by rw [hpz, hMij]⟩
  · rintro ⟨ij, rfl⟩
    exact bipVertex_mem_bipGenerators M ij

/-- Vertex representation of the bipartite implication polytope:
$BIP(M) = \mathrm{conv}\{(e_i, e_j, e_{M(i, j)}) : (i, j) \in \alpha \times \beta\}$. -/
theorem bipartiteImplicationPolytope_eq_convexHull_range (M : α × β → γ) :
    bipartiteImplicationPolytope M = convexHull ℝ (Set.range (bipVertex M)) := by
  rw [bipartiteImplicationPolytope_def, bipGenerators_eq_range_bipVertex]

theorem isPolytope_bipartiteImplicationPolytope (M : α × β → γ) :
    Convex.IsPolytope (bipartiteImplicationPolytope M) := by
  classical
  rw [bipartiteImplicationPolytope_eq_convexHull_range]
  have himg : ((Finset.univ.image (bipVertex M) : Finset _) : Set _) = Set.range (bipVertex M) := by
    ext p
    simp
  rw [← himg]
  exact Convex.isPolytope_convexHull_finset _

omit [Fintype γ] in
private lemma sum_filter_ite_mul_ite [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : α × β → γ) (i₀ : α) (j₀ : β) (l : γ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l),
      (if ij.1 = i₀ then (1 : ℝ) else 0) * (if ij.2 = j₀ then 1 else 0)) =
      if l = M (i₀, j₀) then 1 else 0 := by
  split_ifs with hl
  · rw [Finset.sum_eq_single (i₀, j₀)]
    · simp
    · intro ij _ hij
      split_ifs with h1 h2
      · exact False.elim (hij (Prod.ext h1 h2))
      · ring
      · ring
      · ring
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.symm⟩))
  · refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hM : M ij = l := (Finset.mem_filter.mp hij).2
    split_ifs with h1 h2
    · exfalso
      have hij_eq : ij = (i₀, j₀) := Prod.ext h1 h2
      rw [hij_eq] at hM
      exact hl hM.symm
    · ring
    · ring
    · ring

/-- Equivalence between the bilinear generator formulation and the implication generator
formulation of $BIP(M)$. -/
theorem bipBilinearGenerators_eq_bipGenerators (M : α × β → γ) :
    bipBilinearGenerators M = bipGenerators M := by
  classical
  rw [bipGenerators_eq_range_bipVertex]
  ext p
  constructor
  · intro hp
    rcases p with ⟨x, y, z⟩
    rw [mem_bipBilinearGenerators_iff] at hp
    rcases hp with ⟨hx01, hy01, _, hxsum, hysum, hzbil⟩
    obtain ⟨i₀, hpx⟩ := exists_eq_ite_of_binary_sum_one hx01 hxsum
    obtain ⟨j₀, hpy⟩ := exists_eq_ite_of_binary_sum_one hy01 hysum
    change x = _ at hpx
    change y = _ at hpy
    refine ⟨(i₀, j₀), ?_⟩
    simp only [bipVertex_def, Prod.mk.injEq]
    refine ⟨hpx.symm, hpy.symm, funext fun l ↦ ?_⟩
    have hzl : z l = ∑ ij ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l), x ij.1 * y ij.2 :=
      hzbil l
    have hxy : ∀ ij : α × β, x ij.1 * y ij.2 =
        (if ij.1 = i₀ then (1 : ℝ) else 0) * (if ij.2 = j₀ then 1 else 0) := fun ij ↦ by
      rw [hpx, hpy]
    rw [hzl]
    simp_rw [hxy]
    exact (sum_filter_ite_mul_ite M i₀ j₀ l).symm
  · rintro ⟨⟨i₀, j₀⟩, rfl⟩
    rw [mem_bipBilinearGenerators_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, by simp, by simp, fun l ↦ ?_⟩
    · by_cases h : i = i₀ <;> simp [h]
    · by_cases h : j = j₀ <;> simp [h]
    · by_cases h : l = M (i₀, j₀) <;> simp [h]
    · simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply]
      exact (sum_filter_ite_mul_ite M i₀ j₀ l).symm

/-- Equivalent convex-hull characterization of $BIP(M)$ via bilinear fiber equations. -/
theorem bipartiteImplicationPolytope_eq_convexHull_bilinear (M : α × β → γ) :
    bipartiteImplicationPolytope M = convexHull ℝ (bipBilinearGenerators M) := by
  rw [bipBilinearGenerators_eq_bipGenerators, bipartiteImplicationPolytope_def]

/-- Convex-combination characterization of membership in $BIP(M)$ via nonnegative weights on
`α × β`. -/
theorem mem_bipartiteImplicationPolytope_iff_exists_weights
    {M : α × β → γ} {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ bipartiteImplicationPolytope M ↔
      ∃ w : α × β → ℝ, (∀ ij, 0 ≤ w ij) ∧ ∑ ij, w ij = 1 ∧ p = ∑ ij, w ij • bipVertex M ij := by
  classical
  rw [bipartiteImplicationPolytope_eq_convexHull_range]
  let S : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
    {q | ∃ w : α × β → ℝ, (∀ ij, 0 ≤ w ij) ∧ ∑ ij, w ij = 1 ∧ q = ∑ ij, w ij • bipVertex M ij}
  change p ∈ convexHull ℝ (Set.range (bipVertex M)) ↔ p ∈ S
  constructor
  · refine fun hp ↦ convexHull_min ?_ ?_ hp
    · rintro _ ⟨ij₀, rfl⟩
      refine ⟨fun ij ↦ if ij = ij₀ then 1 else 0, fun ij ↦ ?_, by simp, ?_⟩
      · by_cases h : ij = ij₀ <;> simp [h]
      · simp
    · rintro q₁ ⟨w₁, hw₁_nn, hw₁_sum, rfl⟩ q₂ ⟨w₂, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
      refine ⟨fun ij ↦ a * w₁ ij + b * w₂ ij,
        fun ij ↦ add_nonneg (mul_nonneg ha (hw₁_nn ij)) (mul_nonneg hb (hw₂_nn ij)), ?_, ?_⟩
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
      · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull (s := Set.range (bipVertex M))
      (Finset.univ : Finset (α × β)) (w := w) (z := bipVertex M)
      (fun ij _ ↦ hw_nn ij) (by linarith) (fun ij _ ↦ Set.mem_range_self ij)
    simpa [Finset.centerMass, hw_sum] using hcm

lemma coords_of_mem_bipartiteImplicationPolytope
    {M : α × β → γ} {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)}
    (hp : p ∈ bipartiteImplicationPolytope M) :
    (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ (∀ l, 0 ≤ p.2.2 l) ∧
      (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ (∑ l, p.2.2 l = 1) := by
  classical
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hp
  have hf1 : ∀ i, (∑ ij : α × β, w ij • bipVertex M ij).1 i =
      ∑ ij : α × β, w ij * (bipVertex M ij).1 i := fun i ↦ by
    simp [Prod.fst_sum]
  have hf2 : ∀ j, (∑ ij : α × β, w ij • bipVertex M ij).2.1 j =
      ∑ ij : α × β, w ij * (bipVertex M ij).2.1 j := fun j ↦ by
    simp [Prod.fst_sum, Prod.snd_sum]
  have hf3 : ∀ l, (∑ ij : α × β, w ij • bipVertex M ij).2.2 l =
      ∑ ij : α × β, w ij * (bipVertex M ij).2.2 l := fun l ↦ by
    simp [Prod.snd_sum]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, ?_, ?_, ?_⟩
  · rw [hf1 i]
    refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw_nn ij) ?_
    by_cases h : i = ij.1 <;> simp [h]
  · rw [hf2 j]
    refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw_nn ij) ?_
    by_cases h : j = ij.2 <;> simp [h]
  · rw [hf3 l]
    refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw_nn ij) ?_
    by_cases h : l = M ij <;> simp [h]
  · simp_rw [hf1]
    rw [Finset.sum_comm]
    simp [hw_sum]
  · simp_rw [hf2]
    rw [Finset.sum_comm]
    simp [hw_sum]
  · simp_rw [hf3]
    rw [Finset.sum_comm]
    simp [hw_sum]

end BipartiteImplicationPolytope

/-! ### $n$-Block Inequalities and Combinatorial Realization -/

section NBlockInequalities

variable {α β γ : Type*}

section CoeffAPI

variable [Fintype α] [Fintype β]

/-- Maximum block-overlap count $c_l = \max_{(i, j) \in M^{-1}(l)} |\{k \in [n] : (i, j) \in I_k
\times J_k\}|$ associated with families `I : Fin n → Finset α` and `J : Fin n → Finset β`. -/
noncomputable def nBlockCoeff (M : α × β → γ) {n : ℕ}
    (I : Fin n → Finset α) (J : Fin n → Finset β) (l : γ) : ℕ :=
  (@Finset.filter (α × β) (fun ij ↦ M ij = l) (Classical.decPred _) Finset.univ).sup fun ij ↦
    (@Finset.filter (Fin n) (fun k ↦ ij.1 ∈ I k ∧ ij.2 ∈ J k)
      (Classical.decPred _) Finset.univ).card

@[simp, grind =]
theorem nBlockCoeff_apply [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : α × β → γ) {n : ℕ} (I : Fin n → Finset α) (J : Fin n → Finset β) (l : γ) :
    nBlockCoeff M I J l =
      (Finset.univ.filter fun ij : α × β ↦ M ij = l).sup fun ij ↦
        (Finset.univ.filter fun k : Fin n ↦ ij.1 ∈ I k ∧ ij.2 ∈ J k).card := by
  simp only [nBlockCoeff]
  have h1 : @Finset.filter (α × β) (fun ij ↦ M ij = l) (Classical.decPred _) Finset.univ =
      Finset.univ.filter fun ij : α × β ↦ M ij = l := by
    ext ij
    simp
  rw [h1]
  refine Finset.sup_congr rfl fun ij _ ↦ ?_
  congr 1
  ext k
  simp

/-- Combinatorial data specifying an **$n$-block inequality** for $BIP(M)$: a positive block count
`n ≥ 1`, an antitone chain `I_n ⊆ ⋯ ⊆ I_1` in `α`, a monotone chain `J_1 ⊆ ⋯ ⊆ J_n` in `β`, and
the normalization `min_l c_l = 0` (`∃ l, c_l = 0`). -/
structure NBlockData (M : α × β → γ) where
  /-- Number of blocks `n` in the $n$-block inequality. -/
  n : ℕ
  /-- Positivity of the block count (`1 ≤ n`). -/
  hn : 1 ≤ n
  /-- Antitone family of left-shore subsets `I_k ⊆ α`. -/
  I : Fin n → Finset α
  /-- Monotone family of right-shore subsets `J_k ⊆ β`. -/
  J : Fin n → Finset β
  /-- Antitonicity `I_n ⊆ ⋯ ⊆ I_1`. -/
  hI : Antitone I
  /-- Monotonicity `J_1 ⊆ ⋯ ⊆ J_n`. -/
  hJ : Monotone J
  /-- Normalization `min_l c_l = 0` (`∃ l, c_l = 0`). -/
  hmin : ∃ l : γ, nBlockCoeff M I J l = 0

/-- Overlap coefficient `c_l` of an $n$-block configuration `B : NBlockData M`. -/
noncomputable def NBlockData.c {M : α × β → γ} (B : NBlockData M) (l : γ) : ℕ :=
  nBlockCoeff M B.I B.J l

theorem NBlockData.c_def {M : α × β → γ} (B : NBlockData M) :
    B.c = nBlockCoeff M B.I B.J := by
  rfl

@[simp, grind =]
theorem NBlockData.c_apply {M : α × β → γ} (B : NBlockData M) (l : γ) :
    B.c l = nBlockCoeff M B.I B.J l := by
  rfl

/-- Left-hand side $\sum_{m=1}^n (x(I_m) + y(J_m))$ of the $n$-block inequality. -/
def nBlockLHS {M : α × β → γ} (B : NBlockData M)
    (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) : ℝ :=
  ∑ m : Fin B.n, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j))

theorem nBlockLHS_def {M : α × β → γ} (B : NBlockData M) :
    nBlockLHS B = fun p ↦ ∑ m : Fin B.n, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j)) := by
  rfl

@[simp, grind =]
theorem nBlockLHS_apply {M : α × β → γ} (B : NBlockData M)
    (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    nBlockLHS B p = ∑ m : Fin B.n, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j)) := by
  rfl

private lemma nBlockLHS_eq_sum_card [DecidableEq α] [DecidableEq β]
    {M : α × β → γ} (B : NBlockData M) (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    nBlockLHS B p =
      (∑ i : α, ((Finset.univ.filter fun m : Fin B.n ↦ i ∈ B.I m).card : ℝ) * p.1 i) +
        (∑ j : β, ((Finset.univ.filter fun m : Fin B.n ↦ j ∈ B.J m).card : ℝ) * p.2.1 j) := by
  rw [nBlockLHS_apply, Finset.sum_add_distrib]
  congr 1
  · have h1 : ∀ m : Fin B.n, ∑ i ∈ B.I m, p.1 i = ∑ i : α, if i ∈ B.I m then p.1 i else 0 :=
      fun m ↦ by simp [Finset.sum_ite_mem]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite]
  · have h2 : ∀ m : Fin B.n, ∑ j ∈ B.J m, p.2.1 j =
        ∑ j : β, if j ∈ B.J m then p.2.1 j else 0 :=
      fun m ↦ by simp [Finset.sum_ite_mem]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_ite]

end CoeffAPI

variable [Fintype α] [Fintype β] [Fintype γ]

/-- Right-hand side $\sum_{l \in \gamma} c_l z_l + n$ of the $n$-block inequality. -/
noncomputable def nBlockRHS {M : α × β → γ} (B : NBlockData M)
    (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) : ℝ :=
  (∑ l : γ, (B.c l : ℝ) * p.2.2 l) + (B.n : ℝ)

theorem nBlockRHS_def {M : α × β → γ} (B : NBlockData M) :
    nBlockRHS B = fun p ↦ (∑ l : γ, (B.c l : ℝ) * p.2.2 l) + (B.n : ℝ) := by
  rfl

@[simp, grind =]
theorem nBlockRHS_apply {M : α × β → γ} (B : NBlockData M)
    (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    nBlockRHS B p = (∑ l : γ, (B.c l : ℝ) * p.2.2 l) + (B.n : ℝ) := by
  rfl

/-- Face of $BIP(M)$ induced by an $n$-block inequality `B : NBlockData M`. -/
noncomputable def nBlockFace {M : α × β → γ} (B : NBlockData M) :
    Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  {p ∈ bipartiteImplicationPolytope M | nBlockLHS B p = nBlockRHS B p}

theorem nBlockFace_def {M : α × β → γ} (B : NBlockData M) :
    nBlockFace B = {p ∈ bipartiteImplicationPolytope M | nBlockLHS B p = nBlockRHS B p} := by
  rfl

@[simp, grind =]
theorem mem_nBlockFace_iff {M : α × β → γ} {B : NBlockData M}
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ nBlockFace B ↔ p ∈ bipartiteImplicationPolytope M ∧ nBlockLHS B p = nBlockRHS B p := by
  rfl

private lemma nBlockLHS_bipVertex_le {M : α × β → γ} (B : NBlockData M) (ij : α × β) :
    nBlockLHS B (bipVertex M ij) ≤ nBlockRHS B (bipVertex M ij) := by
  classical
  rcases ij with ⟨i₀, j₀⟩
  have hLHS : nBlockLHS B (bipVertex M (i₀, j₀)) =
      ∑ m : Fin B.n, ((if i₀ ∈ B.I m then (1 : ℝ) else 0) +
        (if j₀ ∈ B.J m then (1 : ℝ) else 0)) := by
    rw [nBlockLHS_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Finset.sum_ite_eq']
  have hRHS : nBlockRHS B (bipVertex M (i₀, j₀)) = (B.c (M (i₀, j₀)) : ℝ) + (B.n : ℝ) := by
    rw [nBlockRHS_apply]
    simp
  rw [hLHS, hRHS]
  have hstep : ∑ m : Fin B.n, ((if i₀ ∈ B.I m then (1 : ℝ) else 0) +
      (if j₀ ∈ B.J m then (1 : ℝ) else 0)) ≤
      ∑ m : Fin B.n, ((1 : ℝ) + if i₀ ∈ B.I m ∧ j₀ ∈ B.J m then 1 else 0) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hi : i₀ ∈ B.I m <;> by_cases hj : j₀ ∈ B.J m <;> simp [hi, hj]
  have hcard_sum : ∑ m : Fin B.n, ((1 : ℝ) + if i₀ ∈ B.I m ∧ j₀ ∈ B.J m then 1 else 0) =
      (B.n : ℝ) +
        ((Finset.univ.filter fun m : Fin B.n ↦ i₀ ∈ B.I m ∧ j₀ ∈ B.J m).card : ℝ) := by
    rw [Finset.sum_add_distrib]
    simp
  have hmem : (i₀, j₀) ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = M (i₀, j₀)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (i₀, j₀), rfl⟩
  have hle_sup : (Finset.univ.filter fun m : Fin B.n ↦ i₀ ∈ B.I m ∧ j₀ ∈ B.J m).card ≤
      B.c (M (i₀, j₀)) := by
    rw [NBlockData.c_apply, nBlockCoeff_apply]
    exact Finset.le_sup (f := fun ij : α × β ↦
      (Finset.univ.filter fun k : Fin B.n ↦ ij.1 ∈ B.I k ∧ ij.2 ∈ B.J k).card) hmem
  have hcast : ((Finset.univ.filter fun m : Fin B.n ↦ i₀ ∈ B.I m ∧ j₀ ∈ B.J m).card : ℝ) ≤
      (B.c (M (i₀, j₀)) : ℝ) := by
    exact_mod_cast hle_sup
  linarith

private noncomputable def bipLinearFunctional
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) :
    StrongDual ℝ ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (∑ i, a i * p.1 i) + (∑ j, b j * p.2.1 j) + (∑ l, c l * p.2.2 l)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm _ r, mul_assoc, ← Finset.mul_sum]
        ring }

@[simp]
private lemma bipLinearFunctional_apply
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    bipLinearFunctional a b c p =
      (∑ i, a i * p.1 i) + (∑ j, b j * p.2.1 j) + (∑ l, c l * p.2.2 l) :=
  rfl

private lemma isExposed_setOf_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P : Set E} (φ : StrongDual ℝ E) (δ : ℝ) (hle : ∀ p ∈ P, φ p ≤ δ) :
    IsExposed ℝ P {p ∈ P | φ p = δ} := by
  rintro ⟨x₀, hx₀P, hx₀eq⟩
  refine ⟨φ, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxP, hxeq⟩
    exact ⟨hxP, fun y hyP ↦ (hle y hyP).trans hxeq.symm.le⟩
  · rintro x ⟨hxP, hmax⟩
    exact ⟨hxP, le_antisymm (hle x hxP) (hx₀eq ▸ hmax x₀ hx₀P)⟩

/-- Validity of every $n$-block inequality on the bipartite implication polytope $BIP(M)$. -/
theorem nBlockLHS_le_nBlockRHS {M : α × β → γ} (B : NBlockData M)
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} (hp : p ∈ bipartiteImplicationPolytope M) :
    nBlockLHS B p ≤ nBlockRHS B p := by
  classical
  let φ := bipLinearFunctional
    (fun i ↦ ((Finset.univ.filter fun m : Fin B.n ↦ i ∈ B.I m).card : ℝ))
    (fun j ↦ ((Finset.univ.filter fun m : Fin B.n ↦ j ∈ B.J m).card : ℝ))
    (fun l ↦ -(B.c l : ℝ))
  have hφ : ∀ q, φ q ≤ (B.n : ℝ) ↔ nBlockLHS B q ≤ nBlockRHS B q := fun q ↦ by
    simp only [φ, bipLinearFunctional_apply, neg_mul, Finset.sum_neg_distrib,
      ← nBlockLHS_eq_sum_card B q, nBlockRHS_apply]
    constructor <;> intro h <;> linarith
  rw [← hφ p]
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hp
  rw [map_sum]
  calc
    ∑ ij : α × β, φ (w ij • bipVertex M ij)
      = ∑ ij : α × β, w ij * φ (bipVertex M ij) := by
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ ≤ ∑ ij : α × β, w ij * (B.n : ℝ) := by
          refine Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn ij)
          exact (hφ (bipVertex M ij)).mpr (nBlockLHS_bipVertex_le B ij)
    _ = (B.n : ℝ) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Every $n$-block inequality induces an exposed face of $BIP(M)$. -/
theorem isExposed_nBlockFace {M : α × β → γ} (B : NBlockData M) :
    IsExposed ℝ (bipartiteImplicationPolytope M) (nBlockFace B) := by
  classical
  let φ := bipLinearFunctional
    (fun i ↦ ((Finset.univ.filter fun m : Fin B.n ↦ i ∈ B.I m).card : ℝ))
    (fun j ↦ ((Finset.univ.filter fun m : Fin B.n ↦ j ∈ B.J m).card : ℝ))
    (fun l ↦ -(B.c l : ℝ))
  have hφ_eq : ∀ q, φ q = (B.n : ℝ) ↔ nBlockLHS B q = nBlockRHS B q := fun q ↦ by
    simp only [φ, bipLinearFunctional_apply, neg_mul, Finset.sum_neg_distrib,
      ← nBlockLHS_eq_sum_card B q, nBlockRHS_apply]
    constructor <;> intro h <;> linarith
  have hface : nBlockFace B = {q ∈ bipartiteImplicationPolytope M | φ q = (B.n : ℝ)} := by
    ext q
    simp [mem_nBlockFace_iff, hφ_eq q]
  rw [hface]
  refine isExposed_setOf_eq_of_le φ (B.n : ℝ) fun q hq ↦ ?_
  have hle := nBlockLHS_le_nBlockRHS B hq
  simp only [φ, bipLinearFunctional_apply, neg_mul, Finset.sum_neg_distrib,
    ← nBlockLHS_eq_sum_card B q, nBlockRHS_apply] at hle ⊢
  linarith

private lemma card_fin_filter_Ico {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    (Finset.univ.filter fun m : Fin n ↦ m.1 + 1 ≤ r ∧ n - m.1 ≤ s).card =
      Int.toNat ((r : ℤ) + (s : ℤ) - (n : ℤ)) := by
  have heq : (Finset.univ.filter fun m : Fin n ↦ m.1 + 1 ≤ r ∧ n - m.1 ≤ s).card =
      (Finset.Ico (n - s) r).card := by
    refine Finset.card_bij (fun (m : Fin n) _ ↦ m.1) ?_ ?_ ?_
    · intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ hval
      exact Fin.ext hval
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp
      omega
  rw [heq, Nat.card_Ico]
  omega

/-- **Key Algebraic Combinatorics Realization Lemma**: any integer tuple `(a, b, c, d)` with
`0 ≤ c`, `∃ l, c l = 0`, and `c l = max_{M(i, j) = l} (a i + b j - d)` is realized by an
`NBlockData M` whose slack on the simplex hyperplane `∑ x_i = 1, ∑ y_j = 1` matches
`(∑ c_l z_l + d) - (∑ a_i x_i + ∑ b_j y_j)` identically. -/
private lemma exists_nBlockData_of_int_tight [Nonempty α] [Nonempty β]
    {M : α × β → γ} (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (d : ℤ)
    (hc_zero : ∃ l, c l = 0) (hc_nonneg : ∀ l, 0 ≤ c l)
    (hc_le : ∀ ij : α × β, a ij.1 + b ij.2 - d ≤ c (M ij))
    (hc_tight : ∀ l : γ, ∃ ij : α × β, M ij = l ∧ a ij.1 + b ij.2 - d = c l) :
    ∃ B : NBlockData M,
      (∀ l, (B.c l : ℤ) = c l) ∧
      ∀ p : (α → ℝ) × (β → ℝ) × (γ → ℝ),
        ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 →
          nBlockLHS B p - nBlockRHS B p =
            (∑ i, (a i : ℝ) * p.1 i) + (∑ j, (b j : ℝ) * p.2.1 j) -
              (∑ l, (c l : ℝ) * p.2.2 l) - (d : ℝ) := by
  classical
  let Mx : ℤ := max 0 (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ -a i)
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ b j - d))
  let My : ℤ := max 0 (max (Finset.univ.sup' Finset.univ_nonempty fun j ↦ -b j)
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i - d))
  let μx : ℤ := Mx + max 0 (1 - d)
  let μy : ℤ := My
  have hMx0 : 0 ≤ Mx := le_max_left _ _
  have hMy0 : 0 ≤ My := le_max_left _ _
  have ha_nn : ∀ i, 0 ≤ a i + μx := fun i ↦ by
    have h1 : -a i ≤ Mx := le_trans (Finset.le_sup' (fun i ↦ -a i) (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : 0 ≤ max 0 (1 - d) := le_max_left _ _
    dsimp [μx]
    omega
  have hb_nn : ∀ j, 0 ≤ b j + μy := fun j ↦ by
    have h1 : -b j ≤ My := le_trans (Finset.le_sup' (fun j ↦ -b j) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp [μy]
    omega
  have ha_ub : ∀ i, a i + μx ≤ d + μx + μy := fun i ↦ by
    have h1 : a i - d ≤ My := le_trans (Finset.le_sup' (fun i ↦ a i - d) (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp [μy]
    omega
  have hb_ub : ∀ j, b j + μy ≤ d + μx + μy := fun j ↦ by
    have h1 : b j - d ≤ Mx := le_trans (Finset.le_sup' (fun j ↦ b j - d) (Finset.mem_univ j))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 0 ≤ max 0 (1 - d) := le_max_left _ _
    dsimp [μx]
    omega
  have hn_pos : 1 ≤ d + μx + μy := by
    have h2 : 1 - d ≤ max 0 (1 - d) := le_max_right _ _
    dsimp [μx, μy]
    omega
  let n : ℕ := (d + μx + μy).toNat
  have hn_cast : (n : ℤ) = d + μx + μy := Int.toNat_of_nonneg (by omega)
  have hn1 : 1 ≤ n := by omega
  let a' : α → ℕ := fun i ↦ (a i + μx).toNat
  let b' : β → ℕ := fun j ↦ (b j + μy).toNat
  have ha'_cast : ∀ i, (a' i : ℤ) = a i + μx := fun i ↦ Int.toNat_of_nonneg (ha_nn i)
  have hb'_cast : ∀ j, (b' j : ℤ) = b j + μy := fun j ↦ Int.toNat_of_nonneg (hb_nn j)
  have ha'_le : ∀ i, a' i ≤ n := fun i ↦ by
    have h1 := ha'_cast i
    have h2 := ha_ub i
    omega
  have hb'_le : ∀ j, b' j ≤ n := fun j ↦ by
    have h1 := hb'_cast j
    have h2 := hb_ub j
    omega
  let I : Fin n → Finset α := fun m ↦ Finset.univ.filter fun i ↦ m.1 + 1 ≤ a' i
  let J : Fin n → Finset β := fun m ↦ Finset.univ.filter fun j ↦ n - m.1 ≤ b' j
  have hI_anti : Antitone I := fun m₁ m₂ hm i hi ↦ by
    have hle : m₁.1 ≤ m₂.1 := hm
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
  have hJ_mono : Monotone J := fun m₁ m₂ hm j hj ↦ by
    have hle : m₁.1 ≤ m₂.1 := hm
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
  have hcard_IJ : ∀ i j,
      (Finset.univ.filter fun m : Fin n ↦ i ∈ I m ∧ j ∈ J m).card =
        Int.toNat (a i + b j - d) := fun i j ↦ by
    have hfilt : (Finset.univ.filter fun m : Fin n ↦ i ∈ I m ∧ j ∈ J m) =
        Finset.univ.filter fun m : Fin n ↦ m.1 + 1 ≤ a' i ∧ n - m.1 ≤ b' j := by
      ext m
      simp [I, J]
    rw [hfilt, card_fin_filter_Ico (ha'_le i) (hb'_le j)]
    congr 1
    have := ha'_cast i
    have := hb'_cast j
    omega
  have hcard_I : ∀ i, (Finset.univ.filter fun m : Fin n ↦ i ∈ I m).card = a' i := fun i ↦ by
    have hfilt : (Finset.univ.filter fun m : Fin n ↦ i ∈ I m) =
        Finset.univ.filter fun m : Fin n ↦ m.1 + 1 ≤ a' i ∧ n - m.1 ≤ n := by
      ext m
      simp [I]
    rw [hfilt, card_fin_filter_Ico (ha'_le i) le_rfl]
    have := ha'_le i
    omega
  have hcard_J : ∀ j, (Finset.univ.filter fun m : Fin n ↦ j ∈ J m).card = b' j := fun j ↦ by
    have hfilt : (Finset.univ.filter fun m : Fin n ↦ j ∈ J m) =
        Finset.univ.filter fun m : Fin n ↦ m.1 + 1 ≤ n ∧ n - m.1 ≤ b' j := by
      ext m
      have hm : m.1 < n := m.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, J]
      omega
    rw [hfilt, card_fin_filter_Ico le_rfl (hb'_le j)]
    have := hb'_le j
    omega
  have hcoeff : ∀ l, nBlockCoeff M I J l = (c l).toNat := fun l ↦ by
    rw [nBlockCoeff_apply]
    apply le_antisymm
    · refine Finset.sup_le fun ij hij ↦ ?_
      have hM : M ij = l := (Finset.mem_filter.mp hij).2
      rw [hcard_IJ ij.1 ij.2]
      have hle := hc_le ij
      rw [hM] at hle
      omega
    · obtain ⟨ij₀, hM₀, heq₀⟩ := hc_tight l
      have hmem : ij₀ ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ij₀, hM₀⟩
      have hval := hcard_IJ ij₀.1 ij₀.2
      rw [heq₀] at hval
      rw [← hval]
      exact Finset.le_sup (f := fun ij : α × β ↦
        (Finset.univ.filter fun k : Fin n ↦ ij.1 ∈ I k ∧ ij.2 ∈ J k).card) hmem
  have hmin : ∃ l, nBlockCoeff M I J l = 0 := by
    obtain ⟨l₀, hl₀⟩ := hc_zero
    exact ⟨l₀, by rw [hcoeff l₀, hl₀]; rfl⟩
  let B : NBlockData M := ⟨n, hn1, I, J, hI_anti, hJ_mono, hmin⟩
  have hBc_int : ∀ l, (B.c l : ℤ) = c l := fun l ↦ by
    rw [NBlockData.c_apply, hcoeff l]
    exact Int.toNat_of_nonneg (hc_nonneg l)
  refine ⟨B, hBc_int, fun p hpx hpy ↦ ?_⟩
  rw [nBlockLHS_eq_sum_card B p, nBlockRHS_apply]
  have hsumI : ∑ i : α, ((Finset.univ.filter fun m : Fin B.n ↦ i ∈ B.I m).card : ℝ) * p.1 i =
      (∑ i : α, (a i : ℝ) * p.1 i) + (μx : ℝ) := by
    have h1 : ∀ i : α, ((Finset.univ.filter fun m : Fin B.n ↦ i ∈ B.I m).card : ℝ) =
        (a i : ℝ) + (μx : ℝ) := fun i ↦ by
      change ((Finset.univ.filter fun m : Fin n ↦ i ∈ I m).card : ℝ) = _
      rw [hcard_I i]
      exact_mod_cast ha'_cast i
    simp_rw [h1, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hpx, mul_one]
  have hsumJ : ∑ j : β, ((Finset.univ.filter fun m : Fin B.n ↦ j ∈ B.J m).card : ℝ) * p.2.1 j =
      (∑ j : β, (b j : ℝ) * p.2.1 j) + (μy : ℝ) := by
    have h1 : ∀ j : β, ((Finset.univ.filter fun m : Fin B.n ↦ j ∈ B.J m).card : ℝ) =
        (b j : ℝ) + (μy : ℝ) := fun j ↦ by
      change ((Finset.univ.filter fun m : Fin n ↦ j ∈ J m).card : ℝ) = _
      rw [hcard_J j]
      exact_mod_cast hb'_cast j
    simp_rw [h1, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hpy, mul_one]
  have hsumC : ∑ l : γ, (B.c l : ℝ) * p.2.2 l = ∑ l : γ, (c l : ℝ) * p.2.2 l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc_real : ((B.c l : ℕ) : ℝ) = (c l : ℝ) := by exact_mod_cast hBc_int l
    rw [hc_real]
  have hn_real : (B.n : ℝ) = (d : ℝ) + (μx : ℝ) + (μy : ℝ) := by
    change (n : ℝ) = _
    exact_mod_cast hn_cast
  rw [hsumI, hsumJ, hsumC, hn_real]
  ring

private lemma exists_nBlockData_of_int_unshifted [Nonempty α] [Nonempty β] [Nonempty γ]
    {M : α × β → γ} (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (d : ℤ)
    (hc_le : ∀ ij : α × β, a ij.1 + b ij.2 - d ≤ c (M ij))
    (hc_tight : ∀ l : γ, ∃ ij : α × β, M ij = l ∧ a ij.1 + b ij.2 - d = c l) :
    ∃ B : NBlockData M, ∀ p : (α → ℝ) × (β → ℝ) × (γ → ℝ),
      ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 → ∑ l, p.2.2 l = 1 →
        nBlockLHS B p - nBlockRHS B p =
          (∑ i, (a i : ℝ) * p.1 i) + (∑ j, (b j : ℝ) * p.2.1 j) -
            (∑ l, (c l : ℝ) * p.2.2 l) - (d : ℝ) := by
  classical
  let c_min : ℤ := Finset.univ.inf' Finset.univ_nonempty c
  let c' : γ → ℤ := fun l ↦ c l - c_min
  let d' : ℤ := d + c_min
  have hc'_zero : ∃ l, c' l = 0 := by
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    exact ⟨l₀, by dsimp [c', c_min]; omega⟩
  have hc'_nn : ∀ l, 0 ≤ c' l := fun l ↦ by
    have := Finset.inf'_le c (Finset.mem_univ l); dsimp [c']; omega
  have hc'_le : ∀ ij : α × β, a ij.1 + b ij.2 - d' ≤ c' (M ij) := fun ij ↦ by
    have := hc_le ij; dsimp [c', d']; omega
  have hc'_tight : ∀ l : γ, ∃ ij : α × β, M ij = l ∧ a ij.1 + b ij.2 - d' = c' l := fun l ↦ by
    obtain ⟨ij, hMij, ht⟩ := hc_tight l
    exact ⟨ij, hMij, by dsimp [c', d']; omega⟩
  obtain ⟨B, _, hB_slack⟩ :=
    exists_nBlockData_of_int_tight a b c' d' hc'_zero hc'_nn hc'_le hc'_tight
  refine ⟨B, fun p hpx hpy hpz ↦ ?_⟩
  rw [hB_slack p hpx hpy]
  have hc'R : ∀ l : γ, (c' l : ℝ) = (c l : ℝ) - (c_min : ℝ) := fun l ↦ by dsimp [c']; push_cast; rfl
  have hd'R : (d' : ℝ) = (d : ℝ) + (c_min : ℝ) := by dsimp [d']; push_cast; rfl
  simp_rw [hc'R, hd'R, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpz, mul_one]
  ring

end NBlockInequalities

/-! ### General Facets, Implicit Equalities, and H-Description of $BIP(M)$ -/

section GeneralFacetsAndHDescription

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Order-theoretic characterization of facets of $BIP(M)$: `F` is a facet of
`bipartiteImplicationPolytope M` if and only if `F` is a nonempty proper exposed face that is
inclusion-maximal among proper exposed faces. -/
theorem isFacet_bipartiteImplicationPolytope_iff_maximal_isExposed
    (M : α × β → γ) (F : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ))) :
    Convex.IsFacet (bipartiteImplicationPolytope M) F ↔
      IsExposed ℝ (bipartiteImplicationPolytope M) F ∧ F.Nonempty ∧
        F ≠ bipartiteImplicationPolytope M ∧
        ∀ G, IsExposed ℝ (bipartiteImplicationPolytope M) G →
          F ⊆ G → G ≠ bipartiteImplicationPolytope M → G = F := by
  have hP := isPolytope_bipartiteImplicationPolytope M
  constructor
  · intro hF
    rcases Convex.isFacet_iff.mp hF with ⟨hFface, hFne, hFP, hdim⟩
    have hFexp : IsExposed ℝ (bipartiteImplicationPolytope M) F := Convex.isFace_iff.mp hFface
    refine ⟨hFexp, hFne, hFP, fun G hGexp hFG hGP ↦ ?_⟩
    have hGface : Convex.IsFace (bipartiteImplicationPolytope M) G := Convex.isFace_iff.mpr hGexp
    obtain ⟨H, hH, hGH⟩ := Convex.exists_isFacet_superset hP hGface (hFne.mono hFG) hGP
    have hdimGH := Convex.affineDim_mono hGH
    have hdimH := (Convex.isFacet_iff.mp hH).2.2.2
    by_contra hGF
    have hFGface : Convex.IsFace G F := Convex.isFace_iff.mpr (hFexp.mono hGexp.subset hFG)
    obtain ⟨H', hH', hFH'⟩ :=
      Convex.exists_isFacet_superset (hP.of_isFace hGface) hFGface hFne (Ne.symm hGF)
    have hdimFH' := Convex.affineDim_mono hFH'
    have hdimH' := (Convex.isFacet_iff.mp hH').2.2.2
    omega
  · rintro ⟨hFexp, hFne, hFP, hmax⟩
    obtain ⟨H, hH, hFH⟩ :=
      Convex.exists_isFacet_superset hP (Convex.isFace_iff.mpr hFexp) hFne hFP
    have hH_iff := Convex.isFacet_iff.mp hH
    exact (hmax H (Convex.isFace_iff.mp hH_iff.1) hFH hH_iff.2.2.1) ▸ hH

private lemma tightFace_eq_convexHull_image {M : α × β → γ}
    (φ : StrongDual ℝ ((α → ℝ) × (β → ℝ) × (γ → ℝ))) (δ : ℝ)
    (hle : ∀ p ∈ bipartiteImplicationPolytope M, φ p ≤ δ) :
    {p ∈ bipartiteImplicationPolytope M | φ p = δ} =
      convexHull ℝ (bipVertex M '' {ij : α × β | φ (bipVertex M ij) = δ}) := by
  classical
  let T : Finset (α × β) := Finset.univ.filter fun ij ↦ φ (bipVertex M ij) = δ
  have hT_set : (T : Set (α × β)) = {ij : α × β | φ (bipVertex M ij) = δ} := by ext ij; simp [T]
  rw [← hT_set]
  apply Set.Subset.antisymm
  · rintro p ⟨hpP, hpeq⟩
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hpP
    have hdiff : ∑ ij : α × β, w ij * (δ - φ (bipVertex M ij)) = 0 := by
      have hmap : φ (∑ ij : α × β, w ij • bipVertex M ij) =
          ∑ ij : α × β, w ij * φ (bipVertex M ij) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun ij _ ↦ by rw [map_smul, smul_eq_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, ← hmap, hpeq,
        sub_self]
    have hterm_nn : ∀ ij : α × β, 0 ≤ w ij * (δ - φ (bipVertex M ij)) := fun ij ↦
      mul_nonneg (hw_nn ij)
        (sub_nonneg.mpr (hle _ (bipVertex_mem_bipartiteImplicationPolytope M ij)))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ ↦ hterm_nn ij).mp hdiff
    have hw_out : ∀ ij ∉ T, w ij = 0 := fun ij hij ↦ by
      rcases mul_eq_zero.mp (hzero ij (Finset.mem_univ ij)) with hw0 | hsub0
      · exact hw0
      · exact False.elim (hij (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, by linarith⟩))
    have hwT_sum : ∑ ij ∈ T, w ij = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ T) fun ij _ hij ↦ hw_out ij hij, hw_sum]
    have hpT : ∑ ij : α × β, w ij • bipVertex M ij = ∑ ij ∈ T, w ij • bipVertex M ij :=
      (Finset.sum_subset (Finset.subset_univ T) fun ij _ hij ↦ by simp [hw_out ij hij]).symm
    rw [hpT]
    have hcm := Finset.centerMass_mem_convexHull (s := bipVertex M '' (T : Set (α × β)))
      T (w := w) (z := bipVertex M) (fun ij _ ↦ hw_nn ij) (by linarith)
      (fun ij hij ↦ ⟨ij, Finset.mem_coe.mpr hij, rfl⟩)
    simpa [Finset.centerMass, hwT_sum] using hcm
  · refine convexHull_min ?_
      ((isExposed_setOf_eq_of_le φ δ hle).convex (convex_bipartiteImplicationPolytope M))
    rintro _ ⟨ij, hij, rfl⟩
    exact ⟨bipVertex_mem_bipartiteImplicationPolytope M ij,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hij)).2⟩

omit [Fintype α] [Fintype β] [Fintype γ] in
private lemma clear_rat_denoms {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (N : ℕ) (z : ι → ℤ), 1 ≤ N ∧ ∀ j : ι, (z j : ℚ) = (N : ℚ) * q j := by
  cases nonempty_fintype ι
  let N : ℕ := ∏ j : ι, (q j).den
  have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ (q j).den_pos
  let z : ι → ℤ := fun j ↦ (q j).num * ((N / (q j).den : ℕ) : ℤ)
  refine ⟨N, z, hN_pos, fun j ↦ ?_⟩
  have hdvd : (q j).den ∣ N := Finset.dvd_prod_of_mem (fun k : ι ↦ (q k).den) (Finset.mem_univ j)
  have hmul : (N / (q j).den) * (q j).den = N := Nat.div_mul_cancel hdvd
  have hden_ne : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).den_pos.ne'
  conv_rhs => rw [← Rat.num_div_den (q j), ← hmul]
  simp only [z, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

omit [Fintype α] [Fintype β] [Fintype γ] in
private lemma exists_int_mulVec_le_of_real {m n : Type*} [Finite m] [Fintype n]
    (D : Matrix m n ℤ) (r : m → ℤ)
    (hR : ∃ x : n → ℝ, (D.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (r i : ℝ)) :
    ∃ (z : n → ℤ) (N : ℕ), 1 ≤ N ∧ ∀ i : m, (D *ᵥ z) i ≤ (N : ℤ) * r i := by
  cases nonempty_fintype m
  have hQ : ∃ x : n → ℚ, (D.map (Int.cast : ℤ → ℚ)) *ᵥ x ≤ fun i ↦ (r i : ℚ) := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw_nn, hDw, hwr⟩
    apply (Matrix.exists_mulVec_le_iff_not_exists_dual (D.map (Int.cast : ℤ → ℝ))
      (fun i ↦ (r i : ℝ))).mp hR
    refine ⟨fun i ↦ (w i : ℝ), fun i ↦ Rat.cast_nonneg.mpr (hw_nn i), ?_, ?_⟩
    · ext j
      have hj := congr_fun hDw j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply] at hj ⊢
      have hjR : (∑ i : m, ((D i j : ℚ) * w i : ℚ) : ℝ) = 0 := by exact_mod_cast hj
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hjR
    · simp only [dotProduct] at hwr ⊢
      have hwrR : (∑ i : m, (w i * (r i : ℚ) : ℚ) : ℝ) < 0 := by exact_mod_cast hwr
      simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hwrR
  obtain ⟨x, hxQ⟩ := hQ
  obtain ⟨N, z, hN1, hz_eq⟩ := clear_rat_denoms x
  refine ⟨z, N, hN1, fun i ↦ ?_⟩
  have hi := mul_le_mul_of_nonneg_left (hxQ i) (Nat.cast_nonneg (α := ℚ) N)
  have hsum : ((D *ᵥ z) i : ℚ) = (N : ℚ) * ((D.map (Int.cast : ℤ → ℚ) *ᵥ x) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq j]; ring
  have hleQ : ((D *ᵥ z) i : ℚ) ≤ (((N : ℤ) * r i : ℤ) : ℚ) := by
    rw [hsum, Int.cast_mul, Int.cast_natCast]; exact hi
  exact Int.cast_le.mp hleQ

private lemma isExposed_fst_eq_zero (M : α × β → γ) (i₀ : α) :
    IsExposed ℝ (bipartiteImplicationPolytope M)
      {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0} := by
  classical
  let φ := bipLinearFunctional (fun i ↦ if i = i₀ then (-1 : ℝ) else 0) (0 : β → ℝ) (0 : γ → ℝ)
  have heq : {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0} =
      {p ∈ bipartiteImplicationPolytope M | φ p = 0} := by
    ext p; simp [φ, bipLinearFunctional_apply]
  rw [heq]
  refine isExposed_setOf_eq_of_le φ 0 fun p hp ↦ ?_
  have hnn := (coords_of_mem_bipartiteImplicationPolytope hp).1 i₀
  simp only [φ, bipLinearFunctional_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

private lemma isExposed_snd_fst_eq_zero (M : α × β → γ) (j₀ : β) :
    IsExposed ℝ (bipartiteImplicationPolytope M)
      {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0} := by
  classical
  let φ := bipLinearFunctional (0 : α → ℝ) (fun j ↦ if j = j₀ then (-1 : ℝ) else 0) (0 : γ → ℝ)
  have heq : {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0} =
      {p ∈ bipartiteImplicationPolytope M | φ p = 0} := by
    ext p; simp [φ, bipLinearFunctional_apply]
  rw [heq]
  refine isExposed_setOf_eq_of_le φ 0 fun p hp ↦ ?_
  have hnn := (coords_of_mem_bipartiteImplicationPolytope hp).2.1 j₀
  simp only [φ, bipLinearFunctional_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  linarith

private lemma isExposed_snd_snd_eq_zero (M : α × β → γ) (l₀ : γ) :
    IsExposed ℝ (bipartiteImplicationPolytope M)
      {p ∈ bipartiteImplicationPolytope M | p.2.2 l₀ = 0} := by
  classical
  let φ := bipLinearFunctional (0 : α → ℝ) (0 : β → ℝ) (fun l ↦ if l = l₀ then (-1 : ℝ) else 0)
  have heq : {p ∈ bipartiteImplicationPolytope M | p.2.2 l₀ = 0} =
      {p ∈ bipartiteImplicationPolytope M | φ p = 0} := by
    ext p; simp [φ, bipLinearFunctional_apply]
  rw [heq]
  refine isExposed_setOf_eq_of_le φ 0 fun p hp ↦ ?_
  have hnn := (coords_of_mem_bipartiteImplicationPolytope hp).2.2.1 l₀
  simp only [φ, bipLinearFunctional_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

/-- **General Facet Classification for $BIP(M)$**: for nonempty finite index sets and surjective
`M : α × β → γ`, every facet of `bipartiteImplicationPolytope M` is induced either by a
nonnegativity lower bound (`x_i = 0`, `y_j = 0`, or `z_l = 0`) or by an $n$-block inequality. -/
theorem isFacet_bipartiteImplicationPolytope [Nonempty α] [Nonempty β] [Nonempty γ]
    {M : α × β → γ} (hM : Function.Surjective M)
    {F : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ))}
    (hF : Convex.IsFacet (bipartiteImplicationPolytope M) F) :
    (∃ i : α, F = {p ∈ bipartiteImplicationPolytope M | p.1 i = 0}) ∨
      (∃ j : β, F = {p ∈ bipartiteImplicationPolytope M | p.2.1 j = 0}) ∨
      (∃ l : γ, F = {p ∈ bipartiteImplicationPolytope M | p.2.2 l = 0}) ∨
      (∃ B : NBlockData M, F = nBlockFace B) := by
  classical
  rcases (isFacet_bipartiteImplicationPolytope_iff_maximal_isExposed M F).mp hF with
    ⟨hFexp, hFne, hFP, hmax⟩
  obtain ⟨φ, hφ_eq⟩ := hFexp hFne
  rcases hFne with ⟨p₀, hp₀F⟩
  have hp₀_mem : p₀ ∈ {x ∈ bipartiteImplicationPolytope M |
      ∀ y ∈ bipartiteImplicationPolytope M, φ y ≤ φ x} := hφ_eq ▸ hp₀F
  let δ : ℝ := φ p₀
  have hle : ∀ y ∈ bipartiteImplicationPolytope M, φ y ≤ δ := hp₀_mem.2
  have hF_set : F = {x ∈ bipartiteImplicationPolytope M | φ x = δ} := by
    rw [hφ_eq]; ext x; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hxP
    exact ⟨fun h ↦ le_antisymm (hle x hxP) (h p₀ hp₀_mem.1),
      fun h y hyP ↦ (hle y hyP).trans h.symm.le⟩
  let T : Finset (α × β) := Finset.univ.filter fun ij ↦ φ (bipVertex M ij) = δ
  have hT_set : (T : Set (α × β)) = {ij : α × β | φ (bipVertex M ij) = δ} := by ext ij; simp [T]
  have hF_hull : F = convexHull ℝ (bipVertex M '' (T : Set (α × β))) := by
    rw [hF_set, tightFace_eq_convexHull_image φ δ hle, ← hT_set]
  by_cases hi_miss : ∃ i₀ : α, ∀ ij ∈ T, ij.1 ≠ i₀
  · obtain ⟨i₀, hi₀⟩ := hi_miss
    let G := {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0}
    have hGexp := isExposed_fst_eq_zero M i₀
    have hFG : F ⊆ G := by
      rw [hF_hull]; refine convexHull_min ?_ (hGexp.convex (convex_bipartiteImplicationPolytope M))
      rintro _ ⟨ij, hij, rfl⟩
      exact ⟨bipVertex_mem_bipartiteImplicationPolytope M ij,
        by simp [Ne.symm (hi₀ ij (Finset.mem_coe.mp hij))]⟩
    have hGP : G ≠ bipartiteImplicationPolytope M := fun heq ↦ by
      have hmem : bipVertex M (i₀, Classical.arbitrary β) ∈ G :=
        heq ▸ bipVertex_mem_bipartiteImplicationPolytope M _
      have h1 : (bipVertex M (i₀, Classical.arbitrary β)).1 i₀ = 0 := hmem.2
      simp at h1
    exact Or.inl ⟨i₀, (hmax G hGexp hFG hGP).symm⟩
  by_cases hj_miss : ∃ j₀ : β, ∀ ij ∈ T, ij.2 ≠ j₀
  · obtain ⟨j₀, hj₀⟩ := hj_miss
    let G := {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0}
    have hGexp := isExposed_snd_fst_eq_zero M j₀
    have hFG : F ⊆ G := by
      rw [hF_hull]; refine convexHull_min ?_ (hGexp.convex (convex_bipartiteImplicationPolytope M))
      rintro _ ⟨ij, hij, rfl⟩
      exact ⟨bipVertex_mem_bipartiteImplicationPolytope M ij,
        by simp [Ne.symm (hj₀ ij (Finset.mem_coe.mp hij))]⟩
    have hGP : G ≠ bipartiteImplicationPolytope M := fun heq ↦ by
      have hmem : bipVertex M (Classical.arbitrary α, j₀) ∈ G :=
        heq ▸ bipVertex_mem_bipartiteImplicationPolytope M _
      have h1 : (bipVertex M (Classical.arbitrary α, j₀)).2.1 j₀ = 0 := hmem.2
      simp at h1
    exact Or.inr (Or.inl ⟨j₀, (hmax G hGexp hFG hGP).symm⟩)
  by_cases hl_miss : ∃ l₀ : γ, ∀ ij ∈ T, M ij ≠ l₀
  · obtain ⟨l₀, hl₀⟩ := hl_miss
    let G := {p ∈ bipartiteImplicationPolytope M | p.2.2 l₀ = 0}
    have hGexp := isExposed_snd_snd_eq_zero M l₀
    have hFG : F ⊆ G := by
      rw [hF_hull]; refine convexHull_min ?_ (hGexp.convex (convex_bipartiteImplicationPolytope M))
      rintro _ ⟨ij, hij, rfl⟩
      exact ⟨bipVertex_mem_bipartiteImplicationPolytope M ij,
        by simp [Ne.symm (hl₀ ij (Finset.mem_coe.mp hij))]⟩
    have hGP : G ≠ bipartiteImplicationPolytope M := fun heq ↦ by
      obtain ⟨ij₀, hM₀⟩ := hM l₀
      have hmem : bipVertex M ij₀ ∈ G := heq ▸ bipVertex_mem_bipartiteImplicationPolytope M ij₀
      have h1 : (bipVertex M ij₀).2.2 l₀ = 0 := hmem.2
      simp [hM₀] at h1
    exact Or.inr (Or.inr (Or.inl ⟨l₀, (hmax G hGexp hFG hGP).symm⟩))
  push Not at hl_miss
  have hTc_ne : (Finset.univ \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    have hTeq : T = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ T) hsub
    apply hFP; rw [hF_hull, hTeq, Finset.coe_univ, Set.image_univ,
      ← bipartiteImplicationPolytope_eq_convexHull_range]
  let αR : α → ℝ := fun i ↦ φ (fun i' ↦ if i' = i then 1 else 0, 0, 0)
  let βR : β → ℝ := fun j ↦ φ (0, fun j' ↦ if j' = j then 1 else 0, 0)
  let γR : γ → ℝ := fun l ↦ -φ (0, 0, fun l' ↦ if l' = l then 1 else 0)
  have hφ_vert : ∀ ij : α × β, φ (bipVertex M ij) = αR ij.1 + βR ij.2 - γR (M ij) := fun ij ↦ by
    have hv : bipVertex M ij =
        ((fun i' ↦ if i' = ij.1 then (1 : ℝ) else 0), 0, 0) +
        (0, (fun j' ↦ if j' = ij.2 then (1 : ℝ) else 0), 0) +
        (0, 0, (fun l' ↦ if l' = M ij then (1 : ℝ) else 0)) := by rw [bipVertex_def]; ext k <;> simp
    rw [hv, map_add, map_add]; dsimp [αR, βR, γR]; ring
  let η : ℝ := (Finset.univ \ T).inf' hTc_ne fun ij ↦ δ - φ (bipVertex M ij)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hTc_ne).mpr fun ij hij ↦ by
    have hijT : ij ∉ T := (Finset.mem_sdiff.mp hij).2
    have hlt : φ (bipVertex M ij) < δ := lt_of_le_of_ne
      (hle _ (bipVertex_mem_bipartiteImplicationPolytope M ij))
      (fun heq ↦ hijT (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, heq⟩))
    linarith
  let Col := (α ⊕ β) ⊕ (γ ⊕ Unit)
  let Row := (α × β) ⊕ (α × β)
  let D : Matrix Row Col ℤ := Matrix.of fun row col ↦
    match row with
    | Sum.inl ij =>
      match col with
      | Sum.inl (Sum.inl i) => if i = ij.1 then 1 else 0
      | Sum.inl (Sum.inr j) => if j = ij.2 then 1 else 0
      | Sum.inr (Sum.inl l) => if l = M ij then -1 else 0
      | Sum.inr (Sum.inr ()) => -1
    | Sum.inr ij =>
      if ij ∈ T then
        match col with
        | Sum.inl (Sum.inl i) => if i = ij.1 then -1 else 0
        | Sum.inl (Sum.inr j) => if j = ij.2 then -1 else 0
        | Sum.inr (Sum.inl l) => if l = M ij then 1 else 0
        | Sum.inr (Sum.inr ()) => 1
      else 0
  let r : Row → ℤ := fun row ↦
    match row with
    | Sum.inl ij => if ij ∈ T then 0 else -1
    | Sum.inr _ => 0
  have hD_eval : ∀ (uA : α → ℝ) (uB : β → ℝ) (uC : γ → ℝ) (uD : ℝ) (ij : α × β),
      ((D.map (Int.cast : ℤ → ℝ)) *ᵥ
        Sum.elim (Sum.elim uA uB) (Sum.elim uC (fun _ ↦ uD))) (Sum.inl ij) =
        uA ij.1 + uB ij.2 - uC (M ij) - uD ∧
      ((D.map (Int.cast : ℤ → ℝ)) *ᵥ
        Sum.elim (Sum.elim uA uB) (Sum.elim uC (fun _ ↦ uD))) (Sum.inr ij) =
        if ij ∈ T then -(uA ij.1 + uB ij.2 - uC (M ij) - uD) else 0 := by
    intro uA uB uC uD ij
    constructor
    · simp only [Matrix.mulVec, dotProduct, D, Col, Matrix.of_apply, Matrix.map_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
      simp only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, Int.cast_neg,
        ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · by_cases hij : ij ∈ T
      · simp only [Matrix.mulVec, dotProduct, D, Col, Matrix.of_apply, Matrix.map_apply, hij,
          ↓reduceIte, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
        simp only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, Int.cast_neg,
          ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · simp [Matrix.mulVec, dotProduct, D, hij]
  have hR_feas : ∃ x : Col → ℝ, (D.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun row ↦ (r row : ℝ) := by
    refine ⟨Sum.elim (Sum.elim (fun i ↦ η⁻¹ * αR i) (fun j ↦ η⁻¹ * βR j))
      (Sum.elim (fun l ↦ η⁻¹ * γR l) (fun _ ↦ η⁻¹ * δ)), fun row ↦ ?_⟩
    rcases row with ij | ij
    · rw [(hD_eval _ _ _ _ ij).1]
      have hlin : η⁻¹ * αR ij.1 + η⁻¹ * βR ij.2 - η⁻¹ * γR (M ij) - η⁻¹ * δ =
          η⁻¹ * (φ (bipVertex M ij) - δ) := by rw [hφ_vert ij]; ring
      rw [hlin]
      by_cases hij : ij ∈ T
      · simp [r, hij, (Finset.mem_filter.mp hij).2]
      · simp only [r, hij, ↓reduceIte, Int.cast_neg, Int.cast_one]
        have hle_η := Finset.inf'_le (fun ij' ↦ δ - φ (bipVertex M ij'))
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ ij, hij⟩)
        have hdiv : (φ (bipVertex M ij) - δ) / η ≤ -1 := (div_le_iff₀ hη_pos).mpr (by linarith)
        linarith [show η⁻¹ * (φ (bipVertex M ij) - δ) = (φ (bipVertex M ij) - δ) / η by ring]
    · rw [(hD_eval _ _ _ _ ij).2]
      by_cases hij : ij ∈ T
      · have heq := (Finset.mem_filter.mp hij).2
        simp only [hij, ↓reduceIte, r, Int.cast_zero]
        have h0 : -(η⁻¹ * αR ij.1 + η⁻¹ * βR ij.2 - η⁻¹ * γR (M ij) - η⁻¹ * δ) =
            -(η⁻¹ * (φ (bipVertex M ij) - δ)) := by rw [hφ_vert ij]; ring
        simp [h0, heq]
      · simp [r, hij]
  obtain ⟨z, N, hN1, hz_le⟩ := exists_int_mulVec_le_of_real D r hR_feas
  let a : α → ℤ := fun i ↦ z (Sum.inl (Sum.inl i))
  let b : β → ℤ := fun j ↦ z (Sum.inl (Sum.inr j))
  let c : γ → ℤ := fun l ↦ z (Sum.inr (Sum.inl l))
  let d : ℤ := z (Sum.inr (Sum.inr ()))
  have hz_inl : ∀ ij : α × β, (D *ᵥ z) (Sum.inl ij) = a ij.1 + b ij.2 - c (M ij) - d := fun ij ↦ by
    simp only [Matrix.mulVec, dotProduct, D, Col, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, a, b, c, d, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  have hz_inr : ∀ ij ∈ T, (D *ᵥ z) (Sum.inr ij) = -(a ij.1 + b ij.2 - c (M ij) - d) :=
      fun ij hij ↦ by
    simp only [Matrix.mulVec, dotProduct, D, Col, Matrix.of_apply, hij, ↓reduceIte,
      Fintype.sum_sum_type, Fintype.sum_unique, a, b, c, d, ite_mul, one_mul, zero_mul, neg_mul,
      Finset.sum_ite_eq', Finset.mem_univ]; ring
  have htight_T : ∀ ij ∈ T, a ij.1 + b ij.2 - c (M ij) - d = 0 := fun ij hij ↦ by
    have h1 := hz_le (Sum.inl ij); have h2 := hz_le (Sum.inr ij)
    rw [hz_inl ij] at h1; rw [hz_inr ij hij] at h2
    simp only [r, hij, ↓reduceIte, mul_zero] at h1 h2; omega
  have hstrict_Tc : ∀ ij ∉ T, a ij.1 + b ij.2 - c (M ij) - d < 0 := fun ij hij ↦ by
    have h1 := hz_le (Sum.inl ij); rw [hz_inl ij] at h1
    simp only [r, hij, ↓reduceIte, mul_neg, mul_one] at h1; omega
  have hc_le : ∀ ij : α × β, a ij.1 + b ij.2 - d ≤ c (M ij) := fun ij ↦ by
    by_cases hij : ij ∈ T
    · have := htight_T ij hij; omega
    · have := hstrict_Tc ij hij; omega
  have hc_tight : ∀ l : γ, ∃ ij : α × β, M ij = l ∧ a ij.1 + b ij.2 - d = c l := fun l ↦ by
    obtain ⟨ij, hijT, hMij⟩ := hl_miss l
    have ht := htight_T ij hijT; rw [hMij] at ht; exact ⟨ij, hMij, by omega⟩
  obtain ⟨B, hB_slack⟩ := exists_nBlockData_of_int_unshifted a b c d hc_le hc_tight
  refine Or.inr (Or.inr (Or.inr ⟨B, ?_⟩))
  let ψ := bipLinearFunctional (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) (fun l ↦ -(c l : ℝ))
  have hψ_vert : ∀ ij : α × β,
      ψ (bipVertex M ij) = (a ij.1 : ℝ) + (b ij.2 : ℝ) - (c (M ij) : ℝ) := fun ij ↦ by
    simp only [ψ, bipLinearFunctional_apply, bipVertex_fst_apply, bipVertex_snd_fst_apply,
      bipVertex_snd_snd_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]; ring
  have hψ_le : ∀ p ∈ bipartiteImplicationPolytope M, ψ p ≤ (d : ℝ) := fun p hp ↦ by
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hp
    rw [map_sum]
    calc
      ∑ ij : α × β, ψ (w ij • bipVertex M ij)
        = ∑ ij : α × β, w ij * ψ (bipVertex M ij) :=
            Finset.sum_congr rfl fun ij _ ↦ by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ ij : α × β, w ij * (d : ℝ) := Finset.sum_le_sum fun ij _ ↦
            mul_le_mul_of_nonneg_left (by
              rw [hψ_vert ij]
              exact_mod_cast (show a ij.1 + b ij.2 - c (M ij) ≤ d by have := hc_le ij; omega))
              (hw_nn ij)
      _ = (d : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hψ_T : {ij : α × β | ψ (bipVertex M ij) = (d : ℝ)} = (T : Set (α × β)) := by
    ext ij; simp only [Set.mem_ofPred_eq, Finset.mem_coe, hψ_vert ij]
    refine ⟨fun heq ↦ ?_, fun hijT ↦ ?_⟩
    · by_contra hijT
      have hlt : (a ij.1 : ℝ) + (b ij.2 : ℝ) - (c (M ij) : ℝ) < (d : ℝ) :=
        by exact_mod_cast (show a ij.1 + b ij.2 - c (M ij) < d by have := hstrict_Tc ij hijT; omega)
      linarith
    · exact_mod_cast (show a ij.1 + b ij.2 - c (M ij) = d by have := htight_T ij hijT; omega)
  have hF_ψ : F = {p ∈ bipartiteImplicationPolytope M | ψ p = (d : ℝ)} := by
    rw [hF_hull, ← hψ_T, ← tightFace_eq_convexHull_image ψ (d : ℝ) hψ_le]
  rw [hF_ψ, nBlockFace_def]; ext p; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hpP
  rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨_, _, _, hpx, hpy, hpz⟩
  have hslack := hB_slack p hpx hpy hpz
  simp only [ψ, bipLinearFunctional_apply, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- **Integer Implicit-Equality Realization**: every valid integer equation
`∑ a_i x_i + ∑ b_j y_j - ∑ c_l z_l = d` on $BIP(M)$ (for surjective `M`) is realized by an
`NBlockData M` whose $n$-block inequality holds with equality throughout $BIP(M)$ and matches the
equation identically on the simplex affine subspace `∑ x_i = 1, ∑ y_j = 1, ∑ z_l = 1`. -/
theorem exists_nBlockData_of_int_valid_eq [Nonempty α] [Nonempty β] [Nonempty γ]
    {M : α × β → γ} (hM : Function.Surjective M)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (d : ℤ)
    (hvalid : ∀ p ∈ bipartiteImplicationPolytope M,
      (∑ i, (a i : ℝ) * p.1 i) + (∑ j, (b j : ℝ) * p.2.1 j) -
        (∑ l, (c l : ℝ) * p.2.2 l) = (d : ℝ)) :
    ∃ B : NBlockData M,
      (∀ p ∈ bipartiteImplicationPolytope M, nBlockLHS B p = nBlockRHS B p) ∧
      ∀ p : (α → ℝ) × (β → ℝ) × (γ → ℝ),
        ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 → ∑ l, p.2.2 l = 1 →
          nBlockLHS B p - nBlockRHS B p =
            (∑ i, (a i : ℝ) * p.1 i) + (∑ j, (b j : ℝ) * p.2.1 j) -
              (∑ l, (c l : ℝ) * p.2.2 l) - (d : ℝ) := by
  classical
  have hvert : ∀ ij : α × β, a ij.1 + b ij.2 - d = c (M ij) := fun ij ↦ by
    have hv := hvalid (bipVertex M ij) (bipVertex_mem_bipartiteImplicationPolytope M ij)
    simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
    have hvZ : ((a ij.1 + b ij.2 - c (M ij) : ℤ) : ℝ) = (d : ℝ) := by push_cast; linarith
    have := Int.cast_injective hvZ; omega
  obtain ⟨B, hident⟩ := exists_nBlockData_of_int_unshifted a b c d (fun ij ↦ (hvert ij).le)
    (fun l ↦ by obtain ⟨ij, hMij⟩ := hM l; exact ⟨ij, hMij, hMij ▸ hvert ij⟩)
  refine ⟨B, fun p hp ↦ ?_, hident⟩
  rcases coords_of_mem_bipartiteImplicationPolytope hp with ⟨_, _, _, hpx, hpy, hpz⟩
  linarith [hident p hpx hpy hpz, hvalid p hp]

/-- **Full Linear Description of $BIP(M)$**: for nonempty finite index sets and surjective
`M : α × β → γ`, a point `p = (x, y, z)` belongs to `bipartiteImplicationPolytope M` if and only if
it lies in the product of unit simplices (`0 ≤ x, y, z` and `∑ x_i = ∑ y_j = ∑ z_l = 1`) and
satisfies every $n$-block inequality. -/
theorem mem_bipartiteImplicationPolytope_iff_nBlock [Nonempty α] [Nonempty β] [Nonempty γ]
    {M : α × β → γ} (hM : Function.Surjective M)
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ bipartiteImplicationPolytope M ↔
      (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ (∀ l, 0 ≤ p.2.2 l) ∧
        (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ (∑ l, p.2.2 l = 1) ∧
        (∀ B : NBlockData M, nBlockLHS B p ≤ nBlockRHS B p) := by
  classical
  constructor
  · intro hp
    rcases coords_of_mem_bipartiteImplicationPolytope hp with ⟨hx, hy, hz, hxs, hys, hzs⟩
    exact ⟨hx, hy, hz, hxs, hys, hzs, fun B ↦ nBlockLHS_le_nBlockRHS B hp⟩
  · rintro ⟨hx_nn, hy_nn, hz_nn, hx_sum, hy_sum, hz_sum, hB_all⟩
    by_contra hp_not
    let Row := α ⊕ (β ⊕ γ)
    let A : Matrix Row (α × β) ℝ := Matrix.of fun row ij ↦
      match row with
      | Sum.inl i => if i = ij.1 then 1 else 0
      | Sum.inr (Sum.inl j) => if j = ij.2 then 1 else 0
      | Sum.inr (Sum.inr l) => if l = M ij then 1 else 0
    let rhs : Row → ℝ := Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
    have hno_primal : ¬ ∃ w : α × β → ℝ, 0 ≤ w ∧ A *ᵥ w = rhs := by
      rintro ⟨w, hw_nn, hAw⟩; apply hp_not
      rw [mem_bipartiteImplicationPolytope_iff_exists_weights]
      have hw_fst : ∀ i : α, ∑ ij : α × β, w ij * (if i = ij.1 then (1 : ℝ) else 0) = p.1 i :=
        fun i ↦ by
          simpa [Matrix.mulVec, dotProduct, A, rhs, mul_comm] using congr_fun hAw (Sum.inl i)
      have hw_snd : ∀ j : β, ∑ ij : α × β, w ij * (if j = ij.2 then (1 : ℝ) else 0) = p.2.1 j :=
        fun j ↦ by
          simpa [Matrix.mulVec, dotProduct, A, rhs, mul_comm] using
            congr_fun hAw (Sum.inr (Sum.inl j))
      have hw_trd : ∀ l : γ, ∑ ij : α × β, w ij * (if l = M ij then (1 : ℝ) else 0) = p.2.2 l :=
        fun l ↦ by
          simpa [Matrix.mulVec, dotProduct, A, rhs, mul_comm] using
            congr_fun hAw (Sum.inr (Sum.inr l))
      have hw_sum : ∑ ij : α × β, w ij = 1 := by
        have h1 : ∑ i : α, p.1 i = ∑ ij : α × β, w ij := by
          simp_rw [← hw_fst]; rw [Finset.sum_comm]; simp
        linarith
      refine ⟨w, hw_nn, hw_sum, ?_⟩
      rcases p with ⟨px, py, pz⟩; ext k
      · simpa [Prod.fst_sum, bipVertex_fst_apply] using (hw_fst k).symm
      · simpa [Prod.fst_sum, Prod.snd_sum, bipVertex_snd_fst_apply] using (hw_snd k).symm
      · simpa [Prod.snd_sum, bipVertex_snd_snd_apply] using (hw_trd k).symm
    obtain ⟨u, hu_dual, hu_neg⟩ : ∃ u : Row → ℝ, 0 ≤ Aᵀ *ᵥ u ∧ rhs ⬝ᵥ u < 0 := by
      rcases A.xor_exists_nonneg_mulVec_eq rhs with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact False.elim (hno_primal h1)
      · exact h2
    let αR : α → ℝ := fun i ↦ -u (Sum.inl i)
    let βR : β → ℝ := fun j ↦ -u (Sum.inr (Sum.inl j))
    let γR : γ → ℝ := fun l ↦ u (Sum.inr (Sum.inr l))
    have hγ_ge : ∀ ij : α × β, αR ij.1 + βR ij.2 ≤ γR (M ij) := fun ij ↦ by
      have hij := hu_dual ij
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Row, Matrix.of_apply,
        Fintype.sum_sum_type, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hij
      dsimp [αR, βR, γR]; linarith
    have hsep : ∑ l : γ, γR l * p.2.2 l <
        (∑ i : α, αR i * p.1 i) + (∑ j : β, βR j * p.2.1 j) := by
      simp only [dotProduct, rhs, Row, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hu_neg
      have hx_eq : ∑ i : α, p.1 i * u (Sum.inl i) = -∑ i : α, αR i * p.1 i := by
        simp [αR, mul_comm, Finset.sum_neg_distrib]
      have hy_eq : ∑ j : β, p.2.1 j * u (Sum.inr (Sum.inl j)) = -∑ j : β, βR j * p.2.1 j := by
        simp [βR, mul_comm, Finset.sum_neg_distrib]
      have hz_eq : ∑ l : γ, p.2.2 l * u (Sum.inr (Sum.inr l)) = ∑ l : γ, γR l * p.2.2 l := by
        simp [γR, mul_comm]
      linarith
    let ε : ℝ := (∑ i : α, αR i * p.1 i) + (∑ j : β, βR j * p.2.1 j) - ∑ l : γ, γR l * p.2.2 l
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    choose qA hqA_lb hqA_ub using fun i : α ↦ exists_rat_btwn (x := αR i - ε / 4) (y := αR i)
      (by linarith)
    choose qB hqB_lb hqB_ub using fun j : β ↦ exists_rat_btwn (x := βR j - ε / 4) (y := βR j)
      (by linarith)
    obtain ⟨N, abZ, hN1, habZ⟩ := clear_rat_denoms (Sum.elim qA qB)
    let a : α → ℤ := fun i ↦ abZ (Sum.inl i)
    let b : β → ℤ := fun j ↦ abZ (Sum.inr j)
    have haR : ∀ i : α, (a i : ℝ) = (N : ℝ) * (qA i : ℝ) :=
      fun i ↦ by exact_mod_cast habZ (Sum.inl i)
    have hbR : ∀ j : β, (b j : ℝ) = (N : ℝ) * (qB j : ℝ) :=
      fun j ↦ by exact_mod_cast habZ (Sum.inr j)
    have hfib_ne : ∀ l : γ, (Finset.univ.filter fun ij : α × β ↦ M ij = l).Nonempty := fun l ↦ by
      obtain ⟨ij, hMij⟩ := hM l; exact ⟨ij, Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hMij⟩⟩
    let c₀ : γ → ℤ := fun l ↦
      (Finset.univ.filter fun ij : α × β ↦ M ij = l).sup' (hfib_ne l) fun ij ↦ a ij.1 + b ij.2
    have hc₀_ub : ∀ l : γ, (c₀ l : ℝ) ≤ (N : ℝ) * γR l := fun l ↦ by
      obtain ⟨ij₀, hij₀, hmax₀⟩ :=
        Finset.exists_mem_eq_sup' (hfib_ne l) (fun ij : α × β ↦ a ij.1 + b ij.2)
      have hM₀ : M ij₀ = l := (Finset.mem_filter.mp hij₀).2
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have h1 : (c₀ l : ℝ) = (a ij₀.1 : ℝ) + (b ij₀.2 : ℝ) := by
        dsimp only [c₀]; rw [hmax₀]; push_cast; rfl
      rw [h1, haR ij₀.1, hbR ij₀.2, ← hM₀]; nlinarith [hqA_ub ij₀.1, hqB_ub ij₀.2, hγ_ge ij₀]
    obtain ⟨B, hB_slack⟩ := exists_nBlockData_of_int_unshifted (M := M) a b c₀ 0
      (fun ij ↦ by
        dsimp only [c₀]
        have hle := Finset.le_sup' (fun p' : α × β ↦ a p'.1 + b p'.2)
          (s := Finset.univ.filter fun p' : α × β ↦ M p' = M ij)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, rfl⟩)
        omega)
      (fun l ↦ by
        dsimp only [c₀]
        obtain ⟨ij₀, hij₀, hmax₀⟩ :=
          Finset.exists_mem_eq_sup' (hfib_ne l) (fun ij : α × β ↦ a ij.1 + b ij.2)
        exact ⟨ij₀, (Finset.mem_filter.mp hij₀).2, by omega⟩)
    have hslack := hB_slack p hx_sum hy_sum hz_sum
    have hax_lb : (∑ i : α, αR i * p.1 i) - ε / 4 ≤ ∑ i : α, (qA i : ℝ) * p.1 i := by
      have h1 : (∑ i : α, αR i * p.1 i) - ε / 4 = ∑ i : α, (αR i - ε / 4) * p.1 i := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, mul_one]
      rw [h1]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hqA_lb i).le (hx_nn i)
    have hby_lb : (∑ j : β, βR j * p.2.1 j) - ε / 4 ≤ ∑ j : β, (qB j : ℝ) * p.2.1 j := by
      have h1 : (∑ j : β, βR j * p.2.1 j) - ε / 4 = ∑ j : β, (βR j - ε / 4) * p.2.1 j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum, mul_one]
      rw [h1]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hqB_lb j).le (hy_nn j)
    have hcz_ub : ∑ l : γ, (c₀ l : ℝ) * p.2.2 l ≤ (N : ℝ) * ∑ l : γ, γR l * p.2.2 l := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc₀_ub l) (hz_nn l)
    have hax_N : ∑ i : α, (a i : ℝ) * p.1 i = (N : ℝ) * ∑ i : α, (qA i : ℝ) * p.1 i := by
      simp_rw [haR, mul_assoc, ← Finset.mul_sum]
    have hby_N : ∑ j : β, (b j : ℝ) * p.2.1 j = (N : ℝ) * ∑ j : β, (qB j : ℝ) * p.2.1 j := by
      simp_rw [hbR, mul_assoc, ← Finset.mul_sum]
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hq_lb : (∑ i : α, (qA i : ℝ) * p.1 i) + (∑ j : β, (qB j : ℝ) * p.2.1 j) -
        ∑ l : γ, γR l * p.2.2 l ≥ ε / 2 := by dsimp [ε] at hax_lb hby_lb ⊢; linarith
    have hpos_prod : 0 < (N : ℝ) * (ε / 2) := mul_pos hN_posR (by linarith)
    rw [Int.cast_zero, sub_zero] at hslack
    nlinarith [hB_all B]

end GeneralFacetsAndHDescription

end Papers.arxiv_2507_12199
