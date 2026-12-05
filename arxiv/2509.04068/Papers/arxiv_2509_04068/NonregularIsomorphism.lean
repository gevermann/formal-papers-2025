module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import Papers.arxiv_2509_04068.NonregularThin
public import Papers.arxiv_2509_04068.NonregularClassification

import Mathlib.Data.Fintype.BigOperators

/-!
# Section 3.1 (cont.): Two-Fiber WL-Closure and Isomorphism Criterion (`Thm L482`)

Formalizes Theorem (L482) of Muzychuk–Pech–Woldar (*Classification of thin Jordan schemes*,
arXiv:2509.04068):

* `twoFiberGroupRelSet`, `isRelCoherentConfig_twoFiberGroupRelSet`, and
  `relCoherentClosure_jGroupRelSet_eq`: Explicit two-fiber coherent closure $\mathcal{W}$ of
  `jGroupRelSet G`.
* `mem_coherentClosure_jGroupRelSet_iff`: Explicit block characterization of the WL-closure.
* `thm_L482_c`, `thm_L482_c_alg`, and `thm_L482`: Complete classification `(a)`, `(b)`, and `(c)`
  (`RelRainbowIso (jGroupRelSet G) (jGroupRelSet H) ↔ G ≃* H`).
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

universe u v w

/-! ### Two-Fiber WL-Closure and Classification Theorem (Theorem L482) -/

section NonregularTheorem

/-- Diagonal relation in fiber $0$ of the two-fiber WL-closure $\mathcal{W}$ of $\mathcal{J}(G)$.
-/
def twoFiber00Rel {G : Type*} [Mul G] (g : G) : Set ((G ⊕ G) × (G ⊕ G)) :=
  {p : (G ⊕ G) × (G ⊕ G) | ∃ x : G, p = (Sum.inl x, Sum.inl (x * g))}

/-- Diagonal relation in fiber $1$ of the two-fiber WL-closure $\mathcal{W}$ of $\mathcal{J}(G)$.
-/
def twoFiber11Rel {G : Type*} [Mul G] (g : G) : Set ((G ⊕ G) × (G ⊕ G)) :=
  {p : (G ⊕ G) × (G ⊕ G) | ∃ x : G, p = (Sum.inr x, Sum.inr (x * g))}

/-- The basic relations of the two-fiber coherent configuration $\mathcal{W}$ on $G \oplus G$. -/
def twoFiberGroupRelSet (G : Type*) [Mul G] : Set (Set ((G ⊕ G) × (G ⊕ G))) :=
  Set.range (twoFiber00Rel (G := G)) ∪ Set.range (twoFiber11Rel (G := G)) ∪
    Set.range (jOff01Rel (G := G)) ∪ Set.range (jOff10Rel (G := G))

@[simp] lemma mem_twoFiber00Rel_inl_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inl y) ∈ twoFiber00Rel g ↔ x * g = y := by
  simp [twoFiber00Rel, eq_comm]

@[simp] lemma notMem_twoFiber00Rel_inl_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inr y) ∉ twoFiber00Rel g := by
  simp [twoFiber00Rel]

@[simp] lemma notMem_twoFiber00Rel_inr_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inl y) ∉ twoFiber00Rel g := by
  simp [twoFiber00Rel]

@[simp] lemma notMem_twoFiber00Rel_inr_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inr y) ∉ twoFiber00Rel g := by
  simp [twoFiber00Rel]

@[simp] lemma mem_twoFiber11Rel_inr_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inr y) ∈ twoFiber11Rel g ↔ x * g = y := by
  simp [twoFiber11Rel, eq_comm]

@[simp] lemma notMem_twoFiber11Rel_inl_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inl y) ∉ twoFiber11Rel g := by
  simp [twoFiber11Rel]

@[simp] lemma notMem_twoFiber11Rel_inl_inr {G : Type*} [Mul G] {g x y : G} :
    (Sum.inl x, Sum.inr y) ∉ twoFiber11Rel g := by
  simp [twoFiber11Rel]

@[simp] lemma notMem_twoFiber11Rel_inr_inl {G : Type*} [Mul G] {g x y : G} :
    (Sum.inr x, Sum.inl y) ∉ twoFiber11Rel g := by
  simp [twoFiber11Rel]

lemma relTranspose_twoFiber00Rel {G : Type*} [Group G] (g : G) :
    relTranspose (twoFiber00Rel g) = twoFiber00Rel g⁻¹ := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma relTranspose_twoFiber11Rel {G : Type*} [Group G] (g : G) :
    relTranspose (twoFiber11Rel g) = twoFiber11Rel g⁻¹ := by
  ext ⟨a | a, b | b⟩ <;> simp [mem_relTranspose_iff, eq_mul_inv_iff_mul_eq, eq_comm]

lemma isRelRainbow_twoFiberGroupRelSet {G : Type*} [Group G] :
    IsRelRainbow (twoFiberGroupRelSet G) := by
  rw [isRelRainbow_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ (((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩)
    · exact ⟨(Sum.inl 1, Sum.inl g), by simp⟩
    · exact ⟨(Sum.inr 1, Sum.inr g), by simp⟩
    · exact ⟨(Sum.inl 1, Sum.inr g), by simp⟩
    · exact ⟨(Sum.inr 1, Sum.inl g), by simp⟩
  · rintro (x | x) (y | y)
    · refine ⟨twoFiber00Rel (x⁻¹ * y),
        ⟨Or.inl (Or.inl (Or.inl ⟨x⁻¹ * y, rfl⟩)), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · congr 1; exact eq_inv_mul_iff_mul_eq.mpr (mem_twoFiber00Rel_inl_inl.mp hxy)
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
    · refine ⟨jOff01Rel (x⁻¹ * y),
        ⟨Or.inl (Or.inr ⟨x⁻¹ * y, rfl⟩), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
      · congr 1; exact eq_inv_mul_iff_mul_eq.mpr (mem_jOff01Rel_inl_inr.mp hxy)
      · exact absurd hxy (by simp)
    · refine ⟨jOff10Rel (x⁻¹ * y),
        ⟨Or.inr ⟨x⁻¹ * y, rfl⟩, by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
      · congr 1; exact eq_inv_mul_iff_mul_eq.mpr (mem_jOff10Rel_inr_inl.mp hxy)
    · refine ⟨twoFiber11Rel (x⁻¹ * y),
        ⟨Or.inl (Or.inl (Or.inr ⟨x⁻¹ * y, rfl⟩)), by simp⟩, fun s ⟨hs, hxy⟩ ↦ ?_⟩
      rcases hs with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact absurd hxy (by simp)
      · congr 1; exact eq_inv_mul_iff_mul_eq.mpr (mem_twoFiber11Rel_inr_inr.mp hxy)
      · exact absurd hxy (by simp)
      · exact absurd hxy (by simp)
  · refine ⟨{twoFiber00Rel 1, twoFiber11Rel 1}, ?_, ?_⟩
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · exact Or.inl (Or.inl (Or.inl ⟨1, rfl⟩))
      · rw [Set.mem_singleton_iff.mp hs']; exact Or.inl (Or.inl (Or.inr ⟨1, rfl⟩))
    · ext ⟨a | a, b | b⟩ <;> simp [mem_fullDiagRel_iff]
  · rintro _ (((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩)
    · rw [relTranspose_twoFiber00Rel]; exact Or.inl (Or.inl (Or.inl ⟨g⁻¹, rfl⟩))
    · rw [relTranspose_twoFiber11Rel]; exact Or.inl (Or.inl (Or.inr ⟨g⁻¹, rfl⟩))
    · rw [relTranspose_jOff01Rel]; exact Or.inr ⟨g⁻¹, rfl⟩
    · rw [relTranspose_jOff10Rel]; exact Or.inl (Or.inr ⟨g⁻¹, rfl⟩)

private lemma relAdjMatrix_twoFiber00Rel {G : Type*} [Mul G] (g : G) :
    relAdjMatrix ℂ (twoFiber00Rel g) =
      Matrix.fromBlocks (relAdjMatrix ℂ (groupRegularRel g)) 0 0 0 := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma relAdjMatrix_twoFiber11Rel {G : Type*} [Mul G] (g : G) :
    relAdjMatrix ℂ (twoFiber11Rel g) =
      Matrix.fromBlocks 0 0 0 (relAdjMatrix ℂ (groupRegularRel g)) := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma relAdjMatrix_jOff01Rel {G : Type*} [Mul G] (g : G) :
    relAdjMatrix ℂ (jOff01Rel g) =
      Matrix.fromBlocks 0 (relAdjMatrix ℂ (groupRegularRel g)) 0 0 := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma relAdjMatrix_jOff10Rel {G : Type*} [Mul G] (g : G) :
    relAdjMatrix ℂ (jOff10Rel g) =
      Matrix.fromBlocks 0 0 (relAdjMatrix ℂ (groupRegularRel g)) 0 := by
  classical
  ext (x | x) (y | y) <;>
    by_cases h : x * g = y <;>
    simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]

private lemma relAdjMatrix_groupRegularRel_mul_complex {G : Type*} [Group G] [Fintype G]
    (a b : G) :
    relAdjMatrix ℂ (groupRegularRel a) * relAdjMatrix ℂ (groupRegularRel b) =
      relAdjMatrix ℂ (groupRegularRel (a * b)) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  have hsum : ∑ z : G,
      relAdjMatrix ℂ (groupRegularRel a) x z * relAdjMatrix ℂ (groupRegularRel b) z y =
      relAdjMatrix ℂ (groupRegularRel a) x (x * a) *
        relAdjMatrix ℂ (groupRegularRel b) (x * a) y := by
    refine Finset.sum_eq_single (x * a) (fun z _ hza ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [relAdjMatrix_apply_of_notMem fun hm ↦ hza (mem_groupRegularRel_iff.mp hm).symm, zero_mul]
  rw [hsum, relAdjMatrix_apply_of_mem (mem_groupRegularRel_iff.mpr rfl), one_mul]
  by_cases h : x * (a * b) = y
  · rw [relAdjMatrix_apply_of_mem (by simpa [mul_assoc] using h),
      relAdjMatrix_apply_of_mem (by simpa using h)]
  · rw [relAdjMatrix_apply_of_notMem (by simpa [mul_assoc] using h),
      relAdjMatrix_apply_of_notMem (by simpa using h)]

private lemma mul_relAdj_twoFiber {G : Type*} [Group G] [Fintype G] (a b : G) :
    (relAdjMatrix ℂ (twoFiber00Rel a) * relAdjMatrix ℂ (twoFiber00Rel b) =
      relAdjMatrix ℂ (twoFiber00Rel (a * b))) ∧
    (relAdjMatrix ℂ (twoFiber00Rel a) * relAdjMatrix ℂ (jOff01Rel b) =
      relAdjMatrix ℂ (jOff01Rel (a * b))) ∧
    (relAdjMatrix ℂ (jOff01Rel a) * relAdjMatrix ℂ (twoFiber11Rel b) =
      relAdjMatrix ℂ (jOff01Rel (a * b))) ∧
    (relAdjMatrix ℂ (jOff01Rel a) * relAdjMatrix ℂ (jOff10Rel b) =
      relAdjMatrix ℂ (twoFiber00Rel (a * b))) ∧
    (relAdjMatrix ℂ (jOff10Rel a) * relAdjMatrix ℂ (twoFiber00Rel b) =
      relAdjMatrix ℂ (jOff10Rel (a * b))) ∧
    (relAdjMatrix ℂ (jOff10Rel a) * relAdjMatrix ℂ (jOff01Rel b) =
      relAdjMatrix ℂ (twoFiber11Rel (a * b))) ∧
    (relAdjMatrix ℂ (twoFiber11Rel a) * relAdjMatrix ℂ (jOff10Rel b) =
      relAdjMatrix ℂ (jOff10Rel (a * b))) ∧
    (relAdjMatrix ℂ (twoFiber11Rel a) * relAdjMatrix ℂ (twoFiber11Rel b) =
      relAdjMatrix ℂ (twoFiber11Rel (a * b))) := by
  simp only [relAdjMatrix_twoFiber00Rel, relAdjMatrix_twoFiber11Rel, relAdjMatrix_jOff01Rel,
    relAdjMatrix_jOff10Rel, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, relAdjMatrix_groupRegularRel_mul_complex, and_self]

/-- The two-fiber relation set `twoFiberGroupRelSet G` is a relational coherent configuration for
every finite group `G`. -/
theorem isRelCoherentConfig_twoFiberGroupRelSet {G : Type*} [Group G] [Finite G] :
    IsRelCoherentConfig (twoFiberGroupRelSet G) := by
  classical
  cases nonempty_fintype G
  refine (isRelCoherentConfig_iff_mul_mem isRelRainbow_twoFiberGroupRelSet).mpr ?_
  rintro s hs r hr
  have hm := mul_relAdj_twoFiber (G := G)
  have hzero : (0 : Matrix (G ⊕ G) (G ⊕ G) ℂ) ∈
      rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet :=
    (rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet).zero_mem
  rcases hs with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;>
    rcases hr with ((⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩) | ⟨b, rfl⟩
  · rw [(hm a b).1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inl ⟨a * b, rfl⟩)))
  · rw [relAdjMatrix_twoFiber00Rel, relAdjMatrix_twoFiber11Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inr ⟨a * b, rfl⟩))
  · rw [relAdjMatrix_twoFiber00Rel, relAdjMatrix_jOff10Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [relAdjMatrix_twoFiber11Rel, relAdjMatrix_twoFiber00Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.2.2.2.2.2.2]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inr ⟨a * b, rfl⟩)))
  · rw [relAdjMatrix_twoFiber11Rel, relAdjMatrix_jOff01Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.2.2.2.2.2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inr ⟨a * b, rfl⟩)
  · rw [relAdjMatrix_jOff01Rel, relAdjMatrix_twoFiber00Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inr ⟨a * b, rfl⟩))
  · rw [relAdjMatrix_jOff01Rel, relAdjMatrix_jOff01Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.2.2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inl ⟨a * b, rfl⟩)))
  · rw [(hm a b).2.2.2.2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inr ⟨a * b, rfl⟩)
  · rw [relAdjMatrix_jOff10Rel, relAdjMatrix_twoFiber11Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero
  · rw [(hm a b).2.2.2.2.2.1]
    exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inr ⟨a * b, rfl⟩)))
  · rw [relAdjMatrix_jOff10Rel, relAdjMatrix_jOff10Rel, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
    exact hzero

/-- The coherent algebra generated by `jGroupRelSet G` equals the two-fiber coherent algebra
associated with `twoFiberGroupRelSet G`. -/
theorem coherentClosure_jGroupRelSet_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    coherentClosure (relAdjMatrix ℂ '' jGroupRelSet G) =
      (isRelCoherentConfig_twoFiberGroupRelSet (G := G)).coherentAlgebra := by
  refine le_antisymm ?_ ?_
  · rw [coherentClosure_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    change relAdjMatrix ℂ s ∈ (isRelCoherentConfig_twoFiberGroupRelSet (G := G)).coherentAlgebra
    rw [IsRelCoherentConfig.mem_coherentAlgebra_iff]
    rw [mem_jGroupRelSet_iff] at hs
    rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
    · have hadd : relAdjMatrix ℂ (jDiagRel g) =
          relAdjMatrix ℂ (twoFiber00Rel g) + relAdjMatrix ℂ (twoFiber11Rel g) := by
        simp only [relAdjMatrix_twoFiber00Rel, relAdjMatrix_twoFiber11Rel]
        ext (x | x) (y | y) <;>
          by_cases h : x * g = y <;>
          simp [relAdjMatrix_apply_of_mem, relAdjMatrix_apply_of_notMem, h]
      rw [hadd]
      exact (rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet).add_mem
        (relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inl ⟨g, rfl⟩))))
        (relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inl (Or.inr ⟨g, rfl⟩))))
    · exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inl (Or.inr ⟨g, rfl⟩))
    · exact relAdjMatrix_mem_rainbowAlgebra ℂ _ (Or.inr ⟨g, rfl⟩)
  · rw [CoherentAlgebra.le_iff]
    intro M hM
    rw [IsRelCoherentConfig.mem_coherentAlgebra_iff, mem_rainbowAlgebra_iff] at hM
    induction hM using Submodule.span_induction with
    | mem _ hs =>
      rcases hs with ⟨t, ht, rfl⟩
      rcases ht with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · have hprod := (mul_relAdj_twoFiber (G := G) (1 : G) g).2.2.2.1
        rw [one_mul] at hprod
        rw [← hprod]
        exact (coherentClosure _).mul_mem
          (subset_coherentClosure _
            ⟨jOff01Rel 1, mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨1, rfl⟩)), rfl⟩)
          (subset_coherentClosure _
            ⟨jOff10Rel g, mem_jGroupRelSet_iff.mpr (Or.inr ⟨g, rfl⟩), rfl⟩)
      · have hprod := (mul_relAdj_twoFiber (G := G) (1 : G) g).2.2.2.2.2.1
        rw [one_mul] at hprod
        rw [← hprod]
        exact (coherentClosure _).mul_mem
          (subset_coherentClosure _
            ⟨jOff10Rel 1, mem_jGroupRelSet_iff.mpr (Or.inr ⟨1, rfl⟩), rfl⟩)
          (subset_coherentClosure _
            ⟨jOff01Rel g, mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨g, rfl⟩)), rfl⟩)
      · exact subset_coherentClosure _
          ⟨jOff01Rel g, mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨g, rfl⟩)), rfl⟩
      · exact subset_coherentClosure _
          ⟨jOff10Rel g, mem_jGroupRelSet_iff.mpr (Or.inr ⟨g, rfl⟩), rfl⟩
    | zero => exact (coherentClosure _).zero_mem
    | add _ _ _ _ ih1 ih2 => exact (coherentClosure _).add_mem ih1 ih2
    | smul c _ _ ih => exact (coherentClosure _).smul_mem c ih

/-- Relational WL-closure identity (Theorem L482 proof): $\mathrm{WL}(\mathcal{J}(G)) =
\mathcal{W}$ (two-fiber coherent configuration with each constituent equal to $\mathcal{A}(G, G)$).
-/
theorem relCoherentClosure_jGroupRelSet_eq {G : Type*} [Group G] [Finite G] :
    relCoherentClosure (jGroupRelSet G) = twoFiberGroupRelSet G := by
  classical
  cases nonempty_fintype G
  rw [relCoherentClosure_eq_relSet, coherentClosure_jGroupRelSet_eq,
    IsRelCoherentConfig.coherentAlgebra_toCoherentJordanAlgebra,
    relSet_coherentJordanAlgebra]

/-- Explicit block-matrix characterization of the WL-closure $\mathcal{W}$ of $\mathcal{J}(G)$:
$\mathcal{W} = \{\begin{bsmallmatrix} A & B \\ C & D \end{bsmallmatrix} \mid A, B, C, D \in
\mathcal{A}(G, G)\}$. -/
theorem mem_coherentClosure_jGroupRelSet_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (M : Matrix (G ⊕ G) (G ⊕ G) ℂ) :
    M ∈ coherentClosure (relAdjMatrix ℂ '' jGroupRelSet G) ↔
      ∃ A ∈ groupRegularAlg ℂ G, ∃ B ∈ groupRegularAlg ℂ G,
      ∃ C ∈ groupRegularAlg ℂ G, ∃ D ∈ groupRegularAlg ℂ G,
        M = Matrix.fromBlocks A B C D := by
  let R := rainbowAlgebra ℂ (isRelRainbow_twoFiberGroupRelSet (G := G))
  rw [coherentClosure_jGroupRelSet_eq, IsRelCoherentConfig.mem_coherentAlgebra_iff]
  constructor
  · intro hM
    rw [mem_rainbowAlgebra_iff] at hM
    induction hM using Submodule.span_induction with
    | mem _ hs =>
      rcases hs with ⟨t, ht, rfl⟩
      rcases ht with ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact ⟨_, (mem_groupRegularAlg_iff _).mpr
            (relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_groupRegularRelSet
              (mem_groupRegularRelSet_iff.mpr ⟨g, rfl⟩)),
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem, relAdjMatrix_twoFiber00Rel g⟩
      · exact ⟨_, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (mem_groupRegularAlg_iff _).mpr
            (relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_groupRegularRelSet
              (mem_groupRegularRelSet_iff.mpr ⟨g, rfl⟩)),
          relAdjMatrix_twoFiber11Rel g⟩
      · exact ⟨_, (groupRegularAlg ℂ G).zero_mem,
          _, (mem_groupRegularAlg_iff _).mpr
            (relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_groupRegularRelSet
              (mem_groupRegularRelSet_iff.mpr ⟨g, rfl⟩)),
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem, relAdjMatrix_jOff01Rel g⟩
      · exact ⟨_, (groupRegularAlg ℂ G).zero_mem,
          _, (groupRegularAlg ℂ G).zero_mem,
          _, (mem_groupRegularAlg_iff _).mpr
            (relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_groupRegularRelSet
              (mem_groupRegularRelSet_iff.mpr ⟨g, rfl⟩)),
          _, (groupRegularAlg ℂ G).zero_mem, relAdjMatrix_jOff10Rel g⟩
    | zero =>
      exact ⟨0, (groupRegularAlg ℂ G).zero_mem, 0, (groupRegularAlg ℂ G).zero_mem,
        0, (groupRegularAlg ℂ G).zero_mem, 0, (groupRegularAlg ℂ G).zero_mem,
        Matrix.fromBlocks_zero.symm⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, D₁, hD₁, rfl⟩
      rcases ih2 with ⟨A₂, hA₂, B₂, hB₂, C₂, hC₂, D₂, hD₂, rfl⟩
      exact ⟨A₁ + A₂, (groupRegularAlg ℂ G).add_mem hA₁ hA₂,
        B₁ + B₂, (groupRegularAlg ℂ G).add_mem hB₁ hB₂,
        C₁ + C₂, (groupRegularAlg ℂ G).add_mem hC₁ hC₂,
        D₁ + D₂, (groupRegularAlg ℂ G).add_mem hD₁ hD₂,
        Matrix.fromBlocks_add A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂⟩
    | smul k _ _ ih =>
      rcases ih with ⟨A, hA, B, hB, C, hC, D, hD, rfl⟩
      exact ⟨k • A, (groupRegularAlg ℂ G).smul_mem k hA,
        k • B, (groupRegularAlg ℂ G).smul_mem k hB,
        k • C, (groupRegularAlg ℂ G).smul_mem k hC,
        k • D, (groupRegularAlg ℂ G).smul_mem k hD,
        Matrix.fromBlocks_smul k A B C D⟩
  · rintro ⟨A, hA, B, hB, C, hC, D, hD, rfl⟩
    change Matrix.fromBlocks A B C D ∈ R
    have h1 : Matrix.fromBlocks A 0 0 0 ∈ R := by
      rw [mem_groupRegularAlg_iff, mem_rainbowAlgebra_iff] at hA
      induction hA using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨_, hx', rfl⟩
        rw [mem_groupRegularRelSet_iff] at hx'
        rcases hx' with ⟨g, rfl⟩
        rw [← relAdjMatrix_twoFiber00Rel]
        exact relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet
          (Or.inl (Or.inl (Or.inl ⟨g, rfl⟩)))
      | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
      | add P Q _ _ ih1 ih2 => simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
      | smul k P _ ih => simpa [Matrix.fromBlocks_smul] using R.smul_mem k ih
    have h2 : Matrix.fromBlocks 0 B 0 0 ∈ R := by
      rw [mem_groupRegularAlg_iff, mem_rainbowAlgebra_iff] at hB
      induction hB using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨_, hx', rfl⟩
        rw [mem_groupRegularRelSet_iff] at hx'
        rcases hx' with ⟨g, rfl⟩
        rw [← relAdjMatrix_jOff01Rel]
        exact relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet
          (Or.inl (Or.inr ⟨g, rfl⟩))
      | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
      | add P Q _ _ ih1 ih2 => simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
      | smul k P _ ih => simpa [Matrix.fromBlocks_smul] using R.smul_mem k ih
    have h3 : Matrix.fromBlocks 0 0 C 0 ∈ R := by
      rw [mem_groupRegularAlg_iff, mem_rainbowAlgebra_iff] at hC
      induction hC using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨_, hx', rfl⟩
        rw [mem_groupRegularRelSet_iff] at hx'
        rcases hx' with ⟨g, rfl⟩
        rw [← relAdjMatrix_jOff10Rel]
        exact relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet
          (Or.inr ⟨g, rfl⟩)
      | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
      | add P Q _ _ ih1 ih2 => simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
      | smul k P _ ih => simpa [Matrix.fromBlocks_smul] using R.smul_mem k ih
    have h4 : Matrix.fromBlocks 0 0 0 D ∈ R := by
      rw [mem_groupRegularAlg_iff, mem_rainbowAlgebra_iff] at hD
      induction hD using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨_, hx', rfl⟩
        rw [mem_groupRegularRelSet_iff] at hx'
        rcases hx' with ⟨g, rfl⟩
        rw [← relAdjMatrix_twoFiber11Rel]
        exact relAdjMatrix_mem_rainbowAlgebra ℂ isRelRainbow_twoFiberGroupRelSet
          (Or.inl (Or.inl (Or.inr ⟨g, rfl⟩)))
      | zero => rw [Matrix.fromBlocks_zero]; exact R.zero_mem
      | add P Q _ _ ih1 ih2 => simpa [Matrix.fromBlocks_add] using R.add_mem ih1 ih2
      | smul k P _ ih => simpa [Matrix.fromBlocks_smul] using R.smul_mem k ih
    have hdecomp : Matrix.fromBlocks A B C D =
        Matrix.fromBlocks A 0 0 0 + Matrix.fromBlocks 0 B 0 0 +
          Matrix.fromBlocks 0 0 C 0 + Matrix.fromBlocks 0 0 0 D := by
      ext (x | x) (y | y) <;> simp
    rw [hdecomp]
    exact R.add_mem (R.add_mem (R.add_mem h1 h2) h3) h4

private lemma isRegularRel_jDiagRel {G : Type*} [Group G] (g : G) : IsRegularRel (jDiagRel g) := by
  refine ⟨1, ?_⟩
  rintro (x | x)
  · have h : relNbhd (jDiagRel g) (Sum.inl x) = {Sum.inl (x * g)} := by
      ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
    rw [h, Set.ncard_singleton]
  · have h : relNbhd (jDiagRel g) (Sum.inr x) = {Sum.inr (x * g)} := by
      ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
    rw [h, Set.ncard_singleton]

private lemma not_isRegularRel_jOff01Rel {G : Type*} [Group G] (g : G) :
    ¬ IsRegularRel (jOff01Rel g) := by
  rintro ⟨k, hk⟩
  have h1 := hk (Sum.inl (1 : G))
  have h2 := hk (Sum.inr (1 : G))
  have he1 : relNbhd (jOff01Rel g) (Sum.inl (1 : G)) = {Sum.inr g} := by
    ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
  have he2 : relNbhd (jOff01Rel g) (Sum.inr (1 : G)) = ∅ := by
    ext (z | z) <;> simp [mem_relNbhd_iff]
  rw [he1, Set.ncard_singleton] at h1
  rw [he2, Set.ncard_empty] at h2
  omega

private lemma not_isRegularRel_jOff10Rel {G : Type*} [Group G] (g : G) :
    ¬ IsRegularRel (jOff10Rel g) := by
  rintro ⟨k, hk⟩
  have h1 := hk (Sum.inr (1 : G))
  have h2 := hk (Sum.inl (1 : G))
  have he1 : relNbhd (jOff10Rel g) (Sum.inr (1 : G)) = {Sum.inl g} := by
    ext (z | z) <;> simp [mem_relNbhd_iff, eq_comm]
  have he2 : relNbhd (jOff10Rel g) (Sum.inl (1 : G)) = ∅ := by
    ext (z | z) <;> simp [mem_relNbhd_iff]
  rw [he1, Set.ncard_singleton] at h1
  rw [he2, Set.ncard_empty] at h2
  omega

private def jGroupSumCommIso (G : Type*) [Group G] :
    RelRainbowIso (jGroupRelSet G) (jGroupRelSet G) where
  toEquiv := Equiv.sumComm G G
  image_eq' := by
    ext t
    rw [mem_jGroupRelSet_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_jGroupRelSet_iff] at hs
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · refine Or.inl (Or.inl ⟨g, ?_⟩)
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
      · refine Or.inr ⟨g, ?_⟩
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
      · refine Or.inl (Or.inr ⟨g, ?_⟩)
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
    · intro ht
      rcases ht with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · refine ⟨jDiagRel g, mem_jGroupRelSet_iff.mpr (Or.inl (Or.inl ⟨g, rfl⟩)), ?_⟩
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
      · refine ⟨jOff10Rel g, mem_jGroupRelSet_iff.mpr (Or.inr ⟨g, rfl⟩), ?_⟩
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
      · refine ⟨jOff01Rel g, mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨g, rfl⟩)), ?_⟩
        ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp

/-- **Theorem (L482c)** (combinatorial isomorphism criterion): $\mathcal{J}(G) \cong
\mathcal{J}(H)$ if and only if $G \simeq^* H$. -/
theorem thm_L482_c {G : Type u} {H : Type v} [Group G] [Group H] :
    Nonempty (RelRainbowIso (jGroupRelSet G) (jGroupRelSet H)) ↔ Nonempty (G ≃* H) := by
  classical
  constructor
  · rintro ⟨φ⟩
    have hmem1 : Prod.map φ.toEquiv φ.toEquiv '' jOff01Rel (1 : G) ∈ jGroupRelSet H :=
      φ.map_mem_iff.mpr (mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨1, rfl⟩)))
    have hnreg1 : ¬ IsRegularRel (Prod.map φ.toEquiv φ.toEquiv '' jOff01Rel (1 : G)) := by
      rw [isRegularRel_image_equiv]
      exact not_isRegularRel_jOff01Rel 1
    rw [mem_jGroupRelSet_iff] at hmem1
    have hnorm : ∃ (ψ : RelRainbowIso (jGroupRelSet G) (jGroupRelSet H)) (h₀ : H),
        Prod.map ψ.toEquiv ψ.toEquiv '' jOff01Rel (1 : G) = jOff01Rel h₀ := by
      rcases hmem1 with (⟨h₀, hh₀⟩ | ⟨h₀, hh₀⟩) | ⟨h₀, hh₀⟩
      · exact absurd (hh₀ ▸ isRegularRel_jDiagRel h₀) hnreg1
      · exact ⟨φ, h₀, hh₀.symm⟩
      · have hcomp : ∀ s : Set ((G ⊕ G) × (G ⊕ G)),
            Prod.map (φ.toEquiv.trans (Equiv.sumComm H H))
              (φ.toEquiv.trans (Equiv.sumComm H H)) '' s =
            Prod.map (Equiv.sumComm H H) (Equiv.sumComm H H) ''
              (Prod.map φ.toEquiv φ.toEquiv '' s) := fun s ↦ by
          rw [← Set.image_comp]; rfl
        refine ⟨⟨φ.toEquiv.trans (Equiv.sumComm H H), ?_⟩, h₀, ?_⟩
        · have hcommEq : (jGroupSumCommIso H).toEquiv = Equiv.sumComm H H := rfl
          have hcommImg :
              (fun s ↦ Prod.map (Equiv.sumComm H H) (Equiv.sumComm H H) '' s) ''
                jGroupRelSet H = jGroupRelSet H := by
            simpa [hcommEq] using (jGroupSumCommIso H).image_eq'
          ext u
          constructor
          · rintro ⟨s, hs, rfl⟩
            have hs' : Prod.map φ.toEquiv φ.toEquiv '' s ∈ jGroupRelSet H :=
              (Set.ext_iff.mp φ.image_eq' _).mp ⟨s, hs, rfl⟩
            have hs'' : Prod.map (Equiv.sumComm H H) (Equiv.sumComm H H) ''
                (Prod.map φ.toEquiv φ.toEquiv '' s) ∈ jGroupRelSet H :=
              (Set.ext_iff.mp hcommImg _).mp ⟨_, hs', rfl⟩
            dsimp only
            rwa [hcomp s]
          · intro hu
            obtain ⟨t, ht, htu⟩ := (Set.ext_iff.mp hcommImg u).mpr hu
            obtain ⟨s, hs, hst⟩ := (Set.ext_iff.mp φ.image_eq' t).mpr ht
            exact ⟨s, hs, by dsimp only at hst htu ⊢; rw [hcomp s, hst, htu]⟩
        · rw [hcomp, ← hh₀]
          ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff] <;> simp
    obtain ⟨ψ, h₀, h_off⟩ := hnorm
    have h_off_symm :
        Prod.map ψ.toEquiv.symm ψ.toEquiv.symm '' jOff01Rel h₀ = jOff01Rel (1 : G) := by
      rw [← h_off]
      ext ⟨x, y⟩
      simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
        simpa using hab
      · intro hxy
        exact ⟨ψ.toEquiv x, ψ.toEquiv y, ⟨x, y, hxy, rfl, rfl⟩,
          ψ.toEquiv.symm_apply_apply x, ψ.toEquiv.symm_apply_apply y⟩
    have h_inl : ∀ x : G, ∃ y : H, ψ.toEquiv (Sum.inl x) = Sum.inl y := fun x ↦ by
      have hm : (ψ.toEquiv (Sum.inl x), ψ.toEquiv (Sum.inr x)) ∈ jOff01Rel h₀ := by
        rw [← h_off]
        exact ⟨(Sum.inl x, Sum.inr x), mem_jOff01Rel_inl_inr.mpr (mul_one x), rfl⟩
      cases h1 : ψ.toEquiv (Sum.inl x) with
      | inl y => exact ⟨y, rfl⟩
      | inr y =>
        rw [h1] at hm
        cases h2 : ψ.toEquiv (Sum.inr x) with
        | inl z => rw [h2] at hm; exact absurd hm notMem_jOff01Rel_inr_inl
        | inr z => rw [h2] at hm; exact absurd hm notMem_jOff01Rel_inr_inr
    have h_inl_symm : ∀ y : H, ∃ x : G, ψ.toEquiv.symm (Sum.inl y) = Sum.inl x := fun y ↦ by
      have hm : (ψ.toEquiv.symm (Sum.inl y), ψ.toEquiv.symm (Sum.inr (y * h₀))) ∈
          jOff01Rel (1 : G) := by
        rw [← h_off_symm]
        exact ⟨(Sum.inl y, Sum.inr (y * h₀)), mem_jOff01Rel_inl_inr.mpr rfl, rfl⟩
      cases h1 : ψ.toEquiv.symm (Sum.inl y) with
      | inl x => exact ⟨x, rfl⟩
      | inr x =>
        rw [h1] at hm
        cases h2 : ψ.toEquiv.symm (Sum.inr (y * h₀)) with
        | inl z => rw [h2] at hm; exact absurd hm notMem_jOff01Rel_inr_inl
        | inr z => rw [h2] at hm; exact absurd hm notMem_jOff01Rel_inr_inr
    let f : G → H := fun x ↦ Classical.choose (h_inl x)
    have hf : ∀ x : G, ψ.toEquiv (Sum.inl x) = Sum.inl (f x) :=
      fun x ↦ Classical.choose_spec (h_inl x)
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · have h1 : ψ.toEquiv (Sum.inl x₁) = ψ.toEquiv (Sum.inl x₂) := by rw [hf, hf, h]
        exact Sum.inl.inj (ψ.toEquiv.injective h1)
      · obtain ⟨x, hx⟩ := h_inl_symm y
        have hfx := (Equiv.eq_symm_apply ψ.toEquiv).mp hx.symm
        rw [hf] at hfx
        exact ⟨x, Sum.inl.inj hfx⟩
    have hdiag_img : ∀ g : G, ∃ k : H,
        Prod.map ψ.toEquiv ψ.toEquiv '' jDiagRel g = jDiagRel k := fun g ↦ by
      have hm := ψ.map_mem_iff.mpr (mem_jGroupRelSet_iff.mpr (Or.inl (Or.inl ⟨g, rfl⟩)))
      have hreg : IsRegularRel (Prod.map ψ.toEquiv ψ.toEquiv '' jDiagRel g) :=
        (isRegularRel_image_equiv ψ.toEquiv).mpr (isRegularRel_jDiagRel g)
      rw [mem_jGroupRelSet_iff] at hm
      rcases hm with (⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk⟩
      · exact ⟨k, hk.symm⟩
      · exact absurd (hk ▸ hreg) (not_isRegularRel_jOff01Rel k)
      · exact absurd (hk ▸ hreg) (not_isRegularRel_jOff10Rel k)
    let f_e : G → H := fun x ↦ (f 1)⁻¹ * f x
    have h_mul : ∀ x g : G, f_e (x * g) = f_e x * f_e g := by
      intro x g
      obtain ⟨k, hk⟩ := hdiag_img g
      have hk_rel : ∀ z : G, f z * k = f (z * g) := fun z ↦ by
        have hm : (ψ.toEquiv (Sum.inl z), ψ.toEquiv (Sum.inl (z * g))) ∈ jDiagRel k := by
          rw [← hk]
          exact ⟨(Sum.inl z, Sum.inl (z * g)), mem_jDiagRel_inl_inl.mpr rfl, rfl⟩
        rw [hf, hf, mem_jDiagRel_inl_inl] at hm
        exact hm
      have hk_eq : k = (f 1)⁻¹ * f g := by
        have h1 := hk_rel 1
        rw [one_mul] at h1
        exact eq_inv_mul_iff_mul_eq.mpr h1
      dsimp only [f_e]
      rw [← hk_rel x, hk_eq, mul_assoc]
    have hf_e_bij : Function.Bijective f_e :=
      (Equiv.mulLeft (f 1)⁻¹).bijective.comp hf_bij
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f_e h_mul) hf_e_bij⟩
  · rintro ⟨e⟩
    let φ : G ⊕ G ≃ H ⊕ H := e.toEquiv.sumCongr e.toEquiv
    have hφ_inl : ∀ z : H, φ.symm (Sum.inl z) = Sum.inl (e.symm z) := fun _ ↦ rfl
    have hφ_inr : ∀ z : H, φ.symm (Sum.inr z) = Sum.inr (e.symm z) := fun _ ↦ rfl
    have himg_d : ∀ g : G, Prod.map φ φ '' jDiagRel g = jDiagRel (e g) := fun g ↦ by
      ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff]
      · simp only [hφ_inl, mem_jDiagRel_inl_inl]
        rw [← e.injective.eq_iff, map_mul, e.apply_symm_apply, e.apply_symm_apply]
      · simp only [hφ_inl, hφ_inr, notMem_jDiagRel_inl_inr]
      · simp only [hφ_inl, hφ_inr, notMem_jDiagRel_inr_inl]
      · simp only [hφ_inr, mem_jDiagRel_inr_inr]
        rw [← e.injective.eq_iff, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    have himg_01 : ∀ g : G, Prod.map φ φ '' jOff01Rel g = jOff01Rel (e g) := fun g ↦ by
      ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff]
      · simp only [hφ_inl, notMem_jOff01Rel_inl_inl]
      · simp only [hφ_inl, hφ_inr, mem_jOff01Rel_inl_inr]
        rw [← e.injective.eq_iff, map_mul, e.apply_symm_apply, e.apply_symm_apply]
      · simp only [hφ_inl, hφ_inr, notMem_jOff01Rel_inr_inl]
      · simp only [hφ_inr, notMem_jOff01Rel_inr_inr]
    have himg_10 : ∀ g : G, Prod.map φ φ '' jOff10Rel g = jOff10Rel (e g) := fun g ↦ by
      ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff]
      · simp only [hφ_inl, notMem_jOff10Rel_inl_inl]
      · simp only [hφ_inl, hφ_inr, notMem_jOff10Rel_inl_inr]
      · simp only [hφ_inl, hφ_inr, mem_jOff10Rel_inr_inl]
        rw [← e.injective.eq_iff, map_mul, e.apply_symm_apply, e.apply_symm_apply]
      · simp only [hφ_inr, notMem_jOff10Rel_inr_inr]
    refine ⟨φ, ?_⟩
    ext t
    rw [mem_jGroupRelSet_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_jGroupRelSet_iff] at hs
      rcases hs with (⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩
      · exact Or.inl (Or.inl ⟨e g, (himg_d g).symm⟩)
      · exact Or.inl (Or.inr ⟨e g, (himg_01 g).symm⟩)
      · exact Or.inr ⟨e g, (himg_10 g).symm⟩
    · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩)
      · exact ⟨jDiagRel (e.symm h),
          mem_jGroupRelSet_iff.mpr (Or.inl (Or.inl ⟨e.symm h, rfl⟩)),
          by simpa using himg_d (e.symm h)⟩
      · exact ⟨jOff01Rel (e.symm h),
          mem_jGroupRelSet_iff.mpr (Or.inl (Or.inr ⟨e.symm h, rfl⟩)),
          by simpa using himg_01 (e.symm h)⟩
      · exact ⟨jOff10Rel (e.symm h),
          mem_jGroupRelSet_iff.mpr (Or.inr ⟨e.symm h, rfl⟩),
          by simpa using himg_10 (e.symm h)⟩

/-- Algebraic form of **Theorem (L482c)**: for finite abelian groups $G, H$ and a field $F$ with
$\mathrm{char}(F) \neq 2$, the coherent Jordan algebras $\mathcal{J}(G)$ and $\mathcal{J}(H)$ are
permutation-conjugate if and only if $G \simeq^* H$. -/
theorem thm_L482_c_alg {G : Type u} {H : Type v} {F : Type*}
    [CommGroup G] [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H]
    [Field F] [NeZero (2 : F)] :
    (∃ φ : G ⊕ G ≃ H ⊕ H, (jGroupAlg F G).map φ = jGroupAlg F H) ↔ Nonempty (G ≃* H) := by
  rw [← thm_L482_c]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rw [← relSet_jGroupAlg F G, ← relSet_jGroupAlg F H, ← hφ,
      CoherentJordanAlgebra.toRainbowAlgebra_map, RainbowAlgebra.relSet_map]
  · rintro ⟨ψ⟩
    refine ⟨ψ.toEquiv, ?_⟩
    have hrain : ((jGroupAlg F G).map ψ.toEquiv).toRainbowAlgebra =
        (jGroupAlg F H).toRainbowAlgebra := by
      rw [CoherentJordanAlgebra.toRainbowAlgebra_map, toRainbowAlgebra_jGroupAlg,
        toRainbowAlgebra_jGroupAlg,
        map_rainbowAlgebra F isRelRainbow_jGroupRelSet isRelRainbow_jGroupRelSet ψ]
    have hEq : ∀ A B : CoherentJordanAlgebra (H ⊕ H) F,
        A.toRainbowAlgebra = B.toRainbowAlgebra → A = B := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; congr!
    exact hEq _ _ hrain

/-- **Theorem (L482)**: Full classification of finite nonregular thin Jordan schemes (`(a)`, `(b)`,
and `(c)`). -/
theorem thm_L482 {Ω : Type u} [Finite Ω] {G : Type v} {H : Type w}
    [CommGroup G] [Finite G] [CommGroup H] :
    (IsThinRelJordanScheme (jGroupRelSet G) ∧ ¬ IsRegularRelRainbow (jGroupRelSet G)) ∧
    (∀ {S : Set (Set (Ω × Ω))}, IsThinRelJordanScheme S → ¬ IsRegularRelRainbow S →
      ∃ (K : Type u) (_ : CommGroup K) (_ : Finite K),
        Nonempty (RelRainbowIso S (jGroupRelSet K))) ∧
    (Nonempty (RelRainbowIso (jGroupRelSet G) (jGroupRelSet H)) ↔ Nonempty (G ≃* H)) :=
  ⟨⟨isThinRelJordanScheme_jGroupRelSet, not_isRegularRelRainbow_jGroupRelSet⟩,
   fun hJ hnreg ↦ prop_L347_clm2 hJ hnreg, thm_L482_c⟩

end NonregularTheorem

end Papers.arxiv_2509_04068
