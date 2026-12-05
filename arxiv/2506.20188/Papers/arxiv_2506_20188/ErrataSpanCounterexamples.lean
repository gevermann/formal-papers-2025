module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.Algorithms
public import Papers.arxiv_2506_20188.PolynomialSpaces

/-!
# Column-Wise Evaluation Matrix Counterexamples on the Reference Interval

This module formalizes compiling counterexamples under standard Lean axioms for the column-wise
evaluation matrix stacking bug in  (`main.tex` lines 1979–1994 of
`arXiv:2506.20188`), constructing explicit nonzero polynomial families on `intervalCell.entitySet
.cell = refInterval` evaluated on the distinguishing lattice `intervalSamplePoints`:

1. A false positive (`literalCheckSameSpan_spanFalsePos`, `not_checkSameSpan_spanFalsePos`):
   `spanFalsePosA = ![1]` and `spanFalsePosB = ![x]` span distinct 1D spaces on `refInterval`, yet
   vertically stacking their `3 × 1` column matrices preserves rank `1`.
2. A false negative (`checkSameSpan_spanFalseNeg`, `not_literalCheckSameSpan_spanFalseNeg`):
   `spanFalseNegA = ![1, 2]` and `spanFalseNegB = ![1, 3]` span the exact same 1D space of
   constant functions on `refInterval`, yet vertically stacking their `3 × 2` matrices yields rank
   `2 ≠ 1`.

## Main declarations

* `Papers.arxiv_2506_20188.intervalSamplePoints`,
  `Papers.arxiv_2506_20188.intervalFlatQuadSpace`,
  `Papers.arxiv_2506_20188.isDistinguishingPointSet_intervalSamplePoints`.
* `Papers.arxiv_2506_20188.spanFalsePosA`, `Papers.arxiv_2506_20188.spanFalsePosB`,
  `Papers.arxiv_2506_20188.not_checkSameSpan_spanFalsePos`,
  `Papers.arxiv_2506_20188.literalCheckSameSpan_spanFalsePos`.
* `Papers.arxiv_2506_20188.spanFalseNegA`, `Papers.arxiv_2506_20188.spanFalseNegB`,
  `Papers.arxiv_2506_20188.checkSameSpan_spanFalseNeg`,
  `Papers.arxiv_2506_20188.not_literalCheckSameSpan_spanFalseNeg`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 1979–1994 vs. lines 2005–2013): `intervalSamplePoints`,
    `isDistinguishingPointSet_intervalSamplePoints`, `not_checkSameSpan_spanFalsePos`,
    `literalCheckSameSpan_spanFalsePos`, `checkSameSpan_spanFalseNeg`,
    `not_literalCheckSameSpan_spanFalseNeg`.

## Formalization Notes

*  (`main.tex` lines 1979–1994 of `arXiv:2506.20188`): placing sample points on
  rows and input functions on columns (`M_a ∈ ℝ^{n_P × s_a n_a}`) while vertically stacking `M_a`
  over `M_b` yields both false positives and false negatives on a distinguishing point set.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### Column-Wise Evaluation Matrix Counterexamples on the Reference Interval -/

section ColumnWiseSpanCounterexamples

/-- Three-point Lagrange sample lattice `0, 1/2, 1` on `intervalCell.entitySet .cell =
refInterval`. -/
noncomputable def intervalSamplePoints : Fin 3 → (Fin 1 → ℝ) := ![![0], ![1 / 2], ![1]]

/-- `Fin 1 → ℝ`-valued embedding of `intervalPolySpace 2` on `Fin 1 → ℝ`. -/
def intervalFlatQuadSpace : Submodule ℝ ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
  (intervalPolySpace 2).map
    (flattenValueEquiv (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).toLinearMap

private lemma exists_quad_coeffs_of_mem_intervalPolySpace {g : (Fin 1 → ℝ) → ℝ}
    (hg : g ∈ intervalPolySpace 2) :
    ∃ a b c : ℝ, ∀ x : Fin 1 → ℝ, g x = a + b * x 0 + c * (x 0) ^ 2 := by
  refine Submodule.span_induction ?_ ⟨0, 0, 0, fun _ ↦ by simp⟩
    (fun _ _ _ _ ⟨a₁, b₁, c₁, h₁⟩ ⟨a₂, b₂, c₂, h₂⟩ ↦
      ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun x ↦ by simp [h₁ x, h₂ x]; ring⟩)
    (fun r _ _ ⟨a, b, c, h⟩ ↦ ⟨r * a, r * b, r * c, fun x ↦ by simp [h x]; ring⟩) hg
  rintro _ ⟨p₀, hp₀, rfl⟩
  interval_cases p₀
  · exact ⟨1, 0, 0, fun _ ↦ by ring⟩
  · exact ⟨0, 1, 0, fun _ ↦ by ring⟩
  · exact ⟨0, 0, 1, fun _ ↦ by ring⟩

/-- `intervalSamplePoints` is a distinguishing point set on `intervalCell.entitySet .cell`
(`= refInterval`) for `intervalFlatQuadSpace`. -/
theorem isDistinguishingPointSet_intervalSamplePoints :
    IsDistinguishingPointSet (intervalCell.entitySet .cell) intervalSamplePoints
      intervalFlatQuadSpace := by
  refine ⟨fun i ↦ ?_, fun f hf hvan ↦ ?_⟩
  · change intervalSamplePoints i ∈ refInterval
    fin_cases i <;> norm_num [intervalSamplePoints, mem_refInterval_iff]
  · rcases Submodule.mem_map.mp hf with ⟨g, hg, rfl⟩
    rcases exists_quad_coeffs_of_mem_intervalPolySpace hg with ⟨a, b, c, hquad⟩
    have h0 : g ![0] = 0 := congrFun (hvan 0) 0
    have h1 : g ![1 / 2] = 0 := congrFun (hvan 1) 0
    have h2 : g ![1] = 0 := congrFun (hvan 2) 0
    rw [hquad ![0]] at h0; rw [hquad ![1 / 2]] at h1; rw [hquad ![1]] at h2
    simp only [Matrix.cons_val_zero] at h0 h1 h2
    intro x _; ext k; fin_cases k; change g x = 0
    rw [hquad x, show a = 0 by linarith, show b = 0 by linarith, show c = 0 by linarith]; ring

private lemma mem_intervalFlatQuadSpace_of_poly {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : (fun x ↦ f x 0) ∈ intervalPolySpace 2) : f ∈ intervalFlatQuadSpace :=
  Submodule.mem_map.mpr ⟨fun x ↦ f x 0, hf, by ext x k; fin_cases k; rfl⟩

/-- Constant singleton family `![1]` on `Fin 1 → ℝ` (`na = 1, s = 1`). -/
def spanFalsePosA : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := ![fun _ ↦ ![1]]

/-- Linear coordinate singleton family `![x 0]` on `Fin 1 → ℝ` (`nb = 1, s = 1`). -/
def spanFalsePosB : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := ![fun x ↦ ![x 0]]

/-- `intervalSamplePoints` distinguishes `span(spanFalsePosA) ⊔ span(spanFalsePosB)` on
`refInterval`. -/
theorem isDistinguishingPointSet_spanFalsePos :
    IsDistinguishingPointSet refInterval intervalSamplePoints
      (Submodule.span ℝ (Set.range spanFalsePosA) ⊔
        Submodule.span ℝ (Set.range spanFalsePosB)) := by
  refine isDistinguishingPointSet_intervalSamplePoints.mono (sup_le ?_ ?_) <;>
    rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩ <;> fin_cases k <;>
    apply mem_intervalFlatQuadSpace_of_poly
  · simpa [spanFalsePosA] using pow_mem_intervalPolySpace (p₀ := 0) (k := 2) (by decide)
  · simpa [spanFalsePosB] using pow_mem_intervalPolySpace (p₀ := 1) (k := 2) (by decide)

/-- The restrictions of `spanFalsePosA` (`ℝ · 1`) and `spanFalsePosB` (`ℝ · x`) to `refInterval`
span distinct subspaces. -/
theorem span_restrict_spanFalsePos_ne :
    Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalsePosA k)) ≠
      Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalsePosB k)) := by
  intro heq
  have hmem : refInterval.domRestrict (spanFalsePosA 0) ∈
      Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalsePosB k)) := by
    rw [← heq]; exact Submodule.subset_span ⟨0, rfl⟩
  have h0_mem : (![0] : Fin 1 → ℝ) ∈ refInterval := by norm_num [mem_refInterval_iff]
  have hzero : ∀ g ∈ Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalsePosB k)),
      g ⟨![0], h0_mem⟩ 0 = 0 := fun g hg ↦ by
    refine Submodule.span_induction (p := fun q _ ↦ q ⟨![0], h0_mem⟩ 0 = 0)
      ?_ rfl (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1]) hg
    rintro _ ⟨k, rfl⟩; fin_cases k; simp [spanFalsePosB]
  have h1 := hzero _ hmem; simp [spanFalsePosA] at h1

/-- The row-wise span check `checkSameSpan` rightly rejects `(spanFalsePosA, spanFalsePosB)`. -/
theorem not_checkSameSpan_spanFalsePos :
    ¬ checkSameSpan intervalSamplePoints spanFalsePosA spanFalsePosB := by
  rw [checkSameSpan_iff_span_restrict_eq refInterval intervalSamplePoints
    spanFalsePosA spanFalsePosB isDistinguishingPointSet_spanFalsePos]
  exact span_restrict_spanFalsePos_ne

/-- **False positive of `literalCheckSameSpan`**: despite `spanFalsePosA` and `spanFalsePosB`
having distinct spans on `refInterval`, `literalCheckSameSpan` accepts them because stacking two
nonzero `3 × 1` column vectors produces a `6 × 1` column vector of rank `1`. -/
theorem literalCheckSameSpan_spanFalsePos :
    literalCheckSameSpan intervalSamplePoints spanFalsePosA spanFalsePosB := by
  rw [literalCheckSameSpan_def, rank_fromRows_eq_rank_iff]
  have htop (M : Matrix (Fin 3) (Fin 1 × Fin 1) ℝ) (i : Fin 3) (hi : M i (0, 0) = 1) :
      rowSpanSubmodule M = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = v (0, 0) • M i := by
      ext ⟨a, b⟩; fin_cases a; fin_cases b
      change v (0, 0) = v (0, 0) * M i (0, 0); rw [hi, mul_one]
    rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [htop (literalEvalColMatrix intervalSamplePoints spanFalsePosA) 0 (by simp [spanFalsePosA]),
    htop (literalEvalColMatrix intervalSamplePoints spanFalsePosB) 2
      (by simp [spanFalsePosB, intervalSamplePoints])]

/-- Two-element nonzero constant family `![1, 2]` on `Fin 1 → ℝ` (`na = 2, s = 1`). -/
def spanFalseNegA : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := ![fun _ ↦ ![1], fun _ ↦ ![2]]

/-- Two-element nonzero constant family `![1, 3]` on `Fin 1 → ℝ` (`nb = 2, s = 1`). -/
def spanFalseNegB : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := ![fun _ ↦ ![1], fun _ ↦ ![3]]

/-- Every function in `spanFalseNegA` is nonzero on `refInterval`. -/
theorem spanFalseNegA_ne_zero (k : Fin 2) : ¬ Set.EqOn (spanFalseNegA k) 0 refInterval := fun h ↦ by
  have h0 := congrFun (h (by norm_num [mem_refInterval_iff] : (![0] : Fin 1 → ℝ) ∈ refInterval)) 0
  fin_cases k <;> simp [spanFalseNegA] at h0

/-- Every function in `spanFalseNegB` is nonzero on `refInterval`. -/
theorem spanFalseNegB_ne_zero (k : Fin 2) : ¬ Set.EqOn (spanFalseNegB k) 0 refInterval := fun h ↦ by
  have h0 := congrFun (h (by norm_num [mem_refInterval_iff] : (![0] : Fin 1 → ℝ) ∈ refInterval)) 0
  fin_cases k <;> simp [spanFalseNegB] at h0

/-- `intervalSamplePoints` distinguishes `span(spanFalseNegA) ⊔ span(spanFalseNegB)` on
`refInterval`. -/
theorem isDistinguishingPointSet_spanFalseNeg :
    IsDistinguishingPointSet refInterval intervalSamplePoints
      (Submodule.span ℝ (Set.range spanFalseNegA) ⊔
        Submodule.span ℝ (Set.range spanFalseNegB)) := by
  have hconst (c : ℝ) : (fun _ : Fin 1 → ℝ ↦ ![c]) ∈ intervalFlatQuadSpace := by
    apply mem_intervalFlatQuadSpace_of_poly
    convert Submodule.smul_mem _ c (pow_mem_intervalPolySpace (p₀ := 0) (k := 2) (by decide))
      using 1
    ext x; simp
  refine isDistinguishingPointSet_intervalSamplePoints.mono (sup_le ?_ ?_) <;>
    rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩ <;> fin_cases k
  · exact hconst 1
  · exact hconst 2
  · exact hconst 1
  · exact hconst 3

/-- Both `spanFalseNegA` and `spanFalseNegB` span the exact same `1`-dimensional space of constant
functions on `refInterval`. -/
theorem span_restrict_spanFalseNeg_eq :
    Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalseNegA k)) =
      Submodule.span ℝ (Set.range fun k ↦ refInterval.domRestrict (spanFalseNegB k)) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩ <;> fin_cases k
  · exact Submodule.subset_span ⟨0, rfl⟩
  · change refInterval.domRestrict (spanFalseNegA 1) ∈ _
    have h2 : refInterval.domRestrict (spanFalseNegA 1) =
        (2 : ℝ) • refInterval.domRestrict (spanFalseNegB 0) := by
      ext x j; fin_cases j; simp [spanFalseNegA, spanFalseNegB]
    rw [h2]; exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · change refInterval.domRestrict (spanFalseNegB 1) ∈ _
    have h3 : refInterval.domRestrict (spanFalseNegB 1) =
        (3 : ℝ) • refInterval.domRestrict (spanFalseNegA 0) := by
      ext x j; fin_cases j; simp [spanFalseNegA, spanFalseNegB]
    rw [h3]; exact Submodule.smul_mem _ 3 (Submodule.subset_span ⟨0, rfl⟩)

/-- The row-wise span check `checkSameSpan` rightly accepts `(spanFalseNegA, spanFalseNegB)`. -/
theorem checkSameSpan_spanFalseNeg :
    checkSameSpan intervalSamplePoints spanFalseNegA spanFalseNegB := by
  rw [checkSameSpan_iff_span_restrict_eq refInterval intervalSamplePoints
    spanFalseNegA spanFalseNegB isDistinguishingPointSet_spanFalseNeg]
  exact span_restrict_spanFalseNeg_eq

/-- **False negative of `literalCheckSameSpan`**: although `spanFalseNegA` and `spanFalseNegB` have
identical spans on `refInterval`, `literalCheckSameSpan` rejects them because the rows `(1, 2)` of
`M_A` and `(1, 3)` of `M_B` span distinct `1`-dimensional lines in `ℝ²` (stacked rank `2 ≠ 1`). -/
theorem not_literalCheckSameSpan_spanFalseNeg :
    ¬ literalCheckSameSpan intervalSamplePoints spanFalseNegA spanFalseNegB := by
  rw [literalCheckSameSpan_def, rank_fromRows_eq_rank_iff]
  intro heq
  have hrel : ∀ v ∈ rowSpanSubmodule (literalEvalColMatrix intervalSamplePoints spanFalseNegA),
      v (1, 0) = 2 * v (0, 0) := fun v hv ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ w (1, 0) = 2 * w (0, 0)) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy]; ring)
      (fun c x _ hx ↦ by simp [hx]; ring) hv
    rintro _ ⟨i, rfl⟩; simp [spanFalseNegA]
  have hrowB : literalEvalColMatrix intervalSamplePoints spanFalseNegB 0 ∈
      rowSpanSubmodule (literalEvalColMatrix intervalSamplePoints spanFalseNegA) := by
    rw [heq]; exact Submodule.subset_span ⟨0, rfl⟩
  have hbad := hrel _ hrowB
  simp [spanFalseNegB] at hbad

end ColumnWiseSpanCounterexamples

end Papers.arxiv_2506_20188
