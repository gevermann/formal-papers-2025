module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Basic
public import PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Spectral
public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.Bourin
public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.Dilation

/-!
# Closed Linear Spans, Unit-Interval Lipschitz Constants, and Compression Preliminaries

Foundational definitions and preliminary operator-compression results for Vladimir Müller and
Yuri Tomilov, *On regularity of compressions and diagonals of operator functions*
(`arXiv:2512.15467`, `continuous_parameter22.tex`), built on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations

- **Closed linear spans** ($Z(f)$ and $Z(V)$):
  `Papers.«arxiv-2512.15467».closedSpanRange`, `Papers.«arxiv-2512.15467».closedSpanRange_def`,
  `Papers.«arxiv-2512.15467».closedSpanOpRangeOn`,
  `Papers.«arxiv-2512.15467».closedSpanOpRange`,
  `Papers.«arxiv-2512.15467».isOrtho_closedSpanOpRange_iff`.
- **Unit-interval Lipschitz bounds** ($\mathrm{Lip}(V)$):
  `Papers.«arxiv-2512.15467».HasLipBoundOn`, `Papers.«arxiv-2512.15467».unitIntervalLip`,
  `Papers.«arxiv-2512.15467».norm_sub_le_unitIntervalLip`,
  `Papers.«arxiv-2512.15467».hasLipBoundOn_unitIntervalLip_iff`.
- **Preliminary essential-numerical-range and compression results**:
  `Papers.«arxiv-2512.15467».codim_a_iff`, `Papers.«arxiv-2512.15467».codim_a_compression`,
  `Papers.«arxiv-2512.15467».codim_b_unit_vector`, `Papers.«arxiv-2512.15467».codim_b_projection`,
  `Papers.«arxiv-2512.15467».codim_b_selfAdjoint_unit_vector`,
  `Papers.«arxiv-2512.15467».codim_b_selfAdjoint_unit_vector_of_mem_interior_convexHull`,
  `Papers.«arxiv-2512.15467».codim_b_selfAdjoint_projection`,
  `Papers.«arxiv-2512.15467».codim_b_selfAdjoint_projection_of_mem_interior_convexHull`,
  `Papers.«arxiv-2512.15467».comp_near_orthogonal`,
  `Papers.«arxiv-2512.15467».bourin_unit_disk`,
  `Papers.«arxiv-2512.15467».bourin_unit_disk_isometry`,
  `Papers.«arxiv-2512.15467».compression_ball_subset_essentialNumericalRange`,
  `Papers.«arxiv-2512.15467».isometry_compression_ball_subset_essentialNumericalRange`,
  `Papers.«arxiv-2512.15467».pokrzywa_convex_comb`,
  `Papers.«arxiv-2512.15467».pokrzywa_convex_comb_isometry`.
- **Non-vacuity witnesses**:
  `Papers.«arxiv-2512.15467».hasLipBoundOn_line_euclideanFinTwo`,
  `Papers.«arxiv-2512.15467».hasLipBoundOn_line_l2`,
  `Papers.«arxiv-2512.15467».not_hasLipBoundOn_sqrt_real`,
  `Papers.«arxiv-2512.15467».not_hasLipBoundOn_sqrt_l2`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 2 (`lines 444–445`, `lines 641, 714`): `closedSpanRange`, `closedSpanOpRangeOn`,
    `closedSpanOpRange`.
  - Section 3 (`\label{codim}`, `lines 504–531`): `codim_a_iff`, `codim_a_compression`,
    `codim_b_unit_vector`, `codim_b_projection`, `codim_b_selfAdjoint_unit_vector`,
    `codim_b_selfAdjoint_unit_vector_of_mem_interior_convexHull`,
    `codim_b_selfAdjoint_projection`,
    `codim_b_selfAdjoint_projection_of_mem_interior_convexHull`.
  - Section 3 (`\label{comp}`, `lines 544–550`): `comp_near_orthogonal`.
  - Section 3 (`\label{bourin}`, `lines 567–571`): `bourin_unit_disk`, `bourin_unit_disk_isometry`.
  - Section 3 (`lines 575–578`): `HasLipBoundOn`, `unitIntervalLip`.
  - Section 4 (`\label{L1}`, `lines 605–611`): `compression_ball_subset_essentialNumericalRange`,
    `isometry_compression_ball_subset_essentialNumericalRange`.
  - Section 4 (`\label{pokrzywa}`, `lines 1249–1253`): `pokrzywa_convex_comb`,
    `pokrzywa_convex_comb_isometry`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2512_15467

/-! ### Closed Linear Spans $Z(f)$ and $Z(V)$ -/

section ClosedSpan

section RangeSpan

variable (𝕜 : Type*) {G E : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

/-- The closed linear span $Z(f)$ of the range of a function `f : G → E`. -/
def closedSpanRange (f : G → E) : Submodule 𝕜 E :=
  (Submodule.span 𝕜 (Set.range f)).topologicalClosure

/-- Unfolding lemma for `closedSpanRange`. -/
theorem closedSpanRange_def (f : G → E) :
    closedSpanRange 𝕜 f = (Submodule.span 𝕜 (Set.range f)).topologicalClosure :=
  rfl

/-- `closedSpanRange 𝕜 f` is closed in `E`. -/
theorem isClosed_closedSpanRange (f : G → E) : IsClosed (closedSpanRange 𝕜 f : Set E) :=
  Submodule.isClosed_topologicalClosure _

/-- The range of `f` is contained in `closedSpanRange 𝕜 f`. -/
theorem subset_closedSpanRange (f : G → E) :
    Set.range f ⊆ (closedSpanRange 𝕜 f : Set E) :=
  Set.Subset.trans Submodule.subset_span (Submodule.le_topologicalClosure _)

/-- Every value `f g` lies in `closedSpanRange 𝕜 f`. -/
@[simp]
theorem apply_mem_closedSpanRange (f : G → E) (g : G) : f g ∈ closedSpanRange 𝕜 f :=
  subset_closedSpanRange 𝕜 f ⟨g, rfl⟩

/-- A closed submodule `M ≤ E` contains `closedSpanRange 𝕜 f` iff it contains every `f g`. -/
theorem closedSpanRange_le_iff (f : G → E) {M : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) :
    closedSpanRange 𝕜 f ≤ M ↔ ∀ g : G, f g ∈ M := by
  constructor
  · intro hle g
    exact hle (apply_mem_closedSpanRange 𝕜 f g)
  · intro hmem
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) hM

end RangeSpan

section OpRangeSpan

variable {𝕜 ι X H : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid H] [Module 𝕜 H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul 𝕜 H]

/-- The closed linear span $\bigvee_{t \in s} V(t) X$ of the ranges of an operator family `V`
over `s`. -/
def closedSpanOpRangeOn (V : ι → (X →L[𝕜] H)) (s : Set ι) : Submodule 𝕜 H :=
  (⨆ t ∈ s, LinearMap.range (V t : X →ₗ[𝕜] H)).topologicalClosure

/-- Unfolding lemma for `closedSpanOpRangeOn`. -/
theorem closedSpanOpRangeOn_def (V : ι → (X →L[𝕜] H)) (s : Set ι) :
    closedSpanOpRangeOn V s =
      (⨆ t ∈ s, LinearMap.range (V t : X →ₗ[𝕜] H)).topologicalClosure :=
  rfl

/-- `closedSpanOpRangeOn V s` is a closed `𝕜`-submodule of `H`. -/
theorem isClosed_closedSpanOpRangeOn (V : ι → (X →L[𝕜] H)) (s : Set ι) :
    IsClosed (closedSpanOpRangeOn V s : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- For `t ∈ s` and `x : X`, the vector `V t x` lies in `closedSpanOpRangeOn V s`. -/
theorem apply_mem_closedSpanOpRangeOn (V : ι → (X →L[𝕜] H)) {s : Set ι} {t : ι} (ht : t ∈ s)
    (x : X) : V t x ∈ closedSpanOpRangeOn V s := by
  refine Submodule.le_topologicalClosure _ ?_
  exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem ht ⟨x, rfl⟩)

/-- A closed submodule `M ≤ H` contains `closedSpanOpRangeOn V s` iff `V t x ∈ M` for all
`t ∈ s` and `x : X`. -/
theorem closedSpanOpRangeOn_le_iff (V : ι → (X →L[𝕜] H)) (s : Set ι) {M : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) :
    closedSpanOpRangeOn V s ≤ M ↔ ∀ t ∈ s, ∀ x : X, V t x ∈ M := by
  constructor
  · intro hle t ht x
    exact hle (apply_mem_closedSpanOpRangeOn V ht x)
  · intro hmem
    refine Submodule.topologicalClosure_minimal _ ?_ hM
    refine iSup₂_le fun t ht ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact hmem t ht x

/-- `closedSpanOpRangeOn V` is monotone in the index subset `s`. -/
theorem closedSpanOpRangeOn_mono (V : ι → (X →L[𝕜] H)) {s₁ s₂ : Set ι} (hs : s₁ ⊆ s₂) :
    closedSpanOpRangeOn V s₁ ≤ closedSpanOpRangeOn V s₂ :=
  (closedSpanOpRangeOn_le_iff V s₁ (isClosed_closedSpanOpRangeOn V s₂)).mpr fun _ ht x ↦
    apply_mem_closedSpanOpRangeOn V (hs ht) x

/-- The global closed span $Z(V) = \bigvee_{t : \iota} V(t) X$ of an operator family `V`. -/
def closedSpanOpRange (V : ι → (X →L[𝕜] H)) : Submodule 𝕜 H :=
  closedSpanOpRangeOn V Set.univ

/-- Unfolding lemma for `closedSpanOpRange`. -/
theorem closedSpanOpRange_def (V : ι → (X →L[𝕜] H)) :
    closedSpanOpRange V = closedSpanOpRangeOn V Set.univ :=
  rfl

/-- `closedSpanOpRange V` is closed in `H`. -/
theorem isClosed_closedSpanOpRange (V : ι → (X →L[𝕜] H)) :
    IsClosed (closedSpanOpRange V : Set H) :=
  isClosed_closedSpanOpRangeOn V Set.univ

/-- Every vector `V t x` belongs to `closedSpanOpRange V`. -/
@[simp]
theorem apply_mem_closedSpanOpRange (V : ι → (X →L[𝕜] H)) (t : ι) (x : X) :
    V t x ∈ closedSpanOpRange V :=
  apply_mem_closedSpanOpRangeOn V (Set.mem_univ t) x

/-- A closed submodule `M ≤ H` contains `closedSpanOpRange V` iff `V t x ∈ M` for all `t` and
`x`. -/
theorem closedSpanOpRange_le_iff (V : ι → (X →L[𝕜] H)) {M : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) :
    closedSpanOpRange V ≤ M ↔ ∀ t : ι, ∀ x : X, V t x ∈ M := by
  simpa [closedSpanOpRange_def] using closedSpanOpRangeOn_le_iff V Set.univ hM

/-- `closedSpanOpRangeOn V s` is always contained in `closedSpanOpRange V`. -/
theorem closedSpanOpRangeOn_le_closedSpanOpRange (V : ι → (X →L[𝕜] H)) (s : Set ι) :
    closedSpanOpRangeOn V s ≤ closedSpanOpRange V :=
  closedSpanOpRangeOn_mono V (Set.subset_univ s)

end OpRangeSpan

section OpRangeSpanFinite

variable {𝕜 ι X H : Type*} [DivisionRing 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul 𝕜 H]

/-- If `closedSpanOpRangeOn V s` is contained in a finite-dimensional subspace `F`, then
`closedSpanOpRangeOn V s` is finite-dimensional. -/
theorem finiteDimensional_closedSpanOpRangeOn_of_le (V : ι → (X →L[𝕜] H)) (s : Set ι)
    {F : Submodule 𝕜 H} [FiniteDimensional 𝕜 F] (hle : closedSpanOpRangeOn V s ≤ F) :
    FiniteDimensional 𝕜 (closedSpanOpRangeOn V s) :=
  FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- If `closedSpanOpRange V` is contained in a finite-dimensional subspace `F`, then
`closedSpanOpRange V` is finite-dimensional. -/
theorem finiteDimensional_closedSpanOpRange_of_le (V : ι → (X →L[𝕜] H))
    {F : Submodule 𝕜 H} [FiniteDimensional 𝕜 F] (hle : closedSpanOpRange V ≤ F) :
    FiniteDimensional 𝕜 (closedSpanOpRange V) :=
  finiteDimensional_closedSpanOpRangeOn_of_le V Set.univ hle

end OpRangeSpanFinite

section OpRangeSpanOrtho

variable {𝕜 ι₁ ι₂ X₁ X₂ H : Type*} [RCLike 𝕜]
  [AddCommMonoid X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
  [AddCommMonoid X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Orthogonality of `closedSpanOpRangeOn V₁ s₁` and `closedSpanOpRangeOn V₂ s₂` holds iff all
vectors `V₁ t₁ x₁` and `V₂ t₂ x₂` (`t₁ ∈ s₁`, `t₂ ∈ s₂`) are orthogonal. -/
theorem isOrtho_closedSpanOpRangeOn_iff (V₁ : ι₁ → (X₁ →L[𝕜] H)) (s₁ : Set ι₁)
    (V₂ : ι₂ → (X₂ →L[𝕜] H)) (s₂ : Set ι₂) :
    closedSpanOpRangeOn V₁ s₁ ⟂ closedSpanOpRangeOn V₂ s₂ ↔
      ∀ t₁ ∈ s₁, ∀ t₂ ∈ s₂, ∀ (x₁ : X₁) (x₂ : X₂), ⟪V₁ t₁ x₁, V₂ t₂ x₂⟫_𝕜 = 0 := by
  constructor
  · intro hortho t₁ ht₁ t₂ ht₂ x₁ x₂
    exact hortho.inner_eq (apply_mem_closedSpanOpRangeOn V₁ ht₁ x₁)
      (apply_mem_closedSpanOpRangeOn V₂ ht₂ x₂)
  · intro hortho
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    have hv_mem : v ∈ (𝕜 ∙ u)ᗮ := by
      revert v hv
      change closedSpanOpRangeOn V₂ s₂ ≤ (𝕜 ∙ u)ᗮ
      refine (closedSpanOpRangeOn_le_iff V₂ s₂ (Submodule.isClosed_orthogonal _)).mpr ?_
      intro t₂ ht₂ x₂
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hu_mem : u ∈ (𝕜 ∙ V₂ t₂ x₂)ᗮ := by
        revert u hu
        change closedSpanOpRangeOn V₁ s₁ ≤ (𝕜 ∙ V₂ t₂ x₂)ᗮ
        refine (closedSpanOpRangeOn_le_iff V₁ s₁ (Submodule.isClosed_orthogonal _)).mpr ?_
        intro t₁ ht₁ x₁
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact inner_eq_zero_symm.mp (hortho t₁ ht₁ t₂ ht₂ x₁ x₂)
      exact inner_eq_zero_symm.mp
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu_mem)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem

/-- Orthogonality of `closedSpanOpRange V₁` and `closedSpanOpRange V₂` holds iff all vectors
`V₁ t₁ x₁` and `V₂ t₂ x₂` are orthogonal. -/
theorem isOrtho_closedSpanOpRange_iff (V₁ : ι₁ → (X₁ →L[𝕜] H)) (V₂ : ι₂ → (X₂ →L[𝕜] H)) :
    closedSpanOpRange V₁ ⟂ closedSpanOpRange V₂ ↔
      ∀ (t₁ : ι₁) (t₂ : ι₂) (x₁ : X₁) (x₂ : X₂), ⟪V₁ t₁ x₁, V₂ t₂ x₂⟫_𝕜 = 0 := by
  simpa [closedSpanOpRange_def] using
    isOrtho_closedSpanOpRangeOn_iff V₁ Set.univ V₂ Set.univ

end OpRangeSpanOrtho

end ClosedSpan

/-! ### Unit-Interval Lipschitz Constant $\mathrm{Lip}(V)$ -/

section UnitIntervalLip

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `HasLipBoundOn f s C` asserts that `0 ≤ C` and `‖f t' - f t‖ ≤ C * |t' - t|` for all
`t, t' ∈ s`. -/
def HasLipBoundOn (f : ℝ → E) (s : Set ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t ∈ s, ∀ t' ∈ s, ‖f t' - f t‖ ≤ C * |t' - t|

/-- Unfolding lemma for `HasLipBoundOn`. -/
theorem hasLipBoundOn_def (f : ℝ → E) (s : Set ℝ) (C : ℝ) :
    HasLipBoundOn f s C ↔ 0 ≤ C ∧ ∀ t ∈ s, ∀ t' ∈ s, ‖f t' - f t‖ ≤ C * |t' - t| :=
  Iff.rfl

/-- Nonnegativity of a Lipschitz constant from `HasLipBoundOn`. -/
theorem HasLipBoundOn.nonneg {f : ℝ → E} {s : Set ℝ} {C : ℝ} (h : HasLipBoundOn f s C) : 0 ≤ C :=
  h.1

/-- Norm-difference bound from `HasLipBoundOn`. -/
theorem HasLipBoundOn.norm_sub_le {f : ℝ → E} {s : Set ℝ} {C : ℝ} (h : HasLipBoundOn f s C)
    {t t' : ℝ} (ht : t ∈ s) (ht' : t' ∈ s) : ‖f t' - f t‖ ≤ C * |t' - t| :=
  h.2 t ht t' ht'

/-- Restricting a `HasLipBoundOn` witness to a smaller set. -/
theorem HasLipBoundOn.mono {f : ℝ → E} {s₁ s₂ : Set ℝ} {C : ℝ} (h : HasLipBoundOn f s₂ C)
    (hs : s₁ ⊆ s₂) : HasLipBoundOn f s₁ C :=
  ⟨h.nonneg, fun _ ht _ ht' ↦ h.norm_sub_le (hs ht) (hs ht')⟩

/-- Relaxing the Lipschitz constant in `HasLipBoundOn`. -/
theorem HasLipBoundOn.of_le {f : ℝ → E} {s : Set ℝ} {C C' : ℝ} (h : HasLipBoundOn f s C)
    (hC : C ≤ C') : HasLipBoundOn f s C' :=
  ⟨h.nonneg.trans hC, fun _ ht _ ht' ↦
    (h.norm_sub_le ht ht').trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))⟩

/-- Any function satisfying `HasLipBoundOn f s C` is continuous on `s`. -/
theorem HasLipBoundOn.continuousOn {f : ℝ → E} {s : Set ℝ} {C : ℝ} (h : HasLipBoundOn f s C) :
    ContinuousOn f s := by
  let K : NNReal := ⟨C, h.nonneg⟩
  have hlip : LipschitzOnWith K f s := by
    intro t ht t' ht'
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
      show (K : ENNReal) = ENNReal.ofReal (K : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      rw [norm_sub_rev, abs_sub_comm]
      exact h.norm_sub_le ht ht')
  exact hlip.continuousOn

private lemma unitIntervalQuotientSet_nonempty (f : ℝ → E) :
    { r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ Set.Icc (0 : ℝ) 1,
      t' ≠ t ∧ r = ‖f t' - f t‖ / |t' - t| }.Nonempty :=
  ⟨‖f 1 - f 0‖ / |1 - (0 : ℝ)|, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
    one_ne_zero, rfl⟩

private lemma unitIntervalQuotientSet_bddAbove_of_hasLipBoundOn {f : ℝ → E} {C : ℝ}
    (h : HasLipBoundOn f (Set.Icc 0 1) C) :
    BddAbove { r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ Set.Icc (0 : ℝ) 1,
      t' ≠ t ∧ r = ‖f t' - f t‖ / |t' - t| } := by
  refine ⟨C, ?_⟩
  rintro r ⟨t, ht, t', ht', hne, rfl⟩
  have hpos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact (div_le_iff₀ hpos).mpr (h.norm_sub_le ht ht')

/-- The supremum of difference quotients $\mathrm{Lip}(f)$ on `[0, 1]`. -/
noncomputable def unitIntervalLip (f : ℝ → E) : ℝ :=
  sSup { r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ Set.Icc (0 : ℝ) 1,
    t' ≠ t ∧ r = ‖f t' - f t‖ / |t' - t| }

/-- Unfolding lemma for `unitIntervalLip`. -/
theorem unitIntervalLip_def (f : ℝ → E) :
    unitIntervalLip f =
      sSup { r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ Set.Icc (0 : ℝ) 1,
        t' ≠ t ∧ r = ‖f t' - f t‖ / |t' - t| } :=
  rfl

/-- `unitIntervalLip f` is always nonnegative. -/
theorem unitIntervalLip_nonneg (f : ℝ → E) : 0 ≤ unitIntervalLip f := by
  rw [unitIntervalLip_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨t, -, t', -, -, rfl⟩
  positivity

/-- Every `HasLipBoundOn` bound on `[0, 1]` bounds `unitIntervalLip f` from above. -/
theorem unitIntervalLip_le_of_hasLipBoundOn {f : ℝ → E} {C : ℝ}
    (h : HasLipBoundOn f (Set.Icc 0 1) C) : unitIntervalLip f ≤ C := by
  rw [unitIntervalLip_def]
  refine csSup_le (unitIntervalQuotientSet_nonempty f) ?_
  rintro r ⟨t, ht, t', ht', hne, rfl⟩
  have hpos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact (div_le_iff₀ hpos).mpr (h.norm_sub_le ht ht')

/-- When `f` is Lipschitz on `[0, 1]`, `unitIntervalLip f` is a valid Lipschitz bound on `[0, 1]`.
-/
theorem norm_sub_le_unitIntervalLip {f : ℝ → E}
    (hf : ∃ C, HasLipBoundOn f (Set.Icc 0 1) C)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    ‖f t' - f t‖ ≤ unitIntervalLip f * |t' - t| := by
  obtain ⟨C, hC⟩ := hf
  have hbdd := unitIntervalQuotientSet_bddAbove_of_hasLipBoundOn hC
  by_cases hne : t' = t
  · subst hne; simp
  · have hpos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [unitIntervalLip_def]
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨t, ht, t', ht', hne, rfl⟩)

/-- `unitIntervalLip f` is a Lipschitz bound on `[0, 1]` iff `f` admits some Lipschitz bound on
`[0, 1]`. -/
theorem hasLipBoundOn_unitIntervalLip_iff (f : ℝ → E) :
    HasLipBoundOn f (Set.Icc 0 1) (unitIntervalLip f) ↔ ∃ C, HasLipBoundOn f (Set.Icc 0 1) C := by
  constructor
  · exact fun h ↦ ⟨unitIntervalLip f, h⟩
  · exact fun hf ↦
      ⟨unitIntervalLip_nonneg f, fun _ ht _ ht' ↦ norm_sub_le_unitIntervalLip hf ht ht'⟩

end UnitIntervalLip

/-! ### Essential Numerical Range and Compression Preliminaries -/

section PreliminaryLemmas

section EssentialNumRangePrelims

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compact-set near-orthogonality inside a closed finite-codimension subspace: for any compact set
`K ⊆ H`, closed finite-codimension subspace `M ≤ H`, and `ε > 0`, there is a closed
finite-codimension subspace `L ≤ M` such that every unit vector `f ∈ L` satisfies
`‖⟪x, f⟫_ℂ‖ ≤ ε` for all `x ∈ K`. -/
theorem comp_near_orthogonal {K : Set H} (hK : IsCompact K)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Submodule ℂ H, L ≤ M ∧ IsClosed (L : Set H) ∧ FiniteDimensional ℂ (H ⧸ L) ∧
      ∀ f ∈ L, ‖f‖ = 1 → ∀ x ∈ K, ‖⟪x, f⟫_ℂ‖ ≤ ε :=
  Submodule.exists_finiteCodim_le_forall_norm_inner_le hK hM hε

variable [CompleteSpace H]

/-- Finite-codimension characterization of `A.essentialNumericalRange`: `lam ∈ W_e(A)` iff every
closed finite-codimension subspace `M ≤ H` contains a unit vector `x ∈ M` with
`‖⟪x, A x⟫_ℂ - lam‖ < ε`. -/
theorem codim_a_iff (A : H →L[ℂ] H) (lam : ℂ) :
    lam ∈ A.essentialNumericalRange ↔
      ∀ ε > 0, ∀ M : Submodule ℂ H, IsClosed (M : Set H) → FiniteDimensional ℂ (H ⧸ M) →
        ∃ x ∈ M, ‖x‖ = 1 ∧ ‖⟪x, A x⟫_ℂ - lam‖ < ε :=
  A.mem_essentialNumericalRange_iff_forall_finiteCodim lam

/-- Compressing `A` to a closed finite-codimension subspace `M ≤ H` preserves
`essentialNumericalRange`. -/
theorem codim_a_compression (A : H →L[ℂ] H)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    have : CompleteSpace M := hM.completeSpace_coe
    (A.compression M.subtypeL).essentialNumericalRange = A.essentialNumericalRange :=
  have : CompleteSpace M := hM.completeSpace_coe
  A.essentialNumericalRange_compression_of_finiteCodim

/-- Exact unit-vector realization of interior points of `W_e(A)` inside any closed
finite-codimension subspace. -/
theorem codim_b_unit_vector (A : H →L[ℂ] H) {lam : ℂ}
    (hlam : lam ∈ interior A.essentialNumericalRange)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = lam :=
  A.exists_unit_mem_inner_eq_of_mem_interior_essentialNumericalRange hlam hM

/-- Infinite-rank scalar projection compression for interior points of `W_e(A)`. -/
theorem codim_b_projection (A : H →L[ℂ] H) {lam : ℂ}
    (hlam : lam ∈ interior A.essentialNumericalRange) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L A ∘L K.starProjection = lam • K.starProjection :=
  A.exists_infiniteRank_scalar_compression hlam

/-- Self-adjoint exact unit-vector realization for points in the relative real interior
`interior (((↑) : ℝ → ℂ) ⁻¹' A.essentialNumericalRange)` inside any closed finite-codimension
subspace. -/
theorem codim_b_selfAdjoint_unit_vector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {lam : ℝ}
    (hlam : lam ∈ interior (((↑) : ℝ → ℂ) ⁻¹' A.essentialNumericalRange))
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = (lam : ℂ) := by
  by_cases hinf : FiniteDimensional ℂ H
  · have hempty : A.essentialNumericalRange = ∅ :=
      A.essentialNumericalRange_eq_empty_of_finiteDimensional
    rw [hempty, Set.preimage_empty, interior_empty] at hlam
    exact False.elim (Set.notMem_empty lam hlam)
  · rw [hA.ofReal_preimage_essentialNumericalRange_eq_Icc hinf, interior_Icc] at hlam
    exact hA.exists_unit_mem_inner_eq_of_lt_essentialSup hinf hlam.1 hlam.2 hM

/-- Self-adjoint exact unit-vector realization for points in
`interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A))`. -/
theorem codim_b_selfAdjoint_unit_vector_of_mem_interior_convexHull
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {lam : ℝ}
    (hlam : lam ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A)))
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = (lam : ℂ) := by
  by_cases hinf : FiniteDimensional ℂ H
  · have hempty : ContinuousLinearMap.realEssentialSpectrum A = ∅ := by
      ext x
      rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
        ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
      simp
    rw [hempty, convexHull_empty, interior_empty] at hlam
    exact False.elim (Set.notMem_empty lam hlam)
  · exact hA.exists_unit_mem_inner_eq_of_mem_interior_realEssentialNumericalRange hinf hlam hM

/-- Self-adjoint infinite-rank scalar projection compression for points in the relative real
interior `interior (((↑) : ℝ → ℂ) ⁻¹' A.essentialNumericalRange)`. -/
theorem codim_b_selfAdjoint_projection {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {lam : ℝ}
    (hlam : lam ∈ interior (((↑) : ℝ → ℂ) ⁻¹' A.essentialNumericalRange)) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L A ∘L K.starProjection = (lam : ℂ) • K.starProjection := by
  by_cases hinf : FiniteDimensional ℂ H
  · have hempty : A.essentialNumericalRange = ∅ :=
      A.essentialNumericalRange_eq_empty_of_finiteDimensional
    rw [hempty, Set.preimage_empty, interior_empty] at hlam
    exact False.elim (Set.notMem_empty lam hlam)
  · rw [hA.ofReal_preimage_essentialNumericalRange_eq_Icc hinf, interior_Icc] at hlam
    exact hA.exists_infiniteRank_scalar_compression hinf hlam.1 hlam.2

/-- Self-adjoint infinite-rank scalar projection compression for points in
`interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A))`. -/
theorem codim_b_selfAdjoint_projection_of_mem_interior_convexHull
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {lam : ℝ}
    (hlam : lam ∈ interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A))) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ [K.HasOrthogonalProjection],
        K.starProjection ∘L A ∘L K.starProjection = (lam : ℂ) • K.starProjection := by
  by_cases hinf : FiniteDimensional ℂ H
  · have hempty : ContinuousLinearMap.realEssentialSpectrum A = ∅ := by
      ext x
      rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
        ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
      simp
    rw [hempty, convexHull_empty, interior_empty] at hlam
    exact False.elim (Set.notMem_empty lam hlam)
  · rw [hA.interior_convexHull_realEssentialSpectrum_eq_Ioo hinf] at hlam
    exact hA.exists_infiniteRank_scalar_compression hinf hlam.1 hlam.2

end EssentialNumRangePrelims

section CompressionPrelims

variable {H X : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- Bourin's compression theorem on the open unit disk (subspace form): if
`Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange` and `‖D‖ < 1`, then `D` is unitarily
equivalent to the compression of `A` to a closed subspace `M ≤ H`. -/
theorem bourin_unit_disk (A : H →L[ℂ] H)
    (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < 1) :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      have : CompleteSpace M := hM.completeSpace_coe
      ContinuousLinearMap.IsUnitarilyEquiv (A.compression M.subtypeL) D :=
  A.exists_subspace_compression_of_unitBall_subset_essentialNumericalRange hball D hD

/-- Bourin's compression theorem on the open unit disk (isometry form): if
`Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange` and `‖D‖ < 1`, then `D = A.compression V`
for some isometry `V : X →L[ℂ] H`. -/
theorem bourin_unit_disk_isometry (A : H →L[ℂ] H)
    (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < 1) :
    ∃ V : X →L[ℂ] H, Isometry V ∧ A.compression V = D :=
  A.exists_isometry_compression_of_unitBall_subset_essentialNumericalRange hball D hD

/-- Finite-codimension Bourin compression on an open disk of radius `r > 0` (subspace form): if
`Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange`, `‖D‖ < r`, and `L ≤ H` is closed of finite
codimension, then `D` is unitarily equivalent to `A.compression M.subtypeL` for a closed
subspace `M ≤ L`. -/
theorem compression_ball_subset_essentialNumericalRange (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      M ≤ L ∧
        (have : CompleteSpace M := hM.completeSpace_coe
         ContinuousLinearMap.IsUnitarilyEquiv (A.compression M.subtypeL) D) :=
  A.exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange hr hball D hD L hL

/-- Finite-codimension Bourin compression on an open disk of radius `r > 0` (isometry form): if
`Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange`, `‖D‖ < r`, and `L ≤ H` is closed of finite
codimension, then `A.compression V = D` for an isometry `V : X →L[ℂ] H` taking values in `L`. -/
theorem isometry_compression_ball_subset_essentialNumericalRange (A : H →L[ℂ] H) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : X →L[ℂ] H, Isometry V ∧ (∀ x, V x ∈ L) ∧ A.compression V = D :=
  A.exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange hr hball D hD L hL

/-- Pokrzywa's convex-combination compression lemma (subspace form): any convex combination
`∑ j, (α j : ℂ) • A' j` of operators unitarily equivalent to `A j` is unitarily equivalent to a
closed-subspace compression of `ContinuousLinearMap.piLpDirectSum A`. -/
theorem pokrzywa_convex_comb {n : ℕ}
    (A A' : Fin n → (H →L[ℂ] H))
    (hEq : ∀ j, ContinuousLinearMap.IsUnitarilyEquiv (A j) (A' j))
    (α : Fin n → ℝ) (hα_nonneg : ∀ j, 0 ≤ α j) (hα_sum : ∑ j, α j = 1) :
    ∃ (M : Submodule ℂ (PiLp 2 (fun _ : Fin n ↦ H)))
      (hM : IsClosed (M : Set (PiLp 2 (fun _ : Fin n ↦ H)))),
      have : CompleteSpace M := hM.completeSpace_coe
      ContinuousLinearMap.IsUnitarilyEquiv
        ((ContinuousLinearMap.piLpDirectSum A).compression M.subtypeL)
        (∑ j, (α j : ℂ) • A' j) :=
  ContinuousLinearMap.exists_subspace_compression_convexComb A A' hEq α hα_nonneg hα_sum

/-- Pokrzywa's convex-combination compression lemma (isometry form): any convex combination
`∑ j, (α j : ℂ) • A' j` of operators unitarily equivalent to `A j` is an isometric compression of
`ContinuousLinearMap.piLpDirectSum A`. -/
theorem pokrzywa_convex_comb_isometry {n : ℕ}
    (A A' : Fin n → (H →L[ℂ] H))
    (hEq : ∀ j, ContinuousLinearMap.IsUnitarilyEquiv (A j) (A' j))
    (α : Fin n → ℝ) (hα_nonneg : ∀ j, 0 ≤ α j) (hα_sum : ∑ j, α j = 1) :
    ∃ V : H →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H),
      Isometry V ∧ (ContinuousLinearMap.piLpDirectSum A).compression V = ∑ j, (α j : ℂ) • A' j :=
  ContinuousLinearMap.exists_isometry_compression_convexComb A A' hEq α hα_nonneg hα_sum

end CompressionPrelims

end PreliminaryLemmas

/-! ### Non-Vacuity Witnesses for `HasLipBoundOn` -/

section LipWitnesses

/-- Positive witness for `HasLipBoundOn` on `EuclideanSpace ℂ (Fin 2)`: a unit-speed ray on `[0, 1]`
satisfies `HasLipBoundOn` with constant `1`. -/
theorem hasLipBoundOn_line_euclideanFinTwo :
    HasLipBoundOn (fun t : ℝ ↦ (t : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (Set.Icc 0 1) 1 := by
  refine ⟨zero_le_one, fun t _ t' _ ↦ ?_⟩
  have hsingle : ‖EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) (1 : ℂ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsingle,
    mul_one, one_mul]

/-- Positive witness for `HasLipBoundOn` on `lp (fun _ : ℕ ↦ ℂ) 2`: a unit-speed ray on `[0, 1]`
satisfies `HasLipBoundOn` with constant `1`. -/
theorem hasLipBoundOn_line_l2 :
    HasLipBoundOn (fun t : ℝ ↦ (t : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
      (Set.Icc 0 1) 1 := by
  refine ⟨zero_le_one, fun t _ t' _ ↦ ?_⟩
  have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
    simp [lp.norm_single]
  rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsingle,
    mul_one, one_mul]

/-- Negative witness for `HasLipBoundOn` on `ℝ`: `t ↦ Real.sqrt (max t 0)` admits no Lipschitz
bound on `[0, 1]`. -/
theorem not_hasLipBoundOn_sqrt_real :
    ∀ C : ℝ, ¬ HasLipBoundOn (fun t : ℝ ↦ Real.sqrt (max t 0)) (Set.Icc 0 1) C := by
  intro C hC
  have hC0 : 0 ≤ C := hC.nonneg
  let t : ℝ := 1 / (C + 1) ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hbd := hC.norm_sub_le ⟨le_rfl, zero_le_one⟩ ⟨ht_pos.le, ht_le⟩
  rw [max_eq_right le_rfl, Real.sqrt_zero, sub_zero, max_eq_left ht_pos.le, sub_zero,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ht_pos] at hbd
  have hsq : Real.sqrt t = 1 / (C + 1) := by
    simp only [t, one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith : 0 ≤ C + 1)]
  rw [hsq] at hbd
  have hmul : 1 / (C + 1) ≤ C * (1 / (C + 1) ^ 2) := hbd
  have hpos1 : 0 < C + 1 := by linarith
  have hle_c : C + 1 ≤ C := by
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (C + 1) ^ 2)
    have h1 : 1 / (C + 1) * (C + 1) ^ 2 = C + 1 := by field_simp
    have h2 : C * (1 / (C + 1) ^ 2) * (C + 1) ^ 2 = C := by field_simp
    linarith
  linarith

/-- Negative witness for `HasLipBoundOn` on `lp (fun _ : ℕ ↦ ℂ) 2`: the scaled square-root curve
`t ↦ (Real.sqrt (max t 0) : ℂ) • lp.single 2 0 1` admits no Lipschitz bound on `[0, 1]`. -/
theorem not_hasLipBoundOn_sqrt_l2 :
    ∀ C : ℝ, ¬ HasLipBoundOn
      (fun t : ℝ ↦ ((Real.sqrt (max t 0) : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
      (Set.Icc 0 1) C := by
  intro C hC
  refine not_hasLipBoundOn_sqrt_real C ⟨hC.nonneg, fun t ht t' ht' ↦ ?_⟩
  have hbd := hC.norm_sub_le ht ht'
  have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
    simp [lp.norm_single]
  rwa [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsingle,
    mul_one] at hbd

end LipWitnesses

end Papers.arxiv_2512_15467
