module

public import PaperLib.Combinatorics.PlanarIncidence.SpannedLines

/-!
# Concurrent Rays, Dihedral Normalization, and Ordinary-Line Geometry

This module develops the affine-geometric and planar ray-decomposition machinery for Section 2 of
Jan Florek, *On Dirac and Motzkin problem in discrete geometry* (`arXiv:2501.18406v1`). Given a
finite non-collinear point set $\mathcal{X}$ distributed on three concurrent lines passing through a
common point $A$ in a real affine plane, we formalize:

1. **Open half-lines (`openRayFrom`), line decomposition, and closest-point existence**: open rays
   originating at $A$, decomposition of an affine line into $\{A\}$ and two opposite open rays,
   open-segment parameterization along a ray, metric closest-point equivalence, and unique
   existence of the point of $\mathcal{X}$ on a hit open ray closest to $A$.
2. **Reduction to three distinct lines and canonical concurrent model**: reduction to three
   pairwise distinct concurrent lines, the standard six-ray / three-line model (`stdDirVec`,
   `stdRay`, `stdLineP`, `stdLineQ`, `stdLineR`) in `EuclideanSpace ℝ (Fin 2)`, and affine
   normalization mapping any three distinct concurrent planar lines onto the standard model.
3. **Dihedral symmetries and cyclic ray dichotomy**: the order-$6$ symmetry `rotSix`, the
   reflection `swapPQ`, and the cyclic dichotomy reducing $\mathcal{X}$ to either three pairwise
   non-successive rays (`stdRay 0`, `stdRay 2`, `stdRay 4`) or two successive hit rays (`stdRay 0`
   and `stdRay 1`).
4. **Ordinary-line and inductive deletion lemmas**: ordinary-line property on three non-successive
   rays, intersection/parallelism dichotomy of `line[ℝ, P₁, Q₁]` with `stdLineR`, ordinary-line
   criteria in Cases ($a$) and ($c$), and the inductive deletion construction producing
   $\mathcal{X}'$ with $|\mathcal{X}| \le |\mathcal{X}'| + 2k$ and simultaneous degree drop at
   least $k$ at both $P_1$ and $Q_1$.

## Main declarations

- **Open rays and closest points**: `Papers.arxiv_2501_18406.AffineSubspace.openRayFrom`,
  `Papers.arxiv_2501_18406.AffineSubspace.coe_eq_singleton_union_openRayFrom`,
  `Papers.arxiv_2501_18406.AffineSubspace.mem_openSegment_of_eq_smul_vadd_iff`,
  `Papers.arxiv_2501_18406.AffineSubspace.disjoint_openSegment_iff_forall_dist_le`,
  `Papers.arxiv_2501_18406.AffineSubspace.existsUnique_closest_mem_openRayFrom`.
- **Standard concurrent model and affine normalization**:
  `Papers.arxiv_2501_18406.AffineSubspace.exists_three_distinct_concurrent_lines`,
  `Papers.arxiv_2501_18406.AffineSubspace.stdDirVec`,
  `Papers.arxiv_2501_18406.AffineSubspace.stdRay`,
  `Papers.arxiv_2501_18406.AffineSubspace.stdLineP`,
  `Papers.arxiv_2501_18406.AffineSubspace.stdLineQ`,
  `Papers.arxiv_2501_18406.AffineSubspace.stdLineR`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_affineEquiv_stdConcurrentLines`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_affineEquiv_subset_stdConcurrentLines`.
- **Dihedral symmetries and cyclic ray dichotomy**:
  `Papers.arxiv_2501_18406.AffineSubspace.rotSix`,
  `Papers.arxiv_2501_18406.AffineSubspace.swapPQ`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_affineEquiv_nonSuccessive_or_successive`.
- **Ordinary-line and inductive reduction lemmas**:
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryLine_of_subset_nonSuccessiveRays`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_inter_stdRay_two_of_lt`,
  `Papers.arxiv_2501_18406.AffineSubspace.disjoint_stdLineR_of_eq`,
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryLine_caseA_of_disjoint_openSegment`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_reduced_finset_caseA`,
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryLine_caseC_stdRay_two`,
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryLine_caseC_stdRay_five`.

## Source correspondence

Corresponds to Jan Florek, `arXiv:2501.18406v1`, Section 2 (proof of Theorem 1).
-/

public section

namespace Papers.arxiv_2501_18406

namespace AffineSubspace

open _root_.AffineSubspace

/-! ### 1. Open Half-Lines, Open Segments, and Closest-Point Existence -/

section OpenRayTorsor

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]

/-- The open half-line originating at `A : E` in direction `v : V`. -/
def openRayFrom (A : E) (v : V) : Set E := {P : E | ∃ t : ℝ, 0 < t ∧ P = t • v +ᵥ A}

theorem openRayFrom_def (A : E) (v : V) :
    openRayFrom A v = {P : E | ∃ t : ℝ, 0 < t ∧ P = t • v +ᵥ A} := by rfl

@[simp, grind =]
theorem mem_openRayFrom_iff {A P : E} {v : V} :
    P ∈ openRayFrom A v ↔ ∃ t : ℝ, 0 < t ∧ P = t • v +ᵥ A := by rfl

/-- For `v ≠ 0`, the origin `A` does not belong to `openRayFrom A v`. -/
theorem notMem_openRayFrom_self {A : E} {v : V} (hv : v ≠ 0) : A ∉ openRayFrom A v := by
  rintro ⟨t, ht, hEq⟩
  have hzero : t • v = 0 := by simpa using vsub_eq_zero_iff_eq.mpr hEq.symm
  exact hv ((smul_eq_zero.mp hzero).resolve_left ht.ne')

/-- Every point on `openRayFrom A v` (`v ≠ 0`) is distinct from `A`. -/
theorem ne_of_mem_openRayFrom {A P : E} {v : V} (hv : v ≠ 0) (hP : P ∈ openRayFrom A v) :
    P ≠ A := fun h ↦ notMem_openRayFrom_self hv (h ▸ hP)

/-- Opposite open rays `openRayFrom A v` and `openRayFrom A (-v)` are disjoint when `v ≠ 0`. -/
theorem disjoint_openRayFrom_neg {A : E} {v : V} (hv : v ≠ 0) :
    Disjoint (openRayFrom A v) (openRayFrom A (-v)) := by
  rw [Set.disjoint_left]; rintro P ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have hsub : (t₁ + t₂) • v = 0 := by
    simpa [add_smul, sub_eq_add_neg] using vsub_eq_zero_iff_eq.mpr hEq
  linarith [(smul_eq_zero.mp hsub).resolve_right hv]

/-- Any affine map sends `openRayFrom A v` onto `openRayFrom (f A) (f.linear v)`. -/
theorem image_openRayFrom {V' E' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' E']
    (f : E →ᵃ[ℝ] E') (A : E) (v : V) :
    f '' openRayFrom A v = openRayFrom (f A) (f.linear v) := by
  ext Q; simp only [Set.mem_image, mem_openRayFrom_iff]; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by rw [f.map_vadd, LinearMap.map_smul]⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t • v +ᵥ A, ⟨t, ht, rfl⟩, by rw [f.map_vadd, LinearMap.map_smul]⟩

/-- Scaling the direction vector by a positive scalar preserves `openRayFrom`. -/
theorem openRayFrom_smul {A : E} {v : V} {c : ℝ} (hc : 0 < c) :
    openRayFrom A (c • v) = openRayFrom A v := by
  ext P; simp only [mem_openRayFrom_iff]; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t * c, mul_pos ht hc, by rw [smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t / c, div_pos ht hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

/-- Scaling the direction vector by a negative scalar reverses `openRayFrom`. -/
theorem openRayFrom_smul_of_neg {A : E} {v : V} {c : ℝ} (hc : c < 0) :
    openRayFrom A (c • v) = openRayFrom A (-v) := by
  rw [show c • v = (-c) • (-v) by simp, openRayFrom_smul (neg_pos.mpr hc)]

/-- Decomposition of an affine subspace `ℓ` with `A ∈ ℓ` and `ℓ.direction = ℝ ∙ v` into `{A}` and
two opposite open rays. -/
theorem coe_eq_singleton_union_openRayFrom {ℓ : AffineSubspace ℝ E} {A : E} {v : V}
    (hA : A ∈ ℓ) (hdir : ℓ.direction = ℝ ∙ v) :
    (ℓ : Set E) = {A} ∪ openRayFrom A v ∪ openRayFrom A (-v) := by
  ext P; simp only [Set.mem_union, Set.mem_singleton_iff, mem_openRayFrom_iff]; constructor
  · intro hP
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir ▸ vsub_mem_direction hP hA)
    have hEq : P = t • v +ᵥ A := by rw [ht, vsub_vadd]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr ⟨-t, neg_pos.mpr hlt, by simpa using hEq⟩
    · exact Or.inl (Or.inl (by simpa using hEq))
    · exact Or.inl (Or.inr ⟨t, hgt, hEq⟩)
  · rintro ((rfl | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩)
    · exact hA
    · exact vadd_mem_of_mem_direction
        (by rw [hdir]; exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v)) hA
    · exact vadd_mem_of_mem_direction (by
        rw [hdir, smul_neg, ← neg_smul]
        exact Submodule.smul_mem _ (-t) (Submodule.mem_span_singleton_self v)) hA

end OpenRayTorsor

section OpenRayVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Parameterization of `openSegment ℝ A P` along a ray when `P = t₀ • v +ᵥ A` (`0 < t₀`). -/
theorem mem_openSegment_of_eq_smul_vadd_iff {A P Q v : E} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hP : P = t₀ • v +ᵥ A) :
    Q ∈ openSegment ℝ A P ↔ ∃ t : ℝ, 0 < t ∧ t < t₀ ∧ Q = t • v +ᵥ A := by
  rw [openSegment_eq_image']; simp only [Set.mem_image, Set.mem_Ioo]
  have hPA : P - A = t₀ • v := by rw [hP, vadd_eq_add, add_sub_cancel_right]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    exact ⟨θ * t₀, mul_pos hθ0 ht₀, by nlinarith, by rw [hPA, smul_smul, vadd_eq_add, add_comm]⟩
  · rintro ⟨t, ht0, htt₀, rfl⟩
    refine ⟨t / t₀, ⟨div_pos ht0 ht₀, (div_lt_one ht₀).mpr htt₀⟩, ?_⟩
    rw [hPA, smul_smul, div_mul_cancel₀ _ ht₀.ne', vadd_eq_add, add_comm]

/-- Along `openRayFrom A v` (`v ≠ 0`, `0 < t₀`), `t • v +ᵥ A ∈ openSegment ℝ A (t₀ • v +ᵥ A)` iff
`0 < t < t₀`. -/
theorem smul_vadd_mem_openSegment_iff {A v : E} {t t₀ : ℝ} (hv : v ≠ 0) (ht₀ : 0 < t₀) :
    t • v +ᵥ A ∈ openSegment ℝ A (t₀ • v +ᵥ A) ↔ 0 < t ∧ t < t₀ := by
  rw [mem_openSegment_of_eq_smul_vadd_iff ht₀ rfl]; constructor
  · rintro ⟨s, hs0, hst₀, hEq⟩
    have hsub : (t - s) • v = 0 := by simpa [sub_smul, vadd_eq_add] using sub_eq_zero.mpr hEq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv) ▸ ⟨hs0, hst₀⟩
  · exact fun ⟨ht0, htt₀⟩ ↦ ⟨t, ht0, htt₀, rfl⟩

/-- If `P ∈ openRayFrom A v`, then `openSegment ℝ A P ⊆ openRayFrom A v`. -/
theorem openSegment_subset_openRayFrom {A P v : E} (hP : P ∈ openRayFrom A v) :
    openSegment ℝ A P ⊆ openRayFrom A v := by
  obtain ⟨t₀, ht₀, rfl⟩ := hP; intro Q hQ
  obtain ⟨t, ht0, -, rfl⟩ := (mem_openSegment_of_eq_smul_vadd_iff ht₀ rfl).mp hQ
  exact ⟨t, ht0, rfl⟩

/-- Closest-point existence and uniqueness on a finite set `𝒳` meeting `openRayFrom A v`
(`v ≠ 0`). -/
theorem existsUnique_closest_mem_openRayFrom {A v : E} (hv : v ≠ 0) {𝒳 : Finset E}
    (h : ((𝒳 : Set E) ∩ openRayFrom A v).Nonempty) :
    ∃! P₁, P₁ ∈ 𝒳 ∧ P₁ ∈ openRayFrom A v ∧ Disjoint (𝒳 : Set E) (openSegment ℝ A P₁) := by
  classical
  have hparam_inj : ∀ {s t : ℝ}, s • v +ᵥ A = t • v +ᵥ A → s = t := fun {s t} hEq ↦ by
    have hsub : (s - t) • v = 0 := by simpa [sub_smul, vadd_eq_add] using sub_eq_zero.mpr hEq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  let S : Finset E := 𝒳.filter (· ∈ openRayFrom A v)
  obtain ⟨x₀, hx₀𝒳, hx₀R⟩ := h
  let coord : E → ℝ := fun x ↦ if hx : x ∈ openRayFrom A v then hx.choose else 0
  have hcoord_spec : ∀ {x : E} (hx : x ∈ openRayFrom A v),
      0 < coord x ∧ x = coord x • v +ᵥ A := fun hx ↦ by
    simp only [coord, hx, ↓reduceDIte]; exact hx.choose_spec
  have hcoord_eq : ∀ {x : E} {t : ℝ}, 0 < t → x = t • v +ᵥ A → coord x = t :=
    fun {x t} ht hEq ↦ hparam_inj ((hcoord_spec ⟨t, ht, hEq⟩).2.symm.trans hEq)
  have hS₀ : x₀ ∈ S := Finset.mem_filter.mpr ⟨hx₀𝒳, hx₀R⟩
  obtain ⟨P₁, hP₁S, hmin⟩ := Finset.exists_min_image S coord ⟨x₀, hS₀⟩
  obtain ⟨hP₁𝒳, hP₁R⟩ := Finset.mem_filter.mp hP₁S
  obtain ⟨ht₁, hP₁_eq⟩ := hcoord_spec hP₁R
  have hdisj₁ : Disjoint (𝒳 : Set E) (openSegment ℝ A P₁) := by
    rw [Set.disjoint_left]; intro X hX𝒳 hXseg
    obtain ⟨t, ht0, htt₁, hX_eq⟩ := (mem_openSegment_of_eq_smul_vadd_iff ht₁ hP₁_eq).mp hXseg
    have hle := hmin X (Finset.mem_filter.mpr ⟨hX𝒳, ⟨t, ht0, hX_eq⟩⟩)
    rw [hcoord_eq ht0 hX_eq] at hle; linarith
  refine ⟨P₁, ⟨hP₁𝒳, hP₁R, hdisj₁⟩, fun P₂ ⟨hP₂𝒳, hP₂R, hdisj₂⟩ ↦ ?_⟩
  obtain ⟨ht₂, hP₂_eq⟩ := hcoord_spec hP₂R
  rcases lt_trichotomy (coord P₁) (coord P₂) with hlt | heq | hgt
  · exact (Set.disjoint_left.mp hdisj₂ hP₁𝒳
      ((mem_openSegment_of_eq_smul_vadd_iff ht₂ hP₂_eq).mpr ⟨coord P₁, ht₁, hlt, hP₁_eq⟩)).elim
  · rw [hP₂_eq, ← heq, ← hP₁_eq]
  · exact (Set.disjoint_left.mp hdisj₁ hP₂𝒳
      ((mem_openSegment_of_eq_smul_vadd_iff ht₁ hP₁_eq).mpr ⟨coord P₂, ht₂, hgt, hP₂_eq⟩)).elim

end OpenRayVectorSpace

section OpenRayNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric characterization of closest-point disjointness along `openRayFrom A v` (`v ≠ 0`). -/
theorem disjoint_openSegment_iff_forall_dist_le {A P₁ v : E} (hv : v ≠ 0)
    (hP₁ : P₁ ∈ openRayFrom A v) {𝒳 : Finset E} :
    Disjoint (𝒳 : Set E) (openSegment ℝ A P₁) ↔
      ∀ X ∈ 𝒳, X ∈ openRayFrom A v → dist A P₁ ≤ dist A X := by
  obtain ⟨t₀, ht₀, rfl⟩ := hP₁
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdist : ∀ {t : ℝ}, 0 < t → dist A (t • v +ᵥ A) = t * ‖v‖ := fun ht ↦ by
    rw [vadd_eq_add, dist_eq_norm, sub_add_cancel_right, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
  constructor
  · rintro hdisj X hX𝒳 ⟨t, ht, rfl⟩
    rw [hdist ht₀, hdist ht]; by_contra hlt
    have htt₀ : t < t₀ := lt_of_mul_lt_mul_right (lt_of_not_ge hlt) hv_pos.le
    exact Set.disjoint_left.mp hdisj hX𝒳
      ((mem_openSegment_of_eq_smul_vadd_iff ht₀ rfl).mpr ⟨t, ht, htt₀, rfl⟩)
  · intro hle; rw [Set.disjoint_left]; intro X hX𝒳 hXseg
    obtain ⟨t, ht, htt₀, rfl⟩ := (mem_openSegment_of_eq_smul_vadd_iff ht₀ rfl).mp hXseg
    have hdist_le := hle (t • v +ᵥ A) hX𝒳 ⟨t, ht, rfl⟩
    rw [hdist ht₀, hdist ht] at hdist_le
    linarith [le_of_mul_le_mul_right hdist_le hv_pos]

end OpenRayNormed

/-! ### 2. Standard Concurrent Model and Canonical Affine Normalization -/

section ConcurrentNormalizationHelpers

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]

private lemma exists_direction_eq_span_singleton {ℓ : AffineSubspace ℝ E} (hℓ : ℓ.IsAffineLine)
    {A : E} (hA : A ∈ ℓ) :
    ∃ v : V, v ≠ 0 ∧ ℓ.direction = ℝ ∙ v ∧ ℓ = line[ℝ, A, v +ᵥ A] := by
  obtain ⟨x, y, hxy, rfl⟩ := isAffineLine_iff.mp hℓ
  by_cases hAx : A = x
  · subst hAx
    exact ⟨y -ᵥ A, vsub_ne_zero.mpr hxy.symm, by rw [direction_affineSpan, vectorSpan_pair_rev],
      by rw [vsub_vadd]⟩
  · have hEq : line[ℝ, x, y] = line[ℝ, A, (x -ᵥ A) +ᵥ A] := by
      rw [vsub_vadd]
      exact (isAffineLine_affineSpan_pair hxy).eq_affineSpan_pair hAx hA
        (left_mem_affineSpan_pair ℝ x y)
    exact ⟨x -ᵥ A, vsub_ne_zero.mpr (Ne.symm hAx),
      by rw [hEq, direction_affineSpan, vectorSpan_pair_rev, vadd_vsub], hEq⟩

private lemma not_mem_span_of_concurrent_ne {A : E} {ℓ₁ ℓ₂ : AffineSubspace ℝ E}
    {v₁ v₂ : V} (hv₂ : v₂ ≠ 0) (hdir₁ : ℓ₁.direction = ℝ ∙ v₁) (hdir₂ : ℓ₂.direction = ℝ ∙ v₂)
    (hne : ℓ₁ ≠ ℓ₂) (hA₁ : A ∈ ℓ₁) (hA₂ : A ∈ ℓ₂) : v₂ ∉ ℝ ∙ v₁ := by
  intro hmem; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : c ≠ 0 := fun hc0 ↦ hv₂ (by simp [hc0])
  have hspan_eq : (ℝ ∙ (c • v₁)) = (ℝ ∙ v₁) := Submodule.span_singleton_smul_eq hc.isUnit _
  exact hne (AffineSubspace.ext_of_direction_eq (hdir₁.trans (hspan_eq.symm.trans hdir₂.symm))
    ⟨A, hA₁, hA₂⟩)

private lemma exists_third_concurrent_line {A : E} {ℓ₁ ℓ₂ : AffineSubspace ℝ E}
    (h₁ : ℓ₁.IsAffineLine) (h₂ : ℓ₂.IsAffineLine) (hne : ℓ₁ ≠ ℓ₂)
    (hA₁ : A ∈ ℓ₁) (hA₂ : A ∈ ℓ₂) :
    ∃ ℓ₃ : AffineSubspace ℝ E, ℓ₃.IsAffineLine ∧ A ∈ ℓ₃ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃ := by
  obtain ⟨v₁, hv₁, hdir₁, -⟩ := exists_direction_eq_span_singleton h₁ hA₁
  obtain ⟨v₂, hv₂, hdir₂, -⟩ := exists_direction_eq_span_singleton h₂ hA₂
  have hv₂_not := not_mem_span_of_concurrent_ne hv₂ hdir₁ hdir₂ hne hA₁ hA₂
  have hv₁_not := not_mem_span_of_concurrent_ne hv₁ hdir₂ hdir₁ hne.symm hA₂ hA₁
  let v₃ : V := v₁ + v₂
  have hv₃ : v₃ ≠ 0 := fun h0 ↦ hv₂_not (by
    have hv₂_eq : v₂ = (-1 : ℝ) • v₁ := by
      simpa [v₃, add_eq_zero_iff_eq_neg] using eq_neg_of_add_eq_zero_right h0
    exact hv₂_eq ▸ Submodule.smul_mem _ (-1 : ℝ) (Submodule.mem_span_singleton_self v₁))
  have hAv₃ : A ≠ v₃ +ᵥ A := fun h ↦ hv₃ (by simpa using vsub_eq_zero_iff_eq.mpr h.symm)
  refine ⟨line[ℝ, A, v₃ +ᵥ A], isAffineLine_affineSpan_pair hAv₃,
    left_mem_affineSpan_pair ℝ A _, ?_, ?_⟩
  · intro hEq
    have hvadd : v₃ +ᵥ A ∈ ℓ₁ := hEq.symm ▸ right_mem_affineSpan_pair ℝ A (v₃ +ᵥ A)
    have hmem : v₃ ∈ ℝ ∙ v₁ := hdir₁ ▸ by simpa using vsub_mem_direction hvadd hA₁
    exact hv₂_not
      (by simpa [v₃] using Submodule.sub_mem _ hmem (Submodule.mem_span_singleton_self v₁))
  · intro hEq
    have hvadd : v₃ +ᵥ A ∈ ℓ₂ := hEq.symm ▸ right_mem_affineSpan_pair ℝ A (v₃ +ᵥ A)
    have hmem : v₃ ∈ ℝ ∙ v₂ := hdir₂ ▸ by simpa using vsub_mem_direction hvadd hA₂
    exact hv₁_not
      (by simpa [v₃] using Submodule.sub_mem _ hmem (Submodule.mem_span_singleton_self v₂))

/-- Reduction of three concurrent lines covering a non-collinear finite set `𝒳` to three pairwise
distinct concurrent lines through `A`. -/
theorem exists_three_distinct_concurrent_lines {A : E} {p q r : AffineSubspace ℝ E}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    {𝒳 : Finset E} (hsub : (𝒳 : Set E) ⊆ (p : Set E) ∪ q ∪ r)
    (hnc : ¬ Collinear ℝ (𝒳 : Set E)) :
    ∃ p' q' r' : AffineSubspace ℝ E,
      (p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r') ∧ p'.IsAffineLine ∧ q'.IsAffineLine ∧ r'.IsAffineLine ∧
      A ∈ p' ∧ A ∈ q' ∧ A ∈ r' ∧ (𝒳 : Set E) ⊆ (p' : Set E) ∪ q' ∪ r' := by
  by_cases hpq : p = q
  · subst hpq
    have hpr : p ≠ r := fun h ↦ hnc (hp.collinear.subset (hsub.trans fun x hx ↦ by
      subst h; rcases hx with (hx | hx) | hx <;> exact hx))
    obtain ⟨s, hs, hAs, hps, hrs⟩ := exists_third_concurrent_line hp hr hpr hAp hAr
    exact ⟨p, r, s, ⟨hpr, hps, hrs⟩, hp, hr, hs, hAp, hAr, hAs,
      hsub.trans fun x hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto⟩
  · by_cases hpr : p = r
    · subst hpr
      obtain ⟨s, hs, hAs, hps, hqs⟩ := exists_third_concurrent_line hp hq hpq hAp hAq
      exact ⟨p, q, s, ⟨hpq, hps, hqs⟩, hp, hq, hs, hAp, hAq, hAs,
        hsub.trans fun x hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto⟩
    · by_cases hqr : q = r
      · subst hqr
        obtain ⟨s, hs, hAs, hps, hqs⟩ := exists_third_concurrent_line hp hq hpq hAp hAq
        exact ⟨p, q, s, ⟨hpq, hps, hqs⟩, hp, hq, hs, hAp, hAq, hAs,
          hsub.trans fun x hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto⟩
      · exact ⟨p, q, r, ⟨hpq, hpr, hqr⟩, hp, hq, hr, hAp, hAq, hAr, hsub⟩

end ConcurrentNormalizationHelpers

section StandardConcurrentModel

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The six standard ray direction vectors in `EuclideanSpace ℝ (Fin 2)` ordered cyclicly around
`0`: `(1, 0)`, `(0, 1)`, `(-1, 1)`, `(-1, 0)`, `(0, -1)`, `(1, -1)`. -/
def stdDirVec (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![-1, 1]
  | 3 => WithLp.toLp 2 ![-1, 0]
  | 4 => WithLp.toLp 2 ![0, -1]
  | 5 => WithLp.toLp 2 ![1, -1]

theorem stdDirVec_def (i : Fin 6) :
    stdDirVec i = match i with
      | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![-1, 1] | 3 => WithLp.toLp 2 ![-1, 0]
      | 4 => WithLp.toLp 2 ![0, -1] | 5 => WithLp.toLp 2 ![1, -1] := by rfl

@[simp] theorem stdDirVec_zero_zero : stdDirVec 0 0 = 1 := by rfl
@[simp] theorem stdDirVec_zero_one : stdDirVec 0 1 = 0 := by rfl
@[simp] theorem stdDirVec_one_zero : stdDirVec 1 0 = 0 := by rfl
@[simp] theorem stdDirVec_one_one : stdDirVec 1 1 = 1 := by rfl
@[simp] theorem stdDirVec_two_zero : stdDirVec 2 0 = -1 := by rfl
@[simp] theorem stdDirVec_two_one : stdDirVec 2 1 = 1 := by rfl
@[simp] theorem stdDirVec_three_zero : stdDirVec 3 0 = -1 := by rfl
@[simp] theorem stdDirVec_three_one : stdDirVec 3 1 = 0 := by rfl
@[simp] theorem stdDirVec_four_zero : stdDirVec 4 0 = 0 := by rfl
@[simp] theorem stdDirVec_four_one : stdDirVec 4 1 = -1 := by rfl
@[simp] theorem stdDirVec_five_zero : stdDirVec 5 0 = 1 := by rfl
@[simp] theorem stdDirVec_five_one : stdDirVec 5 1 = -1 := by rfl

/-- Every standard direction vector `stdDirVec i` (`i : Fin 6`) is nonzero. -/
theorem stdDirVec_ne_zero (i : Fin 6) : stdDirVec i ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : E2 ↦ x 0) h; have h1 := congrArg (fun x : E2 ↦ x 1) h
  fin_cases i <;> simp at h0 h1

/-- Opposite indices in `Fin 6` give opposite direction vectors. -/
theorem stdDirVec_add_three (i : Fin 6) : stdDirVec (i + 3) = -stdDirVec i := by
  fin_cases i <;> (ext j; fin_cases j <;> simp)

/-- The six standard open half-lines `openRayFrom 0 (stdDirVec i)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdRay (i : Fin 6) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openRayFrom 0 (stdDirVec i)

theorem stdRay_def (i : Fin 6) : stdRay i = openRayFrom 0 (stdDirVec i) := by rfl

@[simp]
theorem zero_notMem_stdRay (i : Fin 6) : (0 : EuclideanSpace ℝ (Fin 2)) ∉ stdRay i :=
  notMem_openRayFrom_self (stdDirVec_ne_zero i)

theorem ne_zero_of_mem_stdRay {i : Fin 6} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ stdRay i) :
    x ≠ 0 := ne_of_mem_openRayFrom (stdDirVec_ne_zero i) hx

theorem mem_stdRay_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 0 ↔ 0 < x 0 ∧ x 1 = 0 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht],
    fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, by ext j; fin_cases j <;> simp [hx1]⟩⟩

theorem mem_stdRay_one_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 1 ↔ x 0 = 0 ∧ 0 < x 1 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht],
    fun ⟨hx0, hx1⟩ ↦ ⟨x 1, hx1, by ext j; fin_cases j <;> simp [hx0]⟩⟩

theorem mem_stdRay_two_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 2 ↔ x 0 + x 1 = 0 ∧ 0 < x 1 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht], fun ⟨hsum, hx1⟩ ↦ ⟨x 1, hx1, ?_⟩⟩
  ext j; fin_cases j
  · simp; linarith
  · simp

theorem mem_stdRay_three_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 3 ↔ x 0 < 0 ∧ x 1 = 0 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 0, neg_pos.mpr hx0, by ext j; fin_cases j <;> simp [hx1]⟩⟩

theorem mem_stdRay_four_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 4 ↔ x 0 = 0 ∧ x 1 < 0 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 1, neg_pos.mpr hx1, by ext j; fin_cases j <;> simp [hx0]⟩⟩

theorem mem_stdRay_five_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdRay 5 ↔ x 0 + x 1 = 0 ∧ x 1 < 0 := by
  rw [stdRay_def, mem_openRayFrom_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simp [ht], fun ⟨hsum, hx1⟩ ↦ ⟨-x 1, neg_pos.mpr hx1, ?_⟩⟩
  ext j; fin_cases j
  · simp; linarith
  · simp

/-- Distinct standard open rays `stdRay i` and `stdRay j` (`i ≠ j`) are disjoint. -/
theorem disjoint_stdRay {i j : Fin 6} (hij : i ≠ j) : Disjoint (stdRay i) (stdRay j) := by
  rw [Set.disjoint_left, stdRay_def, stdRay_def]
  rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have h0 := congrArg (fun v : E2 ↦ v 0) hEq; have h1 := congrArg (fun v : E2 ↦ v 1) hEq
  fin_cases i <;> fin_cases j
  all_goals try exact hij rfl
  all_goals simp [stdDirVec] at h0 h1; linarith

/-- The horizontal axis $y = 0$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdLineP : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 0]

/-- The vertical axis $x = 0$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdLineQ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 1]

/-- The anti-diagonal $x + y = 0$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdLineR : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 2]

theorem stdLineP_def : stdLineP = line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 0] := by rfl
theorem stdLineQ_def : stdLineQ = line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 1] := by rfl
theorem stdLineR_def : stdLineR = line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), stdDirVec 2] := by rfl

/-- `stdLineP` is an affine line. -/
theorem isAffineLine_stdLineP : stdLineP.IsAffineLine :=
  isAffineLine_affineSpan_pair (stdDirVec_ne_zero 0).symm

/-- `stdLineQ` is an affine line. -/
theorem isAffineLine_stdLineQ : stdLineQ.IsAffineLine :=
  isAffineLine_affineSpan_pair (stdDirVec_ne_zero 1).symm

/-- `stdLineR` is an affine line. -/
theorem isAffineLine_stdLineR : stdLineR.IsAffineLine :=
  isAffineLine_affineSpan_pair (stdDirVec_ne_zero 2).symm

private lemma mem_line_zero_iff_exists_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v x : E} : x ∈ line[ℝ, (0 : E), v] ↔ ∃ t : ℝ, t • v = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; simp [AffineMap.lineMap_apply_module]

@[simp, grind =]
theorem mem_stdLineP_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ stdLineP ↔ x 1 = 0 := by
  rw [stdLineP_def, mem_line_zero_iff_exists_smul]
  exact ⟨fun ⟨t, h⟩ ↦ by subst h; simp, fun hx1 ↦ ⟨x 0, by ext j; fin_cases j <;> simp [hx1]⟩⟩

@[simp, grind =]
theorem mem_stdLineQ_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ stdLineQ ↔ x 0 = 0 := by
  rw [stdLineQ_def, mem_line_zero_iff_exists_smul]
  exact ⟨fun ⟨t, h⟩ ↦ by subst h; simp, fun hx0 ↦ ⟨x 1, by ext j; fin_cases j <;> simp [hx0]⟩⟩

@[simp, grind =]
theorem mem_stdLineR_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ stdLineR ↔ x 0 + x 1 = 0 := by
  rw [stdLineR_def, mem_line_zero_iff_exists_smul]
  refine ⟨fun ⟨t, h⟩ ↦ by subst h; simp, fun hsum ↦ ⟨x 1, ?_⟩⟩
  ext j; fin_cases j
  · simp; linarith
  · simp

theorem stdLineP_ne_stdLineQ : stdLineP ≠ stdLineQ := fun h ↦ by
  have hmem : stdDirVec 0 ∈ stdLineQ := h ▸ right_mem_affineSpan_pair ℝ 0 (stdDirVec 0)
  simp at hmem

theorem stdLineP_ne_stdLineR : stdLineP ≠ stdLineR := fun h ↦ by
  have hmem : stdDirVec 0 ∈ stdLineR := h ▸ right_mem_affineSpan_pair ℝ 0 (stdDirVec 0)
  simp at hmem

theorem stdLineQ_ne_stdLineR : stdLineQ ≠ stdLineR := fun h ↦ by
  have hmem : stdDirVec 1 ∈ stdLineR := h ▸ right_mem_affineSpan_pair ℝ 0 (stdDirVec 1)
  simp at hmem

/-- `stdLineP` and `stdLineQ` intersect solely at `0`. -/
theorem inter_stdLineP_stdLineQ :
    (stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∩ stdLineQ = {0} := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_stdLineP_iff, mem_stdLineQ_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h0⟩ ↦ by ext j; fin_cases j <;> simp [h0, h1], fun h ↦ by simp [h]⟩

/-- `stdLineP` and `stdLineR` intersect solely at `0`. -/
theorem inter_stdLineP_stdLineR :
    (stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∩ stdLineR = {0} := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_stdLineP_iff, mem_stdLineR_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, hsum⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  ext j; fin_cases j
  · simp; linarith
  · simp [h1]

/-- `stdLineQ` and `stdLineR` intersect solely at `0`. -/
theorem inter_stdLineQ_stdLineR :
    (stdLineQ : Set (EuclideanSpace ℝ (Fin 2))) ∩ stdLineR = {0} := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_stdLineQ_iff, mem_stdLineR_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, hsum⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  ext j; fin_cases j
  · simp [h0]
  · simp; linarith

private lemma subset_line_of_subset_opposite_rays (i : Fin 6) :
    ({0} : Set E2) ∪ stdRay i ∪ stdRay (i + 3) = (line[ℝ, (0 : E2), stdDirVec i] : Set E2) := by
  have hdir : (line[ℝ, (0 : E2), stdDirVec i]).direction = ℝ ∙ stdDirVec i := by
    rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, sub_zero]
  have hneg : openRayFrom (0 : E2) (-stdDirVec i) = stdRay (i + 3) := by
    rw [stdRay_def, stdDirVec_add_three]
  rw [coe_eq_singleton_union_openRayFrom (left_mem_affineSpan_pair ℝ 0 _) hdir,
    ← stdRay_def, hneg]

/-- Decomposition of `stdLineP` into `{0}`, `stdRay 0`, and `stdRay 3`. -/
theorem coe_stdLineP_eq :
    (stdLineP : Set (EuclideanSpace ℝ (Fin 2))) = {0} ∪ stdRay 0 ∪ stdRay 3 :=
  (subset_line_of_subset_opposite_rays 0).symm

/-- Decomposition of `stdLineQ` into `{0}`, `stdRay 1`, and `stdRay 4`. -/
theorem coe_stdLineQ_eq :
    (stdLineQ : Set (EuclideanSpace ℝ (Fin 2))) = {0} ∪ stdRay 1 ∪ stdRay 4 :=
  (subset_line_of_subset_opposite_rays 1).symm

/-- Decomposition of `stdLineR` into `{0}`, `stdRay 2`, and `stdRay 5`. -/
theorem coe_stdLineR_eq :
    (stdLineR : Set (EuclideanSpace ℝ (Fin 2))) = {0} ∪ stdRay 2 ∪ stdRay 5 :=
  (subset_line_of_subset_opposite_rays 2).symm

/-- Decomposition of `stdLineP ∪ stdLineQ ∪ stdLineR` into `{0}` and `⋃ i : Fin 6, stdRay i`. -/
theorem coe_stdLineP_union_stdLineQ_union_stdLineR :
    (stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∪ stdLineQ ∪ stdLineR =
      {0} ∪ ⋃ i : Fin 6, stdRay i := by
  rw [coe_stdLineP_eq, coe_stdLineQ_eq, coe_stdLineR_eq]
  ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]; constructor
  · rintro ((((rfl | h) | h) | ((rfl | h) | h)) | ((rfl | h) | h))
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, ‹_›⟩
  · rintro (rfl | ⟨i, hi⟩)
    · tauto
    · fin_cases i <;> tauto

private lemma affineSpan_zero_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    line[ℝ, (0 : E), c • v] = line[ℝ, (0 : E), v] :=
  ((isAffineLine_affineSpan_pair hv.symm).eq_affineSpan_pair (smul_ne_zero hc hv).symm
    (left_mem_affineSpan_pair ℝ 0 v) (mem_line_zero_iff_exists_smul.mpr ⟨c, rfl⟩)).symm

/-- Canonical planar affine normalization mapping `(A, p, q, r)` onto
`(0, stdLineP, stdLineQ, stdLineR)`. -/
theorem exists_affineEquiv_stdConcurrentLines {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V E] (hdim : Module.finrank ℝ V = 2) {A : E} {p q r : AffineSubspace ℝ E}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r) :
    ∃ Φ : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Φ A = 0 ∧ p.map Φ.toAffineMap = stdLineP ∧
      q.map Φ.toAffineMap = stdLineQ ∧ r.map Φ.toAffineMap = stdLineR := by
  obtain ⟨vp, hvp, hdir_p, hp_eq⟩ := exists_direction_eq_span_singleton hp hAp
  obtain ⟨vq, hvq, hdir_q, hq_eq⟩ := exists_direction_eq_span_singleton hq hAq
  obtain ⟨vr, hvr, hdir_r, hr_eq⟩ := exists_direction_eq_span_singleton hr hAr
  have hvq_not := not_mem_span_of_concurrent_ne hvq hdir_p hdir_q hpq hAp hAq
  have hvr_not_p := not_mem_span_of_concurrent_ne hvr hdir_p hdir_r hpr hAp hAr
  have hvr_not_q := not_mem_span_of_concurrent_ne hvr hdir_q hdir_r hqr hAq hAr
  have hli₀ : LinearIndependent ℝ ![vp, vq] := by
    rw [LinearIndependent.pair_iff]; intro s t hst
    by_cases ht : t = 0
    · subst ht; simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hvp, rfl⟩
    · exfalso
      have h1 : t • vq = (-s) • vp := by simpa [neg_smul] using eq_neg_of_add_eq_zero_right hst
      have hvq_eq : vq = (-s / t) • vp := by rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ ht]
      exact hvq_not (hvq_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self vp))
  let b₀ : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli₀ (by simp [hdim])
  let α : ℝ := b₀.repr vr 0; let β : ℝ := b₀.repr vr 1
  have hvr_eq : vr = α • vp + β • vq := by
    have hsum := b₀.sum_repr vr; rw [Fin.sum_univ_two] at hsum; simpa [b₀, α, β] using hsum.symm
  have hα : α ≠ 0 := fun h0 ↦ hvr_not_q (by
    have hvr_q : vr = β • vq := by simpa [h0] using hvr_eq
    exact hvr_q ▸ Submodule.smul_mem _ β (Submodule.mem_span_singleton_self vq))
  have hβ : β ≠ 0 := fun h0 ↦ hvr_not_p (by
    have hvr_p : vr = α • vp := by simpa [h0] using hvr_eq
    exact hvr_p ▸ Submodule.smul_mem _ α (Submodule.mem_span_singleton_self vp))
  let e₁ : V := (-α) • vp; let e₂ : V := β • vq
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff] at hli₀ ⊢; intro s t hst
    obtain ⟨h1, h2⟩ := hli₀ (s * (-α)) (t * β) (by simpa [e₁, e₂, mul_smul] using hst)
    exact ⟨(mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr hα),
      (mul_eq_zero.mp h2).resolve_right hβ⟩
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  let stdB : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : V ≃ₗ[ℝ] E2 := b.equiv stdB (Equiv.refl (Fin 2))
  have hLe₁ : L e₁ = stdDirVec 0 := by
    rw [← show b 0 = e₁ by simp [b]]
    ext j; fin_cases j <;> simp [L, stdB, EuclideanSpace.basisFun_apply]
  have hLe₂ : L e₂ = stdDirVec 1 := by
    rw [← show b 1 = e₂ by simp [b]]
    ext j; fin_cases j <;> simp [L, stdB, EuclideanSpace.basisFun_apply]
  have hLvp : L vp = (-α)⁻¹ • stdDirVec 0 := by
    rw [show vp = (-α)⁻¹ • e₁ by simp [e₁, smul_smul, inv_mul_cancel₀ hα], map_smul, hLe₁]
  have hLvq : L vq = β⁻¹ • stdDirVec 1 := by
    rw [show vq = β⁻¹ • e₂ by simp [e₂, smul_smul, inv_mul_cancel₀ hβ], map_smul, hLe₂]
  have hLvr : L vr = stdDirVec 2 := by
    rw [show vr = -e₁ + e₂ by simp [hvr_eq, e₁, e₂], map_add, map_neg, hLe₁, hLe₂]
    ext j; fin_cases j <;> simp
  let Φ : E ≃ᵃ[ℝ] E2 := (AffineEquiv.vaddConst ℝ A).symm.trans L.toAffineEquiv
  have hΦ_apply : ∀ x : E, Φ x = L (x -ᵥ A) := fun _ ↦ rfl
  have hΦA : Φ A = 0 := by simp [hΦ_apply]
  have hmap : ∀ u : V, (line[ℝ, A, u +ᵥ A]).map Φ.toAffineMap = line[ℝ, 0, L u] := fun u ↦ by
    rw [AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
      Set.image_singleton, hΦA, hΦ_apply, vadd_vsub]
  exact ⟨Φ, hΦA, by rw [hp_eq, hmap, hLvp,
      affineSpan_zero_smul (stdDirVec_ne_zero 0) (inv_ne_zero (neg_ne_zero.mpr hα)), stdLineP_def],
    by rw [hq_eq, hmap, hLvq,
      affineSpan_zero_smul (stdDirVec_ne_zero 1) (inv_ne_zero hβ), stdLineQ_def],
    by rw [hr_eq, hmap, hLvr, stdLineR_def]⟩

/-- Combined affine normalization mapping a finite non-collinear set `𝒳` on three concurrent
planar lines into `stdLineP ∪ stdLineQ ∪ stdLineR`. -/
theorem exists_affineEquiv_subset_stdConcurrentLines {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V E] (hdim : Module.finrank ℝ V = 2) {A : E} {p q r : AffineSubspace ℝ E}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    {𝒳 : Finset E} (hsub : (𝒳 : Set E) ⊆ (p : Set E) ∪ q ∪ r)
    (hnc : ¬ Collinear ℝ (𝒳 : Set E)) :
    ∃ Φ : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Φ A = 0 ∧
      ((𝒳.map Φ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      ¬ Collinear ℝ
          ((𝒳.map Φ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨p', q', r', ⟨hpq, hpr, hqr⟩, hp', hq', hr', hAp', hAq', hAr', hsub'⟩ :=
    exists_three_distinct_concurrent_lines hp hq hr hAp hAq hAr hsub hnc
  obtain ⟨Φ, hΦA, hmapP, hmapQ, hmapR⟩ :=
    exists_affineEquiv_stdConcurrentLines hdim hp' hq' hr' hpq hpr hqr hAp' hAq' hAr'
  refine ⟨Φ, hΦA, fun y hy ↦ ?_, ?_⟩
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hy
    obtain ⟨x, hx𝒳, rfl⟩ := hy
    rcases hsub' hx𝒳 with (hx | hx) | hx
    · exact Or.inl (Or.inl (hmapP ▸ AffineSubspace.mem_map_of_mem Φ.toAffineMap hx))
    · exact Or.inl (Or.inr (hmapQ ▸ AffineSubspace.mem_map_of_mem Φ.toAffineMap hx))
    · exact Or.inr (hmapR ▸ AffineSubspace.mem_map_of_mem Φ.toAffineMap hx)
  · rw [Finset.coe_map, Equiv.coe_toEmbedding]
    change ¬ Collinear ℝ (Φ '' (𝒳 : Set E)); rwa [collinear_image_affineEquiv_iff]

end StandardConcurrentModel

/-! ### 3. Dihedral Symmetries and Cyclic Ray Dichotomy -/

section DihedralSymmetries

private abbrev E2' := EuclideanSpace ℝ (Fin 2)

private def rotSixLinear : E2' ≃ₗ[ℝ] E2' where
  toFun x := WithLp.toLp 2 ![-x 1, x 0 + x 1]
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp; ring
  invFun y := WithLp.toLp 2 ![y 0 + y 1, -y 0]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv y := by ext j; fin_cases j <;> simp

/-- The order-$6$ affine equivalence `(x, y) ↦ (-y, x + y)` cycling `stdRay i` to
`stdRay (i + 1)`. -/
noncomputable def rotSix : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rotSixLinear.toAffineEquiv

@[simp] theorem rotSix_zero : rotSix 0 = 0 := by simp [rotSix]
@[simp] theorem rotSix_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : (rotSix x) 0 = -x 1 := by
  simp [rotSix, rotSixLinear]
@[simp] theorem rotSix_apply_one (x : EuclideanSpace ℝ (Fin 2)) : (rotSix x) 1 = x 0 + x 1 := by
  simp [rotSix, rotSixLinear]

theorem rotSix_stdDirVec (i : Fin 6) : rotSix (stdDirVec i) = stdDirVec (i + 1) := by
  fin_cases i <;> (ext j; fin_cases j <;> simp)

private lemma image_linearToAffine_stdRay (L : E2' ≃ₗ[ℝ] E2')
    {i j : Fin 6} (h : L.toAffineEquiv (stdDirVec i) = stdDirVec j) :
    (L.toAffineEquiv : E2' → E2') '' stdRay i = stdRay j := by
  rw [stdRay_def, stdRay_def, ← AffineEquiv.coe_toAffineMap, image_openRayFrom]
  have h0 : L.toAffineEquiv.toAffineMap 0 = 0 := by simp
  have hlin : L.toAffineEquiv.toAffineMap.linear (stdDirVec i) = stdDirVec j := h
  rw [h0, hlin]

/-- `rotSix` maps `stdRay i` onto `stdRay (i + 1)` for every `i : Fin 6`. -/
@[simp]
theorem image_rotSix_stdRay (i : Fin 6) : rotSix '' stdRay i = stdRay (i + 1) :=
  image_linearToAffine_stdRay rotSixLinear (rotSix_stdDirVec i)

/-- `rotSix` preserves `stdLineP ∪ stdLineQ ∪ stdLineR`. -/
theorem image_rotSix_stdConcurrentLines :
    rotSix '' ((stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∪ stdLineQ ∪ stdLineR) =
      (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR := by
  rw [coe_stdLineP_union_stdLineQ_union_stdLineR, Set.image_union, Set.image_singleton,
    rotSix_zero, Set.image_iUnion]
  congr 1; ext y; simp only [Set.mem_iUnion, image_rotSix_stdRay]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j - 1, by simpa using hj⟩⟩

private def swapPQLinear : E2' ≃ₗ[ℝ] E2' where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by ext j; fin_cases j <;> simp
  map_smul' c x := by ext j; fin_cases j <;> simp
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp

/-- The coordinate-swap involution `(x, y) ↦ (y, x)` exchanging `stdLineP` and `stdLineQ` while
preserving `stdLineR`. -/
noncomputable def swapPQ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  swapPQLinear.toAffineEquiv

@[simp] theorem swapPQ_zero : swapPQ 0 = 0 := by simp [swapPQ]
@[simp] theorem swapPQ_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : (swapPQ x) 0 = x 1 := by
  simp [swapPQ, swapPQLinear]
@[simp] theorem swapPQ_apply_one (x : EuclideanSpace ℝ (Fin 2)) : (swapPQ x) 1 = x 0 := by
  simp [swapPQ, swapPQLinear]
@[simp] theorem swapPQ_swapPQ (x : EuclideanSpace ℝ (Fin 2)) : swapPQ (swapPQ x) = x := by
  ext j; fin_cases j <;> simp

theorem swapPQ_stdDirVec_zero : swapPQ (stdDirVec 0) = stdDirVec 1 := by ext j; fin_cases j <;> simp
theorem swapPQ_stdDirVec_one : swapPQ (stdDirVec 1) = stdDirVec 0 := by ext j; fin_cases j <;> simp
theorem swapPQ_stdDirVec_two : swapPQ (stdDirVec 2) = stdDirVec 5 := by ext j; fin_cases j <;> simp
theorem swapPQ_stdDirVec_five : swapPQ (stdDirVec 5) = stdDirVec 2 := by ext j; fin_cases j <;> simp

@[simp]
theorem map_swapPQ_stdLineP : stdLineP.map swapPQ.toAffineMap = stdLineQ := by
  rw [stdLineP_def, AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
    Set.image_singleton, swapPQ_zero, swapPQ_stdDirVec_zero, stdLineQ_def]

@[simp]
theorem map_swapPQ_stdLineQ : stdLineQ.map swapPQ.toAffineMap = stdLineP := by
  rw [stdLineQ_def, AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
    Set.image_singleton, swapPQ_zero, swapPQ_stdDirVec_one, stdLineP_def]

@[simp]
theorem map_swapPQ_stdLineR : stdLineR.map swapPQ.toAffineMap = stdLineR := by
  rw [stdLineR_def, AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
    Set.image_singleton, swapPQ_zero, swapPQ_stdDirVec_two]
  rw [show stdDirVec 5 = (-1 : ℝ) • stdDirVec 2 by ext j; fin_cases j <;> simp,
    affineSpan_zero_smul (stdDirVec_ne_zero 2) (by norm_num)]

@[simp] theorem image_swapPQ_stdRay_zero : swapPQ '' stdRay 0 = stdRay 1 :=
  image_linearToAffine_stdRay swapPQLinear swapPQ_stdDirVec_zero
@[simp] theorem image_swapPQ_stdRay_one : swapPQ '' stdRay 1 = stdRay 0 :=
  image_linearToAffine_stdRay swapPQLinear swapPQ_stdDirVec_one
@[simp] theorem image_swapPQ_stdRay_two : swapPQ '' stdRay 2 = stdRay 5 :=
  image_linearToAffine_stdRay swapPQLinear swapPQ_stdDirVec_two
@[simp] theorem image_swapPQ_stdRay_five : swapPQ '' stdRay 5 = stdRay 2 :=
  image_linearToAffine_stdRay swapPQLinear swapPQ_stdDirVec_five

theorem image_swapPQ_stdConcurrentLines :
    swapPQ '' ((stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∪ stdLineQ ∪ stdLineR) =
      (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR := by
  have hp : swapPQ '' (stdLineP : Set _) = (stdLineQ : Set _) := by
    rw [← AffineEquiv.coe_toAffineMap, ← AffineSubspace.coe_map, map_swapPQ_stdLineP]
  have hq : swapPQ '' (stdLineQ : Set _) = (stdLineP : Set _) := by
    rw [← AffineEquiv.coe_toAffineMap, ← AffineSubspace.coe_map, map_swapPQ_stdLineQ]
  have hr : swapPQ '' (stdLineR : Set _) = (stdLineR : Set _) := by
    rw [← AffineEquiv.coe_toAffineMap, ← AffineSubspace.coe_map, map_swapPQ_stdLineR]
  rw [Set.image_union, Set.image_union, hp, hq, hr]
  ext x; simp only [Set.mem_union]; tauto

private noncomputable def rotSixIter : ℕ → (E2' ≃ᵃ[ℝ] E2')
  | 0 => AffineEquiv.refl ℝ _
  | m + 1 => (rotSixIter m).trans rotSix

private lemma rotSixIter_zero_pt (m : ℕ) : rotSixIter m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rotSixIter, ih]

private lemma image_rotSixIter_stdRay (m : ℕ) (i : Fin 6) :
    rotSixIter m '' stdRay i = stdRay (i + m • (1 : Fin 6)) := by
  induction m with
  | zero => simp [rotSixIter]
  | succ m ih =>
    have hcomp : (rotSixIter (m + 1) : E2' → E2') '' stdRay i =
        rotSix '' (rotSixIter m '' stdRay i) := by ext y; simp [rotSixIter]
    rw [hcomp, ih, image_rotSix_stdRay, add_nsmul, one_nsmul, add_assoc]

private lemma image_rotSixIter_stdConcurrentLines (m : ℕ) :
    rotSixIter m '' ((stdLineP : Set E2') ∪ stdLineQ ∪ stdLineR) =
      (stdLineP : Set E2') ∪ stdLineQ ∪ stdLineR := by
  induction m with
  | zero => simp [rotSixIter]
  | succ m ih =>
    have hcomp : (rotSixIter (m + 1) : E2' → E2') '' ((stdLineP : Set _) ∪ stdLineQ ∪ stdLineR) =
        rotSix '' (rotSixIter m '' ((stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)) := by
      ext y; simp [rotSixIter]
    rw [hcomp, ih, image_rotSix_stdConcurrentLines]

private lemma fin6_neg_val_nsmul_one (k : Fin 6) : (-k).val • (1 : Fin 6) = -k := by
  revert k; decide

private lemma fin6_rel_opp (i j : Fin 6) :
    j = i ∨ j = i + 1 ∨ j + 1 = i + 3 ∨ j = i + 3 ∨ i + 3 + 1 = j ∨ j + 1 = i := by
  revert i j; decide

private lemma fin6_rel_pair (i₁ i₂ : Fin 6) :
    i₁ = i₂ ∨ i₂ = i₁ + 1 ∨ i₂ = i₁ + 2 ∨ i₂ = i₁ + 3 ∨ i₁ = i₂ + 2 ∨ i₁ = i₂ + 1 := by
  revert i₁ i₂; decide

private lemma fin6_rel_even (k j : Fin 6) :
    j = k + 0 ∨ j = k + 1 ∨ j = k + 2 ∨ k + 2 + 1 = j ∨ j = k + 4 ∨ j + 1 = k := by
  revert k j; decide

/-- Cyclic ray dichotomy on `(stdLineP, stdLineQ, stdLineR)`: for any finite non-collinear set
`𝒳 ⊆ stdLineP ∪ stdLineQ ∪ stdLineR`, some power `Ψ` of `rotSix` maps `𝒳` either into
`stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0}` hitting both `stdRay 0` and `stdRay 2`, or so that it hits
both successive rays `stdRay 0` and `stdRay 1`. -/
theorem exists_affineEquiv_nonSuccessive_or_successive
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Ψ 0 = 0 ∧
      ((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      ¬ Collinear ℝ ((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ((((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0} ∧
        (((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set _) ∩ stdRay 0).Nonempty ∧
        (((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set _) ∩ stdRay 2).Nonempty) ∨
       ((((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set _) ∩ stdRay 0).Nonempty ∧
        (((𝒳.map Ψ.toEquiv.toEmbedding : Finset _) : Set _) ∩ stdRay 1).Nonempty)) := by
  let H : Fin 6 → Prop := fun i ↦ ((𝒳 : Set E2') ∩ stdRay i).Nonempty
  have hrot_props : ∀ k : Fin 6, (rotSixIter ((-k).val)) 0 = 0 ∧
      ((𝒳.map (rotSixIter ((-k).val)).toEquiv.toEmbedding : Finset _) : Set E2') ⊆
        (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      ¬ Collinear ℝ ((𝒳.map (rotSixIter ((-k).val)).toEquiv.toEmbedding : Finset _) : Set E2') :=
    fun k ↦ ⟨rotSixIter_zero_pt _, by
      rw [Finset.coe_map, Equiv.coe_toEmbedding, ← image_rotSixIter_stdConcurrentLines ((-k).val)]
      exact Set.image_mono hsub, by
      rw [Finset.coe_map, Equiv.coe_toEmbedding]
      change ¬ Collinear ℝ ((rotSixIter ((-k).val)) '' (𝒳 : Set E2'))
      rwa [collinear_image_affineEquiv_iff]⟩
  have hrot_hit : ∀ (k j : Fin 6), H (k + j) →
      (((𝒳.map (rotSixIter ((-k).val)).toEquiv.toEmbedding : Finset _) : Set E2') ∩
        stdRay j).Nonempty := fun k j ⟨x, hx𝒳, hxR⟩ ↦ by
    have hmem_map : rotSixIter ((-k).val) x ∈
        ((𝒳.map (rotSixIter ((-k).val)).toEquiv.toEmbedding : Finset _) : Set E2') :=
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, Finset.mem_coe.mp hx𝒳, rfl⟩)
    refine ⟨rotSixIter ((-k).val) x, hmem_map, ?_⟩
    have hEq : k + j + (-k).val • (1 : Fin 6) = j := by rw [fin6_neg_val_nsmul_one]; abel
    rw [← hEq, ← image_rotSixIter_stdRay]; exact ⟨x, hxR, rfl⟩
  by_cases hsucc : ∃ i : Fin 6, H i ∧ H (i + 1)
  · obtain ⟨i, hi0, hi1⟩ := hsucc; obtain ⟨h0, hS, hC⟩ := hrot_props i
    exact ⟨rotSixIter ((-i).val), h0, hS, hC,
      Or.inr ⟨hrot_hit i 0 (by simpa using hi0), hrot_hit i 1 hi1⟩⟩
  · push Not at hsucc
    have hsub_opp : ∀ i : Fin 6, (∀ j : Fin 6, H j → j = i ∨ j = i + 3) → False := fun i honly ↦ by
      have hsub_line : (𝒳 : Set E2') ⊆ (line[ℝ, (0 : E2'), stdDirVec i] : Set E2') := by
        rw [← subset_line_of_subset_opposite_rays i]; intro x hx𝒳
        have hxU := coe_stdLineP_union_stdLineQ_union_stdLineR ▸ hsub hx𝒳
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hxU
        rcases hxU with rfl | ⟨j, hj⟩
        · exact Or.inl (Or.inl rfl)
        · exact (honly j ⟨x, hx𝒳, hj⟩).elim (fun h ↦ Or.inl (Or.inr (h ▸ hj)))
            (fun h ↦ Or.inr (h ▸ hj))
      exact hnc
        ((isAffineLine_affineSpan_pair (stdDirVec_ne_zero i).symm).collinear.subset hsub_line)
    have hno_opp : ∀ i : Fin 6, ¬ (H i ∧ H (i + 3)) := fun i ⟨hi, hi3⟩ ↦
      hsub_opp i fun j hj ↦ by
        rcases fin6_rel_opp i j with rfl | rfl | hj2 | rfl | hj4 | hj5
        · exact Or.inl rfl
        · exact (hsucc i hi hj).elim
        · exact (hsucc j hj (hj2 ▸ hi3)).elim
        · exact Or.inr rfl
        · exact (hsucc (i + 3) hi3 (hj4 ▸ hj)).elim
        · exact (hsucc j hj (hj5 ▸ hi)).elim
    have hex2 : ∃ i₁ i₂ : Fin 6, i₁ ≠ i₂ ∧ H i₁ ∧ H i₂ := by
      by_contra hall; push Not at hall
      by_cases hex1 : ∃ i₀ : Fin 6, H i₀
      · obtain ⟨i₀, hi₀⟩ := hex1
        exact hsub_opp i₀ fun j hj ↦
          if hij : i₀ = j then Or.inl hij.symm else (hall i₀ j hij hi₀ hj).elim
      · push Not at hex1; exact hsub_opp 0 fun j hj ↦ (hex1 j hj).elim
    obtain ⟨i₁, i₂, hne12, hi₁, hi₂⟩ := hex2
    have hk_ex : ∃ k : Fin 6, H k ∧ H (k + 2) := by
      rcases fin6_rel_pair i₁ i₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hne12 rfl).elim
      · exact (hsucc i₁ hi₁ hi₂).elim
      · exact ⟨i₁, hi₁, hi₂⟩
      · exact (hno_opp i₁ ⟨hi₁, hi₂⟩).elim
      · exact ⟨i₂, hi₂, hi₁⟩
      · exact (hsucc i₂ hi₂ hi₁).elim
    obtain ⟨k, hk0, hk2⟩ := hk_ex; obtain ⟨h0, hS, hC⟩ := hrot_props k
    refine ⟨rotSixIter ((-k).val), h0, hS, hC,
      Or.inl ⟨fun y hy ↦ ?_, hrot_hit k 0 (by simpa using hk0), hrot_hit k 2 hk2⟩⟩
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hy
    obtain ⟨x, hx𝒳, rfl⟩ := hy
    have hxU := coe_stdLineP_union_stdLineQ_union_stdLineR ▸ hsub hx𝒳
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hxU
    rcases hxU with rfl | ⟨j, hj⟩
    · change rotSixIter ((-k).val) 0 ∈ _; rw [rotSixIter_zero_pt]; exact Or.inr rfl
    · have hHj : H j := ⟨x, hx𝒳, hj⟩
      have hmem_ray : ∀ r : Fin 6, j = k + r → rotSixIter ((-k).val) x ∈ stdRay r := fun r hr ↦ by
        have hEq : j + (-k).val • (1 : Fin 6) = r := by rw [hr, fin6_neg_val_nsmul_one]; abel
        rw [← hEq, ← image_rotSixIter_stdRay]; exact ⟨x, hj, rfl⟩
      rcases fin6_rel_even k j with hj0 | rfl | hj2 | hj3 | hj4 | hj5
      · exact Or.inl (Or.inl (Or.inl (hmem_ray 0 hj0)))
      · exact (hsucc k hk0 hHj).elim
      · exact Or.inl (Or.inl (Or.inr (hmem_ray 2 hj2)))
      · exact (hsucc (k + 2) hk2 (hj3 ▸ hHj)).elim
      · exact Or.inl (Or.inr (hmem_ray 4 hj4))
      · exact (hsucc j hHj (hj5 ▸ hk0)).elim

end DihedralSymmetries

/-! ### 4. Ordinary-Line and Inductive Reduction Lemmas -/

section PlanarGeometryLemmas

private abbrev E2'' := EuclideanSpace ℝ (Fin 2)

private lemma mem_affineSpan_pair_iff_det {A B X : E2''} (hAB : A ≠ B) :
    X ∈ line[ℝ, A, B] ↔ (X 0 - A 0) * (B 1 - A 1) = (X 1 - A 1) * (B 0 - A 0) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · intro hdet
    by_cases h0 : B 0 - A 0 ≠ 0
    · let t := (X 0 - A 0) / (B 0 - A 0)
      have ht0 : t * (B 0 - A 0) = X 0 - A 0 := div_mul_cancel₀ _ h0
      have ht1 : t * (B 1 - A 1) = X 1 - A 1 :=
        mul_right_cancel₀ h0 (by linear_combination ht0 * (B 1 - A 1) + hdet)
      refine ⟨t, ?_⟩; ext j; fin_cases j
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.zero_eta]; linear_combination ht0
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.mk_one]; linear_combination ht1
    · push Not at h0
      have h1_ne : B 1 - A 1 ≠ 0 := fun h1 ↦ hAB (by ext j; fin_cases j <;> simp <;> linarith)
      let t := (X 1 - A 1) / (B 1 - A 1)
      have ht1 : t * (B 1 - A 1) = X 1 - A 1 := div_mul_cancel₀ _ h1_ne
      have hx0 : X 0 - A 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination hdet + (X 1 - A 1) * h0)).resolve_right h1_ne
      refine ⟨t, ?_⟩; ext j; fin_cases j
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.zero_eta]; linear_combination t * h0 - hx0
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.mk_one]; linear_combination ht1

private lemma pigeonhole_three_in_two {α : Type*} {A B : Set α} {x y z : α}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : x ∈ A ∨ x ∈ B) (hy : y ∈ A ∨ y ∈ B) (hz : z ∈ A ∨ z ∈ B)
    (hA : ∀ u v, u ∈ A → v ∈ A → u = v) (hB : ∀ u v, u ∈ B → v ∈ B → u = v) : False := by
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB <;> rcases hz with hzA | hzB
  · exact hxy (hA x y hxA hyA)
  · exact hxy (hA x y hxA hyA)
  · exact hzx (hA z x hzA hxA)
  · exact hzy (hB z y hzB hyB)
  · exact hzy (hA z y hzA hyA)
  · exact hzx (hB z x hzB hxB)
  · exact hxy (hB x y hxB hyB)
  · exact hxy (hB x y hxB hyB)

private lemma not_mem_inter_of_notMem {m : AffineSubspace ℝ E2''} (hm : m.IsAffineLine)
    {A B Z : E2''} (hAm : A ∉ m) (hBm : B ∈ m) (hZB : Z ≠ B)
    (hZ_AB : Z ∈ line[ℝ, A, B]) (hZm : Z ∈ m) : False := by
  have hAB : A ≠ B := fun h ↦ hAm (h ▸ hBm)
  have hEq : line[ℝ, A, B] = m := (isAffineLine_affineSpan_pair hAB).eq_of_mem hm hZB
    hZ_AB (right_mem_affineSpan_pair ℝ A B) hZm hBm
  exact hAm (hEq ▸ left_mem_affineSpan_pair ℝ A B)

/-- If `𝒳 ⊆ stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0}`, then every spanned line of `𝒳` distinct from
`stdLineP`, `stdLineQ`, and `stdLineR` is an ordinary line of `𝒳`. -/
theorem isOrdinaryLine_of_subset_nonSuccessiveRays
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0})
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ ∈ spannedLines ℝ 𝒳)
    (hneP : ℓ ≠ stdLineP) (hneQ : ℓ ≠ stdLineQ) (hneR : ℓ ≠ stdLineR) :
    ℓ.IsOrdinaryLine 𝒳 := by
  have hline : ℓ.IsAffineLine := isAffineLine_of_mem_spannedLines hℓ
  obtain ⟨x, hx𝒳, y, hy𝒳, hxy, hℓ_eq⟩ := mem_spannedLines_iff.mp hℓ
  rw [hℓ_eq]; refine (isOrdinaryLine_affineSpan_pair_iff hx𝒳 hy𝒳 hxy).mpr fun z hz𝒳 hzℓ ↦ ?_
  rw [← hℓ_eq] at hzℓ
  by_contra hnot; push Not at hnot; obtain ⟨hzx, hzy⟩ := hnot
  have hxℓ : x ∈ ℓ := hℓ_eq ▸ left_mem_affineSpan_pair ℝ x y
  have hyℓ : y ∈ ℓ := hℓ_eq ▸ right_mem_affineSpan_pair ℝ x y
  have h0_not : (0 : E2'') ∉ ℓ := fun h0ℓ ↦ by
    have ⟨w, hw𝒳, hwℓ, hw0⟩ : ∃ w ∈ 𝒳, w ∈ ℓ ∧ w ≠ 0 :=
      if hx0 : x = 0 then ⟨y, hy𝒳, hyℓ, hx0 ▸ hxy.symm⟩ else ⟨x, hx𝒳, hxℓ, hx0⟩
    rcases hsub hw𝒳 with ((hw | hw) | hw) | rfl
    · exact hneP (hline.eq_of_mem isAffineLine_stdLineP hw0 hwℓ h0ℓ
        (mem_stdLineP_iff.mpr (mem_stdRay_zero_iff.mp hw).2) (by simp))
    · exact hneR (hline.eq_of_mem isAffineLine_stdLineR hw0 hwℓ h0ℓ
        (mem_stdLineR_iff.mpr (mem_stdRay_two_iff.mp hw).1) (by simp))
    · exact hneQ (hline.eq_of_mem isAffineLine_stdLineQ hw0 hwℓ h0ℓ
        (mem_stdLineQ_iff.mpr (mem_stdRay_four_iff.mp hw).1) (by simp))
    · exact hw0 rfl
  have honly : ∀ {R : Set E2''} {m : AffineSubspace ℝ E2''}, m.IsAffineLine → ℓ ≠ m →
      R ⊆ m → ∀ u v, u ∈ (ℓ : Set E2'') ∩ R → v ∈ (ℓ : Set E2'') ∩ R → u = v :=
    fun hm hne hRm u v ⟨huℓ, huR⟩ ⟨hvℓ, hvR⟩ ↦ Classical.byContradiction fun huv ↦
      hne (hline.eq_of_mem hm huv huℓ hvℓ (hRm huR) (hRm hvR))
  have honly0 := honly isAffineLine_stdLineP hneP
    (fun _ h ↦ mem_stdLineP_iff.mpr (mem_stdRay_zero_iff.mp h).2)
  have honly2 := honly isAffineLine_stdLineR hneR
    (fun _ h ↦ mem_stdLineR_iff.mpr (mem_stdRay_two_iff.mp h).1)
  have honly4 := honly isAffineLine_stdLineQ hneQ
    (fun _ h ↦ mem_stdLineQ_iff.mpr (mem_stdRay_four_iff.mp h).1)
  let S₀ : Set E2'' := (ℓ : Set E2'') ∩ stdRay 0
  let S₂ : Set E2'' := (ℓ : Set E2'') ∩ stdRay 2
  let S₄ : Set E2'' := (ℓ : Set E2'') ∩ stdRay 4
  have hmem3 : ∀ w ∈ 𝒳, w ∈ ℓ → w ∈ S₀ ∨ w ∈ S₂ ∨ w ∈ S₄ := fun w hw𝒳 hwℓ ↦ by
    rcases hsub hw𝒳 with ((h | h) | h) | rfl
    · exact Or.inl ⟨hwℓ, h⟩
    · exact Or.inr (Or.inl ⟨hwℓ, h⟩)
    · exact Or.inr (Or.inr ⟨hwℓ, h⟩)
    · exact (h0_not hwℓ).elim
  have ⟨u, huℓ, hu0⟩ : ∃ u, u ∈ S₀ := by
    by_contra hno; push Not at hno
    exact pigeonhole_three_in_two hxy hzx hzy ((hmem3 x hx𝒳 hxℓ).resolve_left (hno x))
      ((hmem3 y hy𝒳 hyℓ).resolve_left (hno y))
      ((hmem3 z hz𝒳 hzℓ).resolve_left (hno z)) honly2 honly4
  have ⟨v, hvℓ, hv2⟩ : ∃ v, v ∈ S₂ := by
    by_contra hno; push Not at hno
    exact pigeonhole_three_in_two hxy hzx hzy
      ((hmem3 x hx𝒳 hxℓ).imp_right fun h ↦ h.resolve_left (hno x))
      ((hmem3 y hy𝒳 hyℓ).imp_right fun h ↦ h.resolve_left (hno y))
      ((hmem3 z hz𝒳 hzℓ).imp_right fun h ↦ h.resolve_left (hno z)) honly0 honly4
  have ⟨w, hwℓ, hw4⟩ : ∃ w, w ∈ S₄ := by
    by_contra hno; push Not at hno
    exact pigeonhole_three_in_two hxy hzx hzy
      ((hmem3 x hx𝒳 hxℓ).imp_right fun h ↦ h.resolve_right (hno x))
      ((hmem3 y hy𝒳 hyℓ).imp_right fun h ↦ h.resolve_right (hno y))
      ((hmem3 z hz𝒳 hzℓ).imp_right fun h ↦ h.resolve_right (hno z)) honly0 honly2
  obtain ⟨hu_pos, hu1⟩ := mem_stdRay_zero_iff.mp hu0
  obtain ⟨hv_sum, hv1_pos⟩ := mem_stdRay_two_iff.mp hv2
  obtain ⟨hw0, hw1_neg⟩ := mem_stdRay_four_iff.mp hw4
  have huv : u ≠ v := fun h ↦ by subst h; linarith
  have hdet := (mem_affineSpan_pair_iff_det huv).mp ((hline.eq_affineSpan_pair huv huℓ hvℓ) ▸ hwℓ)
  nlinarith

/-- Case ($a$) intersection with `stdLineR`: when `Q₁ 1 < P₁ 0`, `line[ℝ, P₁, Q₁]` meets
`stdLineR` at a unique point `B`, and `B ∈ stdRay 2`. -/
theorem exists_inter_stdRay_two_of_lt {P₁ Q₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ∈ stdRay 0) (hQ₁ : Q₁ ∈ stdRay 1) (hlt : Q₁ 1 < P₁ 0) :
    ∃ B : EuclideanSpace ℝ (Fin 2),
      B ∈ stdRay 2 ∧ B ∈ line[ℝ, P₁, Q₁] ∧
      (line[ℝ, P₁, Q₁] : Set (EuclideanSpace ℝ (Fin 2))) ∩ stdLineR = {B} := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  have hPQ : P₁ ≠ Q₁ := fun h ↦ by subst h; linarith
  have hsub_pos : 0 < P₁ 0 - Q₁ 1 := sub_pos.mpr hlt
  let tB : ℝ := P₁ 0 * Q₁ 1 / (P₁ 0 - Q₁ 1)
  let B : E2'' := WithLp.toLp 2 ![-tB, tB]
  have hB_ray : B ∈ stdRay 2 :=
    mem_stdRay_two_iff.mpr ⟨by simp [B], by simpa [B] using div_pos (mul_pos hp0 hq1) hsub_pos⟩
  have hB_line : B ∈ line[ℝ, P₁, Q₁] := by
    rw [mem_affineSpan_pair_iff_det hPQ]
    change (-tB - P₁ 0) * (Q₁ 1 - P₁ 1) = (tB - P₁ 1) * (Q₁ 0 - P₁ 0)
    rw [hp1, hq0]; linear_combination mul_div_cancel₀ (P₁ 0 * Q₁ 1) hsub_pos.ne'
  refine ⟨B, hB_ray, hB_line, ?_⟩
  ext X; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_stdLineR_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX_line, hX_sum⟩
    have hdet := (mem_affineSpan_pair_iff_det hPQ).mp hX_line; rw [hp1, hq0] at hdet
    have hX1_eq : (P₁ 0 - Q₁ 1) * X 1 = P₁ 0 * Q₁ 1 := by linear_combination hdet - Q₁ 1 * hX_sum
    have hX1 : X 1 = tB := by rw [eq_div_iff hsub_pos.ne']; linarith
    ext j; fin_cases j
    · change X 0 = -tB; linarith
    · exact hX1
  · rintro rfl; exact ⟨hB_line, (mem_stdRay_two_iff.mp hB_ray).1⟩

/-- Case ($c$) parallelism with `stdLineR`: when `P₁ 0 = Q₁ 1`, `line[ℝ, P₁, Q₁]` is disjoint from
`stdLineR`. -/
theorem disjoint_stdLineR_of_eq {P₁ Q₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ∈ stdRay 0) (hQ₁ : Q₁ ∈ stdRay 1) (heq : P₁ 0 = Q₁ 1) :
    Disjoint (line[ℝ, P₁, Q₁] : Set (EuclideanSpace ℝ (Fin 2))) (stdLineR : Set _) := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  have hPQ : P₁ ≠ Q₁ := fun h ↦ by subst h; linarith
  rw [Set.disjoint_left]; intro X hX_line hX_R
  rw [SetLike.mem_coe, mem_stdLineR_iff] at hX_R
  have hdet := (mem_affineSpan_pair_iff_det hPQ).mp hX_line
  rw [hp1, hq0, heq] at hdet; nlinarith

private lemma coord_B_eq_of_mem_line_and_stdRay_two {P₁ Q₁ B : E2''}
    (hP₁ : P₁ ∈ stdRay 0) (hQ₁ : Q₁ ∈ stdRay 1) (hlt : Q₁ 1 < P₁ 0)
    (hB_line : B ∈ line[ℝ, P₁, Q₁]) (hB_ray : B ∈ stdRay 2) :
    (P₁ 0 - Q₁ 1) * B 1 = P₁ 0 * Q₁ 1 ∧ Q₁ 1 < B 1 := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  obtain ⟨hB_sum, _⟩ := mem_stdRay_two_iff.mp hB_ray
  have hPQ : P₁ ≠ Q₁ := fun h ↦ by subst h; linarith
  have hdet := (mem_affineSpan_pair_iff_det hPQ).mp hB_line; rw [hp1, hq0] at hdet
  have hprod : (P₁ 0 - Q₁ 1) * B 1 = P₁ 0 * Q₁ 1 := by linear_combination hdet - Q₁ 1 * hB_sum
  have hdiff : (P₁ 0 - Q₁ 1) * (B 1 - Q₁ 1) = Q₁ 1 ^ 2 := by linear_combination hprod
  have hpos := pos_of_mul_pos_right (hdiff.symm ▸ sq_pos_of_pos hq1) (sub_pos.mpr hlt).le
  exact ⟨hprod, by linarith⟩

private lemma mem_openSegment_zero_stdRay_zero_iff {P₁ X : E2''} (hP₁ : P₁ ∈ stdRay 0) :
    X ∈ openSegment ℝ 0 P₁ ↔ 0 < X 0 ∧ X 0 < P₁ 0 ∧ X 1 = 0 := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  have hP₁_eq : P₁ = P₁ 0 • stdDirVec 0 +ᵥ (0 : E2'') := by ext j; fin_cases j <;> simp [hp1]
  rw [mem_openSegment_of_eq_smul_vadd_iff hp0 hP₁_eq]
  exact ⟨fun ⟨t, ht0, htt₀, h⟩ ↦ by subst h; simp [ht0, htt₀],
    fun ⟨hx0, hlt, hx1⟩ ↦ ⟨X 0, hx0, hlt, by ext j; fin_cases j <;> simp [hx1]⟩⟩

private lemma mem_openSegment_zero_stdRay_one_iff {Q₁ X : E2''} (hQ₁ : Q₁ ∈ stdRay 1) :
    X ∈ openSegment ℝ 0 Q₁ ↔ X 0 = 0 ∧ 0 < X 1 ∧ X 1 < Q₁ 1 := by
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  have hQ₁_eq : Q₁ = Q₁ 1 • stdDirVec 1 +ᵥ (0 : E2'') := by ext j; fin_cases j <;> simp [hq0]
  rw [mem_openSegment_of_eq_smul_vadd_iff hq1 hQ₁_eq]
  exact ⟨fun ⟨t, ht0, htt₀, h⟩ ↦ by subst h; simp [ht0, htt₀],
    fun ⟨hx0, hx1, hlt⟩ ↦ ⟨X 1, hx1, hlt, by ext j; fin_cases j <;> simp [hx0]⟩⟩

private lemma mem_openSegment_zero_stdRay_two_iff {B X : E2''} (hB : B ∈ stdRay 2) :
    X ∈ openSegment ℝ 0 B ↔ X 0 + X 1 = 0 ∧ 0 < X 1 ∧ X 1 < B 1 := by
  obtain ⟨hB_sum, hB1⟩ := mem_stdRay_two_iff.mp hB
  have hB_eq : B = B 1 • stdDirVec 2 +ᵥ (0 : E2'') := by
    ext j; fin_cases j
    · simp; linarith
    · simp
  rw [mem_openSegment_of_eq_smul_vadd_iff hB1 hB_eq]
  refine ⟨fun ⟨t, ht0, htt₀, h⟩ ↦ by subst h; simp [ht0, htt₀],
    fun ⟨hsum, hx1, hlt⟩ ↦ ⟨X 1, hx1, hlt, ?_⟩⟩
  ext j; fin_cases j
  · simp; linarith
  · simp

private lemma mem_openSegment_stdRay_one_of_mem_line {P₁ Q₁ T Z : E2''}
    (hP₁ : P₁ ∈ stdRay 0) (hQ₁ : Q₁ ∈ stdRay 1)
    (hT_sum : T 0 + T 1 = 0) (hT1_pos : 0 < T 1)
    (hbound : (P₁ 0 - Q₁ 1) * T 1 < P₁ 0 * Q₁ 1)
    (hZQ : Z ∈ stdLineQ) (hZ_PT : Z ∈ line[ℝ, P₁, T]) :
    Z ∈ openSegment ℝ 0 Q₁ := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  have hPT : P₁ ≠ T := fun h ↦ by subst h; linarith
  have hZ0 : Z 0 = 0 := mem_stdLineQ_iff.mp hZQ
  have hdet := (mem_affineSpan_pair_iff_det hPT).mp hZ_PT; rw [hp1, hZ0] at hdet
  have hZ1_eq : Z 1 * (P₁ 0 + T 1) = P₁ 0 * T 1 := by linear_combination hdet + Z 1 * hT_sum
  have hZ1_pos : 0 < Z 1 := pos_of_mul_pos_left (hZ1_eq.symm ▸ mul_pos hp0 hT1_pos) (by linarith)
  have hdiff : (Q₁ 1 - Z 1) * (P₁ 0 + T 1) = P₁ 0 * Q₁ 1 - (P₁ 0 - Q₁ 1) * T 1 := by
    linear_combination -hZ1_eq
  have hZ1_lt : Z 1 < Q₁ 1 := by
    linarith [pos_of_mul_pos_left (hdiff.symm ▸ sub_pos.mpr hbound) (by linarith)]
  exact (mem_openSegment_zero_stdRay_one_iff hQ₁).mpr ⟨hZ0, hZ1_pos, hZ1_lt⟩

/-- Case ($a$), base case $k = 0$: if `𝒳` is disjoint from both `openSegment ℝ 0 P₁` and
`openSegment ℝ 0 B`, then for every `S ∈ 𝒳 ∩ (stdLineP ∪ stdLineR)` distinct from `0`, `P₁`, and
`B`, `line[ℝ, Q₁, S]` is an ordinary line of `𝒳` distinct from `stdLineQ` and `line[ℝ, P₁, Q₁]`. -/
theorem isOrdinaryLine_caseA_of_disjoint_openSegment
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ B S : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ∈ stdRay 0)
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hlt : Q₁ 1 < P₁ 0)
    (hB_line : B ∈ line[ℝ, P₁, Q₁]) (hB_ray : B ∈ stdRay 2)
    (hdisjP : Disjoint (𝒳 : Set _) (openSegment ℝ 0 P₁))
    (hdisjB : Disjoint (𝒳 : Set _) (openSegment ℝ 0 B))
    (hS𝒳 : S ∈ 𝒳) (hSPR : S ∈ (stdLineP : Set _) ∪ stdLineR)
    (hS0 : S ≠ 0) (hSP₁ : S ≠ P₁) (hSB : S ≠ B) :
    (line[ℝ, Q₁, S]).IsOrdinaryLine 𝒳 ∧
      line[ℝ, Q₁, S] ≠ stdLineQ ∧ line[ℝ, Q₁, S] ≠ line[ℝ, P₁, Q₁] := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  obtain ⟨hB_sum, _⟩ := mem_stdRay_two_iff.mp hB_ray
  obtain ⟨hprodB, hq_lt_B⟩ := coord_B_eq_of_mem_line_and_stdRay_two hP₁ hQ₁ hlt hB_line hB_ray
  have hPQ : P₁ ≠ Q₁ := fun h ↦ by subst h; linarith
  have hQ₁_notP : Q₁ ∉ stdLineP := by rw [mem_stdLineP_iff]; linarith
  have hQ₁_notR : Q₁ ∉ stdLineR := by rw [mem_stdLineR_iff, hq0]; linarith
  have hS_notQ : S ∉ stdLineQ := fun hSQ ↦ hS0 (by
    have hS0' : S 0 = 0 := mem_stdLineQ_iff.mp hSQ
    rcases hSPR with hSP | hSR
    · have hS1' := mem_stdLineP_iff.mp hSP; ext j; fin_cases j <;> simp [hS0', hS1']
    · have hSsum := mem_stdLineR_iff.mp hSR
      ext j; fin_cases j
      · simp [hS0']
      · simp; linarith)
  have hQ₁S : Q₁ ≠ S := fun h ↦ hS_notQ (h ▸ mem_stdLineQ_iff.mpr hq0)
  have hne_stdQ : line[ℝ, Q₁, S] ≠ stdLineQ := fun hEq ↦
    hS_notQ (hEq ▸ right_mem_affineSpan_pair ℝ Q₁ S)
  have hne_PQ : line[ℝ, Q₁, S] ≠ line[ℝ, P₁, Q₁] := fun hEq ↦ by
    have hS_PQ : S ∈ line[ℝ, P₁, Q₁] := hEq ▸ right_mem_affineSpan_pair ℝ Q₁ S
    rcases hSPR with hSP | hSR
    · exact not_mem_inter_of_notMem isAffineLine_stdLineP hQ₁_notP (mem_stdLineP_iff.mpr hp1)
        hSP₁ (by rwa [affineSpan_pair_comm]) hSP
    · obtain ⟨B', -, -, hinter⟩ := exists_inter_stdRay_two_of_lt hP₁ hQ₁ hlt
      have hBB' : B = B' := Set.mem_singleton_iff.mp
        (hinter ▸ Set.mem_inter hB_line (mem_stdLineR_iff.mpr hB_sum))
      have hSB' : S = B' := Set.mem_singleton_iff.mp (hinter ▸ Set.mem_inter hS_PQ hSR)
      exact hSB (hSB'.trans hBB'.symm)
  refine ⟨(isOrdinaryLine_affineSpan_pair_iff hQ₁𝒳 hS𝒳 hQ₁S).mpr ?_, hne_stdQ, hne_PQ⟩
  intro Z hZ𝒳 hZ_line
  by_contra hnot; push Not at hnot; obtain ⟨hZQ₁, hZS⟩ := hnot
  have hlineQS : (line[ℝ, Q₁, S]).IsAffineLine := isAffineLine_affineSpan_pair hQ₁S
  have hZ_notQ : Z ∉ stdLineQ := fun hZQ ↦
    not_mem_inter_of_notMem isAffineLine_stdLineQ hS_notQ (mem_stdLineQ_iff.mpr hq0) hZQ₁
      (by rwa [affineSpan_pair_comm]) hZQ
  have hZ0 : Z ≠ 0 := fun h ↦ hZ_notQ (h ▸ by simp)
  have hZP₁ : Z ≠ P₁ := fun h ↦ hne_PQ (hlineQS.eq_of_mem (isAffineLine_affineSpan_pair hPQ)
    hPQ.symm (left_mem_affineSpan_pair ℝ Q₁ S) (h ▸ hZ_line)
    (right_mem_affineSpan_pair ℝ P₁ Q₁) (left_mem_affineSpan_pair ℝ P₁ Q₁))
  have hZPR : Z ∈ (stdLineP : Set _) ∪ stdLineR :=
    (hsub hZ𝒳).elim (fun h ↦ h.elim Or.inl fun hZQ ↦ (hZ_notQ hZQ).elim) Or.inr
  have hcross : ∀ U W : E2'', U ∈ 𝒳 → W ∈ 𝒳 → U ∈ stdLineP → W ∈ stdLineR →
      U ≠ 0 → U ≠ P₁ → W ∈ line[ℝ, Q₁, U] → False := by
    intro U W hU𝒳 hW𝒳 hUP hWR hU0 hUP₁ hW_QU
    have hU1 : U 1 = 0 := mem_stdLineP_iff.mp hUP
    have hU0_ne : U 0 ≠ 0 := fun h ↦ hU0 (by ext j; fin_cases j <;> simp [h, hU1])
    have hQU : Q₁ ≠ U := fun h ↦ hU0_ne (by subst h; exact hq0)
    have hW_sum : W 0 + W 1 = 0 := mem_stdLineR_iff.mp hWR
    have hdet := (mem_affineSpan_pair_iff_det hQU).mp hW_QU; rw [hq0, hU1] at hdet
    have hhyp : (U 0 - Q₁ 1) * (W 1 - Q₁ 1) = Q₁ 1 ^ 2 := by
      linear_combination -hdet - Q₁ 1 * hW_sum
    have hU_range : U 0 < 0 ∨ P₁ 0 < U 0 := by
      rcases lt_trichotomy (U 0) 0 with hlt0 | heq0 | hgt0
      · exact Or.inl hlt0
      · exact (hU0_ne heq0).elim
      · rcases lt_trichotomy (U 0) (P₁ 0) with hltP | heqP | hgtP
        · exact (Set.disjoint_left.mp hdisjP hU𝒳
            ((mem_openSegment_zero_stdRay_zero_iff hP₁).mpr ⟨hgt0, hltP, hU1⟩)).elim
        · exact (hUP₁ (by ext j; fin_cases j <;> simp [heqP, hU1, hp1])).elim
        · exact Or.inr hgtP
    have hW_seg : 0 < W 1 ∧ W 1 < B 1 := by
      rcases hU_range with hUneg | hUgt
      · have h2 : (Q₁ 1 - U 0) * (Q₁ 1 - W 1) = Q₁ 1 ^ 2 := by linear_combination hhyp
        have h3 := pos_of_mul_pos_right (h2.symm ▸ sq_pos_of_pos hq1) (by linarith)
        exact ⟨by nlinarith, by linarith⟩
      · have h2 := pos_of_mul_pos_right (hhyp.symm ▸ sq_pos_of_pos hq1) (by linarith)
        exact ⟨by linarith, by nlinarith⟩
    exact Set.disjoint_left.mp hdisjB hW𝒳
      ((mem_openSegment_zero_stdRay_two_iff hB_ray).mpr ⟨hW_sum, hW_seg.1, hW_seg.2⟩)
  rcases hSPR with hSP | hSR <;> rcases hZPR with hZP | hZR
  · exact not_mem_inter_of_notMem isAffineLine_stdLineP hQ₁_notP hSP hZS hZ_line hZP
  · exact hcross S Z hS𝒳 hZ𝒳 hSP hZR hS0 hSP₁ hZ_line
  · have hEq := hlineQS.eq_affineSpan_pair hZQ₁.symm (left_mem_affineSpan_pair ℝ Q₁ S) hZ_line
    exact hcross Z S hZ𝒳 hS𝒳 hZP hSR hZ0 hZP₁ (hEq ▸ right_mem_affineSpan_pair ℝ Q₁ S)
  · exact not_mem_inter_of_notMem isAffineLine_stdLineR hQ₁_notR hSR hZS hZ_line hZR

private lemma incidentLineCount_add_card_le_of_notMem_stdLineR
    {𝒳 𝒳' 𝒦 : Finset E2''} (h𝒳'_sub : 𝒳' ⊆ 𝒳) (h𝒦_sub_𝒳 : 𝒦 ⊆ 𝒳)
    (h𝒦_sub_R : (𝒦 : Set E2'') ⊆ stdLineR) {P₀ : E2''} (hP₀𝒳 : P₀ ∈ 𝒳) (hP₀_notR : P₀ ∉ stdLineR)
    (hno_other : ∀ T ∈ 𝒦, ∀ Z ∈ 𝒳', Z ≠ P₀ → Z ∈ line[ℝ, P₀, T] → False) :
    incidentLineCount ℝ 𝒳' P₀ + 𝒦.card ≤ incidentLineCount ℝ 𝒳 P₀ := by
  classical
  let ℒ := 𝒦.image (fun T ↦ line[ℝ, P₀, T])
  have hinj : Set.InjOn (fun T ↦ line[ℝ, P₀, T]) (𝒦 : Set E2'') :=
    (isAffineLine_stdLineR.injOn_affineSpan_pair_of_notMem hP₀_notR).mono h𝒦_sub_R
  have hcard : ℒ.card = 𝒦.card := Finset.card_image_of_injOn hinj
  have hℒ_sub : ℒ ⊆ incidentSpannedLines ℝ 𝒳 P₀ := fun ℓ hℓ ↦ by
    obtain ⟨T, hT𝒦, rfl⟩ := Finset.mem_image.mp hℓ
    exact mem_incidentSpannedLines_iff.mpr ⟨affineSpan_pair_mem_spannedLines hP₀𝒳 (h𝒦_sub_𝒳 hT𝒦)
      (fun h ↦ hP₀_notR (h ▸ h𝒦_sub_R hT𝒦)), left_mem_affineSpan_pair ℝ P₀ T⟩
  have hdisj : Disjoint (incidentSpannedLines ℝ 𝒳' P₀) ℒ := by
    rw [Finset.disjoint_left]; intro ℓ hℓ' hℓℒ
    obtain ⟨hℓ_span, -⟩ := mem_incidentSpannedLines_iff.mp hℓ'
    obtain ⟨T, hT𝒦, rfl⟩ := Finset.mem_image.mp hℓℒ
    obtain ⟨x, hx', y, hy', hxy, hEq⟩ := mem_spannedLines_iff.mp hℓ_span
    by_cases hxP : x = P₀
    · exact hno_other T hT𝒦 y hy' (hxP ▸ hxy.symm) (hEq ▸ right_mem_affineSpan_pair ℝ x y)
    · exact hno_other T hT𝒦 x hx' hxP (hEq ▸ left_mem_affineSpan_pair ℝ x y)
  rw [incidentLineCount_def, incidentLineCount_def, ← hcard, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (incidentSpannedLines_mono h𝒳'_sub) hℒ_sub)

/-- Case ($a$), inductive deletion step: let `k = Set.ncard ((𝒳 : Set _) ∩ openSegment ℝ 0 B)`.
Deleting `𝒳 ∩ openSegment ℝ 0 B` together with the `stdLineP`-projections of non-horizontal lines
`line[ℝ, Q₁, T]` yields `𝒳' ⊆ 𝒳` containing `P₁` and all of `𝒳 ∩ stdLineQ`, with
`𝒳.card ≤ 𝒳'.card + 2 * k` and degree drop at least `k` at both `P₁` and `Q₁`. -/
theorem exists_reduced_finset_caseA
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ B : EuclideanSpace ℝ (Fin 2)}
    (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hlt : Q₁ 1 < P₁ 0)
    (hB_line : B ∈ line[ℝ, P₁, Q₁]) (hB_ray : B ∈ stdRay 2)
    (hdisjQ : Disjoint (𝒳 : Set _) (openSegment ℝ 0 Q₁)) :
    let k := Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ openSegment ℝ 0 B)
    ∃ 𝒳' : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳' ⊆ 𝒳 ∧
      (𝒳' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      P₁ ∈ 𝒳' ∧ (∀ x ∈ 𝒳, x ∈ stdLineQ → x ∈ 𝒳') ∧
      𝒳.card ≤ 𝒳'.card + 2 * k ∧ (0 < k → 𝒳'.card < 𝒳.card) ∧
      incidentLineCount ℝ 𝒳' P₁ + k ≤ incidentLineCount ℝ 𝒳 P₁ ∧
      incidentLineCount ℝ 𝒳' Q₁ + k ≤ incidentLineCount ℝ 𝒳 Q₁ := by
  classical
  intro k
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  obtain ⟨hprodB, hq_lt_B⟩ := coord_B_eq_of_mem_line_and_stdRay_two hP₁ hQ₁ hlt hB_line hB_ray
  let 𝒦 : Finset E2'' := 𝒳.filter (· ∈ openSegment ℝ 0 B)
  have hk_eq : 𝒦.card = k := by
    have hcoe : ((𝒦 : Finset E2'') : Set E2'') = (𝒳 : Set E2'') ∩ openSegment ℝ 0 B := by
      ext x; simp [𝒦]
    rw [← Set.ncard_coe_finset, hcoe]
  let 𝒦₀ : Finset E2'' := 𝒦.filter (fun T ↦ T 1 ≠ Q₁ 1)
  let φ : E2'' → E2'' := fun T ↦ WithLp.toLp 2 ![T 1 * Q₁ 1 / (T 1 - Q₁ 1), 0]
  let 𝒟 : Finset E2'' := 𝒦 ∪ 𝒦₀.image φ
  let 𝒳' : Finset E2'' := 𝒳 \ 𝒟
  have h𝒳'_sub : 𝒳' ⊆ 𝒳 := Finset.sdiff_subset
  have h𝒦_seg : ∀ {T}, T ∈ 𝒦 → T 0 + T 1 = 0 ∧ 0 < T 1 ∧ T 1 < B 1 := fun hT ↦
    (mem_openSegment_zero_stdRay_two_iff hB_ray).mp (Finset.mem_filter.mp hT).2
  have hP₁_mem : P₁ ∈ 𝒳' := by
    refine Finset.mem_sdiff.mpr ⟨hP₁𝒳, ?_⟩
    simp only [𝒟, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun hP₁𝒦 ↦ by linarith [(h𝒦_seg hP₁𝒦).2.1], fun T hT0 hEq ↦ ?_⟩
    obtain ⟨hT𝒦, hTne⟩ := Finset.mem_filter.mp hT0
    obtain ⟨-, hT1_pos, hT1_lt⟩ := h𝒦_seg hT𝒦
    have hφ0 : T 1 * Q₁ 1 / (T 1 - Q₁ 1) = P₁ 0 := congrArg (fun x : E2'' ↦ x 0) hEq
    have hmul : (T 1 - Q₁ 1) * P₁ 0 = T 1 * Q₁ 1 := by
      rw [← hφ0, mul_div_cancel₀ _ (sub_ne_zero.mpr hTne)]
    nlinarith
  have hQ_sub : ∀ x ∈ 𝒳, x ∈ stdLineQ → x ∈ 𝒳' := fun x hx𝒳 hxQ ↦ by
    have hx0 : x 0 = 0 := mem_stdLineQ_iff.mp hxQ
    refine Finset.mem_sdiff.mpr ⟨hx𝒳, ?_⟩
    simp only [𝒟, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun hx𝒦 ↦ by obtain ⟨hsum, hx1, -⟩ := h𝒦_seg hx𝒦; linarith, fun T hT0 hEq ↦ ?_⟩
    obtain ⟨hT𝒦, hTne⟩ := Finset.mem_filter.mp hT0
    have hφ0 : T 1 * Q₁ 1 / (T 1 - Q₁ 1) = 0 := by
      simpa [φ, hx0] using congrArg (fun y : E2'' ↦ y 0) hEq
    exact div_ne_zero (mul_pos (h𝒦_seg hT𝒦).2.1 hq1).ne' (sub_ne_zero.mpr hTne) hφ0
  have hcard_bound : 𝒳.card ≤ 𝒳'.card + 2 * k := by
    have hunion : 𝒳 ⊆ 𝒳' ∪ 𝒟 := fun x hx ↦
      if hx𝒟 : x ∈ 𝒟 then Finset.mem_union_right _ hx𝒟
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx𝒟⟩)
    have h𝒟_card : 𝒟.card ≤ 2 * k := by
      calc 𝒟.card ≤ 𝒦.card + (𝒦₀.image φ).card := Finset.card_union_le _ _
        _ ≤ 𝒦.card + 𝒦₀.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 𝒦.card + 𝒦.card := Nat.add_le_add_left (Finset.card_filter_le _ _) _
        _ = 2 * k := by rw [hk_eq]; omega
    exact (Finset.card_le_card hunion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h𝒟_card _))
  have hcard_lt : 0 < k → 𝒳'.card < 𝒳.card := fun hk_pos ↦ by
    obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp (hk_eq.symm ▸ hk_pos)
    exact Finset.card_lt_card ⟨h𝒳'_sub, fun hall ↦
      (Finset.mem_sdiff.mp (hall (Finset.mem_filter.mp hT₀).1)).2 (Finset.mem_union_left _ hT₀)⟩
  have h𝒦_sub_R : (𝒦 : Set E2'') ⊆ stdLineR := fun T hT ↦ mem_stdLineR_iff.mpr (h𝒦_seg hT).1
  have hP₁_notR : P₁ ∉ stdLineR := by rw [mem_stdLineR_iff, hp1]; linarith
  have hQ₁_notR : Q₁ ∉ stdLineR := by rw [mem_stdLineR_iff, hq0]; linarith
  have hdegP₁ : incidentLineCount ℝ 𝒳' P₁ + k ≤ incidentLineCount ℝ 𝒳 P₁ := by
    rw [← hk_eq]
    refine incidentLineCount_add_card_le_of_notMem_stdLineR h𝒳'_sub (Finset.filter_subset _ _)
      h𝒦_sub_R hP₁𝒳 hP₁_notR fun T hT𝒦 Z hZ' hZP₁ hZ_PT ↦ ?_
    obtain ⟨hT_sum, hT1_pos, hT1_lt⟩ := h𝒦_seg hT𝒦
    obtain ⟨hZ𝒳, hZ_not𝒟⟩ := Finset.mem_sdiff.mp hZ'
    rcases hsub hZ𝒳 with (hZP | hZQ) | hZR
    · exact not_mem_inter_of_notMem isAffineLine_stdLineP (by rw [mem_stdLineP_iff]; linarith)
        (mem_stdLineP_iff.mpr hp1) hZP₁ (by rwa [affineSpan_pair_comm]) hZP
    · exact Set.disjoint_left.mp hdisjQ hZ𝒳 (mem_openSegment_stdRay_one_of_mem_line hP₁ hQ₁
        hT_sum hT1_pos (by nlinarith) hZQ hZ_PT)
    · by_cases hZT : Z = T
      · exact hZ_not𝒟 (hZT ▸ Finset.mem_union_left _ hT𝒦)
      · exact not_mem_inter_of_notMem isAffineLine_stdLineR hP₁_notR (h𝒦_sub_R hT𝒦) hZT hZ_PT hZR
  have hdegQ₁ : incidentLineCount ℝ 𝒳' Q₁ + k ≤ incidentLineCount ℝ 𝒳 Q₁ := by
    rw [← hk_eq]
    refine incidentLineCount_add_card_le_of_notMem_stdLineR h𝒳'_sub (Finset.filter_subset _ _)
      h𝒦_sub_R hQ₁𝒳 hQ₁_notR fun T hT𝒦 Z hZ' hZQ₁ hZ_QT ↦ ?_
    obtain ⟨hT_sum, hT1_pos, -⟩ := h𝒦_seg hT𝒦
    have hQT : Q₁ ≠ T := fun h ↦ hQ₁_notR (h ▸ h𝒦_sub_R hT𝒦)
    obtain ⟨hZ𝒳, hZ_not𝒟⟩ := Finset.mem_sdiff.mp hZ'
    rcases hsub hZ𝒳 with (hZP | hZQ) | hZR
    · have hZ1 : Z 1 = 0 := mem_stdLineP_iff.mp hZP
      have hdet := (mem_affineSpan_pair_iff_det hQT).mp hZ_QT; rw [hq0, hZ1] at hdet
      have hmul : (T 1 - Q₁ 1) * Z 0 = T 1 * Q₁ 1 := by linear_combination hdet - Q₁ 1 * hT_sum
      have hTne : T 1 ≠ Q₁ 1 := fun heq ↦ by
        rw [heq, sub_self, zero_mul] at hmul; linarith [mul_pos hq1 hq1]
      have hZ0_eq : Z 0 = T 1 * Q₁ 1 / (T 1 - Q₁ 1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hTne)]; linarith
      have hZ_eq_φ : Z = φ T := by ext j; fin_cases j <;> simp [φ, hZ0_eq, hZ1]
      exact hZ_not𝒟 (hZ_eq_φ ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hT𝒦, hTne⟩)))
    · exact not_mem_inter_of_notMem isAffineLine_stdLineQ (by rw [mem_stdLineQ_iff]; linarith)
        (mem_stdLineQ_iff.mpr hq0) hZQ₁ (by rwa [affineSpan_pair_comm]) hZQ
    · by_cases hZT : Z = T
      · exact hZ_not𝒟 (hZT ▸ Finset.mem_union_left _ hT𝒦)
      · exact not_mem_inter_of_notMem isAffineLine_stdLineR hQ₁_notR (h𝒦_sub_R hT𝒦) hZT hZ_QT hZR
  exact ⟨𝒳', h𝒳'_sub, fun x hx ↦ hsub (h𝒳'_sub hx), hP₁_mem, hQ_sub,
    hcard_bound, hcard_lt, hdegP₁, hdegQ₁⟩

/-- Case ($c$), ordinary lines from `P₁` to `stdRay 2`: when `P₁ 0 = Q₁ 1` and `𝒳` is disjoint
from `openSegment ℝ 0 Q₁`, every `S ∈ 𝒳 ∩ stdRay 2` spans an ordinary line `line[ℝ, P₁, S]`. -/
theorem isOrdinaryLine_caseC_stdRay_two
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ S : EuclideanSpace ℝ (Fin 2)}
    (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0) (hQ₁ : Q₁ ∈ stdRay 1)
    (heq : P₁ 0 = Q₁ 1) (hdisjQ : Disjoint (𝒳 : Set _) (openSegment ℝ 0 Q₁))
    (hS𝒳 : S ∈ 𝒳) (hS : S ∈ stdRay 2) :
    (line[ℝ, P₁, S]).IsOrdinaryLine 𝒳 := by
  obtain ⟨hp0, hp1⟩ := mem_stdRay_zero_iff.mp hP₁
  obtain ⟨hq0, hq1⟩ := mem_stdRay_one_iff.mp hQ₁
  obtain ⟨hS_sum, hS1_pos⟩ := mem_stdRay_two_iff.mp hS
  have hP₁_notR : P₁ ∉ stdLineR := by rw [mem_stdLineR_iff, hp1]; linarith
  have hPS : P₁ ≠ S := fun h ↦ hP₁_notR (h ▸ mem_stdLineR_iff.mpr hS_sum)
  refine (isOrdinaryLine_affineSpan_pair_iff hP₁𝒳 hS𝒳 hPS).mpr fun Z hZ𝒳 hZ_PS ↦ ?_
  by_contra hnot; push Not at hnot; obtain ⟨hZP₁, hZS⟩ := hnot
  rcases hsub hZ𝒳 with (hZP | hZQ) | hZR
  · exact not_mem_inter_of_notMem isAffineLine_stdLineP (by rw [mem_stdLineP_iff]; linarith)
      (mem_stdLineP_iff.mpr hp1) hZP₁ (by rwa [affineSpan_pair_comm]) hZP
  · exact Set.disjoint_left.mp hdisjQ hZ𝒳 (mem_openSegment_stdRay_one_of_mem_line hP₁ hQ₁
      hS_sum hS1_pos (by nlinarith) hZQ hZ_PS)
  · exact not_mem_inter_of_notMem isAffineLine_stdLineR hP₁_notR (mem_stdLineR_iff.mpr hS_sum)
      hZS hZ_PS hZR

/-- Case ($c$), ordinary lines from `Q₁` to `stdRay 5`: when `P₁ 0 = Q₁ 1` and `𝒳` is disjoint
from `openSegment ℝ 0 P₁`, every `S ∈ 𝒳 ∩ stdRay 5` spans an ordinary line `line[ℝ, Q₁, S]`. -/
theorem isOrdinaryLine_caseC_stdRay_five
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ S : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : P₁ ∈ stdRay 0) (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (heq : P₁ 0 = Q₁ 1) (hdisjP : Disjoint (𝒳 : Set _) (openSegment ℝ 0 P₁))
    (hS𝒳 : S ∈ 𝒳) (hS : S ∈ stdRay 5) :
    (line[ℝ, Q₁, S]).IsOrdinaryLine 𝒳 := by
  let 𝒴 := 𝒳.map swapPQ.toEquiv.toEmbedding
  have hsub𝒴 : (𝒴 : Set E2'') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding, ← image_swapPQ_stdConcurrentLines]
    exact Set.image_mono hsub
  have hQ₁𝒴 : swapPQ Q₁ ∈ 𝒴 := by simp [𝒴, hQ₁𝒳]
  have hS𝒴 : swapPQ S ∈ 𝒴 := by simp [𝒴, hS𝒳]
  have hQ₁' : swapPQ Q₁ ∈ stdRay 0 := by rw [← image_swapPQ_stdRay_one]; exact ⟨Q₁, hQ₁, rfl⟩
  have hP₁' : swapPQ P₁ ∈ stdRay 1 := by rw [← image_swapPQ_stdRay_zero]; exact ⟨P₁, hP₁, rfl⟩
  have hS' : swapPQ S ∈ stdRay 2 := by rw [← image_swapPQ_stdRay_five]; exact ⟨S, hS, rfl⟩
  have heq' : (swapPQ Q₁) 0 = (swapPQ P₁) 1 := by simp [heq]
  have hdisj' : Disjoint (𝒴 : Set E2'') (openSegment ℝ 0 (swapPQ P₁)) := by
    have hseg : openSegment ℝ 0 (swapPQ P₁) = swapPQ '' openSegment ℝ 0 P₁ := by
      simpa using (image_openSegment ℝ swapPQ.toAffineMap 0 P₁).symm
    rw [Finset.coe_map, Equiv.coe_toEmbedding, hseg]
    exact Set.disjoint_image_of_injective swapPQ.injective hdisjP
  have hord := isOrdinaryLine_caseC_stdRay_two hsub𝒴 hQ₁𝒴 hQ₁' hP₁' heq' hdisj' hS𝒴 hS'
  have hmap_line : (line[ℝ, Q₁, S]).map swapPQ.toAffineMap = line[ℝ, swapPQ Q₁, swapPQ S] := by
    rw [AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Set.image_insert_eq,
      Set.image_singleton]
  rwa [← hmap_line, isOrdinaryLine_map_affineEquiv_iff] at hord

end PlanarGeometryLemmas

end AffineSubspace

end Papers.arxiv_2501_18406
