module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis,
"Fuglede's conjecture on orthogonal bases of exponentials", arXiv:2509.05782 (v1),
https://arxiv.org/abs/2509.05782v1. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2509_05782/README.md.
-/

public import Papers.arxiv_2509_05782.TriangleStrips

/-!
# Non-Tiling and General Non-Degenerate Planar Triangles (`arXiv:2509.05782`, §4.4)

Formalizes the non-tiling argument and affine invariance to arbitrary non-degenerate planar
triangles in Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*
(`arXiv:2509.05782v1`, lines 203, 229, 285):

1. A direct corner-covering geometric contradiction proves that `stdRightTriangle` ($T_0$) does
   not tile $\mathbb{R}^2$ by translations (`not_isTranslationalTile_stdRightTriangle`).
2. Linear/affine invariance transfers both non-spectrality and non-tiling from $T_0$ to every
   non-degenerate planar triangle $b + A(T_0)$ with $\det A \neq 0$
   (`not_isSpectralSet_affine_triangle`, `not_isTranslationalTile_affine_triangle`) and to the
   convex hull $\mathrm{conv}\{v_0, v_1, v_2\}$ of any three affinely independent points
   $v_0, v_1, v_2 \in \mathbb{R}^2$ (`convexHull_triangle_eq_affine_stdRightTriangle`,
   `not_isSpectralSet_convexHull_triangle`, `not_isTranslationalTile_convexHull_triangle`).

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* `not_isTranslationalTile_stdRightTriangle`
* `not_isSpectralSet_affine_triangle`
* `not_isTranslationalTile_affine_triangle`
* `convexHull_triangle_eq_affine_stdRightTriangle`
* `not_isSpectralSet_convexHull_triangle`
* `not_isTranslationalTile_convexHull_triangle`

## Source correspondence

`mk.tex` (`arXiv:2509.05782v1`, lines 203, 229, 285):
* Non-tiling of the triangle and affine/vertex-triangle extension:
  `not_isTranslationalTile_stdRightTriangle`, `not_isSpectralSet_affine_triangle`,
  `not_isTranslationalTile_affine_triangle`,
  `convexHull_triangle_eq_affine_stdRightTriangle`,
  `not_isSpectralSet_convexHull_triangle`, `not_isTranslationalTile_convexHull_triangle`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped Matrix Pointwise

private def vec2A (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- **Non-tiling of `stdRightTriangle`**: `stdRightTriangle` does not tile $\mathbb{R}^2$ by
translations. -/
theorem not_isTranslationalTile_stdRightTriangle :
    ¬ IsTranslationalTile stdRightTriangle := by
  intro htile
  obtain ⟨T, hT⟩ := isTranslationalTile_iff_exists_isTranslationalTileWith.mp htile
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hT
    exact not_isTranslationalTileWith_empty_right _ hT
  obtain ⟨t₀, ht₀⟩ := hT_ne
  let T' : Set (EuclideanSpace ℝ (Fin 2)) := (-t₀) +ᵥ T
  have hT' : IsTranslationalTileWith stdRightTriangle T' := hT.vadd_right (-t₀)
  have h0T' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T' :=
    Set.mem_vadd_set_iff_neg_vadd_mem.mpr (by simpa using ht₀)
  have hcov := hT'.measure_univ_sdiff_eq_zero
  have hcover_corner : ∀ (a₀ a₁ b₀ b₁ : ℝ),
      a₀ < a₁ → b₀ < b₁ → a₁ < 1 → b₁ < 1 → 1 < a₀ + b₀ →
      ∃ t ∈ T', 1 - b₁ < t 0 ∧ t 0 < a₁ ∧ 1 - a₁ < t 1 ∧ t 1 < b₁ ∧ 1 ≤ t 0 + t 1 := by
    intro a₀ a₁ b₀ b₁ ha hb ha1 hb1 hab1
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | a₀ < x 0 ∧ x 0 < a₁ ∧ b₀ < x 1 ∧ x 1 < b₁}
    have hU_open : IsOpen U := by
      have h0 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a₀ < x 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 < a₁} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
      have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | b₀ < x 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 1 < b₁} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const
      exact h0.inter (h1.inter (h2.inter h3))
    have hU_ne : U.Nonempty := ⟨vec2A ((a₀ + a₁) / 2) ((b₀ + b₁) / 2), by
      change a₀ < (a₀ + a₁) / 2 ∧ (a₀ + a₁) / 2 < a₁ ∧ b₀ < (b₀ + b₁) / 2 ∧ (b₀ + b₁) / 2 < b₁
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hinter_ne : (U ∩ ⋃ t ∈ T', t +ᵥ stdRightTriangle).Nonempty := by
      by_contra hemp
      apply hU_pos.ne'
      refine measure_mono_null
        (fun x hx ↦ Set.mem_sdiff_of_mem (Set.mem_univ x) (fun hm ↦ hemp ⟨x, hx, hm⟩)) hcov
    obtain ⟨x, hxU, hxCov⟩ := hinter_ne
    obtain ⟨t, htT', hxt⟩ := Set.mem_iUnion₂.mp hxCov
    change a₀ < x 0 ∧ x 0 < a₁ ∧ b₀ < x 1 ∧ x 1 < b₁ at hxU
    have ht_ne0 : t ≠ 0 := by
      rintro rfl
      rw [zero_vadd, mem_stdRightTriangle_iff] at hxt
      linarith [hxU.1, hxU.2.2.1, hxt.2.2]
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_stdRightTriangle_iff] at hxt
    simp only [PiLp.add_apply, PiLp.neg_apply] at hxt
    have hdisj : volume (((0 : EuclideanSpace ℝ (Fin 2)) +ᵥ stdRightTriangle) ∩
        (t +ᵥ stdRightTriangle)) = 0 :=
      hT'.measure_inter_eq_zero h0T' htT' ht_ne0.symm
    rw [zero_vadd] at hdisj
    have hsum_ge1 : 1 ≤ t 0 + t 1 := by
      by_contra hlt1
      push Not at hlt1
      have hbox_pos : 0 < volume (stdRightTriangle ∩ (t +ᵥ stdRightTriangle)) := by
        let V : Set (EuclideanSpace ℝ (Fin 2)) :=
          {y | max 0 (t 0) < y 0 ∧ max 0 (t 1) < y 1 ∧
            y 0 + y 1 < min 1 (t 0 + t 1 + 1)}
        have hV_open : IsOpen V := by
          have h0 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | max 0 (t 0) < y 0} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          have h1 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | max 0 (t 1) < y 1} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
          have h2 : IsOpen {y : EuclideanSpace ℝ (Fin 2) |
              y 0 + y 1 < min 1 (t 0 + t 1 + 1)} :=
            isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
              (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const
          exact h0.inter (h1.inter h2)
        have hV_sub : V ⊆ stdRightTriangle ∩ (t +ᵥ stdRightTriangle) := by
          intro y hy
          change max 0 (t 0) < y 0 ∧ max 0 (t 1) < y 1 ∧
            y 0 + y 1 < min 1 (t 0 + t 1 + 1) at hy
          refine ⟨?_, ?_⟩
          · rw [mem_stdRightTriangle_iff]
            exact ⟨(le_max_left 0 (t 0)).trans hy.1.le, (le_max_left 0 (t 1)).trans hy.2.1.le,
              hy.2.2.le.trans (min_le_left 1 _)⟩
          · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_stdRightTriangle_iff]
            simp only [PiLp.add_apply, PiLp.neg_apply]
            have h0' : t 0 < y 0 := (le_max_right 0 (t 0)).trans_lt hy.1
            have h1' : t 1 < y 1 := (le_max_right 0 (t 1)).trans_lt hy.2.1
            have h2' : y 0 + y 1 < t 0 + t 1 + 1 := hy.2.2.trans_le (min_le_right 1 _)
            exact ⟨by linarith, by linarith, by linarith⟩
        have hV_ne : V.Nonempty := by
          have ht0_lt : t 0 < 1 := by linarith [hxU.2.1, hxt.1]
          have ht1_lt : t 1 < 1 := by linarith [hxU.2.2.2, hxt.2.1]
          have htsum_pos : 0 < t 0 + t 1 := by linarith [hxU.1, hxU.2.2.1, hxt.2.2]
          let a : ℝ := max 0 (t 0)
          let b : ℝ := max 0 (t 1)
          let m : ℝ := min 1 (t 0 + t 1 + 1)
          have habm : a + b < m := by
            dsimp only [a, b, m]
            rcases le_total (t 0) 0 with ht0 | ht0 <;> rcases le_total (t 1) 0 with ht1 | ht1
            · linarith
            · simp [max_eq_left ht0, max_eq_right ht1, lt_min_iff]; constructor <;> linarith
            · simp [max_eq_right ht0, max_eq_left ht1, lt_min_iff]; constructor <;> linarith
            · simp [max_eq_right ht0, max_eq_right ht1, lt_min_iff]; linarith
          let δ : ℝ := (m - (a + b)) / 3
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          refine ⟨vec2A (a + δ) (b + δ), ?_⟩
          change max 0 (t 0) < a + δ ∧ max 0 (t 1) < b + δ ∧
            (a + δ) + (b + δ) < min 1 (t 0 + t 1 + 1)
          dsimp only [δ]
          exact ⟨by linarith, by linarith, by linarith⟩
        exact (hV_open.measure_pos volume hV_ne).trans_le (measure_mono hV_sub)
      rw [hdisj] at hbox_pos
      exact lt_irrefl _ hbox_pos
    refine ⟨t, htT', ?_, ?_, ?_, ?_, hsum_ge1⟩ <;> linarith [hxU.2.1, hxU.2.2.2, hxt.1, hxt.2.1]
  obtain ⟨t₁, ht₁T', _, ht₁0_hi, ht₁1_lo, ht₁1_hi, ht₁_sum⟩ :=
    hcover_corner (3 / 16) (1 / 4) (7 / 8) (31 / 32)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t₂, ht₂T', ht₂0_lo, ht₂0_hi, _, ht₂1_hi, ht₂_sum⟩ :=
    hcover_corner (7 / 8) (31 / 32) (3 / 16) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht₁₂ : t₁ ≠ t₂ := by
    intro heq
    rw [heq] at ht₁0_hi
    linarith
  have hdisj₁₂ : volume ((t₁ +ᵥ stdRightTriangle) ∩ (t₂ +ᵥ stdRightTriangle)) = 0 :=
    hT'.measure_inter_eq_zero ht₁T' ht₂T' ht₁₂
  have hbox₁₂ : 0 < volume ((t₁ +ᵥ stdRightTriangle) ∩ (t₂ +ᵥ stdRightTriangle)) := by
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | t₂ 0 < y 0 ∧ t₁ 1 < y 1 ∧ y 0 + y 1 < 2}
    have hW_open : IsOpen W := by
      have h0 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | t₂ 0 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      have h1 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | t₁ 1 < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      have h2 : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 + y 1 < 2} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const
      exact h0.inter (h1.inter h2)
    have hW_sub : W ⊆ (t₁ +ᵥ stdRightTriangle) ∩ (t₂ +ᵥ stdRightTriangle) := by
      intro y hy
      change t₂ 0 < y 0 ∧ t₁ 1 < y 1 ∧ y 0 + y 1 < 2 at hy
      refine ⟨?_, ?_⟩
      · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_stdRightTriangle_iff]
        simp only [PiLp.add_apply, PiLp.neg_apply]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_stdRightTriangle_iff]
        simp only [PiLp.add_apply, PiLp.neg_apply]
        exact ⟨by linarith, by linarith, by linarith⟩
    have hW_ne : W.Nonempty := ⟨vec2A ((t₂ 0 + 1) / 2) ((t₁ 1 + 1) / 2), by
      change t₂ 0 < (t₂ 0 + 1) / 2 ∧ t₁ 1 < (t₁ 1 + 1) / 2 ∧
        (t₂ 0 + 1) / 2 + (t₁ 1 + 1) / 2 < 2
      exact ⟨by linarith, by linarith, by linarith⟩⟩
    exact (hW_open.measure_pos volume hW_ne).trans_le (measure_mono hW_sub)
  rw [hdisj₁₂] at hbox₁₂
  exact lt_irrefl _ hbox₁₂

/-- **Non-spectrality of arbitrary non-degenerate triangles in $\mathbb{R}^2$**:
for every invertible $2 \times 2$ real matrix $A$ ($\det A \neq 0$) and translation
$b \in \mathbb{R}^2$, the triangle $b + A(T_0)$ is not a spectral set. -/
theorem not_isSpectralSet_affine_triangle {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (b : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsSpectralSet (b +ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' stdRightTriangle)) := by
  rw [isSpectralSet_vadd_iff, isSpectralSet_image_matrix_iff hA]
  exact not_isSpectralSet_stdRightTriangle

/-- **Non-tiling of arbitrary non-degenerate triangles in $\mathbb{R}^2$**:
for every invertible $2 \times 2$ real matrix $A$ ($\det A \neq 0$) and translation
$b \in \mathbb{R}^2$, the triangle $b + A(T_0)$ does not tile $\mathbb{R}^2$ by translations. -/
theorem not_isTranslationalTile_affine_triangle {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (b : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsTranslationalTile (b +ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' stdRightTriangle)) := by
  rw [isTranslationalTile_vadd_iff, isTranslationalTile_image_matrix_iff hA]
  exact not_isTranslationalTile_stdRightTriangle

/-- **Affine equivalence of non-degenerate planar triangles**: for any three affinely
independent points $v_0, v_1, v_2 \in \mathbb{R}^2$, the convex hull
$\mathrm{conv}\{v_0, v_1, v_2\}$ equals $v_0 + A(T_0)$ where $A$ is the $2 \times 2$ matrix
with columns $v_1 - v_0$ and $v_2 - v_0$ ($\det A \neq 0$). -/
theorem convexHull_triangle_eq_affine_stdRightTriangle
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ ![v₀, v₁, v₂]) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 ∧
      convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) =
        v₀ +ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' stdRightTriangle) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(v₁ - v₀) 0, (v₂ - v₀) 0], ![(v₁ - v₀) 1, (v₂ - v₀) 1]]
  refine ⟨A, ?_, ?_⟩
  · intro hdet
    have hlin : ∀ c₁ c₂ : ℝ, c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hc
      let w : Fin 3 → ℝ := ![-(c₁ + c₂), c₁, c₂]
      have hw0 : ∑ i : Fin 3, w i = 0 := by
        simp [w, Fin.sum_univ_three]
      have hw1 : ∑ i : Fin 3, w i • ![v₀, v₁, v₂] i = 0 := by
        rw [Fin.sum_univ_three]
        change (-(c₁ + c₂)) • v₀ + c₁ • v₁ + c₂ • v₂ = 0
        rw [← hc]
        module
      have hzero := haff.eq_zero_of_sum_eq_zero hw0 hw1
      exact ⟨hzero 1 (Finset.mem_univ _), hzero 2 (Finset.mem_univ _)⟩
    rw [Matrix.det_fin_two] at hdet
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    have hcol0 : ((v₂ - v₀) 0) • (v₁ - v₀) + (-(v₁ - v₀) 0) • (v₂ - v₀) = 0 := by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        linarith
    have hcol1 : ((v₂ - v₀) 1) • (v₁ - v₀) + (-(v₁ - v₀) 1) • (v₂ - v₀) = 0 := by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        ring
    obtain ⟨hv20, hv10⟩ := hlin _ _ hcol0
    obtain ⟨hv21, hv11⟩ := hlin _ _ hcol1
    have hv1 : v₁ - v₀ = 0 := by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨neg_eq_zero.mp hv10, neg_eq_zero.mp hv11⟩
    have hv2 : v₂ - v₀ = 0 := by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨hv20, hv21⟩
    have h10 : (1 : ℝ) • (v₁ - v₀) + (0 : ℝ) • (v₂ - v₀) = 0 := by
      rw [hv1, hv2, smul_zero, smul_zero, add_zero]
    exact one_ne_zero (hlin 1 0 h10).1
  · have hCLM : ∀ z : EuclideanSpace ℝ (Fin 2),
        Matrix.toEuclideanCLM (𝕜 := ℝ) A z = z 0 • (v₁ - v₀) + z 1 • (v₂ - v₀) := by
      intro z
      ext i
      revert i
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      · rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
    let T : Set (EuclideanSpace ℝ (Fin 2)) :=
      v₀ +ᵥ (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' stdRightTriangle)
    have hmem_T : ∀ x : EuclideanSpace ℝ (Fin 2),
        x ∈ T ↔ ∃ w₁ w₂ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ ≤ 1 ∧
          v₀ + (w₁ • (v₁ - v₀) + w₂ • (v₂ - v₀)) = x := by
      intro x
      dsimp only [T]
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_image]
      constructor
      · rintro ⟨z, hz, hzeq⟩
        rw [mem_stdRightTriangle_iff] at hz
        refine ⟨z 0, z 1, hz.1, hz.2.1, hz.2.2, ?_⟩
        rw [← hCLM z, hzeq, vadd_eq_add, add_neg_cancel_left]
      · rintro ⟨w₁, w₂, hw₁, hw₂, hwsum, rfl⟩
        refine ⟨vec2A w₁ w₂, ?_, ?_⟩
        · rw [mem_stdRightTriangle_iff]
          exact ⟨hw₁, hw₂, hwsum⟩
        · rw [hCLM (vec2A w₁ w₂)]
          change w₁ • (v₁ - v₀) + w₂ • (v₂ - v₀) =
            -v₀ +ᵥ (v₀ + (w₁ • (v₁ - v₀) + w₂ • (v₂ - v₀)))
          rw [vadd_eq_add, neg_add_cancel_left]
    refine Set.Subset.antisymm ?_ ?_
    · have hsub : ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T := by
        intro x hx
        rcases hx with hx0 | hx1 | hx2
        · rw [hx0]; exact (hmem_T v₀).mpr ⟨0, 0, le_rfl, le_rfl, by norm_num, by module⟩
        · rw [hx1]; exact (hmem_T v₁).mpr ⟨1, 0, zero_le_one, le_rfl, by norm_num, by module⟩
        · rw [hx2]; exact (hmem_T v₂).mpr ⟨0, 1, le_rfl, zero_le_one, by norm_num, by module⟩
      have hstd_conv : Convex ℝ stdRightTriangle := by
        intro x hx y hy a b ha hb hab
        rw [mem_stdRightTriangle_iff] at hx hy ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hconv : Convex ℝ T :=
        (hstd_conv.linear_image (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap).vadd v₀
      exact convexHull_min hsub hconv
    · intro x hx
      obtain ⟨w₁, w₂, hw₁, hw₂, hwsum, rfl⟩ := (hmem_T x).mp hx
      let w : Fin 3 → ℝ := ![1 - w₁ - w₂, w₁, w₂]
      let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂]
      have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
        intro i _
        fin_cases i <;> simp [w] <;> linarith
      have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
        simp [w, Fin.sum_univ_three]
        ring
      have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          p i ∈ convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro i _
        fin_cases i <;> refine subset_convexHull ℝ _ ?_ <;> simp [p]
      have hcomb :=
        (convex_convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))).sum_mem
          hw_nonneg hw_sum hp_mem
      have heq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • p i =
          v₀ + (w₁ • (v₁ - v₀) + w₂ • (v₂ - v₀)) := by
        rw [Fin.sum_univ_three]
        change (1 - w₁ - w₂) • v₀ + w₁ • v₁ + w₂ • v₂ = _
        module
      rwa [heq] at hcomb

/-- **Non-spectrality of arbitrary non-degenerate planar triangles in vertex form**:
for any three affinely independent points $v_0, v_1, v_2 \in \mathbb{R}^2$, their convex hull
$\mathrm{conv}\{v_0, v_1, v_2\}$ is not a spectral set. -/
theorem not_isSpectralSet_convexHull_triangle
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ ![v₀, v₁, v₂]) :
    ¬ IsSpectralSet (convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨A, hA, heq⟩ := convexHull_triangle_eq_affine_stdRightTriangle haff
  rw [heq]
  exact not_isSpectralSet_affine_triangle hA v₀

/-- **Non-tiling of arbitrary non-degenerate planar triangles in vertex form**:
for any three affinely independent points $v_0, v_1, v_2 \in \mathbb{R}^2$, their convex hull
$\mathrm{conv}\{v_0, v_1, v_2\}$ does not tile $\mathbb{R}^2$ by translations. -/
theorem not_isTranslationalTile_convexHull_triangle
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ ![v₀, v₁, v₂]) :
    ¬ IsTranslationalTile (convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨A, hA, heq⟩ := convexHull_triangle_eq_affine_stdRightTriangle haff
  rw [heq]
  exact not_isTranslationalTile_affine_triangle hA v₀

end Papers.arxiv_2509_05782

end
