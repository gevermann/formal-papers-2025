module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18669.OptimalRatio

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_18669.InfiniteFamilies.Helpers
import TauCeti.Analysis.Convex.Exposed

/-!
# Regular $n$-Simplices ($n \ge 1$) and Tables 2–4 Optimal GCG Ratios

Formalization of the centered equilateral regular $n$-simplex in `EuclideanSpace ℝ (Fin n)`:
regularity (`Convex.IsRegularPolytope`), edge classification, edge length $\sqrt{2}$, parallel
diameter $\delta_\parallel = \sqrt{2}$, unique optimal ratio $1/2$, and Tables 2–4
specializations (tetrahedron, 5-cell, 5-simplex).

## Main declarations

- `regularSimplexVertex`, `regularSimplexVertex_def`, `regularSimplexHull`,
  `regularSimplexHull_def`, `isPolytope_regularSimplexHull`,
  `isFullDimensional_regularSimplexHull`, `regularSimplexHull_subset_closedBall`,
  `extremePoints_regularSimplexHull`, `isRegularPolytope_regularSimplexHull`,
  `isEdge_regularSimplexHull_iff`, `edgeLength_regularSimplexHull`,
  `deltaParallel_regularSimplexHull`, `isOptimalRatio_regularSimplexHull`.
- **Tables 2–4 specializations**: `isOptimalRatio_tetrahedron`, `isOptimalRatio_fiveCell`,
  `isOptimalRatio_fiveSimplex`.

## Source correspondence

Corresponds to `main.tex`, Section 5, Tables 2–4 (lines 481, 499,
516).
-/

public section

open Set TopologicalSpace Metric
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2505_18669

section RegularSimplex

private noncomputable def simplexOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private noncomputable def simplexSumSubmodule (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℝ ∙ simplexOnesVec n)ᗮ

private lemma mem_simplexSumSubmodule_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ simplexSumSubmodule n ↔ ∑ i : Fin (n + 1), x i = 0 := by
  rw [simplexSumSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_left,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, simplexOnesVec]

private noncomputable def simplexOrthoBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (simplexSumSubmodule n) :=
  (stdOrthonormalBasis ℝ (simplexSumSubmodule n)).reindex <|
    finCongr <| by
      have hne : simplexOnesVec n ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) h
        simp [simplexOnesVec] at h0
      have hadd := (ℝ ∙ simplexOnesVec n).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd
      change 1 + Module.finrank ℝ (simplexSumSubmodule n) = n + 1 at hadd; omega

/-- Canonical centered regular `n`-simplex vertex `i : Fin (n + 1)` in `EuclideanSpace ℝ (Fin n)`.
-/
@[expose] noncomputable def regularSimplexVertex (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  let ones : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let hfin : Module.finrank ℝ (ℝ ∙ ones)ᗮ = n := by
    have hne : ones ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) h; simp [ones] at h0
    have hadd := (ℝ ∙ ones).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd; omega
  let bas := (stdOrthonormalBasis ℝ (ℝ ∙ ones)ᗮ).reindex (finCongr hfin)
  bas.repr ⟨EuclideanSpace.single i (1 : ℝ) - ((n : ℝ) + 1)⁻¹ • ones, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
    have h1 : ∑ j : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1))) j = 1 := by simp [PiLp.single_apply]
    have h2 : ∑ _j : Fin (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by simp
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [dotProduct, star_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ones, h1, h2]
    field_simp [hn]; ring⟩

/-- Definitional unfolding of `regularSimplexVertex`. -/
theorem regularSimplexVertex_def (n : ℕ) (i : Fin (n + 1)) :
    regularSimplexVertex n i =
      let ones : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let hfin : Module.finrank ℝ (ℝ ∙ ones)ᗮ = n := by
        have hne : ones ≠ 0 := fun h ↦ by
          have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0) h
          simp [ones] at h0
        have hadd := (ℝ ∙ ones).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd; omega
      let bas := (stdOrthonormalBasis ℝ (ℝ ∙ ones)ᗮ).reindex (finCongr hfin)
      bas.repr ⟨EuclideanSpace.single i (1 : ℝ) - ((n : ℝ) + 1)⁻¹ • ones, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          EuclideanSpace.inner_eq_star_dotProduct]
        have h1 : ∑ j : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ) :
            EuclideanSpace ℝ (Fin (n + 1))) j = 1 := by simp [PiLp.single_apply]
        have h2 : ∑ _j : Fin (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by simp
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [dotProduct, star_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ones, h1, h2]
        field_simp [hn]; ring⟩ := rfl

/-- Closed convex hull of the canonical centered regular `n`-simplex in `EuclideanSpace ℝ (Fin n)`.
-/
@[expose] noncomputable def regularSimplexHull (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range (regularSimplexVertex n))

/-- Definitional unfolding of `regularSimplexHull`. -/
theorem regularSimplexHull_def (n : ℕ) :
    regularSimplexHull n = convexHull ℝ (Set.range (regularSimplexVertex n)) := rfl

private lemma regularSimplexVertex_eq_repr (n : ℕ) (i : Fin (n + 1)) :
    regularSimplexVertex n i = (simplexOrthoBasis n).repr
      ⟨EuclideanSpace.single i (1 : ℝ) - ((n : ℝ) + 1)⁻¹ • simplexOnesVec n,
        (mem_simplexSumSubmodule_iff.mpr <| by
          have h1 : ∑ j : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ) :
              EuclideanSpace ℝ (Fin (n + 1))) j = 1 := by simp [PiLp.single_apply]
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            h1, simplexOnesVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
          field_simp [hn]; ring)⟩ := rfl

private lemma inner_regularSimplexVertex (n : ℕ) (i j : Fin (n + 1)) :
    ⟪regularSimplexVertex n i, regularSimplexVertex n j⟫ =
      (if i = j then 1 else 0) - 1 / ((n : ℝ) + 1) := by
  rw [regularSimplexVertex_eq_repr, regularSimplexVertex_eq_repr,
    (simplexOrthoBasis n).repr.inner_map_map, Submodule.coe_inner]
  simp only [inner_sub_left, inner_sub_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, simplexOnesVec, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs <;> · field_simp [hn]; ring

private lemma dist_regularSimplexVertex {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    dist (regularSimplexVertex n i) (regularSimplexVertex n j) = Real.sqrt 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_regularSimplexVertex n i i, inner_regularSimplexVertex n j j,
    inner_regularSimplexVertex n i j]
  simp [hij]; ring_nf

private lemma norm_regularSimplexVertex_sq (n : ℕ) (i : Fin (n + 1)) :
    ‖regularSimplexVertex n i‖ ^ 2 = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_regularSimplexVertex n i i,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]; ring

private lemma affineIndependent_regularSimplexVertex (n : ℕ) :
    AffineIndependent ℝ (regularSimplexVertex n) := by
  have horth : Orthonormal ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal
  have haff0 : AffineIndependent ℝ (fun i : Fin (n + 1) ↦
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))) := by
    simpa [EuclideanSpace.basisFun_apply] using horth.linearIndependent.affineIndependent
  have haff1 : AffineIndependent ℝ (fun i : Fin (n + 1) ↦
      -(((n : ℝ) + 1)⁻¹ • simplexOnesVec n) +ᵥ
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (affineIndependent_vadd (k := ℝ)).mpr haff0
  let φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((simplexSumSubmodule n).subtype.comp
      (simplexOrthoBasis n).repr.symm.toLinearMap).toAffineMap
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp (simplexOrthoBasis n).repr.symm.injective
  have hcomp : φ ∘ regularSimplexVertex n = fun i ↦
      -(((n : ℝ) + 1)⁻¹ • simplexOnesVec n) +ᵥ
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) := by
    ext i j; rw [Function.comp_apply, regularSimplexVertex_eq_repr]
    change (((simplexOrthoBasis n).repr.symm ((simplexOrthoBasis n).repr ⟨_, _⟩) :
      simplexSumSubmodule n) : EuclideanSpace ℝ (Fin (n + 1))) j = _
    rw [LinearIsometryEquiv.symm_apply_apply]; dsimp; rw [sub_eq_add_neg, add_comm]
  exact (φ.affineIndependent_iff hφ_inj).mp (hcomp.symm ▸ haff1)

private noncomputable def regularSimplex (n : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
  ⟨regularSimplexVertex n, affineIndependent_regularSimplexVertex n⟩

private lemma regularSimplex_closedSimplex (n : ℕ) :
    (regularSimplex n).closedSimplex = regularSimplexHull n :=
  (Affine.Simplex.closedSimplex_def (regularSimplex n)).symm ▸ rfl

/-- `regularSimplexHull n` is a convex polytope for every `n : ℕ`. -/
theorem isPolytope_regularSimplexHull (n : ℕ) :
    Convex.IsPolytope (regularSimplexHull n) := by
  classical
  exact ⟨Finset.univ.image (regularSimplexVertex n), by
    rw [regularSimplexHull_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩

/-- `regularSimplexHull n` is full-dimensional in `EuclideanSpace ℝ (Fin n)`. -/
theorem isFullDimensional_regularSimplexHull (n : ℕ) :
    Convex.IsFullDimensional (regularSimplexHull n) := by
  rw [Convex.isFullDimensional_iff, regularSimplexHull_def, affineSpan_convexHull, eq_top_iff]
  have hdir : (affineSpan ℝ (Set.range (regularSimplexVertex n))).direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, finrank_euclideanSpace_fin]
    exact (regularSimplex n).independent.finrank_vectorSpan (Fintype.card_fin _)
  intro x _
  have hv : x -ᵥ regularSimplexVertex n 0 ∈
      (affineSpan ℝ (Set.range (regularSimplexVertex n))).direction := hdir ▸ Submodule.mem_top
  simpa [vsub_eq_sub, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hv
    (subset_affineSpan ℝ _ (mem_range_self 0))

/-- `regularSimplexHull n` is contained in the closed unit ball around `0`. -/
theorem regularSimplexHull_subset_closedBall (n : ℕ) :
    regularSimplexHull n ⊆ Metric.closedBall 0 1 := by
  refine convexHull_min ?_ (convex_closedBall 0 1)
  rintro _ ⟨i, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖regularSimplexVertex n i‖ ^ 2 ≤ 1 := by
    rw [norm_regularSimplexVertex_sq n i]; exact (div_le_one (by positivity)).mpr (by linarith)
  nlinarith [norm_nonneg (regularSimplexVertex n i)]

/-- The extreme points of `regularSimplexHull n` are its `n + 1` vertices. -/
theorem extremePoints_regularSimplexHull (n : ℕ) :
    (regularSimplexHull n).extremePoints ℝ = Set.range (regularSimplexVertex n) := by
  rw [← regularSimplex_closedSimplex n, Convex.extremePoints_closedSimplex]; rfl

private noncomputable def simplexPermLinIsoSub {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    simplexSumSubmodule n ≃ₗᵢ[ℝ] simplexSumSubmodule n :=
  let P : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hmem : ∀ x ∈ simplexSumSubmodule n, P x ∈ simplexSumSubmodule n := fun x hx ↦ by
    rw [mem_simplexSumSubmodule_iff] at hx ⊢
    simpa [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using
      (Equiv.sum_comp σ.symm (fun i ↦ x i)).trans hx
  have hsymm : ∀ x ∈ simplexSumSubmodule n, P.symm x ∈ simplexSumSubmodule n := fun x hx ↦ by
    rw [mem_simplexSumSubmodule_iff] at hx ⊢
    simpa [P, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'] using (Equiv.sum_comp σ (fun i ↦ x i)).trans hx
  { toFun := fun x ↦ ⟨P x.1, hmem x.1 x.2⟩
    invFun := fun x ↦ ⟨P.symm x.1, hsymm x.1 x.2⟩
    left_inv := fun x ↦ Subtype.ext (P.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (P.apply_symm_apply x.1)
    map_add' := fun x y ↦ Subtype.ext (P.map_add x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (P.map_smul c x.1)
    norm_map' := fun x ↦ P.norm_map x.1 }

private noncomputable def simplexPermLinIso {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (simplexOrthoBasis n).repr.symm.trans
    ((simplexPermLinIsoSub σ).trans (simplexOrthoBasis n).repr)

private lemma simplexPermLinIso_vertex {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexPermLinIso σ (regularSimplexVertex n i) = regularSimplexVertex n (σ i) := by
  rw [regularSimplexVertex_eq_repr, regularSimplexVertex_eq_repr, simplexPermLinIso,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  congr 1; apply Subtype.ext
  have hones : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ (simplexOnesVec n) =
      simplexOnesVec n := by
    ext j; simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', simplexOnesVec]
  change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ _ = _
  simp only [map_sub, map_smul, EuclideanSpace.piLpCongrLeft_single, hones]

/-- For every `n : ℕ`, `regularSimplexHull n` is a regular polytope. -/
theorem isRegularPolytope_regularSimplexHull (n : ℕ) :
    Convex.IsRegularPolytope (regularSimplexHull n) := by
  classical
  let s := regularSimplex n
  let F₀ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ convexHull ℝ (regularSimplexVertex n '' (Finset.Iic k : Set (Fin (n + 1))))
  refine isRegularPolytope_of_gradedFlag_transitive (isPolytope_regularSimplexHull n)
    (isFullDimensional_regularSimplexHull n) finrank_euclideanSpace_fin (F₀ := F₀) fun F hF ↦ ?_
  have hI_ex : ∀ k : Fin (n + 1), ∃ I : Finset (Fin (n + 1)),
      F k = convexHull ℝ (regularSimplexVertex n '' (I : Set (Fin (n + 1)))) ∧
        I.card = (k : ℕ) + 1 := by
    intro k
    have hFk : Convex.IsFace s.closedSimplex (F k) := by
      simpa [s, regularSimplex_closedSimplex n] using hF.isFace k
    obtain ⟨I, hFI⟩ := (Convex.isFace_closedSimplex_iff s).mp hFk
    let If : Finset (Fin (n + 1)) := I.toFinite.toFinset
    have hIf : (If : Set (Fin (n + 1))) = I := Set.Finite.coe_toFinset _
    have hne : If.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hI0 : I = ∅ := by rw [← hIf, h]; simp
      obtain ⟨x, hx⟩ := hF.nonempty k; simp [hFI, hI0] at hx
    let m : ℕ := If.card - 1
    have hm : m + 1 = If.card := Nat.sub_add_cancel hne.card_pos
    let e : Fin (m + 1) ≃ If := (finCongr hm).trans If.equivFin.symm
    let t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) m :=
      ⟨fun i ↦ s.points (e i).1,
        s.independent.comp_embedding (e.toEmbedding.trans (Function.Embedding.subtype _))⟩
    have htr : Set.range t.points = s.points '' (If : Set (Fin (n + 1))) := by
      ext x; simp only [t, Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩,
        fun ⟨j, hj, hjx⟩ ↦ ⟨e.symm ⟨j, hj⟩, by simpa using hjx⟩⟩
    have hdim : Convex.affineDim (F k) = m := by
      rw [hFI, ← hIf, Convex.affineDim_def, ← htr, ← direction_affineSpan,
        affineSpan_convexHull, direction_affineSpan]
      exact t.independent.finrank_vectorSpan (Fintype.card_fin _)
    have hkd : Convex.affineDim (F k) = k := hF.affineDim_eq k
    exact ⟨If, by rwa [hIf], by omega⟩
  choose I hFI hIcard using hI_ex
  have hI_mono : ∀ {a b : Fin (n + 1)}, a ≤ b → I a ⊆ I b := fun {a b} hab j hj ↦ by
    have hmem : s.points j ∈ F b :=
      hF.monotone hab (by rw [hFI a]; exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    rw [hFI b] at hmem
    change s.points j ∈ convexHull ℝ (s.points '' (I b : Set (Fin (n + 1)))) at hmem
    have hmem' : s.points j ∈ s.faceSet (I b) := by simpa [Affine.Simplex.faceSet_def] using hmem
    exact (s.point_mem_faceSet_iff).mp hmem'
  let pick : (k : Fin (n + 1)) →
      {x : Fin (n + 1) // x ∈ I k ∧ ∀ j : Fin (n + 1), j < k → x ∉ I j} := fun k ↦ by
    have hkl := k.isLt
    by_cases hk0 : (k : ℕ) = 0
    · have hne : (I k).Nonempty := Finset.card_pos.mp (by rw [hIcard k]; omega)
      exact ⟨hne.choose, hne.choose_spec, fun j hj ↦ absurd (Fin.lt_def.mp hj) (by omega)⟩
    · let k' : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      have hk'val : (k' : ℕ) = (k : ℕ) - 1 := rfl
      have hsub : I k' ⊆ I k := hI_mono (Fin.mk_le_mk.mpr (by omega))
      have hdiff : (I k \ I k').Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hsub, hIcard k, hIcard k', hk'val]; omega)
      exact ⟨hdiff.choose, (Finset.mem_sdiff.mp hdiff.choose_spec).1, fun j hj hxj ↦
        (Finset.mem_sdiff.mp hdiff.choose_spec).2
          (hI_mono (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp hj; omega)) hxj)⟩
  let f : Fin (n + 1) → Fin (n + 1) := fun k ↦ (pick k).1
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have heq : (pick a).1 = (pick b).1 := hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim ((pick b).2.2 a hlt (heq ▸ (pick a).2.1))
    · rfl
    · exact False.elim ((pick a).2.2 b hgt (heq.symm ▸ (pick b).2.1))
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  let L := simplexPermLinIso σ
  have hL_pt (i : Fin (n + 1)) : L (regularSimplexVertex n i) = regularSimplexVertex n (σ i) :=
    simplexPermLinIso_vertex σ i
  have hL_hull : L.toAffineIsometryEquiv '' regularSimplexHull n = regularSimplexHull n := by
    change L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap '' regularSimplexHull n = _
    rw [regularSimplexHull_def,
      (L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨σ i, (hL_pt i).symm.trans hy⟩,
      fun ⟨j, hj⟩ ↦ ⟨regularSimplexVertex n (σ.symm j), ⟨σ.symm j, rfl⟩,
        by change L (regularSimplexVertex n (σ.symm j)) = y
           rw [hL_pt, Equiv.apply_symm_apply, hj]⟩⟩
  refine ⟨L.toAffineIsometryEquiv, hL_hull, fun k ↦ ?_⟩
  have hσ_img : (Finset.Iic k).image σ = I k := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact hI_mono (Finset.mem_Iic.mp hj) (pick j).2.1)
    (by rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, hIcard k])
  change L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap '' F₀ k = F k
  dsimp only [F₀]; rw [(L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull, hFI k]
  congr 1; ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨σ j, Finset.mem_coe.mpr (hσ_img ▸ Finset.mem_image_of_mem σ hj), (hL_pt j).symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, ← hσ_img, Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx; exact ⟨regularSimplexVertex n j, ⟨j, hj, rfl⟩, hL_pt j⟩

/-- Every pair of distinct vertices of `regularSimplexHull n` spans an edge. -/
theorem isEdge_regularSimplexHull_iff {n : ℕ} {i j : Fin (n + 1)} :
    Convex.IsEdge (regularSimplexHull n)
      (segment ℝ (regularSimplexVertex n i) (regularSimplexVertex n j)) ↔ i ≠ j := by
  constructor
  · intro hedge heq; subst heq; exact (ne_of_isEdge_segment hedge) rfl
  · intro hij
    have hface : Convex.IsFace (regularSimplexHull n)
        (segment ℝ (regularSimplexVertex n i) (regularSimplexVertex n j)) := by
      rw [← regularSimplex_closedSimplex n, Convex.isFace_closedSimplex_iff]
      refine ⟨{i, j}, ?_⟩
      change segment ℝ ((regularSimplex n).points i) ((regularSimplex n).points j) =
        convexHull ℝ ((regularSimplex n).points '' {i, j})
      rw [Set.image_pair, convexHull_pair]
    rw [Convex.isEdge_iff, Convex.isKFace_iff]
    refine ⟨hface, ⟨_, left_mem_segment ℝ _ _⟩, ?_⟩
    rw [Convex.affineDim_def, ifVectorSpan_segment_eq_span_singleton, finrank_span_singleton]
    exact sub_ne_zero.mpr (((regularSimplex n).independent.injective.ne hij).symm)

/-- Edge length of `regularSimplexHull n` (`1 ≤ n`): $\ell = \sqrt{2}$. -/
theorem edgeLength_regularSimplexHull {n : ℕ} (hn : 1 ≤ n) :
    edgeLength (regularSimplexHull n) = Real.sqrt 2 := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hedge := isEdge_regularSimplexHull_iff.mpr hne
  have heq := isRegularPolytope_equilateral (isRegularPolytope_regularSimplexHull n)
    (isFullDimensional_regularSimplexHull n) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hmem : regularSimplexVertex n i1 - regularSimplexVertex n i0 ∈
      edgeDiffVectors (regularSimplexHull n) := by
    refine ⟨_, ?_, _, ?_, (regularSimplex n).independent.injective.ne hne.symm, ?_, rfl⟩
    · rw [extremePoints_regularSimplexHull]; exact mem_range_self i1
    · rw [extremePoints_regularSimplexHull]; exact mem_range_self i0
    · rw [segment_symm]; exact hedge
  rw [← heq _ hmem, ← dist_eq_norm]; exact dist_regularSimplexVertex hne.symm

/-- Parallel diameter of `regularSimplexHull n` (`1 ≤ n`): $\delta_\parallel = \sqrt{2}$. -/
theorem deltaParallel_regularSimplexHull {n : ℕ} (hn : 1 ≤ n) :
    deltaParallel (regularSimplexHull n) = Real.sqrt 2 := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hdist : ‖regularSimplexVertex n i1 - regularSimplexVertex n i0‖ = Real.sqrt 2 := by
    rw [← dist_eq_norm]; exact dist_regularSimplexVertex hne.symm
  have hu : regularSimplexVertex n i0 ∈ (regularSimplexHull n).extremePoints ℝ := by
    rw [extremePoints_regularSimplexHull]; exact mem_range_self i0
  have hv : regularSimplexVertex n i1 ∈ (regularSimplexHull n).extremePoints ℝ := by
    rw [extremePoints_regularSimplexHull]; exact mem_range_self i1
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope
      (isRegularPolytope_regularSimplexHull n) (isFullDimensional_regularSimplexHull n)
      (by rw [finrank_euclideanSpace_fin]; exact hn)
      hu hv (isEdge_regularSimplexHull_iff.mpr hne),
    directionalWidth_eq_extremePoints (isPolytope_regularSimplexHull n),
    extremePoints_regularSimplexHull, directionalWidth_def]
  let S := (fun x : EuclideanSpace ℝ (Fin n) ↦
    ⟪x, ‖regularSimplexVertex n i1 - regularSimplexVertex n i0‖⁻¹ •
      (regularSimplexVertex n i1 - regularSimplexVertex n i0)⟫) ''
    Set.range (regularSimplexVertex n)
  have hinner : ∀ j : Fin (n + 1),
      ⟪regularSimplexVertex n j, ‖regularSimplexVertex n i1 - regularSimplexVertex n i0‖⁻¹ •
        (regularSimplexVertex n i1 - regularSimplexVertex n i0)⟫ =
      ((if j = i1 then (1 : ℝ) else 0) - (if j = i0 then 1 else 0)) / Real.sqrt 2 := fun j ↦ by
    rw [real_inner_smul_right, inner_sub_right, hdist, inner_regularSimplexVertex,
      inner_regularSimplexVertex]
    ring
  have hle : ∀ x ∈ S, x ≤ 1 / Real.sqrt 2 := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; change ⟪regularSimplexVertex n j, _⟫ ≤ 1 / Real.sqrt 2
    rw [hinner j]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 2)
    by_cases h1 : j = i1 <;> by_cases h0 : j = i0 <;> simp_all
  have hge : ∀ x ∈ S, -1 / Real.sqrt 2 ≤ x := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; change -1 / Real.sqrt 2 ≤ ⟪regularSimplexVertex n j, _⟫
    rw [hinner j]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 2)
    by_cases h1 : j = i1 <;> by_cases h0 : j = i0 <;> simp_all
  have hmem1 : 1 / Real.sqrt 2 ∈ S := ⟨regularSimplexVertex n i1, mem_range_self i1, by
    change ⟪regularSimplexVertex n i1, _⟫ = _; rw [hinner i1]; simp [hne.symm]⟩
  have hmem0 : -1 / Real.sqrt 2 ∈ S := ⟨regularSimplexVertex n i0, mem_range_self i0, by
    change ⟪regularSimplexVertex n i0, _⟫ = _; rw [hinner i0]; simp [hne]⟩
  rw [le_antisymm (csSup_le ⟨_, hmem1⟩ hle) (le_csSup ⟨_, hle⟩ hmem1),
    le_antisymm (csInf_le ⟨_, hge⟩ hmem0) (le_csInf ⟨_, hmem0⟩ hge)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]; nlinarith [hsq2]

/-- Optimal ratio of `regularSimplexHull n` (`1 ≤ n`): $r_{\mathrm{opt}} = 1 / 2$ (unique). -/
theorem isOptimalRatio_regularSimplexHull {n : ℕ} (hn : 1 ≤ n) :
    deltaParallel (regularSimplexHull n) = edgeLength (regularSimplexHull n) ∧
      optimalRatioFormula (regularSimplexHull n) = 1 / 2 ∧
      IsOptimalRatio (regularSimplexHull n) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularSimplexHull n) r ↔ r = 1 / 2 := by
  have hℓ := edgeLength_regularSimplexHull hn
  have hδ := deltaParallel_regularSimplexHull hn
  have hopt : optimalRatioFormula (regularSimplexHull n) = 1 / 2 := by
    rw [optimalRatioFormula_def, hδ, hℓ]; have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; ring
  have hsep : ∀ u ∈ (regularSimplexHull n).extremePoints ℝ,
      ∀ v ∈ (regularSimplexHull n).extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge (regularSimplexHull n) (segment ℝ u v) →
      2 * (1 : ℝ) ≤ (deltaParallel (regularSimplexHull n) /
        edgeLength (regularSimplexHull n)) * dist u v := by
    intro u hu v hv huv hnot
    rw [extremePoints_regularSimplexHull] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact False.elim (hnot (isEdge_regularSimplexHull_iff.mpr
      fun hij ↦ huv (congrArg _ hij)))
  have hmain := isOptimalRatio_optimalRatioFormula_of_ball_separation
    (isRegularPolytope_regularSimplexHull n) (isFullDimensional_regularSimplexHull n)
    (by rw [finrank_euclideanSpace_fin]; exact hn) (regularSimplexHull_subset_closedBall n) hsep
  have huniq := isOptimalRatio_iff_eq_of_ball_separation
    (isRegularPolytope_regularSimplexHull n) (isFullDimensional_regularSimplexHull n)
    (by rw [finrank_euclideanSpace_fin]; exact hn) (regularSimplexHull_subset_closedBall n) hsep
  rw [hopt] at hmain huniq
  exact ⟨hδ.trans hℓ.symm, hopt, hmain, huniq⟩

/-- Table 2 (Regular tetrahedron, $n = 3$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_tetrahedron :
    edgeLength (regularSimplexHull 3) = Real.sqrt 2 ∧
      deltaParallel (regularSimplexHull 3) = Real.sqrt 2 ∧
      IsOptimalRatio (regularSimplexHull 3) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularSimplexHull 3) r ↔ r = 1 / 2 :=
  ⟨edgeLength_regularSimplexHull (by omega), deltaParallel_regularSimplexHull (by omega),
    (isOptimalRatio_regularSimplexHull (by omega)).2.2⟩

/-- Table 3 (Regular 5-cell, $n = 4$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_fiveCell :
    edgeLength (regularSimplexHull 4) = Real.sqrt 2 ∧
      deltaParallel (regularSimplexHull 4) = Real.sqrt 2 ∧
      IsOptimalRatio (regularSimplexHull 4) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularSimplexHull 4) r ↔ r = 1 / 2 :=
  ⟨edgeLength_regularSimplexHull (by omega), deltaParallel_regularSimplexHull (by omega),
    (isOptimalRatio_regularSimplexHull (by omega)).2.2⟩

/-- Table 4 (Regular 5-simplex, $n = 5$): $\delta_\parallel = \ell = \sqrt{2}$ and
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_fiveSimplex :
    edgeLength (regularSimplexHull 5) = Real.sqrt 2 ∧
      deltaParallel (regularSimplexHull 5) = Real.sqrt 2 ∧
      IsOptimalRatio (regularSimplexHull 5) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularSimplexHull 5) r ↔ r = 1 / 2 :=
  ⟨edgeLength_regularSimplexHull (by omega), deltaParallel_regularSimplexHull (by omega),
    (isOptimalRatio_regularSimplexHull (by omega)).2.2⟩

end RegularSimplex

end Papers.arxiv_2505_18669
