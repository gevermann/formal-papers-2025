module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ProjectionEquality
public import Papers.arxiv_2505_24526.ZonotopeInclusion

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Dual-Ball Sandwich Models and Sufficiency for Maximal Projection Constant Spaces

This module develops the dual-unit-ball models and proves the sufficiency half (`⟸`) of
Theorem 1.2 from Tomasz Kobos, *Spaces with the maximal projection constant
revisited* (`arXiv:2505.24526v2`), under standard Lean axioms:

1. We define `euclideanDualBall 𝕜 e` for any `𝕜`-linear identification
   `e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` under Kobos's inner-product pairing
   `<e x, v> = ⟪v, e x⟫_𝕜`, prove the bipolar formula for finite absolutely convex hulls, and
   establish exact equivalence between:
   - the intrinsic `StrongDual 𝕜 X` unit-ball sandwich
     `absconv(w) ⊆ T '' Metric.closedBall 0 1 ⊆ (n / (d * δ_𝕜(n))) • balancedZonotope 𝕜 w`,
   - the coordinate `euclideanDualBall 𝕜 e` sandwich, and
   - the explicit norm formula `‖x‖ = sSup ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K)`.
2. Using the finite-rank nuclear Chalmers–Metcalf trace bound on `lp (fun _ : ℕ ↦ 𝕜) ∞` from
   `PaperLib.Analysis.BanachLocalTheory.ChalmersMetcalf` together with Lemma 3.1
   (`IsMaximalETF.eq_smul_sum_scalarSign`), we prove that every `n`-dimensional `𝕜`-normed space
   whose dual unit ball satisfies this sandwich attains `konigTomczakBound 𝕜 n` (and hence
   `maxProjectionConstant 𝕜 n`).

## Main declarations

- `Papers.arxiv_2505_24526.euclideanDualBall`: the dual unit ball in
  `EuclideanSpace 𝕜 (Fin n)` induced by `e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`.
- `Papers.arxiv_2505_24526.euclideanDualBall_eq_convexHull_balancedHull_of_norm_eq`: bipolar
  characterization of `euclideanDualBall 𝕜 e` for finitely generated norms.
- `Papers.arxiv_2505_24526.strongDual_sandwich_iff_euclideanDualBall_sandwich`,
  `Papers.arxiv_2505_24526.strongDual_sandwich_iff_exists_norm_eq`: equivalence of the three
  formulations of the dual-ball sandwich condition in Theorem 1.2.
- `Papers.arxiv_2505_24526.projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich`,
  `Papers.arxiv_2505_24526.projectionConstant_eq_maxProjectionConstant_of_strongDual_sandwich`:
  sufficiency half (`⟸`) of Theorem 1.2.

## Source correspondence

Corresponds to Theorem 1.2 (`\label{twrchar}`, lines 135–139), `\label{normateza}` (line 502),
and the sufficiency proof in Sections 3–4 of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Pointwise

universe u v

/-! ### 1. Euclidean Dual Unit Ball, Riesz Representation, and Coordinate Conjugation -/

section DualBallModels

/-- The dual unit ball in `EuclideanSpace 𝕜 (Fin n)` associated with a `𝕜`-seminormed space `X`
via a linear equivalence `e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`, under Kobos's inner-product
pairing `<e x, v> = ⟪v, e x⟫_𝕜`. -/
def euclideanDualBall (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    Set (EuclideanSpace 𝕜 (Fin n)) :=
  {v : EuclideanSpace 𝕜 (Fin n) | ∀ x : X, ‖⟪v, e x⟫_𝕜‖ ≤ ‖x‖}

theorem euclideanDualBall_def (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    euclideanDualBall 𝕜 e =
      {v : EuclideanSpace 𝕜 (Fin n) | ∀ x : X, ‖⟪v, e x⟫_𝕜‖ ≤ ‖x‖} := by rfl

@[simp, grind =]
theorem mem_euclideanDualBall_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    {v : EuclideanSpace 𝕜 (Fin n)} :
    v ∈ euclideanDualBall 𝕜 e ↔ ∀ x : X, ‖⟪v, e x⟫_𝕜‖ ≤ ‖x‖ := Iff.rfl

private lemma euclideanSpace_eq_sum_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (z : EuclideanSpace 𝕜 (Fin n)) :
    z = ∑ r : Fin n, z r • PiLp.single 2 r (1 : 𝕜) := by
  ext s
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private lemma exists_re_inner_eq_of_strongDual {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (f : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    ∃ x₀ : EuclideanSpace 𝕜 (Fin n),
      ∀ z : EuclideanSpace 𝕜 (Fin n), RCLike.re ⟪z, x₀⟫_𝕜 = RCLike.re (f z) := by
  refine ⟨WithLp.toLp 2 fun r : Fin n ↦ conj (f (PiLp.single 2 r 1)), fun z ↦ ?_⟩
  have hinner : ⟪z, WithLp.toLp 2 fun r : Fin n ↦ conj (f (PiLp.single 2 r 1))⟫_𝕜 = conj (f z) := by
    conv_rhs => rw [euclideanSpace_eq_sum_single z, map_sum, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RCLike.inner_apply, map_smul, smul_eq_mul, map_mul]
    exact mul_comm _ _
  rw [hinner, RCLike.conj_re]

/-- Coordinatewise conjugation involution on `EuclideanSpace 𝕜 (Fin n)`. -/
def conjVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 fun r ↦ star (v r)

@[simp]
theorem conjVec_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) (r : Fin n) :
    conjVec v r = star (v r) := by
  simp [conjVec]

@[simp]
theorem conjVec_conjVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    conjVec (conjVec v) = v := by
  ext r; simp [conjVec]

theorem conjVec_add {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (u v : EuclideanSpace 𝕜 (Fin n)) :
    conjVec (u + v) = conjVec u + conjVec v := by
  ext r; simp [conjVec]

theorem conjVec_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (c : 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    conjVec (c • v) = star c • conjVec v := by
  ext r; simp [conjVec]

theorem conjVec_real_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (c : ℝ) (v : EuclideanSpace 𝕜 (Fin n)) :
    conjVec (c • v) = c • conjVec v := by
  rw [← algebraMap_smul 𝕜 c v, ← algebraMap_smul 𝕜 c (conjVec v), RCLike.algebraMap_eq_ofReal,
    conjVec_smul, RCLike.star_def, RCLike.conj_ofReal]

theorem inner_conjVec_conjVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u v : EuclideanSpace 𝕜 (Fin n)) :
    ⟪conjVec u, conjVec v⟫_𝕜 = star ⟪u, v⟫_𝕜 := by
  simp [PiLp.inner_apply, conjVec_apply, RCLike.inner_apply, RCLike.star_def]

@[simp]
theorem norm_conjVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (u : EuclideanSpace 𝕜 (Fin n)) :
    ‖conjVec u‖ = ‖u‖ := by
  have hsq : ‖conjVec u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      inner_conjVec_conjVec, RCLike.star_def, RCLike.conj_re]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem IsMaximalETF.comp_conjVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    IsMaximalETF 𝕜 (conjVec ∘ w) := by
  have hw' := hw
  rw [isMaximalETF_iff] at hw ⊢
  refine ⟨⟨hw.1.1, ?_⟩, ⟨hw.2.1, hw.2.2.1, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · ext r s
    have hmat := congrArg star (congrFun (congrFun hw.1.2 r) s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vectorMatrix_apply,
      Function.comp_apply, conjVec_apply, star_star, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_sum, star_mul'] at hmat ⊢
    refine hmat.trans ?_
    split_ifs <;> simp
  · simp [norm_conjVec, hw'.norm_eq_one j]
  · simp [inner_conjVec_conjVec, hw'.norm_inner_of_ne hjk.symm]

theorem image_conjVec_convexHull_balancedHull {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → EuclideanSpace 𝕜 (Fin n)) :
    conjVec '' convexHull ℝ (balancedHull 𝕜 (Set.range v)) =
      convexHull ℝ (balancedHull 𝕜 (Set.range (conjVec ∘ v))) := by
  cases nonempty_fintype ι
  ext y
  simp only [Set.mem_image, mem_convexHull_balancedHull_fintype_iff, Function.comp_apply]
  constructor
  · rintro ⟨x, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨fun i ↦ star (α i), by simpa using hα, ?_⟩
    ext r
    simp [conjVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨∑ i : ι, star (β i) • v i, ⟨fun i ↦ star (β i), by simpa using hβ, rfl⟩, ?_⟩
    ext r
    simp [conjVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]

theorem image_conjVec_smul_balancedZonotope {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → EuclideanSpace 𝕜 (Fin n)) :
    conjVec '' (c • balancedZonotope 𝕜 v) = c • balancedZonotope 𝕜 (conjVec ∘ v) := by
  ext y
  simp only [Set.mem_image, Set.mem_smul_set, mem_balancedZonotope_iff, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    refine ⟨∑ i : ι, star (a i) • conjVec (v i), ⟨fun i ↦ star (a i), fun i ↦ by simpa using ha i,
      rfl⟩, ?_⟩
    rw [conjVec_real_smul]
    congr 1
    ext r
    simp [conjVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨c • ∑ i : ι, star (b i) • v i,
      ⟨∑ i : ι, star (b i) • v i, ⟨fun i ↦ star (b i), fun i ↦ by simpa using hb i, rfl⟩, rfl⟩, ?_⟩
    rw [conjVec_real_smul]
    congr 1
    ext r
    simp [conjVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]

/-- Conjugating a `𝕜`-linear endomorphism of `EuclideanSpace 𝕜 (Fin n)` by `conjVec` produces a
`𝕜`-linear endomorphism. -/
def conjLinearMap {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (L : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toFun u := conjVec (L (conjVec u))
  map_add' u v := by rw [conjVec_add, map_add, conjVec_add]
  map_smul' c u := by rw [conjVec_smul, map_smul, conjVec_smul, star_star]; rfl

/-- Canonical `𝕜`-linear equivalence `StrongDual 𝕜 X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` induced by
`e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` on a finite-dimensional `𝕜`-normed space `X`. -/
noncomputable def strongDualEquivEuclidean {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    StrongDual 𝕜 X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toFun φ := WithLp.toLp 2 fun r : Fin n ↦ φ (e.symm (PiLp.single 2 r 1))
  map_add' _ _ := by ext r; simp
  map_smul' _ _ := by ext r; simp
  invFun u := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟪conjVec u, e x⟫_𝕜
      map_add' := fun x y ↦ by rw [map_add, inner_add_right]
      map_smul' := fun c x ↦ by rw [map_smul, inner_smul_right]; rfl }
  left_inv φ := by
    ext x
    change ⟪conjVec (WithLp.toLp 2 fun r ↦ φ (e.symm (PiLp.single 2 r 1))), e x⟫_𝕜 = φ x
    have hex : x = ∑ r : Fin n, (e x) r • e.symm (PiLp.single 2 r 1) := by
      apply e.injective
      rw [map_sum]
      ext s
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_rhs => rw [hex, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [conjVec, RCLike.inner_apply]
  right_inv u := by
    ext r
    change ⟪conjVec u, e (e.symm (PiLp.single 2 r 1))⟫_𝕜 = u r
    rw [e.apply_symm_apply, PiLp.inner_apply]
    rw [Finset.sum_eq_single r
      (fun s _ hsr ↦ by simp [hsr.symm]) (by simp)]
    simp [conjVec, RCLike.inner_apply]

theorem image_strongDualEquivEuclidean_closedBall {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    strongDualEquivEuclidean e '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 =
      conjVec '' euclideanDualBall 𝕜 e := by
  let Φ := strongDualEquivEuclidean e
  ext u
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, mem_euclideanDualBall_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨conjVec (Φ φ), fun x ↦ ?_, conjVec_conjVec _⟩
    have heq : ⟪conjVec (Φ φ), e x⟫_𝕜 = φ x :=
      congrArg (fun ψ : StrongDual 𝕜 X ↦ ψ x) (Φ.left_inv φ)
    rw [heq]
    exact (φ.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hφ)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Φ.symm (conjVec v), ?_, Φ.apply_symm_apply _⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖⟪conjVec (conjVec v), e x⟫_𝕜‖ ≤ ‖x‖
    rw [conjVec_conjVec]
    exact hv x

/-- Equivalence between the intrinsic `StrongDual 𝕜 X` unit-ball sandwich and the coordinate
`euclideanDualBall 𝕜 e` sandwich in Theorem 1.2. -/
theorem strongDual_sandwich_iff_euclideanDualBall_sandwich {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (_hn : 1 ≤ n) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    (∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      IsMaximalETF 𝕜 w ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
        T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ∧
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
        ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
          balancedZonotope 𝕜 w) ↔
    (∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      IsMaximalETF 𝕜 w ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆ T '' euclideanDualBall 𝕜 e ∧
      T '' euclideanDualBall 𝕜 e ⊆
        ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
          balancedZonotope 𝕜 w) := by
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_pos : 0 < d := by have := Matrix.self_le_gerzonBound 𝕜 (d := n); omega
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  let Φ := strongDualEquivEuclidean e
  constructor
  · rintro ⟨w, T₁, hw, hlow, hhigh⟩
    let L : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      conjLinearMap (T₁.comp Φ.symm.toLinearMap)
    have himg : L '' euclideanDualBall 𝕜 e =
        conjVec '' (T₁ '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) := by
      have hball := image_strongDualEquivEuclidean_closedBall e
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hmem : conjVec v ∈ Φ '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
          rw [hball]; exact ⟨v, hv, rfl⟩
        rcases hmem with ⟨φ, hφ, hφ_eq⟩
        refine ⟨T₁ φ, ⟨φ, hφ, rfl⟩, ?_⟩
        change conjVec (T₁ φ) = conjVec (T₁ (Φ.symm (conjVec v)))
        rw [← hφ_eq, Φ.symm_apply_apply]
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        have hmem : Φ φ ∈ conjVec '' euclideanDualBall 𝕜 e := by
          rw [← hball]; exact ⟨φ, hφ, rfl⟩
        rcases hmem with ⟨v, hv, hv_eq⟩
        refine ⟨v, hv, ?_⟩
        change conjVec (T₁ (Φ.symm (conjVec v))) = conjVec (T₁ φ)
        rw [hv_eq, Φ.symm_apply_apply]
    refine ⟨conjVec ∘ w, L, hw.comp_conjVec, ?_, ?_⟩
    · rw [← image_conjVec_convexHull_balancedHull w, himg]
      exact Set.image_mono hlow
    · rw [himg, ← image_conjVec_smul_balancedZonotope C₀ w]
      exact Set.image_mono hhigh
  · rintro ⟨w, T₂, hw, hlow, hhigh⟩
    let T₁ : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      (conjLinearMap T₂).comp Φ.toLinearMap
    have himg : T₁ '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 =
        conjVec '' (T₂ '' euclideanDualBall 𝕜 e) := by
      have hball := image_strongDualEquivEuclidean_closedBall e
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        have hmem : Φ φ ∈ conjVec '' euclideanDualBall 𝕜 e := by
          rw [← hball]; exact ⟨φ, hφ, rfl⟩
        rcases hmem with ⟨v, hv, hv_eq⟩
        refine ⟨T₂ v, ⟨v, hv, rfl⟩, ?_⟩
        change conjVec (T₂ v) = conjVec (T₂ (conjVec (Φ φ)))
        rw [← hv_eq, conjVec_conjVec]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hmem : conjVec v ∈ Φ '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
          rw [hball]; exact ⟨v, hv, rfl⟩
        rcases hmem with ⟨φ, hφ, hφ_eq⟩
        refine ⟨φ, hφ, ?_⟩
        change conjVec (T₂ (conjVec (Φ φ))) = conjVec (T₂ v)
        rw [hφ_eq, conjVec_conjVec]
    refine ⟨conjVec ∘ w, T₁, hw.comp_conjVec, ?_, ?_⟩
    · rw [← image_conjVec_convexHull_balancedHull w, himg]
      exact Set.image_mono hlow
    · rw [himg, ← image_conjVec_smul_balancedZonotope C₀ w]
      exact Set.image_mono hhigh

/-- Bipolar identification of `euclideanDualBall 𝕜 e` when the norm on `X` is generated by a finite
family `v : Fin M → EuclideanSpace 𝕜 (Fin n)` (`‖x‖ = ⨆ i, ‖⟪v i, e x⟫_𝕜‖`). -/
theorem euclideanDualBall_eq_convexHull_balancedHull_of_norm_eq {𝕜 : Type*} [RCLike 𝕜] {n M : ℕ}
    [Nonempty (Fin M)] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) (v : Fin M → EuclideanSpace 𝕜 (Fin n))
    (hnorm : ∀ x : X, ‖x‖ = ⨆ i : Fin M, ‖⟪v i, e x⟫_𝕜‖) :
    euclideanDualBall 𝕜 e = convexHull ℝ (balancedHull 𝕜 (Set.range v)) := by
  let K := convexHull ℝ (balancedHull 𝕜 (Set.range v))
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · by_contra hu_not
    have hK_comp : IsCompact K := isCompact_convexHull_balancedHull_range v
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨f, t, hft_K, htu⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hK_conv hK_comp.isClosed hu_not
    obtain ⟨x₀, hx₀⟩ := exists_re_inner_eq_of_strongDual f
    have ht_pos : 0 < t := by
      have h0K : (0 : EuclideanSpace 𝕜 (Fin n)) ∈ K :=
        mem_convexHull_balancedHull_fintype_iff.mpr ⟨0, by simp, by simp⟩
      simpa using hft_K 0 h0K
    have hsup_le : (⨆ i : Fin M, ‖⟪v i, x₀⟫_𝕜‖) ≤ t := by
      refine ciSup_le fun i ↦ ?_
      have hmem : scalarSign ⟪x₀, v i⟫_𝕜 • v i ∈ K := by
        apply subset_convexHull ℝ (balancedHull 𝕜 (Set.range v))
        rw [balancedHull_eq_iUnion]
        exact Set.mem_iUnion₂.mpr ⟨scalarSign ⟪x₀, v i⟫_𝕜, norm_scalarSign_le_one _, v i,
          ⟨i, rfl⟩, rfl⟩
      have hre : RCLike.re ⟪scalarSign ⟪x₀, v i⟫_𝕜 • v i, x₀⟫_𝕜 = ‖⟪v i, x₀⟫_𝕜‖ := by
        rw [inner_smul_left, ← RCLike.star_def, star_scalarSign, RCLike.star_def, inner_conj_symm,
          scalarSign_mul_self, RCLike.ofReal_re]
      rw [← hre, hx₀]
      exact (hft_K _ hmem).le
    have hu_gt : t < ‖⟪u, x₀⟫_𝕜‖ := by
      calc t < RCLike.re (f u) := htu
        _ = RCLike.re ⟪u, x₀⟫_𝕜 := (hx₀ u).symm
        _ ≤ ‖⟪u, x₀⟫_𝕜‖ := RCLike.re_le_norm _
    have hle := mem_euclideanDualBall_iff.mp hu (e.symm x₀)
    rw [e.apply_symm_apply, hnorm (e.symm x₀), e.apply_symm_apply] at hle
    linarith
  · rw [mem_convexHull_balancedHull_fintype_iff] at hu
    rcases hu with ⟨α, hα, rfl⟩
    rw [mem_euclideanDualBall_iff]
    intro x
    rw [sum_inner]
    calc ‖∑ i : Fin M, ⟪α i • v i, e x⟫_𝕜‖
        ≤ ∑ i : Fin M, ‖⟪α i • v i, e x⟫_𝕜‖ := norm_sum_le _ _
      _ = ∑ i : Fin M, ‖α i‖ * ‖⟪v i, e x⟫_𝕜‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, norm_mul, RCLike.norm_conj]
      _ ≤ ∑ i : Fin M, ‖α i‖ * ‖x‖ := by
          gcongr with i
          rw [hnorm x]
          exact le_ciSup (f := fun j : Fin M ↦ ‖⟪v j, e x⟫_𝕜‖) (Finite.bddAbove_range _) i
      _ = (∑ i : Fin M, ‖α i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖

/-- Surjectivity (and hence bijectivity) of any linear map `T : V →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`
from an `n`-dimensional space `V` whose image contains a maximal ETF `w`. -/
theorem bijective_of_range_maximalETF_subset {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 V = n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {T : V →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)} (hsub : Set.range w ⊆ LinearMap.range T) :
    Function.Bijective T := by
  have hsurj : Function.Surjective T := by
    intro z
    have htf := (hasTightFrameConstant_fintype_iff.mp (hw.hasTightFrameConstant hn)) z
    rw [← htf]
    exact Submodule.sum_mem (LinearMap.range T) fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hsub ⟨j, rfl⟩))
  have hfin : Module.finrank 𝕜 V = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    hdim.trans finrank_euclideanSpace_fin.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Equivalence between the intrinsic `StrongDual 𝕜 X` unit-ball sandwich and the explicit norm
formula `\label{normateza}` (`‖x‖ = sSup ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K)`). -/
theorem strongDual_sandwich_iff_exists_norm_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n) :
    (∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      IsMaximalETF 𝕜 w ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
        T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ∧
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
        ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
          balancedZonotope 𝕜 w) ↔
    (∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
        (K : Set (EuclideanSpace 𝕜 (Fin n)))
        (S : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      IsMaximalETF 𝕜 w ∧
      convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆ K ∧
      K ⊆ ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w ∧
      ∀ x : X, ‖x‖ = sSup ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K)) := by
  let bX := Module.finBasis 𝕜 X
  let e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    bX.equivFun.trans ((LinearEquiv.funCongrLeft 𝕜 𝕜 (finCongr hdim).symm).trans
      (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm)
  rw [strongDual_sandwich_iff_euclideanDualBall_sandwich hn e]
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_pos : 0 < d := by have := Matrix.self_le_gerzonBound 𝕜 (d := n); omega
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  constructor
  · rintro ⟨w, T, hw, hlow, hhigh⟩
    have hbij : Function.Bijective T := by
      refine bijective_of_range_maximalETF_subset hn finrank_euclideanSpace_fin hw ?_
      rintro _ ⟨j, rfl⟩
      have hmem : w j ∈ convexHull ℝ (balancedHull 𝕜 (Set.range w)) :=
        subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩)
      rcases hlow hmem with ⟨v, _, hv_eq⟩
      exact ⟨v, hv_eq⟩
    let eT : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      LinearEquiv.ofBijective T hbij
    let adjInv : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      LinearEquiv.ofLinearMap (LinearMap.adjoint eT.symm.toLinearMap)
        (LinearMap.adjoint eT.toLinearMap)
        (by ext z; simp [← LinearMap.adjoint_comp])
        (by ext z; simp [← LinearMap.adjoint_comp])
    let S : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := e.trans adjInv
    have hS_apply : ∀ x : X, S x = LinearMap.adjoint eT.symm.toLinearMap (e x) := fun _ ↦ rfl
    refine ⟨w, T '' euclideanDualBall 𝕜 e, S, hw, hlow, hhigh, fun x ↦ ?_⟩
    have himg : ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' (T '' euclideanDualBall 𝕜 e)) =
        (fun u ↦ ‖⟪u, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [hS_apply x, LinearMap.adjoint_inner_right]
        simp [eT]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨T u, ⟨u, hu, rfl⟩, ?_⟩
        rw [hS_apply x, LinearMap.adjoint_inner_right]
        simp [eT]
    rw [himg]
    have hne : ((fun u ↦ ‖⟪u, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e).Nonempty :=
      ⟨0, 0, by simp [mem_euclideanDualBall_iff], by simp⟩
    have hbdd : BddAbove ((fun u ↦ ‖⟪u, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e) := by
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact mem_euclideanDualBall_iff.mp hu x
    refine le_antisymm ?_ (csSup_le hne fun _ ⟨u, hu, hr⟩ ↦ hr ▸ mem_euclideanDualBall_iff.mp hu x)
    by_cases hx : x = 0
    · subst hx
      exact (norm_zero.trans_le (norm_nonneg _)).trans
        (le_csSup hbdd ⟨0, by simp [mem_euclideanDualBall_iff], rfl⟩)
    · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
      let Φ := strongDualEquivEuclidean e
      let u₀ := conjVec (Φ φ)
      have hu₀_mem : u₀ ∈ euclideanDualBall 𝕜 e := by
        have hmem : Φ φ ∈ conjVec '' euclideanDualBall 𝕜 e := by
          rw [← image_strongDualEquivEuclidean_closedBall e]
          exact ⟨φ, by simp [hφ_norm], rfl⟩
        rcases hmem with ⟨v, hv, hv_eq⟩
        have : u₀ = v := by
          dsimp [u₀]; rw [← hv_eq, conjVec_conjVec]
        rwa [this]
      have hu₀_val : ‖⟪u₀, e x⟫_𝕜‖ = ‖x‖ := by
        have h1 : ⟪u₀, e x⟫_𝕜 = φ x :=
          congrArg (fun ψ : StrongDual 𝕜 X ↦ ψ x) (Φ.left_inv φ)
        rw [h1, hφ_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
      exact hu₀_val ▸ le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩
  · rintro ⟨w, K, S, hw, hlow, hhigh, hnorm⟩
    have hK_ne : K.Nonempty :=
      ⟨w ⟨0, hd_pos⟩, hlow (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨⟨0, hd_pos⟩, rfl⟩))⟩
    have hK_bdd : ∀ x : X, BddAbove ((fun v ↦ ‖⟪v, S x⟫_𝕜‖) '' K) := by
      intro x
      have hZ_comp : IsCompact (C₀ • balancedZonotope 𝕜 w) :=
        (isCompact_balancedZonotope w).smul C₀
      obtain ⟨R, hR⟩ := hZ_comp.isBounded.subset_closedBall 0
      refine ⟨max 0 R * ‖S x‖, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hvR : ‖v‖ ≤ max 0 R := by
        have := Metric.mem_closedBall.mp (hR (hhigh hv))
        rw [dist_zero_right] at this
        exact this.trans (le_max_right 0 R)
      exact (norm_inner_le_norm v (S x)).trans
        (mul_le_mul_of_nonneg_right hvR (norm_nonneg _))
    have hsub_ball : K ⊆ euclideanDualBall 𝕜 S := by
      intro v hv
      rw [mem_euclideanDualBall_iff]
      intro x
      rw [hnorm x]
      exact le_csSup (hK_bdd x) ⟨v, hv, rfl⟩
    have hball_sub : euclideanDualBall 𝕜 S ⊆ C₀ • balancedZonotope 𝕜 w := by
      intro u hu
      by_contra hu_not
      have hZ_comp : IsCompact (C₀ • balancedZonotope 𝕜 w) :=
        (isCompact_balancedZonotope w).smul C₀
      have hZ_conv : Convex ℝ (C₀ • balancedZonotope 𝕜 w) := (convex_balancedZonotope w).smul C₀
      obtain ⟨f, t, hft_Z, htu⟩ :=
        RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hZ_conv hZ_comp.isClosed hu_not
      obtain ⟨y₀, hy₀⟩ := exists_re_inner_eq_of_strongDual f
      have hK_le : ∀ v ∈ K, ‖⟪v, y₀⟫_𝕜‖ ≤ t := by
        intro v hv
        have hbal : scalarSign ⟪y₀, v⟫_𝕜 • v ∈ C₀ • balancedZonotope 𝕜 w := by
          rcases hhigh hv with ⟨z, hz, rfl⟩
          have hcomm : scalarSign ⟪y₀, C₀ • z⟫_𝕜 • (C₀ • z) =
              C₀ • (scalarSign ⟪y₀, C₀ • z⟫_𝕜 • z) := by
            rw [← algebraMap_smul 𝕜 C₀ z, ← algebraMap_smul 𝕜 C₀, RCLike.algebraMap_eq_ofReal,
              smul_smul, smul_smul, mul_comm]
          rw [hcomm]
          exact Set.smul_mem_smul_set
            (balanced_balancedZonotope w _ (norm_scalarSign_le_one _) (Set.smul_mem_smul_set hz))
        have hre : RCLike.re ⟪scalarSign ⟪y₀, v⟫_𝕜 • v, y₀⟫_𝕜 = ‖⟪v, y₀⟫_𝕜‖ := by
          rw [inner_smul_left, ← RCLike.star_def, star_scalarSign, RCLike.star_def,
            inner_conj_symm, scalarSign_mul_self, RCLike.ofReal_re]
        rw [← hre, hy₀]
        exact (hft_Z _ hbal).le
      have hnorm_le : ‖S.symm y₀‖ ≤ t := by
        rw [hnorm (S.symm y₀), S.apply_symm_apply]
        exact csSup_le (hK_ne.image _) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ hK_le v hv
      have hu_gt : t < ‖⟪u, y₀⟫_𝕜‖ := by
        calc t < RCLike.re (f u) := htu
          _ = RCLike.re ⟪u, y₀⟫_𝕜 := (hy₀ u).symm
          _ ≤ ‖⟪u, y₀⟫_𝕜‖ := RCLike.re_le_norm _
      have hu_le := mem_euclideanDualBall_iff.mp hu (S.symm y₀)
      rw [S.apply_symm_apply] at hu_le
      linarith
    let U : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := e.symm.trans S
    let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      LinearMap.adjoint U.symm.toLinearMap
    have hT_img : T '' euclideanDualBall 𝕜 e = euclideanDualBall 𝕜 S := by
      ext v
      simp only [Set.mem_image, mem_euclideanDualBall_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩ x
        have hadj : ⟪LinearMap.adjoint U.symm.toLinearMap u, S x⟫_𝕜 = ⟪u, e x⟫_𝕜 := by
          rw [LinearMap.adjoint_inner_left]
          change ⟪u, e (S.symm (S x))⟫_𝕜 = ⟪u, e x⟫_𝕜
          rw [S.symm_apply_apply]
        rw [hadj]; exact hu x
      · intro hv
        refine ⟨LinearMap.adjoint U.toLinearMap v, fun x ↦ ?_, ?_⟩
        · have hadj : ⟪LinearMap.adjoint U.toLinearMap v, e x⟫_𝕜 = ⟪v, S x⟫_𝕜 := by
            rw [LinearMap.adjoint_inner_left]
            change ⟪v, S (e.symm (e x))⟫_𝕜 = ⟪v, S x⟫_𝕜
            rw [e.symm_apply_apply]
          rw [hadj]; exact hv x
        · change (LinearMap.adjoint U.symm.toLinearMap) (LinearMap.adjoint U.toLinearMap v) = v
          have hcomp : (LinearMap.adjoint U.symm.toLinearMap).comp
              (LinearMap.adjoint U.toLinearMap) = LinearMap.id := by
            rw [← LinearMap.adjoint_comp]
            have hid : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by ext; simp
            rw [hid, LinearMap.adjoint_id]
          exact LinearMap.congr_fun hcomp v
    exact ⟨w, T, hw, hT_img ▸ hlow.trans hsub_ball, hT_img ▸ hball_sub⟩

end DualBallModels

/-! ### 2. Sufficiency (`⟸`) of the Dual-Ball Sandwich in Theorem 1.2 -/

section Sufficiency

/-- Sufficiency half (`⟸`) of Theorem 1.2: if `2 ≤ n`, `Module.finrank 𝕜 X = n`,
and there exist a maximal ETF `w` in `EuclideanSpace 𝕜 (Fin n)` and a `𝕜`-linear map
`T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)` sandwiching the dual unit ball between
`convexHull ℝ (balancedHull 𝕜 (Set.range w))` and
`((n : ℝ) / (d * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w`, then
`(NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n`. -/
theorem projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hlow : convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1)
    (hhigh : T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w) :
    (NormedSpace.projectionConstant 𝕜 X).toReal = konigTomczakBound 𝕜 n := by
  classical
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let δ : ℝ := konigTomczakBound 𝕜 n
  let C₀ : ℝ := (n : ℝ) / ((d : ℝ) * δ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  have hmax_eq : maxProjectionConstant 𝕜 n = δ :=
    (maxProjectionConstant_eq_konigTomczakBound_iff 𝕜 hn).mpr (existsMaximalETF_iff.mpr ⟨w, hw⟩)
  refine le_antisymm ((le_maxProjectionConstant_of_finrank_eq X hdim).trans_eq hmax_eq) ?_
  have hdim_dual : Module.finrank 𝕜 (StrongDual 𝕜 X) = n := by
    let bX := Module.finBasis 𝕜 X
    let e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      bX.equivFun.trans ((LinearEquiv.funCongrLeft 𝕜 𝕜 (finCongr hdim).symm).trans
        (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm)
    exact (strongDualEquivEuclidean e).finrank_eq.trans finrank_euclideanSpace_fin
  have hbij : Function.Bijective T := by
    refine bijective_of_range_maximalETF_subset (by omega) hdim_dual hw ?_
    rintro _ ⟨j, rfl⟩
    have hmem : w j ∈ convexHull ℝ (balancedHull 𝕜 (Set.range w)) :=
      subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩)
    rcases hlow hmem with ⟨φ, _, hφ_eq⟩
    exact ⟨φ, hφ_eq⟩
  let eT : StrongDual 𝕜 X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := LinearEquiv.ofBijective T hbij
  have hφ_w_ex : ∀ j : Fin d, ∃ φ : StrongDual 𝕜 X, ‖φ‖ ≤ 1 ∧ eT φ = w j := fun j ↦ by
    have hmem : w j ∈ convexHull ℝ (balancedHull 𝕜 (Set.range w)) :=
      subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩)
    rcases hlow hmem with ⟨φ, hφ_ball, hTφ⟩
    exact ⟨φ, by simpa using hφ_ball, hTφ⟩
  choose φ_w hφ_w_norm hφ_w_eq using hφ_w_ex
  have hφ_w_symm : ∀ j : Fin d, eT.symm (w j) = φ_w j :=
    fun j ↦ eT.symm_apply_eq.mpr (hφ_w_eq j).symm
  obtain ⟨ψ_seq, hψ_norm, hψ_sup⟩ := NormedSpace.exists_linearIsometry_lp_nat_top (𝕜 := 𝕜) X
  have ha_ex : ∀ m : ℕ, ∃ a : Fin d → 𝕜,
      (∀ i : Fin d, ‖a i‖ ≤ 1) ∧
      ψ_seq m = ((C₀ : ℝ) : 𝕜) • ∑ i : Fin d, a i • φ_w i := fun m ↦ by
    have hmem : T (ψ_seq m) ∈ C₀ • balancedZonotope 𝕜 w :=
      hhigh ⟨ψ_seq m, Metric.mem_closedBall.mpr (by simpa using hψ_norm m), rfl⟩
    rcases hmem with ⟨z, hz, hTz⟩
    rcases mem_balancedZonotope_iff.mp hz with ⟨a, ha, rfl⟩
    refine ⟨a, ha, ?_⟩
    have heT_eq : eT (ψ_seq m) = ((C₀ : ℝ) : 𝕜) • ∑ i : Fin d, a i • w i := by
      rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
      exact hTz.symm
    have hsym := congrArg eT.symm heT_eq
    rw [eT.symm_apply_apply, map_smul, map_sum] at hsym
    simpa [map_smul, hφ_w_symm] using hsym
  choose a_seq ha_norm hψ_decomp using ha_ex
  let f : ℕ → StrongDual 𝕜 X := fun k ↦ if hk : k < d then φ_w ⟨k, hk⟩ else ψ_seq (k - d)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ by
    dsimp [f]; split_ifs with hk
    · exact hφ_w_norm ⟨k, hk⟩
    · exact hψ_norm (k - d)
  have hf_sup : ∀ x : X, ‖x‖ = ⨆ k : ℕ, ‖f k x‖ := fun x ↦ by
    have hfx_le (k : ℕ) : ‖f k x‖ ≤ ‖x‖ :=
      ((f k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hf_norm k))
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖f k x‖) :=
      ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact hfx_le k⟩
    refine le_antisymm ?_ (ciSup_le hfx_le)
    rw [hψ_sup x]
    refine ciSup_le fun m ↦ ?_
    have hm_eq : f (d + m) = ψ_seq m := by
      have hnot : ¬ (d + m < d) := by omega
      simp [f, hnot]
    exact hm_eq ▸ le_ciSup hbdd (d + m)
  let J : X →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := fun x ↦ ⟨fun k ↦ f k x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨k, rfl⟩
        exact ((f k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hf_norm k))⟩⟩
      map_add' := fun x₁ x₂ ↦ by ext k; exact map_add (f k) x₁ x₂
      map_smul' := fun c x ↦ by ext k; exact map_smul (f k) c x
      norm_map' := fun x ↦ (lp.norm_eq_ciSup _).trans (hf_sup x).symm }
  let Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.range J.toLinearMap
  have _ : FiniteDimensional 𝕜 Y := Module.Finite.equiv J.equivRange.toLinearEquiv
  have hY_dim : Module.finrank 𝕜 Y = n := J.equivRange.toLinearEquiv.finrank_eq.symm.trans hdim
  have hy_coord_le (i : ℕ) (hi : i < d) (k : ℕ) :
      ‖(if hk : k < d then (1 / (d : 𝕜)) * scalarSign ⟪w ⟨k, hk⟩, w ⟨i, hi⟩⟫_𝕜
        else (1 / (d : 𝕜)) * a_seq (k - d) ⟨i, hi⟩)‖ ≤ 1 / (d : ℝ) := by
    have hd_norm : ‖(1 / (d : 𝕜))‖ = 1 / (d : ℝ) := by simp
    by_cases hk : k < d
    · simp only [hk, ↓reduceDIte, norm_mul, hd_norm]
      exact mul_le_of_le_one_right (by positivity) (norm_scalarSign_le_one _)
    · simp only [hk, ↓reduceDIte, norm_mul, hd_norm]
      exact mul_le_of_le_one_right (by positivity) (ha_norm (k - d) ⟨i, hi⟩)
  let y_col : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun i ↦
    if hi : i < d then
      ⟨fun k ↦ if hk : k < d then
          (1 / (d : 𝕜)) * scalarSign ⟪w ⟨k, hk⟩, w ⟨i, hi⟩⟫_𝕜
        else
          (1 / (d : 𝕜)) * a_seq (k - d) ⟨i, hi⟩,
        memℓp_infty ⟨1 / (d : ℝ), by rintro _ ⟨k, rfl⟩; exact hy_coord_le i hi k⟩⟩
    else 0
  have hy_norm : ∀ i ∈ Finset.range d, ‖y_col i‖ ≤ 1 / (d : ℝ) := fun i hi ↦ by
    have hi_lt : i < d := Finset.mem_range.mp hi
    simp only [y_col, hi_lt, ↓reduceDIte]
    rw [lp.norm_eq_ciSup]
    exact ciSup_le fun k ↦ hy_coord_le i hi_lt k
  have hy_sum : ∑ i ∈ Finset.range d, ‖y_col i‖ ≤ 1 := by
    calc ∑ i ∈ Finset.range d, ‖y_col i‖
        ≤ ∑ _i ∈ Finset.range d, (1 / (d : ℝ)) := Finset.sum_le_sum hy_norm
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hd_pos.ne']
  let E_lin : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := fun z ↦ ∑ i ∈ Finset.range d, (z : ℕ → 𝕜) i • y_col i
      map_add' := fun z₁ z₂ ↦ by
        simp_rw [lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rfl }
  let E : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    E_lin.mkContinuous 1 fun z ↦ by
      rw [one_mul]
      calc ‖∑ i ∈ Finset.range d, (z : ℕ → 𝕜) i • y_col i‖
          ≤ ∑ i ∈ Finset.range d, ‖(z : ℕ → 𝕜) i • y_col i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range d, ‖(z : ℕ → 𝕜) i‖ * ‖y_col i‖ :=
            Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
        _ ≤ ∑ i ∈ Finset.range d, ‖z‖ * ‖y_col i‖ := by
            gcongr with i
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero z i
        _ = ‖z‖ * ∑ i ∈ Finset.range d, ‖y_col i‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hy_sum (norm_nonneg z)
        _ = ‖z‖ := mul_one ‖z‖
  have hC_inv : ((δ / (n : ℝ) : ℝ) : 𝕜) * ((C₀ : ℝ) : 𝕜) = 1 / (d : 𝕜) := by
    rw [← RCLike.ofReal_mul]
    have hreal : (δ / (n : ℝ)) * C₀ = 1 / (d : ℝ) := by
      dsimp [C₀]; field_simp [hn_pos.ne', hd_pos.ne', hδ_pos.ne']
    rw [hreal]; push_cast; rfl
  have hEJ_eq : ∀ x : X, E (J x) = ((δ / (n : ℝ) : ℝ) : 𝕜) • J x := fun x ↦ by
    ext k
    change (∑ i ∈ Finset.range d, (J x : ℕ → 𝕜) i • y_col i : lp (fun _ : ℕ ↦ 𝕜) ∞) k =
      ((δ / (n : ℝ) : ℝ) : 𝕜) * (J x : ℕ → 𝕜) k
    rw [lp.coeFn_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    have h_lhs (i : Fin d) :
        ((J x : ℕ → 𝕜) i.1 • y_col i.1 : lp (fun _ : ℕ ↦ 𝕜) ∞) k =
          φ_w i x * (if hk : k < d then (1 / (d : 𝕜)) * scalarSign ⟪w ⟨k, hk⟩, w i⟫_𝕜
            else (1 / (d : 𝕜)) * a_seq (k - d) i) := by
      have hJi : (J x : ℕ → 𝕜) i.1 = φ_w i x := by simp [J, f, i.2]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hJi]
      congr 1
      simp [y_col, i.2]
    simp_rw [h_lhs]
    by_cases hk : k < d
    · simp only [hk, ↓reduceDIte]
      have hJk : (J x : ℕ → 𝕜) k = φ_w ⟨k, hk⟩ x := by simp [J, f, hk]
      rw [hJk]
      have hsign_dual : φ_w ⟨k, hk⟩ =
          ((C₀ : ℝ) : 𝕜) • ∑ i : Fin d, scalarSign ⟪w ⟨k, hk⟩, w i⟫_𝕜 • φ_w i := by
        have hsym := congrArg eT.symm (hw.eq_smul_sum_scalarSign hn ⟨k, hk⟩)
        rw [hφ_w_symm ⟨k, hk⟩, map_smul, map_sum] at hsym
        refine hsym.trans ?_
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hφ_w_symm]
      have heval : ((δ / (n : ℝ) : ℝ) : 𝕜) * φ_w ⟨k, hk⟩ x =
          ((δ / (n : ℝ) : ℝ) : 𝕜) *
            (((C₀ : ℝ) : 𝕜) • ∑ i : Fin d, scalarSign ⟪w ⟨k, hk⟩, w i⟫_𝕜 • φ_w i) x := by
        rw [← hsign_dual]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hC_inv,
        FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum] at heval
      rw [heval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [hk, ↓reduceDIte]
      have hJk : (J x : ℕ → 𝕜) k = ψ_seq (k - d) x := by simp [J, f, hk]
      rw [hJk]
      have heval : ((δ / (n : ℝ) : ℝ) : 𝕜) * ψ_seq (k - d) x =
          ((δ / (n : ℝ) : ℝ) : 𝕜) *
            (((C₀ : ℝ) : 𝕜) • ∑ i : Fin d, a_seq (k - d) i • φ_w i) x := by
        rw [← hψ_decomp (k - d)]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hC_inv,
        FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum] at heval
      rw [heval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hEY : ∀ z ∈ Y, E z ∈ Y := by
    rintro _ ⟨x, rfl⟩
    change E (J x) ∈ Y
    rw [hEJ_eq x]
    exact Y.smul_mem _ ⟨x, rfl⟩
  have hrest : E.toLinearMap.restrict hEY = ((δ / (n : ℝ) : ℝ) : 𝕜) • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (hEJ_eq x)
  have htr_norm : ‖LinearMap.trace 𝕜 Y (E.toLinearMap.restrict hEY)‖ = δ := by
    rw [hrest, map_smul, LinearMap.trace_id, hY_dim]
    have hcast : ((δ / (n : ℝ) : ℝ) : 𝕜) • (n : 𝕜) = (δ : 𝕜) := by
      have hr : (δ / (n : ℝ)) * (n : ℝ) = δ := div_mul_cancel₀ _ hn_pos.ne'
      calc ((δ / (n : ℝ) : ℝ) : 𝕜) • (n : 𝕜)
          = ((δ / (n : ℝ) : ℝ) : 𝕜) * (((n : ℝ) : 𝕜)) := by simp
        _ = (((δ / (n : ℝ)) * (n : ℝ) : ℝ) : 𝕜) := (RCLike.ofReal_mul _ _).symm
        _ = (δ : 𝕜) := by rw [hr]
    rw [hcast, RCLike.norm_ofReal, abs_of_pos hδ_pos]
  have hbound := Submodule.norm_trace_le_relativeProjectionConstant_lp_top_of_finset
    Y (Finset.range d) y_col E (fun _ ↦ rfl) hEY hy_sum
  rw [htr_norm, ← NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_top J] at hbound
  have hfin_X : NormedSpace.projectionConstant 𝕜 X ≠ ⊤ :=
    (NormedSpace.projectionConstant_lt_top_of_finiteDimensional (𝕜 := 𝕜) X).ne
  have hle := ENNReal.toReal_mono hfin_X hbound
  rwa [ENNReal.toReal_ofReal hδ_pos.le] at hle

/-- Corollary of `projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich`: a space
satisfying the dual-ball sandwich for a maximal ETF attains `maxProjectionConstant 𝕜 n`. -/
theorem projectionConstant_eq_maxProjectionConstant_of_strongDual_sandwich
    {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : Module.finrank 𝕜 X = n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    {T : StrongDual 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)}
    (hlow : convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
      T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1)
    (hhigh : T '' Metric.closedBall (0 : StrongDual 𝕜 X) 1 ⊆
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w) :
    (NormedSpace.projectionConstant 𝕜 X).toReal = maxProjectionConstant 𝕜 n :=
  (projectionConstant_eq_konigTomczakBound_of_strongDual_sandwich hn X hdim hw hlow hhigh).trans
    ((maxProjectionConstant_eq_konigTomczakBound_iff 𝕜 hn).mpr
      (existsMaximalETF_iff.mpr ⟨w, hw⟩)).symm

end Sufficiency

end Papers.arxiv_2505_24526
