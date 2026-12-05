module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04168.CurvePreliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # Non-uniqueness on the Equilateral Triangle in the Unit Disk
Explicit counterexample for `prop:r2-nonuniqueness` (`arXiv:2505.04168`, `main.tex:628-635`,
`2481-2528`) with penalty `β = 73 / 250`, plus the large-`β` uniqueness counterexample (`β > 4`)
showing the missing small-`β` hypothesis in `prop:r2-nonuniqueness`. Standard Lean axioms only. -/

public section
namespace Papers.arxiv_2505_04168

open MeasureTheory Set Filter Function Real
open scoped NNReal ENNReal unitInterval Topology InnerProductSpace

section SpaceAndTriangle

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Closed unit disk in `ℝ²`. -/
noncomputable abbrev unitDisk2 : Set E2 := Metric.closedBall (0 : E2) 1

/-- Center `0` viewed as a point of `unitDisk2`. -/
noncomputable def diskOrigin : unitDisk2 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

@[simp] theorem coe_diskOrigin : ((diskOrigin : unitDisk2) : E2) = 0 := by rfl

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma e2_inner (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- First vertex `(1, 0)` of the equilateral triangle on the unit circle. -/
noncomputable def v₀ : E2 := !₂[1, 0]

/-- Second vertex `(-1/2, √3/2)` of the equilateral triangle on the unit circle. -/
noncomputable def v₁ : E2 := !₂[-1 / 2, √3 / 2]

/-- Third vertex `(-1/2, -√3/2)` of the equilateral triangle on the unit circle. -/
noncomputable def v₂ : E2 := !₂[-1 / 2, -√3 / 2]

@[simp] theorem v₀_zero : v₀ 0 = 1 := by rfl
@[simp] theorem v₀_one : v₀ 1 = 0 := by rfl
@[simp] theorem v₁_zero : v₁ 0 = -1 / 2 := by rfl
@[simp] theorem v₁_one : v₁ 1 = √3 / 2 := by rfl
@[simp] theorem v₂_zero : v₂ 0 = -1 / 2 := by rfl
@[simp] theorem v₂_one : v₂ 1 = -√3 / 2 := by rfl

@[simp] theorem norm_v₀ : ‖v₀‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e2_norm_sq]; norm_num

@[simp] theorem norm_v₁ : ‖v₁‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e2_norm_sq]
  simp only [v₁_zero, v₁_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

@[simp] theorem norm_v₂ : ‖v₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e2_norm_sq]
  simp only [v₂_zero, v₂_one, neg_div, neg_sq, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

@[simp] theorem inner_v₀_v₁ : ⟪v₀, v₁⟫_ℝ = -1 / 2 := by rw [e2_inner]; norm_num
@[simp] theorem inner_v₁_v₂ : ⟪v₁, v₂⟫_ℝ = -1 / 2 := by
  rw [e2_inner]; simp only [v₁_zero, v₁_one, v₂_zero, v₂_one]
  ring_nf; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
@[simp] theorem inner_v₂_v₀ : ⟪v₂, v₀⟫_ℝ = -1 / 2 := by rw [e2_inner]; norm_num
@[simp] theorem inner_v₁_v₀ : ⟪v₁, v₀⟫_ℝ = -1 / 2 := by rw [real_inner_comm, inner_v₀_v₁]
@[simp] theorem inner_v₂_v₁ : ⟪v₂, v₁⟫_ℝ = -1 / 2 := by rw [real_inner_comm, inner_v₁_v₂]
@[simp] theorem inner_v₀_v₂ : ⟪v₀, v₂⟫_ℝ = -1 / 2 := by rw [real_inner_comm, inner_v₂_v₀]

theorem v₀_add_v₁_add_v₂ : v₀ + v₁ + v₂ = 0 := by
  ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring

/-- Filled equilateral triangle inscribed in the unit circle. -/
noncomputable def tri2 : Set E2 := convexHull ℝ {v₀, v₁, v₂}

theorem tri2_def : tri2 = convexHull ℝ {v₀, v₁, v₂} := by rfl

theorem tri2_subset_unitDisk2 : tri2 ⊆ unitDisk2 :=
  convexHull_min (fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> simp [unitDisk2, Metric.mem_closedBall])
    (convex_closedBall (0 : E2) 1)

/-- Parameter triangle `{(u, v) | 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ R}` in `ℝ × ℝ`. -/
def triDomain (R : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ R}

theorem mem_triDomain (R : ℝ) (p : ℝ × ℝ) :
    p ∈ triDomain R ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ R := by rfl

/-- Affine parametrization `(u, v) ↦ (1 - u - v) • v₀ + u • v₁ + v • v₂` of `tri2`. -/
noncomputable def triAffine (p : ℝ × ℝ) : E2 :=
  (1 - p.1 - p.2) • v₀ + p.1 • v₁ + p.2 • v₂

theorem triAffine_apply (p : ℝ × ℝ) :
    triAffine p = (1 - p.1 - p.2) • v₀ + p.1 • v₁ + p.2 • v₂ := by rfl

theorem triAffine_image_eq_tri2 : triAffine '' triDomain 1 = tri2 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    have hc : Convex ℝ tri2 := convex_convexHull ℝ {v₀, v₁, v₂}
    have hv0 : v₀ ∈ tri2 := subset_convexHull _ _ (by simp)
    have hv1 : v₁ ∈ tri2 := subset_convexHull _ _ (by simp)
    have hv2 : v₂ ∈ tri2 := subset_convexHull _ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
    · have hu0 : u = 0 := by linarith
      have hv0' : v = 0 := by linarith
      simpa [triAffine, hu0, hv0'] using hv0
    · let s := u + v
      have hs0 : 0 < s := hpos
      have hs1 : s ≤ 1 := huv
      have hmid : (u / s) • v₁ + (v / s) • v₂ ∈ tri2 := by
        refine hc hv1 hv2 (div_nonneg hu hs0.le) (div_nonneg hv hs0.le) ?_
        rw [← add_div, div_self hs0.ne']
      have hpt : triAffine (u, v) = (1 - s) • v₀ + s • ((u / s) • v₁ + (v / s) • v₂) := by
        simp only [triAffine, smul_add, smul_smul, s]
        rw [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs0.ne']
        module
      rw [hpt]
      exact hc hv0 hmid (sub_nonneg.mpr hs1) hs0.le (by ring)
  · let A : (ℝ × ℝ) →ᵃ[ℝ] E2 :=
      { toFun := triAffine
        linear := {
          toFun := fun p ↦ p.1 • (v₁ - v₀) + p.2 • (v₂ - v₀)
          map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add]; module
          map_smul' := fun c p ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
            module }
        map_vadd' := fun p q ↦ by
          dsimp [triAffine]
          module }
    have hΔ : Convex ℝ (triDomain 1) := by
      rintro ⟨u₁, v₁'⟩ ⟨hu1, hv1, huv1⟩ ⟨u₂, v₂'⟩ ⟨hu2, hv2, huv2⟩ a b ha hb hab
      refine ⟨add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hu2),
        add_nonneg (mul_nonneg ha hv1) (mul_nonneg hb hv2), ?_⟩
      dsimp; nlinarith
    have hconv : Convex ℝ (triAffine '' triDomain 1) := hΔ.affine_image A
    refine convexHull_min (fun x hx ↦ ?_) hconv
    rcases hx with rfl | rfl | rfl
    · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by simp [triAffine]⟩
    · exact ⟨(1, 0), ⟨zero_le_one, le_rfl, by norm_num⟩, by simp [triAffine]⟩
    · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, by norm_num⟩, by simp [triAffine]⟩

private lemma isClosed_triDomain (R : ℝ) : IsClosed (triDomain R) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ R} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  simpa only [triDomain, Set.ofPred_and, ← Set.inter_assoc] using (h1.inter h2).inter h3

private lemma isCompact_triDomain (R : ℝ) : IsCompact (triDomain R) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := R))).of_isClosed_subset (isClosed_triDomain R) ?_
  rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
  exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩

private lemma continuous_triAffine : Continuous triAffine := by
  change Continuous fun p : ℝ × ℝ ↦ (1 - p.1 - p.2) • v₀ + p.1 • v₁ + p.2 • v₂
  fun_prop

theorem isCompact_tri2 : IsCompact tri2 := by
  rw [← triAffine_image_eq_tri2]
  exact (isCompact_triDomain 1).image continuous_triAffine

theorem isClosed_tri2 : IsClosed tri2 := isCompact_tri2.isClosed

theorem measurableSet_tri2 : MeasurableSet tri2 := isClosed_tri2.measurableSet

/-- Matrix of the `120°` counterclockwise rotation on `ℝ²`. -/
noncomputable def rot120Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, -√3 / 2; √3 / 2, -1 / 2]

private lemma rot120Matrix_det : rot120Matrix.det = 1 := by
  rw [rot120Matrix, Matrix.det_fin_two_of]
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

private noncomputable def rot120Lin : E2 →ₗ[ℝ] E2 := rot120Matrix.toEuclideanLin

private lemma rot120Lin_apply (x : E2) :
    rot120Lin x 0 = (-1 / 2) * x 0 + (-√3 / 2) * x 1 ∧
      rot120Lin x 1 = (√3 / 2) * x 0 + (-1 / 2) * x 1 := by
  simp [rot120Lin, rot120Matrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_two]

private lemma rot120Lin_norm (x : E2) : ‖rot120Lin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), e2_norm_sq, e2_norm_sq]
  obtain ⟨h0, h1⟩ := rot120Lin_apply x
  rw [h0, h1]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((x 0) ^ 2 + (x 1) ^ 2) / 4 * hsq

private lemma rot120Lin_cubed (x : E2) : rot120Lin (rot120Lin (rot120Lin x)) = x := by
  ext i
  obtain ⟨h0, h1⟩ := rot120Lin_apply x
  obtain ⟨h0', h1'⟩ := rot120Lin_apply (rot120Lin x)
  obtain ⟨h0'', h1''⟩ := rot120Lin_apply (rot120Lin (rot120Lin x))
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : √3 ^ 3 = 3 * √3 := by rw [show √3 ^ 3 = √3 ^ 2 * √3 by ring, hsq]
  fin_cases i <;> dsimp
  · rw [h0'', h0', h1', h0, h1]; ring_nf; rw [hsq, hcube]; ring
  · rw [h1'', h0', h1', h0, h1]; ring_nf; rw [hsq, hcube]; ring

/-- Counterclockwise `120°` rotation as a linear isometry equivalence of `ℝ²`. -/
noncomputable def rot120 : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearMap := rot120Lin
  invFun := rot120Lin.comp rot120Lin
  left_inv x := rot120Lin_cubed x
  right_inv x := by
    change rot120Lin (rot120Lin (rot120Lin x)) = x
    exact rot120Lin_cubed x
  norm_map' x := rot120Lin_norm x

@[simp] theorem rot120_v₀ : rot120 v₀ = v₁ := by
  ext i
  obtain ⟨h0, h1⟩ := rot120Lin_apply v₀
  fin_cases i <;> dsimp <;> change rot120Lin v₀ _ = _ <;> simp [h0, h1]

@[simp] theorem rot120_v₁ : rot120 v₁ = v₂ := by
  ext i
  obtain ⟨h0, h1⟩ := rot120Lin_apply v₁
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> dsimp <;> change rot120Lin v₁ _ = _
  · rw [h0]; simp; ring_nf; rw [hsq]; ring
  · rw [h1]; simp; ring

@[simp] theorem rot120_v₂ : rot120 v₂ = v₀ := by
  ext i
  obtain ⟨h0, h1⟩ := rot120Lin_apply v₂
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> dsimp <;> change rot120Lin v₂ _ = _
  · rw [h0]; simp; ring_nf; rw [hsq]; ring
  · rw [h1]; simp; ring

theorem rot120_cubed (x : E2) : rot120 (rot120 (rot120 x)) = x := rot120Lin_cubed x

theorem rot120_det : LinearMap.det (rot120 : E2 →ₗ[ℝ] E2) = 1 := by
  change LinearMap.det rot120Lin = 1
  rw [rot120Lin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  exact rot120Matrix_det

theorem rot120_image_tri2 : rot120 '' tri2 = tri2 := by
  have himg : (rot120 : E2 →ₗ[ℝ] E2) '' {v₀, v₁, v₂} = {v₀, v₁, v₂} := by
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl rot120_v₀)
      · exact Or.inr (Or.inr rot120_v₁)
      · exact Or.inl rot120_v₂
    · rintro (rfl | rfl | rfl)
      · exact ⟨v₂, Or.inr (Or.inr rfl), rot120_v₂⟩
      · exact ⟨v₀, Or.inl rfl, rot120_v₀⟩
      · exact ⟨v₁, Or.inr (Or.inl rfl), rot120_v₁⟩
  have hc := congrArg (convexHull ℝ) himg
  rw [← LinearMap.image_convexHull] at hc
  exact hc

/-- Restriction of `rot120` to an isometry equivalence of `unitDisk2`. -/
noncomputable def rot120Disk : unitDisk2 ≃ᵢ unitDisk2 where
  toFun x := ⟨rot120 x.1, by
    have hx := x.2
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    simpa [rot120.norm_map] using hx⟩
  invFun x := ⟨rot120.symm x.1, by
    have hx := x.2
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    simpa [rot120.symm.norm_map] using hx⟩
  left_inv x := Subtype.ext (rot120.symm_apply_apply x.1)
  right_inv x := Subtype.ext (rot120.apply_symm_apply x.1)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp [Subtype.dist_eq, dist_eq_norm, ← map_sub]

@[simp] theorem coe_rot120Disk (x : unitDisk2) : (rot120Disk x : E2) = rot120 (x : E2) := by rfl

theorem rot120Disk_cubed (x : unitDisk2) : rot120Disk (rot120Disk (rot120Disk x)) = x :=
  Subtype.ext (rot120_cubed x.1)

theorem dist_rot120_self (x : E2) : dist (rot120 x) x = √3 * ‖x‖ := by
  have hinner : ⟪rot120 x, x⟫_ℝ = -(1 / 2) * ‖x‖ ^ 2 := by
    obtain ⟨h0, h1⟩ := rot120Lin_apply x
    rw [e2_inner, e2_norm_sq]
    change rot120Lin x 0 * x 0 + rot120Lin x 1 * x 1 = _
    rw [h0, h1]; ring
  have hsq : dist (rot120 x) x ^ 2 = (√3 * ‖x‖) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, rot120.norm_map, hinner, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

end SpaceAndTriangle

section UniformMeasureAndMoments

private noncomputable def e2Prod : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_e2Prod : MeasurePreserving e2Prod volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma e2Prod_symm_apply (p : ℝ × ℝ) :
    e2Prod.symm p 0 = p.1 ∧ e2Prod.symm p 1 = p.2 := by
  simp [e2Prod]

private noncomputable def triCLE : E2 ≃L[ℝ] E2 :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-(3 / 2 : ℝ), -(3 / 2); √3 / 2, -(√3 / 2)]
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 3 : ℝ), 1 / √3; -(1 / 3), -(1 / √3)]
  have hsqrt_ne : √3 ≠ 0 := by positivity
  have hl : ∀ x : E2, Minv.toEuclideanLin (M.toEuclideanLin x) = x := fun x ↦ by
    ext i
    fin_cases i <;> dsimp <;> simp [M, Minv, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  have hr : ∀ x : E2, M.toEuclideanLin (Minv.toEuclideanLin x) = x := fun x ↦ by
    ext i
    fin_cases i <;> dsimp <;> simp [M, Minv, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  { toFun := M.toEuclideanLin
    invFun := Minv.toEuclideanLin
    map_add' := M.toEuclideanLin.map_add
    map_smul' := M.toEuclideanLin.map_smul
    left_inv := hl
    right_inv := hr
    continuous_toFun := M.toEuclideanLin.continuous_of_finiteDimensional
    continuous_invFun := Minv.toEuclideanLin.continuous_of_finiteDimensional }

private noncomputable def triAffE2 (x : E2) : E2 := v₀ + triCLE x

private lemma measurable_triAffE2 : Measurable triAffE2 :=
  (continuous_const.add triCLE.continuous).measurable

private lemma triAffE2_comp_e2Prod_symm (p : ℝ × ℝ) :
    triAffE2 (e2Prod.symm p) = triAffine p := by
  ext i
  obtain ⟨h1, h2⟩ := e2Prod_symm_apply p
  fin_cases i <;> dsimp [triAffE2, triCLE, triAffine] <;>
    simp [dotProduct, Fin.sum_univ_two, h1, h2] <;> ring

private lemma measurableSet_triDomain (R : ℝ) : MeasurableSet (triDomain R) :=
  (isClosed_triDomain R).measurableSet

private lemma triDomain_preimage_mk {R u : ℝ} :
    Prod.mk u ⁻¹' triDomain R = if u ∈ Icc 0 R then Icc 0 (R - u) else ∅ := by
  ext v
  by_cases hu : u ∈ Icc (0 : ℝ) R
  · simp only [hu, ↓reduceIte, mem_preimage, mem_Icc, triDomain, mem_ofPred_eq]
    exact ⟨fun ⟨_, hv, huv⟩ ↦ ⟨hv, by linarith⟩,
      fun ⟨hv, hvu⟩ ↦ ⟨hu.1, hv, by linarith⟩⟩
  · simp only [hu, ↓reduceIte, mem_preimage, mem_empty_iff_false, iff_false, triDomain,
      mem_ofPred_eq, not_and, not_le]
    intro hu0 hv
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hlt | hlt
    · exact (lt_irrefl _ (hlt.trans_le hu0)).elim
    · linarith

private lemma setIntegral_triDomain_eq {R : ℝ} (hR : 0 ≤ R) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) :
    ∫ p in triDomain R, F p = ∫ u in (0 : ℝ)..R, ∫ v in (0 : ℝ)..(R - u), F (u, v) := by
  have hsub : triDomain R ⊆ Icc 0 R ×ˢ Icc 0 R := fun ⟨u, v⟩ ⟨hu, hv, huv⟩ ↦
    ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩
  have hint : IntegrableOn F (Icc 0 R ×ˢ Icc 0 R) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator (measurableSet_triDomain R),
    Measure.volume_eq_prod, setIntegral_prod _ (hint.indicator (measurableSet_triDomain R)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hR] at hu
  have hpre : {v : ℝ | (u, v) ∈ triDomain R} = Icc 0 (R - u) := by
    change Prod.mk u ⁻¹' triDomain R = Icc 0 (R - u)
    simpa [hu] using (triDomain_preimage_mk (R := R) (u := u))
  have hind : ∀ v : ℝ, (triDomain R).indicator F (u, v) =
      (Icc 0 (R - u)).indicator (fun y ↦ F (u, y)) v := fun v ↦ by
    by_cases hv : (u, v) ∈ triDomain R
    · have hv' : v ∈ Icc 0 (R - u) := by rwa [← hpre]
      simp [indicator_of_mem, hv, hv']
    · have hv' : v ∉ Icc 0 (R - u) := by rwa [← hpre]
      simp [indicator_of_notMem, hv, hv']
  simp_rw [hind]
  rw [setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc le_rfl (by linarith [hu.1])),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]

private lemma volume_triDomain_one : volume (triDomain 1) = (2 : ℝ≥0∞)⁻¹ := by
  have hprod : (volume : Measure (ℝ × ℝ)) (triDomain 1) =
      ∫⁻ u : ℝ, volume (Prod.mk u ⁻¹' triDomain 1) ∂volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_apply (measurableSet_triDomain 1)
  rw [hprod]
  have hfn : (fun u : ℝ ↦ volume (Prod.mk u ⁻¹' triDomain 1)) =
      (Icc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (1 - u)) := by
    ext u
    rw [triDomain_preimage_mk]
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · simp [hu, Real.volume_Icc]
    · simp [hu]
  rw [hfn, lintegral_indicator measurableSet_Icc]
  have hint : Integrable (fun u : ℝ ↦ 1 - u) (volume.restrict (Icc 0 1)) :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun u : ℝ ↦ 1 - u) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun _ hu ↦
      sub_nonneg.mpr hu.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hev : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := fun u _ ↦ by
      refine ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [hev, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  simp

/-- Normalized Lebesgue measure on `tri2` in `ℝ²`. -/
noncomputable def uniformTriMeasureE2 : Measure E2 :=
  (volume tri2)⁻¹ • (volume : Measure E2).restrict tri2

theorem uniformTriMeasureE2_eq_map :
    uniformTriMeasureE2 = (2 : ℝ≥0∞) • ((volume.restrict (triDomain 1)).map triAffine) := by
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (triCLE : E2 →ₗ[ℝ] E2))⁻¹|
  have hdet : LinearMap.det (triCLE : E2 →ₗ[ℝ] E2) ≠ 0 :=
    (triCLE : E2 ≃ₗ[ℝ] E2).isUnit_det'.ne_zero
  have hc_pos : 0 < |(LinearMap.det (triCLE : E2 →ₗ[ℝ] E2))⁻¹| :=
    abs_pos.mpr (inv_ne_zero hdet)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have haff : (volume : Measure E2).map triAffE2 = c • (volume : Measure E2) := by
    change (volume : Measure E2).map (fun x ↦ v₀ + triCLE x) = _
    exact Measure.map_affine_addHaar_eq_smul (volume : Measure E2) triCLE v₀
  have hbij : Bijective triAffE2 :=
    ⟨fun x y hxy ↦ triCLE.injective (add_left_cancel hxy),
      fun y ↦ ⟨triCLE.symm (y - v₀), by simp [triAffE2]⟩⟩
  have himg_pre : triAffE2 '' (e2Prod ⁻¹' triDomain 1) = tri2 := by
    rw [← triAffine_image_eq_tri2]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e2Prod x, hx, (triAffE2_comp_e2Prod_symm (e2Prod x)).symm.trans
        (by simp [e2Prod.symm_apply_apply])⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e2Prod.symm p, by simpa using hp, triAffE2_comp_e2Prod_symm p⟩
  have hpre : triAffE2 ⁻¹' tri2 = e2Prod ⁻¹' triDomain 1 := by
    rw [← himg_pre, hbij.1.preimage_image]
  have hvol_eq : c * volume tri2 = (2 : ℝ≥0∞)⁻¹ := by
    calc c * volume tri2 = ((volume : Measure E2).map triAffE2) tri2 := by
          simp [haff]
      _ = volume (triAffE2 ⁻¹' tri2) := Measure.map_apply measurable_triAffE2 measurableSet_tri2
      _ = volume (e2Prod ⁻¹' triDomain 1) := by rw [hpre]
      _ = volume (triDomain 1) :=
          measurePreserving_e2Prod.measure_preimage (measurableSet_triDomain 1).nullMeasurableSet
      _ = (2 : ℝ≥0∞)⁻¹ := volume_triDomain_one
  have hvol_ne0 : volume tri2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hvol_eq; exact ENNReal.inv_ne_zero.mpr (by simp) hvol_eq.symm
  have hvol_netop : volume tri2 ≠ ⊤ := by
    intro ht; rw [ht, ENNReal.mul_top hc0] at hvol_eq
    exact ENNReal.inv_ne_top.mpr (by norm_num) hvol_eq.symm
  have hinv : (volume tri2)⁻¹ = 2 * c := by
    have h1 : (volume tri2)⁻¹ * (c * volume tri2) = (volume tri2)⁻¹ * (2 : ℝ≥0∞)⁻¹ :=
      congrArg ((volume tri2)⁻¹ * ·) hvol_eq
    rw [mul_left_comm, ENNReal.inv_mul_cancel hvol_ne0 hvol_netop, mul_one] at h1
    calc (volume tri2)⁻¹ = ((volume tri2)⁻¹ * (2 : ℝ≥0∞)⁻¹) * 2 := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
      _ = c * 2 := by rw [← h1]
      _ = 2 * c := mul_comm _ _
  have hres : (volume : Measure E2).restrict tri2 =
      c⁻¹ • (((volume : Measure E2).restrict (e2Prod ⁻¹' triDomain 1)).map triAffE2) := by
    have hmap_res : ((volume : Measure E2).map triAffE2).restrict tri2 =
        c • (volume : Measure E2).restrict tri2 := by
      rw [haff, Measure.restrict_smul]
    rw [Measure.restrict_map measurable_triAffE2 measurableSet_tri2, hpre] at hmap_res
    calc (volume : Measure E2).restrict tri2
        = (c⁻¹ * c) • (volume : Measure E2).restrict tri2 := by
            rw [ENNReal.inv_mul_cancel hc0 hc_top, one_smul]
      _ = c⁻¹ • (c • (volume : Measure E2).restrict tri2) := (smul_smul _ _ _).symm
      _ = c⁻¹ • (((volume : Measure E2).restrict (e2Prod ⁻¹' triDomain 1)).map triAffE2) := by
            rw [hmap_res]
  have hmp_res : (volume : Measure E2).restrict (e2Prod ⁻¹' triDomain 1) =
      ((volume : Measure (ℝ × ℝ)).restrict (triDomain 1)).map e2Prod.symm := by
    have hmap : ((volume : Measure E2).restrict (e2Prod ⁻¹' triDomain 1)).map e2Prod =
        volume.restrict (triDomain 1) := by
      rw [← Measure.restrict_map e2Prod.measurable (measurableSet_triDomain 1),
        measurePreserving_e2Prod.map_eq]
    have hcomp := congrArg (Measure.map e2Prod.symm) hmap
    rw [Measure.map_map e2Prod.symm.measurable e2Prod.measurable] at hcomp
    simpa [Function.comp_def] using hcomp
  rw [uniformTriMeasureE2, hinv, hres, smul_smul, mul_assoc,
    ENNReal.mul_inv_cancel hc0 hc_top, mul_one, hmp_res,
    Measure.map_map measurable_triAffE2 e2Prod.symm.measurable,
    show triAffE2 ∘ e2Prod.symm = triAffine from funext triAffE2_comp_e2Prod_symm]

private lemma uniformTriMeasureE2_univ : uniformTriMeasureE2 Set.univ = 1 := by
  rw [uniformTriMeasureE2_eq_map]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply continuous_triAffine.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_triDomain_one,
    ENNReal.mul_inv_cancel (by norm_num) (by simp)]

private lemma uniformTriMeasureE2_disk : uniformTriMeasureE2 unitDisk2 = 1 := by
  have hres : uniformTriMeasureE2.restrict unitDisk2 = uniformTriMeasureE2 := by
    rw [uniformTriMeasureE2, Measure.restrict_smul,
      Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
      inter_eq_self_of_subset_right tri2_subset_unitDisk2]
  calc uniformTriMeasureE2 unitDisk2 = (uniformTriMeasureE2.restrict unitDisk2) Set.univ := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ = uniformTriMeasureE2 Set.univ := by rw [hres]
    _ = 1 := uniformTriMeasureE2_univ

private lemma uniformTriMeasureE2_map_rot120 :
    Measure.map rot120 uniformTriMeasureE2 = uniformTriMeasureE2 := by
  have hmp : MeasurePreserving rot120 (volume : Measure E2) volume := rot120.measurePreserving
  have hres : (Measure.restrict (volume : Measure E2) tri2).map rot120 =
      volume.restrict tri2 := by
    ext s hs
    rw [Measure.map_apply rot120.continuous.measurable hs,
      Measure.restrict_apply (hs.preimage rot120.continuous.measurable),
      Measure.restrict_apply hs]
    have hpre_tri : rot120 ⁻¹' s ∩ tri2 = rot120 ⁻¹' (s ∩ tri2) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, and_congr_right_iff]
      intro _
      conv_rhs => rw [← rot120_image_tri2]
      exact rot120.injective.mem_set_image.symm
    rw [hpre_tri, hmp.measure_preimage (hs.inter measurableSet_tri2).nullMeasurableSet]
  rw [uniformTriMeasureE2, Measure.map_smul _ rot120.continuous.aemeasurable, hres]

/-- Uniform probability measure on the equilateral triangle inside `unitDisk2`. -/
noncomputable def uniformTriMeasure : ProbabilityMeasure unitDisk2 :=
  ⟨Measure.comap Subtype.val uniformTriMeasureE2, ⟨by
    have hemb : MeasurableEmbedding (Subtype.val : unitDisk2 → E2) :=
      MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
    rw [hemb.comap_apply, Subtype.coe_image_univ, uniformTriMeasureE2_disk]⟩⟩

private lemma uniformTriMeasure_map_val :
    Measure.map Subtype.val (uniformTriMeasure : Measure unitDisk2) = uniformTriMeasureE2 := by
  have hemb : MeasurableEmbedding (Subtype.val : unitDisk2 → E2) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  change Measure.map Subtype.val (Measure.comap Subtype.val uniformTriMeasureE2) =
    uniformTriMeasureE2
  rw [hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq, uniformTriMeasureE2,
    Measure.restrict_smul, Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
    inter_eq_right.mpr tri2_subset_unitDisk2]

theorem uniformTriMeasure_map_rot120Disk :
    Measure.map rot120Disk (uniformTriMeasure : Measure unitDisk2) =
      (uniformTriMeasure : Measure unitDisk2) := by
  have hemb : MeasurableEmbedding (Subtype.val : unitDisk2 → E2) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  ext s hs
  rw [Measure.map_apply rot120Disk.continuous.measurable hs]
  change (Measure.comap Subtype.val uniformTriMeasureE2) (rot120Disk ⁻¹' s) =
    (Measure.comap Subtype.val uniformTriMeasureE2) s
  rw [hemb.comap_apply, hemb.comap_apply]
  have himg : Subtype.val '' (rot120Disk ⁻¹' s) = rot120 ⁻¹' (Subtype.val '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rot120Disk x, hx, coe_rot120Disk x⟩
    · rintro ⟨z, hzs, hz⟩
      have hz' : ‖(z : E2)‖ ≤ 1 := by
        have hz2 := z.2
        rwa [Metric.mem_closedBall, dist_zero_right] at hz2
      have hy_mem : y ∈ unitDisk2 := by
        rw [Metric.mem_closedBall, dist_zero_right, ← rot120.norm_map, ← hz]
        exact hz'
      have heq : rot120Disk ⟨y, hy_mem⟩ = z := Subtype.ext hz.symm
      refine ⟨⟨y, hy_mem⟩, ?_, rfl⟩
      rwa [mem_preimage, heq]
  rw [himg, ← Measure.map_apply rot120.continuous.measurable (hemb.measurableSet_image.mpr hs),
    uniformTriMeasureE2_map_rot120]

private lemma integral_uniformTriMeasure_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E2 → F} (hf : Continuous f) :
    ∫ x : unitDisk2, f (x : E2) ∂(uniformTriMeasure : Measure unitDisk2) =
      (2 : ℝ) • ∫ p in triDomain 1, f (triAffine p) := by
  have h1 : ∫ x : unitDisk2, f (x : E2) ∂(uniformTriMeasure : Measure unitDisk2) =
      ∫ y : E2, f y ∂uniformTriMeasureE2 := by
    rw [← uniformTriMeasure_map_val,
      integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
  rw [h1, uniformTriMeasureE2_eq_map, integral_smul_measure]
  have h2 : ∫ y : E2, f y ∂((volume.restrict (triDomain 1)).map triAffine) =
      ∫ p in triDomain 1, f (triAffine p) :=
    integral_map continuous_triAffine.aemeasurable hf.aestronglyMeasurable
  rw [h2, ENNReal.toReal_ofNat]

private lemma triAffine_norm_sq (p : ℝ × ℝ) :
    ‖triAffine p‖ ^ 2 =
      1 - 3 * p.1 - 3 * p.2 + 3 * p.1 ^ 2 + 3 * p.1 * p.2 + 3 * p.2 ^ 2 := by
  have h0 : triAffine p 0 = 1 - 3 / 2 * (p.1 + p.2) := by
    dsimp [triAffine]; simp; ring
  have h1 : triAffine p 1 = √3 / 2 * (p.1 - p.2) := by
    dsimp [triAffine]; simp; ring
  rw [e2_norm_sq, h0, h1]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((p.1 - p.2) ^ 2 / 4) * hsq

private lemma triAffine_inner_v₀ (p : ℝ × ℝ) :
    ⟪triAffine p, v₀⟫_ℝ = 1 - 3 / 2 * (p.1 + p.2) := by
  rw [e2_inner]
  have h0 : triAffine p 0 = 1 - 3 / 2 * (p.1 + p.2) := by
    dsimp [triAffine]; simp; ring
  simp [h0]

theorem integral_sq_norm_uniformTriMeasure :
    ∫ x : unitDisk2, ‖(x : E2)‖ ^ 2 ∂(uniformTriMeasure : Measure unitDisk2) = 1 / 4 := by
  rw [integral_uniformTriMeasure_comp (f := fun x : E2 ↦ ‖x‖ ^ 2) (by fun_prop), smul_eq_mul]
  have hcongr : ∫ p in triDomain 1, ‖triAffine p‖ ^ 2 =
      ∫ p in triDomain 1, (1 - 3 * p.1 - 3 * p.2 + 3 * p.1 ^ 2 + 3 * p.1 * p.2 + 3 * p.2 ^ 2) :=
    setIntegral_congr_fun (measurableSet_triDomain 1) fun p _ ↦ triAffine_norm_sq p
  rw [hcongr, setIntegral_triDomain_eq zero_le_one (by fun_prop)]
  have hinner (u : ℝ) :
      ∫ v in (0 : ℝ)..(1 - u),
        (1 - 3 * u - 3 * v + 3 * u ^ 2 + 3 * u * v + 3 * v ^ 2) =
        1 / 2 - 5 / 2 * u + 9 / 2 * u ^ 2 - 5 / 2 * u ^ 3 := by
    let G : ℝ → ℝ := fun v ↦ (1 - 3 * u + 3 * u ^ 2) * v + (-3 + 3 * u) / 2 * v ^ 2 + v ^ 3
    have hd : ∀ v ∈ uIcc (0 : ℝ) (1 - u),
        HasDerivAt G (1 - 3 * u - 3 * v + 3 * u ^ 2 + 3 * u * v + 3 * v ^ 2) v := fun v _ ↦ by
      have hG := (((hasDerivAt_id v).const_mul (1 - 3 * u + 3 * u ^ 2)).add
        (((hasDerivAt_pow 2 v).const_mul ((-3 + 3 * u) / 2)))).add (hasDerivAt_pow 3 v)
      exact hG.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [G]; ring
  rw [intervalIntegral.integral_congr fun u _ ↦ hinner u]
  let H : ℝ → ℝ := fun u ↦ 1 / 2 * u - 5 / 4 * u ^ 2 + 3 / 2 * u ^ 3 - 5 / 8 * u ^ 4
  have hd2 : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H (1 / 2 - 5 / 2 * u + 9 / 2 * u ^ 2 - 5 / 2 * u ^ 3) u := fun u _ ↦ by
    have hH := ((((hasDerivAt_id u).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_pow 2 u).const_mul (5 / 4 : ℝ))).add
      ((hasDerivAt_pow 3 u).const_mul (3 / 2 : ℝ))).sub
      ((hasDerivAt_pow 4 u).const_mul (5 / 8 : ℝ))
    exact hH.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [H]; norm_num

private lemma compactSpace_unitDisk2 : CompactSpace unitDisk2 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E2) 1)

private lemma integrable_of_cont {F : Type*} [NormedAddCommGroup F]
    (Λ : ProbabilityMeasure unitDisk2) {f : unitDisk2 → F} (hf : Continuous f) :
    Integrable f (Λ : Measure unitDisk2) := by
  let _ : CompactSpace unitDisk2 := compactSpace_unitDisk2
  simpa [Measure.restrict_univ] using
    (hf.continuousOn.integrableOn_compact isCompact_univ
      (μ := (Λ : Measure unitDisk2))).integrable

theorem integral_val_uniformTriMeasure :
    ∫ x : unitDisk2, (x : E2) ∂(uniformTriMeasure : Measure unitDisk2) = 0 := by
  let m : E2 := ∫ x : unitDisk2, (x : E2) ∂(uniformTriMeasure : Measure unitDisk2)
  have hint : Integrable (fun x : unitDisk2 ↦ (x : E2))
      (uniformTriMeasure : Measure unitDisk2) :=
    integrable_of_cont uniformTriMeasure continuous_subtype_val
  have hrot : rot120 m = m := by
    calc rot120 m
        = ∫ x : unitDisk2, rot120 (x : E2) ∂(uniformTriMeasure : Measure unitDisk2) :=
          (rot120.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint).symm
      _ = ∫ x : unitDisk2, (rot120Disk x : E2) ∂(uniformTriMeasure : Measure unitDisk2) := by
          simp [coe_rot120Disk]
      _ = ∫ y : unitDisk2, (y : E2) ∂(Measure.map rot120Disk uniformTriMeasure) :=
          (integral_map rot120Disk.continuous.measurable.aemeasurable
            continuous_subtype_val.aestronglyMeasurable).symm
      _ = m := by rw [uniformTriMeasure_map_rot120Disk]
  have hdist : √3 * ‖m‖ = 0 := by
    rw [← dist_rot120_self m, hrot, dist_self]
  have hzero : ‖m‖ = 0 := (mul_eq_zero.mp hdist).resolve_left (by positivity)
  exact norm_eq_zero.mp hzero

theorem ppcFit_const (c : unitDisk2) :
    ppcFit uniformTriMeasure (ContinuousMap.const I c) = 1 / 4 + ‖(c : E2)‖ ^ 2 := by
  rw [ppcFit_def]
  have hrange : Set.range (ContinuousMap.const I c) = {c} := by ext y; simp [eq_comm]
  have hint_id : Integrable (fun x : unitDisk2 ↦ (x : E2))
      (uniformTriMeasure : Measure unitDisk2) :=
    integrable_of_cont uniformTriMeasure continuous_subtype_val
  have hint_sq : Integrable (fun x : unitDisk2 ↦ ‖(x : E2)‖ ^ 2)
      (uniformTriMeasure : Measure unitDisk2) :=
    integrable_of_cont uniformTriMeasure (continuous_subtype_val.norm.pow 2)
  have hint_in : Integrable (fun x : unitDisk2 ↦ 2 * ⟪(x : E2), (c : E2)⟫_ℝ)
      (uniformTriMeasure : Measure unitDisk2) :=
    integrable_of_cont uniformTriMeasure
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have hint_diff : Integrable (fun x : unitDisk2 ↦ ‖(x : E2)‖ ^ 2 - 2 * ⟪(x : E2), (c : E2)⟫_ℝ)
      (uniformTriMeasure : Measure unitDisk2) :=
    integrable_of_cont uniformTriMeasure
      ((continuous_subtype_val.norm.pow 2).sub
        (continuous_const.mul (continuous_subtype_val.inner continuous_const)))
  have heq : (fun x : unitDisk2 ↦ Metric.infDist x (Set.range (ContinuousMap.const I c)) ^ 2) =
      fun x : unitDisk2 ↦ ‖(x : E2)‖ ^ 2 - 2 * ⟪(x : E2), (c : E2)⟫_ℝ + ‖(c : E2)‖ ^ 2 := by
    ext x
    rw [hrange, Metric.infDist_singleton, Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real]
  rw [heq, integral_add hint_diff (integrable_const _),
    integral_sub hint_sq hint_in, integral_const_mul,
    integral_inner_left hint_id (c : E2), integral_val_uniformTriMeasure,
    inner_zero_left, mul_zero, sub_zero, integral_sq_norm_uniformTriMeasure,
    integral_const, probReal_univ, one_smul]

theorem ppcFit_const_diskOrigin :
    ppcFit uniformTriMeasure (ContinuousMap.const I diskOrigin) = 1 / 4 := by
  simp [ppcFit_const]

end UniformMeasureAndMoments

section NonuniquenessSmallBeta

/-- Rotate a curve in `unitDisk2` counterclockwise by `120°`. -/
noncomputable def rot120Curve (γ : C(I, unitDisk2)) : C(I, unitDisk2) :=
  ⟨fun t ↦ rot120Disk (γ t), rot120Disk.continuous.comp γ.continuous⟩

@[simp] theorem rot120Curve_apply (γ : C(I, unitDisk2)) (t : I) :
    rot120Curve γ t = rot120Disk (γ t) := by simp [rot120Curve]

theorem range_rot120Curve (γ : C(I, unitDisk2)) :
    Set.range (rot120Curve γ) = rot120Disk '' Set.range γ := by
  ext y
  simp only [Set.mem_range, Set.mem_image, rot120Curve_apply]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩

theorem isACCurve_rot120Curve_iff (γ : C(I, unitDisk2)) :
    IsACCurve (rot120Curve γ) ↔ IsACCurve γ := by
  rw [isACCurve_iff, isACCurve_iff]
  have hcomp : IccExtend zero_le_one (rot120Curve γ) =
      rot120Disk ∘ IccExtend zero_le_one γ := by
    ext t; simp [IccExtend]
  rw [hcomp]
  exact rot120Disk.isometry.absolutelyContinuousOnInterval_comp_iff

theorem curveLen_rot120Curve (γ : C(I, unitDisk2)) :
    curveLen (rot120Curve γ) = curveLen γ := by
  rw [curveLen_def, curveLen_def, curveLength_def, curveLength_def]
  have hcomp : (⇑(rot120Curve γ) : I → unitDisk2) = rot120Disk ∘ (⇑γ : I → unitDisk2) := by
    ext t; simp
  have h1 : eVariationOn (rot120Disk ∘ (⇑γ : I → unitDisk2)) Set.univ ≤
      (1 : ℝ≥0) * eVariationOn (⇑γ : I → unitDisk2) Set.univ :=
    (rot120Disk.isometry.lipschitzWith.lipschitzOnWith).comp_eVariationOn_le (mapsTo_univ _ _)
  have h2 : eVariationOn (⇑γ : I → unitDisk2) Set.univ ≤
      (1 : ℝ≥0) * eVariationOn (rot120Disk ∘ (⇑γ : I → unitDisk2)) Set.univ := by
    have hinv : (⇑γ : I → unitDisk2) = rot120Disk.symm ∘ (rot120Disk ∘ (⇑γ : I → unitDisk2)) := by
      ext t; simp
    conv_lhs => rw [hinv]
    exact (rot120Disk.symm.isometry.lipschitzWith.lipschitzOnWith).comp_eVariationOn_le
      (mapsTo_univ _ _)
  simp only [ENNReal.coe_one, one_mul] at h1 h2
  rw [hcomp, le_antisymm h1 h2]

theorem ppcFit_rot120Curve (γ : C(I, unitDisk2)) :
    ppcFit uniformTriMeasure (rot120Curve γ) = ppcFit uniformTriMeasure γ := by
  rw [ppcFit_def, ppcFit_def, range_rot120Curve]
  have hcont : Continuous fun y : unitDisk2 ↦
      (Metric.infDist y (rot120Disk '' Set.range γ)) ^ 2 :=
    (Metric.continuous_infDist_pt _).pow 2
  conv_lhs => rw [← uniformTriMeasure_map_rot120Disk]
  rw [integral_map rot120Disk.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Metric.infDist_image rot120Disk.isometry]

theorem ppc_rot120Curve (β : ℝ) (γ : C(I, unitDisk2)) :
    ppc uniformTriMeasure β (rot120Curve γ) = ppc uniformTriMeasure β γ := by
  simp [ppc_def, ppcFit_rot120Curve, curveLen_rot120Curve]

theorem rot120Curve_isPPCMinimizer {β : ℝ} {γ : C(I, unitDisk2)}
    (hγ : IsPPCMinimizer uniformTriMeasure β γ) :
    IsPPCMinimizer uniformTriMeasure β (rot120Curve γ) := by
  rw [isPPCMinimizer_iff] at hγ ⊢
  exact ⟨(isACCurve_rot120Curve_iff γ).mpr hγ.1, fun η hη ↦ by
    rw [ppc_rot120Curve]; exact hγ.2 η hη⟩

private lemma two_dist_le_curveLen_of_ordered {γ : C(I, unitDisk2)} (hγ : IsACCurve γ)
    {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    dist (γ a) (γ b) + dist (γ b) (γ c) ≤ curveLen γ := by
  have h1 := eVariationOn.edist_le (γ : I → unitDisk2)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have h2 := eVariationOn.edist_le (γ : I → unitDisk2)
    (left_mem_Icc.mpr hbc) (right_mem_Icc.mpr hbc)
  have hadd := eVariationOn.Icc_add_Icc (γ : I → unitDisk2) (s := Set.univ) hab hbc trivial
  simp only [Set.univ_inter] at hadd
  have hle : eVariationOn (γ : I → unitDisk2) (Icc a c) ≤ ENNReal.ofReal (curveLen γ) := by
    rw [ofReal_curveLen_eq_curveLength hγ, curveLength_def]
    exact eVariationOn.mono _ (Set.subset_univ _)
  have hsum : ENNReal.ofReal (dist (γ a) (γ b) + dist (γ b) (γ c)) ≤
      ENNReal.ofReal (curveLen γ) := by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    exact (add_le_add h1 h2).trans (hadd.symm ▸ hle)
  exact (ENNReal.ofReal_le_ofReal_iff (curveLen_nonneg γ)).mp hsum

private lemma curveLen_ge_of_rot120_inv {η : C(I, unitDisk2)} (hη : IsACCurve η)
    (hinv : rot120Disk '' Set.range η = Set.range η) (t₀ : I) :
    2 * √3 * ‖(η t₀ : E2)‖ ≤ curveLen η := by
  have hp1 : rot120Disk (η t₀) ∈ Set.range η := hinv ▸ ⟨η t₀, mem_range_self t₀, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hp1
  have hp2 : rot120Disk (η t₁) ∈ Set.range η := hinv ▸ ⟨η t₁, mem_range_self t₁, rfl⟩
  obtain ⟨t₂, ht₂⟩ := hp2
  set M := ‖(η t₀ : E2)‖
  have d01 : dist (η t₀) (η t₁) = √3 * M := by
    rw [ht₁, dist_comm, Subtype.dist_eq, coe_rot120Disk, dist_rot120_self]
  have d12 : dist (η t₁) (η t₂) = √3 * M := by
    rw [ht₂, dist_comm, Subtype.dist_eq, coe_rot120Disk, dist_rot120_self, ht₁,
      coe_rot120Disk, rot120.norm_map]
  have d20 : dist (η t₂) (η t₀) = √3 * M := by
    have ht3 : rot120Disk (η t₂) = η t₀ := by
      rw [ht₂, ht₁, rot120Disk_cubed]
    have hm2 : ‖(η t₂ : E2)‖ = M := by
      rw [ht₂, ht₁, coe_rot120Disk, coe_rot120Disk, rot120.norm_map, rot120.norm_map]
    rw [← ht3, dist_comm, Subtype.dist_eq, coe_rot120Disk, dist_rot120_self, hm2]
  rcases le_total t₀ t₁ with h01 | h10 <;> rcases le_total t₁ t₂ with h12 | h21 <;>
      rcases le_total t₀ t₂ with h02 | h20
  · linarith [two_dist_le_curveLen_of_ordered hη h01 h12, d01, d12]
  · linarith [two_dist_le_curveLen_of_ordered hη h01 h12, d01, d12]
  · linarith [two_dist_le_curveLen_of_ordered hη h02 h21, d20, d12, dist_comm (η t₀) (η t₂),
      dist_comm (η t₂) (η t₁)]
  · linarith [two_dist_le_curveLen_of_ordered hη h20 h01, d20, d01]
  · linarith [two_dist_le_curveLen_of_ordered hη h10 h02, d01, d20, dist_comm (η t₁) (η t₀),
      dist_comm (η t₀) (η t₂)]
  · linarith [two_dist_le_curveLen_of_ordered hη h12 h20, d12, d20]
  · linarith [two_dist_le_curveLen_of_ordered hη h21 h10, d12, d01, dist_comm (η t₂) (η t₁),
      dist_comm (η t₁) (η t₀)]
  · linarith [two_dist_le_curveLen_of_ordered hη h21 h10, d12, d01, dist_comm (η t₂) (η t₁),
      dist_comm (η t₁) (η t₀)]

private lemma integral_norm_uniformTriMeasure_le :
    ∫ x : unitDisk2, ‖(x : E2)‖ ∂(uniformTriMeasure : Measure unitDisk2) ≤ 1 / 2 := by
  have hmem1 : MemLp (fun x : unitDisk2 ↦ ‖(x : E2)‖) 2
      (uniformTriMeasure : Measure unitDisk2) := by
    refine MemLp.of_bound
      (integrable_of_cont uniformTriMeasure continuous_subtype_val.norm).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hx := x.2
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hx
  have hmem2 : MemLp (fun _ : unitDisk2 ↦ (1 : ℝ)) 2
      (uniformTriMeasure : Measure unitDisk2) :=
    memLp_const 1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul,
    integral_sq_norm_uniformTriMeasure] at hcs
  have hnn : 0 ≤ ∫ x : unitDisk2, ‖(x : E2)‖ ∂(uniformTriMeasure : Measure unitDisk2) :=
    integral_nonneg fun x ↦ norm_nonneg _
  nlinarith

theorem ppc_rot120_inv_ge {η : C(I, unitDisk2)} (hη : IsACCurve η)
    (hinv : rot120Disk '' Set.range η = Set.range η) :
    1 / 4 ≤ ppc uniformTriMeasure (73 / 250) η ∧
      ((∃ t : I, η t ≠ diskOrigin) → 1 / 4 < ppc uniformTriMeasure (73 / 250) η) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn ⟨0, trivial⟩
    (continuous_subtype_val.comp η.continuous).norm.continuousOn
  set M := ‖(η t₀ : E2)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hlen : 2 * √3 * M ≤ curveLen η := curveLen_ge_of_rot120_inv hη hinv t₀
  have hpt : ∀ x : unitDisk2,
      ‖(x : E2)‖ ^ 2 - Metric.infDist x (Set.range η) ^ 2 ≤ 2 * M * ‖(x : E2)‖ := by
    intro x
    have hlow : ‖(x : E2)‖ - M ≤ Metric.infDist x (Set.range η) := by
      refine (Metric.le_infDist (Set.range_nonempty η)).mpr ?_
      rintro _ ⟨t, rfl⟩
      have htM : ‖(η t : E2)‖ ≤ M := ht₀ trivial
      have htri : ‖(x : E2)‖ ≤ dist x (η t) + ‖(η t : E2)‖ := by
        calc ‖(x : E2)‖ = dist x diskOrigin := by
              simp only [Subtype.dist_eq, coe_diskOrigin, dist_zero_right]
          _ ≤ dist x (η t) + dist (η t) diskOrigin := dist_triangle _ _ _
          _ = dist x (η t) + ‖(η t : E2)‖ := by
              simp only [Subtype.dist_eq, coe_diskOrigin, dist_zero_right]
      linarith
    have hd_nn : 0 ≤ Metric.infDist x (Set.range η) := Metric.infDist_nonneg
    rcases le_total ‖(x : E2)‖ M with hxM | hMx
    · nlinarith [norm_nonneg (x : E2), sq_nonneg (Metric.infDist x (Set.range η))]
    · nlinarith [show (‖(x : E2)‖ - M) ^ 2 ≤ Metric.infDist x (Set.range η) ^ 2 by nlinarith]
  have hint1 := integrable_of_cont uniformTriMeasure (continuous_subtype_val.norm.pow 2)
  have hint2 := integrable_of_cont uniformTriMeasure
    (f := fun x : unitDisk2 ↦ Metric.infDist x (Set.range η) ^ 2)
    ((Metric.continuous_infDist_pt (Set.range η)).pow 2)
  have hint3 := integrable_of_cont uniformTriMeasure
    (f := fun x : unitDisk2 ↦ 2 * M * ‖(x : E2)‖)
    (continuous_const.mul continuous_subtype_val.norm)
  have hdiff : 1 / 4 - ppcFit uniformTriMeasure η ≤ M := by
    calc 1 / 4 - ppcFit uniformTriMeasure η
        = (∫ x : unitDisk2, ‖(x : E2)‖ ^ 2 ∂(uniformTriMeasure : Measure unitDisk2)) -
            ∫ x : unitDisk2, Metric.infDist x (Set.range η) ^ 2
              ∂(uniformTriMeasure : Measure unitDisk2) := by
          rw [integral_sq_norm_uniformTriMeasure, ppcFit_def]
      _ = ∫ x : unitDisk2, (‖(x : E2)‖ ^ 2 - Metric.infDist x (Set.range η) ^ 2)
            ∂(uniformTriMeasure : Measure unitDisk2) := (integral_sub hint1 hint2).symm
      _ ≤ ∫ x : unitDisk2, 2 * M * ‖(x : E2)‖ ∂(uniformTriMeasure : Measure unitDisk2) :=
          integral_mono (hint1.sub hint2) hint3 hpt
      _ = 2 * M * ∫ x : unitDisk2, ‖(x : E2)‖ ∂(uniformTriMeasure : Measure unitDisk2) :=
          integral_const_mul _ _
      _ ≤ 2 * M * (1 / 2) :=
          mul_le_mul_of_nonneg_left integral_norm_uniformTriMeasure_le (by linarith)
      _ = M := by ring
  have hsqrt_gt : (1 : ℝ) < 73 / 125 * √3 := by
    have hsq : (1 : ℝ) < (73 / 125 * √3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hppc : 1 / 4 + (73 / 125 * √3 - 1) * M ≤ ppc uniformTriMeasure (73 / 250) η := by
    rw [ppc_def]
    linarith [mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ 73 / 250)]
  refine ⟨by nlinarith, fun ⟨t, ht⟩ ↦ ?_⟩
  have hMpos : 0 < M :=
    lt_of_lt_of_le (norm_pos_iff.mpr fun h0 ↦ ht (Subtype.ext h0)) (ht₀ trivial)
  nlinarith

private lemma mem_unitDisk2_radialSeg (t : I) : ((t : ℝ) / 500) • v₀ ∈ unitDisk2 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_v₀, mul_one,
    abs_of_nonneg (div_nonneg t.2.1 (by norm_num))]
  linarith [t.2.2]

/-- Explicit radial segment `seg(t) = (t / 500) • v₀` beating `const 0` for `β = 73 / 250`. -/
noncomputable def radialSeg : C(I, unitDisk2) :=
  ⟨fun t ↦ ⟨((t : ℝ) / 500) • v₀, mem_unitDisk2_radialSeg t⟩,
    Continuous.subtype_mk ((continuous_subtype_val.div_const 500).smul continuous_const)
      mem_unitDisk2_radialSeg⟩

@[simp] theorem coe_radialSeg (t : I) : (radialSeg t : E2) = ((t : ℝ) / 500) • v₀ := by
  simp [radialSeg]

private lemma lipschitzWith_radialSeg : LipschitzWith (1 / 500 : ℝ≥0) radialSeg := fun s t ↦ by
  rw [edist_dist, edist_dist, Subtype.dist_eq, coe_radialSeg, coe_radialSeg, dist_eq_norm,
    ← sub_smul, norm_smul, norm_v₀, mul_one, ← sub_div, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 500)]
  have hdist : dist s t = |(s : ℝ) - t| := by rw [Subtype.dist_eq, Real.dist_eq]
  rw [hdist, ← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem isACCurve_radialSeg : IsACCurve radialSeg :=
  isACCurve_of_lipschitzWith lipschitzWith_radialSeg

theorem curveLen_radialSeg_le : curveLen radialSeg ≤ 1 / 500 := by
  simpa using curveLen_le_lipschitz lipschitzWith_radialSeg

theorem ppc_radialSeg_lt : ppc uniformTriMeasure (73 / 250) radialSeg < 1 / 4 := by
  have h0_mem : diskOrigin ∈ Set.range radialSeg := ⟨0, Subtype.ext (by simp)⟩
  have h0_pt : (0 : E2) ∈ Subtype.val '' Set.range radialSeg :=
    ⟨diskOrigin, h0_mem, coe_diskOrigin⟩
  have h1_pt : (1 / 500 : ℝ) • v₀ ∈ Subtype.val '' Set.range radialSeg :=
    ⟨radialSeg 1, mem_range_self 1, by simp [coe_radialSeg]⟩
  have hS_sub : triDomain (13 / 20) ⊆ triDomain 1 := fun ⟨u, v⟩ ⟨hu, hv, huv⟩ ↦
    ⟨hu, hv, by linarith⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ (1 / 250) * (1 - 3 / 2 * (p.1 + p.2) - 1 / 1000)
  have hpt : ∀ p ∈ triDomain 1,
      Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) ^ 2 ≤
        ‖triAffine p‖ ^ 2 - (triDomain (13 / 20)).indicator g p := by
    intro p _
    by_cases hp : p ∈ triDomain (13 / 20)
    · rw [indicator_of_mem hp]
      have hd1 : Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) ≤
          dist (triAffine p) ((1 / 500 : ℝ) • v₀) := Metric.infDist_le_dist_of_mem h1_pt
      have hd2 : dist (triAffine p) ((1 / 500 : ℝ) • v₀) ^ 2 = ‖triAffine p‖ ^ 2 - g p := by
        rw [dist_eq_norm, norm_sub_sq_real, inner_smul_right, norm_smul, norm_v₀, mul_one,
          Real.norm_of_nonneg (by norm_num), triAffine_inner_v₀]
        dsimp [g]; ring
      have hd_nn : 0 ≤ Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) :=
        Metric.infDist_nonneg
      nlinarith [hd1, hd2]
    · rw [indicator_of_notMem hp, sub_zero]
      have hd0 : Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) ≤
          ‖triAffine p‖ := by
        simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := triAffine p) h0_pt
      have hd_nn : 0 ≤ Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) :=
        Metric.infDist_nonneg
      nlinarith
  have hfit_eq : ppcFit uniformTriMeasure radialSeg =
      2 * ∫ p in triDomain 1,
        Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) ^ 2 := by
    rw [ppcFit_def]
    have heq : (fun x : unitDisk2 ↦ Metric.infDist x (Set.range radialSeg) ^ 2) =
        fun x : unitDisk2 ↦
          Metric.infDist (x : E2) (Subtype.val '' Set.range radialSeg) ^ 2 := by
      ext x; rw [Metric.infDist_image isometry_subtype_coe]
    rw [heq, integral_uniformTriMeasure_comp
      (f := fun x : E2 ↦ Metric.infDist x (Subtype.val '' Set.range radialSeg) ^ 2)
      ((Metric.continuous_infDist_pt _).pow 2), smul_eq_mul]
  have hint_inf : IntegrableOn
      (fun p ↦ Metric.infDist (triAffine p) (Subtype.val '' Set.range radialSeg) ^ 2)
      (triDomain 1) volume :=
    (((Metric.continuous_infDist_pt _).pow 2).comp
      continuous_triAffine).continuousOn.integrableOn_compact (isCompact_triDomain 1)
  have hint_norm : IntegrableOn (fun p ↦ ‖triAffine p‖ ^ 2) (triDomain 1) volume :=
    ((continuous_norm.pow 2).comp continuous_triAffine).continuousOn.integrableOn_compact
      (isCompact_triDomain 1)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hint_g : IntegrableOn ((triDomain (13 / 20)).indicator g) (triDomain 1) volume :=
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_triDomain 1)).indicator
      (measurableSet_triDomain (13 / 20))).mono_set (Subset.refl _)
  have hint_sub : IntegrableOn (fun p ↦ ‖triAffine p‖ ^ 2 - (triDomain (13 / 20)).indicator g p)
      (triDomain 1) volume := hint_norm.sub hint_g
  have hfit_le : ppcFit uniformTriMeasure radialSeg ≤
      1 / 4 - 2 * ∫ p in triDomain (13 / 20), g p := by
    have hmono := setIntegral_mono_on hint_inf hint_sub (measurableSet_triDomain 1) hpt
    rw [integral_sub hint_norm hint_g,
      setIntegral_indicator (measurableSet_triDomain (13 / 20)),
      inter_comm, inter_eq_left.mpr hS_sub] at hmono
    have hsq_eq : 2 * ∫ p in triDomain 1, ‖triAffine p‖ ^ 2 = 1 / 4 := by
      simpa [smul_eq_mul] using
        (integral_uniformTriMeasure_comp (f := fun x : E2 ↦ ‖x‖ ^ 2) (by fun_prop)).symm.trans
          integral_sq_norm_uniformTriMeasure
    linarith
  have hg_val : ∫ p in triDomain (13 / 20), g p = 58981 / 200000000 := by
    rw [setIntegral_triDomain_eq (by norm_num) hg_cont]
    have hinner (u : ℝ) :
        ∫ v in (0 : ℝ)..(13 / 20 - u), g (u, v) =
          (1 / 250) * ((999 / 1000 - 3 / 2 * u) * (13 / 20 - u) -
            3 / 4 * (13 / 20 - u) ^ 2) := by
      let G : ℝ → ℝ := fun v ↦ (1 / 250) * ((999 / 1000 - 3 / 2 * u) * v - 3 / 4 * v ^ 2)
      have hd : ∀ v ∈ uIcc (0 : ℝ) (13 / 20 - u), HasDerivAt G (g (u, v)) v := fun v _ ↦ by
        have hG := (((hasDerivAt_id v).const_mul (999 / 1000 - 3 / 2 * u)).sub
          ((hasDerivAt_pow 2 v).const_mul (3 / 4 : ℝ))).const_mul (1 / 250 : ℝ)
        exact hG.congr_deriv (by dsimp [g]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      dsimp [G]; ring
    rw [intervalIntegral.integral_congr fun u _ ↦ hinner u]
    let H : ℝ → ℝ := fun u ↦
      (1 / 250) * ((999 / 1000 * (13 / 20) - 3 / 4 * (13 / 20) ^ 2) * u -
        (999 / 1000) / 2 * u ^ 2 + 1 / 4 * u ^ 3)
    have hd2 : ∀ u ∈ uIcc (0 : ℝ) (13 / 20),
        HasDerivAt H ((1 / 250) * ((999 / 1000 - 3 / 2 * u) * (13 / 20 - u) -
          3 / 4 * (13 / 20 - u) ^ 2)) u := fun u _ ↦ by
      have hH := ((((hasDerivAt_id u).const_mul
        (999 / 1000 * (13 / 20) - 3 / 4 * (13 / 20) ^ 2)).sub
        ((hasDerivAt_pow 2 u).const_mul ((999 / 1000) / 2))).add
        ((hasDerivAt_pow 3 u).const_mul (1 / 4 : ℝ))).const_mul (1 / 250 : ℝ)
      exact hH.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [H]; norm_num
  rw [ppc_def]
  linarith [curveLen_radialSeg_le]

theorem range_rot120Curve_ne_of_isPPCMinimizer {γ : C(I, unitDisk2)}
    (hγ : IsPPCMinimizer uniformTriMeasure (73 / 250) γ) :
    Set.range (rot120Curve γ) ≠ Set.range γ := by
  intro heq
  rw [range_rot120Curve] at heq
  have h1 := (ppc_rot120_inv_ge ((isPPCMinimizer_iff _ _ _).mp hγ).1 heq).1
  have h2 := ((isPPCMinimizer_iff _ _ _).mp hγ).2 radialSeg isACCurve_radialSeg
  linarith [ppc_radialSeg_lt]

theorem rot120Curve_ne_of_isPPCMinimizer {γ : C(I, unitDisk2)}
    (hγ : IsPPCMinimizer uniformTriMeasure (73 / 250) γ) :
    rot120Curve γ ≠ γ :=
  fun heq ↦ range_rot120Curve_ne_of_isPPCMinimizer hγ
    (congrArg (fun f : C(I, unitDisk2) ↦ Set.range f) heq)

private lemma ppcFit_lipschitz (Λ : ProbabilityMeasure unitDisk2) (η₁ η₂ : C(I, unitDisk2)) :
    |ppcFit Λ η₁ - ppcFit Λ η₂| ≤ 4 * dist η₁ η₂ := by
  have hpt : ∀ x : unitDisk2,
      |Metric.infDist x (Set.range η₁) ^ 2 - Metric.infDist x (Set.range η₂) ^ 2| ≤
        4 * dist η₁ η₂ := by
    intro x
    have hd_sub1 : Metric.infDist x (Set.range η₁) - Metric.infDist x (Set.range η₂) ≤
        dist η₁ η₂ := by
      have hle : Metric.infDist x (Set.range η₁) - dist η₁ η₂ ≤
          Metric.infDist x (Set.range η₂) := by
        refine (Metric.le_infDist (Set.range_nonempty η₂)).mpr ?_
        rintro _ ⟨t, rfl⟩
        calc Metric.infDist x (Set.range η₁) - dist η₁ η₂
            ≤ dist x (η₁ t) - dist η₁ η₂ :=
              sub_le_sub_right (Metric.infDist_le_dist_of_mem (mem_range_self t)) _
          _ ≤ (dist x (η₂ t) + dist (η₂ t) (η₁ t)) - dist η₁ η₂ :=
              sub_le_sub_right (dist_triangle _ _ _) _
          _ ≤ dist x (η₂ t) := by
              rw [dist_comm (η₂ t) (η₁ t)]
              linarith [ContinuousMap.dist_apply_le_dist (f := η₁) (g := η₂) t]
      linarith
    have hd_sub2 : Metric.infDist x (Set.range η₂) - Metric.infDist x (Set.range η₁) ≤
        dist η₁ η₂ := by
      have hle : Metric.infDist x (Set.range η₂) - dist η₁ η₂ ≤
          Metric.infDist x (Set.range η₁) := by
        refine (Metric.le_infDist (Set.range_nonempty η₁)).mpr ?_
        rintro _ ⟨t, rfl⟩
        calc Metric.infDist x (Set.range η₂) - dist η₁ η₂
            ≤ dist x (η₂ t) - dist η₁ η₂ :=
              sub_le_sub_right (Metric.infDist_le_dist_of_mem (mem_range_self t)) _
          _ ≤ (dist x (η₁ t) + dist (η₁ t) (η₂ t)) - dist η₁ η₂ :=
              sub_le_sub_right (dist_triangle _ _ _) _
          _ ≤ dist x (η₁ t) := by
              linarith [ContinuousMap.dist_apply_le_dist (f := η₁) (g := η₂) t]
      linarith
    have habs : |Metric.infDist x (Set.range η₁) - Metric.infDist x (Set.range η₂)| ≤
        dist η₁ η₂ := abs_le.mpr ⟨by linarith, hd_sub1⟩
    have hbd (η : C(I, unitDisk2)) : Metric.infDist x (Set.range η) ≤ 2 := by
      have hx1 : ‖(x : E2)‖ ≤ 1 := by
        have hx := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at hx
      have hy1 : ‖(η 0 : E2)‖ ≤ 1 := by
        have hy := (η 0).2; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      calc Metric.infDist x (Set.range η) ≤ dist x (η 0) :=
            Metric.infDist_le_dist_of_mem (mem_range_self 0)
        _ ≤ ‖(x : E2)‖ + ‖(η 0 : E2)‖ := by
            rw [Subtype.dist_eq, dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hsum : Metric.infDist x (Set.range η₁) + Metric.infDist x (Set.range η₂) ≤ 4 := by
      linarith [hbd η₁, hbd η₂]
    have hsq_eq : |Metric.infDist x (Set.range η₁) ^ 2 - Metric.infDist x (Set.range η₂) ^ 2| =
        |Metric.infDist x (Set.range η₁) - Metric.infDist x (Set.range η₂)| *
          |Metric.infDist x (Set.range η₁) + Metric.infDist x (Set.range η₂)| := by
      rw [← abs_mul]; congr 1; ring
    rw [hsq_eq, abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    nlinarith [abs_nonneg (Metric.infDist x (Set.range η₁) - Metric.infDist x (Set.range η₂))]
  have hi1 := integrable_of_cont Λ
    (f := fun x : unitDisk2 ↦ Metric.infDist x (Set.range η₁) ^ 2)
    ((Metric.continuous_infDist_pt (Set.range η₁)).pow 2)
  have hi2 := integrable_of_cont Λ
    (f := fun x : unitDisk2 ↦ Metric.infDist x (Set.range η₂) ^ 2)
    ((Metric.continuous_infDist_pt (Set.range η₂)).pow 2)
  rw [ppcFit_def, ppcFit_def, ← integral_sub hi1 hi2]
  calc |∫ x : unitDisk2,
          (Metric.infDist x (Set.range η₁) ^ 2 - Metric.infDist x (Set.range η₂) ^ 2)
          ∂(Λ : Measure unitDisk2)|
      ≤ ∫ x : unitDisk2,
          |Metric.infDist x (Set.range η₁) ^ 2 - Metric.infDist x (Set.range η₂) ^ 2|
          ∂(Λ : Measure unitDisk2) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : unitDisk2, (4 * dist η₁ η₂) ∂(Λ : Measure unitDisk2) :=
        integral_mono (hi1.sub hi2).abs (integrable_const _) hpt
    _ = 4 * dist η₁ η₂ := by simp [probReal_univ]

theorem exists_isPPCMinimizer_unitDisk2 {β : ℝ} (hβ : 0 < β) :
    ∃ γ : C(I, unitDisk2), IsPPCMinimizer uniformTriMeasure β γ := by
  let _ : CompactSpace unitDisk2 := compactSpace_unitDisk2
  let S : Set ℝ := {v | ∃ γ : C(I, unitDisk2), IsACCurve γ ∧ v = ppc uniformTriMeasure β γ}
  have hS_ne : S.Nonempty := ⟨ppc uniformTriMeasure β (ContinuousMap.const I diskOrigin),
    ContinuousMap.const I diskOrigin, isACCurve_const _, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨γ, _, hv⟩ ↦ by
    rw [hv, ppc_def, ppcFit_def]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hβ.le (curveLen_nonneg γ))⟩
  let m := sInf S
  have hseq : ∀ n : ℕ, ∃ γ : C(I, unitDisk2),
      IsACCurve γ ∧ ppc uniformTriMeasure β γ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨v, ⟨γ, hγ, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨γ, hγ, hv⟩
  choose γ₀ hγ₀_ac hγ₀_lt using hseq
  let γ : ℕ → C(I, unitDisk2) := fun n ↦ constSpeedReparam (γ₀ n)
  have hcs : ∀ n, HasConstSpeed (γ n) := fun n ↦ constSpeedReparam_hasConstSpeed (hγ₀_ac n)
  have hlt : ∀ n, ppc uniformTriMeasure β (γ n) < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [ppc_constSpeedReparam uniformTriMeasure β (hγ₀_ac n)]; exact hγ₀_lt n
  have hlen_bdd : ∀ n, curveLen (γ n) ≤ (m + 1) / β := fun n ↦ by
    have hfit : 0 ≤ ppcFit uniformTriMeasure (γ n) := by
      rw [ppcFit_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hle : β * curveLen (γ n) ≤ m + 1 := by
      linarith [hlt n, show ppc uniformTriMeasure β (γ n) =
        ppcFit uniformTriMeasure (γ n) + β * curveLen (γ n) from ppc_def _ _ _]
    exact (le_div_iff₀ hβ).mpr (by linarith)
  have hbdd : BddAbove (Set.range (curveLen ∘ γ)) :=
    ⟨(m + 1) / β, fun _ ⟨n, hn⟩ ↦ hn ▸ hlen_bdd n⟩
  obtain ⟨φ, γ_star, hφ_mono, hγ_ac, hlim, _⟩ :=
    curveLen_compact_of_constSpeed_bdd γ hcs hbdd
  have hfit_lim : Tendsto (fun k ↦ ppcFit uniformTriMeasure (γ (φ k))) atTop
      (𝓝 (ppcFit uniformTriMeasure γ_star)) := by
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    filter_upwards [hlim (ε / 4) (by positivity)] with k hk
    dsimp only [Function.comp_apply] at hk
    rw [Real.dist_eq]
    calc |ppcFit uniformTriMeasure (γ (φ k)) - ppcFit uniformTriMeasure γ_star|
        ≤ 4 * dist (γ (φ k)) γ_star := ppcFit_lipschitz uniformTriMeasure _ _
      _ < 4 * (ε / 4) := by linarith
      _ = ε := by ring
  have hmin_le : ppc uniformTriMeasure β γ_star ≤ m := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_fit : ∀ᶠ k in atTop,
        ppcFit uniformTriMeasure γ_star - ε / 2 < ppcFit uniformTriMeasure (γ (φ k)) := by
      have := (Metric.tendsto_nhds.mp hfit_lim) (ε / 2) (by positivity)
      filter_upwards [this] with k hk
      rw [Real.dist_eq, abs_lt] at hk
      linarith [hk.1]
    have hev_inv : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      exact (Metric.tendsto_nhds.mp ht) (ε / 2) (by positivity) |>.mono fun k hk ↦ by
        dsimp only [Function.comp_apply] at hk
        rw [Real.dist_eq, sub_zero] at hk
        exact lt_of_le_of_lt (le_abs_self _) hk
    have hlen_ev : ∀ᶠ k in atTop,
        curveLen (γ (φ k)) ≤ (m - ppcFit uniformTriMeasure γ_star + ε) / β := by
      filter_upwards [hev_fit, hev_inv] with k hk1 hk2
      have h1 := hlt (φ k)
      rw [ppc_def] at h1
      rw [le_div_iff₀ hβ]
      linarith
    have hC : 0 ≤ (m - ppcFit uniformTriMeasure γ_star + ε) / β := by
      obtain ⟨k, hk⟩ := hlen_ev.exists
      exact (curveLen_nonneg _).trans hk
    have hlen_star := curveLen_le_of_tendsto_of_eventually_le (fun k ↦ γ (φ k)) γ_star hC
      (Filter.Eventually.of_forall fun k ↦ (hcs (φ k)).isACCurve) hlen_ev
      (fun t ↦ (continuous_eval_const t).tendsto γ_star |>.comp hlim)
    rw [ppc_def]
    have hmul := (le_div_iff₀ hβ).mp hlen_star
    linarith
  refine ⟨γ_star, (isPPCMinimizer_iff _ _ _).mpr ⟨hγ_ac, fun η hη ↦ ?_⟩⟩
  exact hmin_le.trans (csInf_le hS_bdd ⟨η, hη, rfl⟩)

theorem nonuniqueness_equilateral_triangle :
    ∃ γ₁ γ₂ : C(I, unitDisk2),
      IsPPCMinimizer uniformTriMeasure (73 / 250) γ₁ ∧
      IsPPCMinimizer uniformTriMeasure (73 / 250) γ₂ ∧
      Set.range γ₁ ≠ Set.range γ₂ ∧
      γ₁ ≠ γ₂ := by
  obtain ⟨γ, hγ⟩ := exists_isPPCMinimizer_unitDisk2 (by norm_num : (0 : ℝ) < 73 / 250)
  exact ⟨γ, rot120Curve γ, hγ, rot120Curve_isPPCMinimizer hγ,
    (range_rot120Curve_ne_of_isPPCMinimizer hγ).symm,
    (rot120Curve_ne_of_isPPCMinimizer hγ).symm⟩

/-- Full statement of `prop:r2-nonuniqueness` on `unitDisk2` with `uniformTriMeasure`
and penalty `β = 73 / 250`. -/
theorem prop_r2_nonuniqueness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (Λ : ProbabilityMeasure X) (β : ℝ),
      0 < β ∧ ∃ γ₁ γ₂ : C(I, X),
        IsPPCMinimizer Λ β γ₁ ∧ IsPPCMinimizer Λ β γ₂ ∧ Set.range γ₁ ≠ Set.range γ₂ := by
  let _ : CompactSpace unitDisk2 := compactSpace_unitDisk2
  obtain ⟨γ₁, γ₂, h1, h2, hr, _⟩ := nonuniqueness_equilateral_triangle
  exact ⟨unitDisk2, inferInstance, inferInstance, inferInstance, inferInstance,
    uniformTriMeasure, 73 / 250, by norm_num, γ₁, γ₂, h1, h2, hr⟩

end NonuniquenessSmallBeta

section ErratumLargeBeta

theorem ppc_large_beta_ge (β : ℝ) {γ : C(I, unitDisk2)} (hγ : IsACCurve γ) :
    ppc uniformTriMeasure β (ContinuousMap.const I diskOrigin) +
      ‖(γ 0 : E2)‖ ^ 2 + (β - 4) * curveLen γ ≤ ppc uniformTriMeasure β γ := by
  set L := curveLen γ
  have hpt : ∀ x : unitDisk2,
      dist x (γ 0) ^ 2 - Metric.infDist x (Set.range γ) ^ 2 ≤ 4 * L := by
    intro x
    have hd_le : Metric.infDist x (Set.range γ) ≤ dist x (γ 0) :=
      Metric.infDist_le_dist_of_mem (mem_range_self 0)
    have hr_le : dist x (γ 0) - L ≤ Metric.infDist x (Set.range γ) := by
      refine (Metric.le_infDist (Set.range_nonempty γ)).mpr ?_
      rintro _ ⟨t, rfl⟩
      have htri := dist_triangle x (γ t) (γ 0)
      have hdt : dist (γ t) (γ 0) ≤ L := dist_le_curveLen hγ t 0
      linarith
    have hx_norm : ‖(x : E2)‖ ≤ 1 := by
      have hx := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have h0_norm : ‖(γ 0 : E2)‖ ≤ 1 := by
      have hg := (γ 0).2; rwa [Metric.mem_closedBall, dist_zero_right] at hg
    have hr_bd : dist x (γ 0) ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    have hd_nn : 0 ≤ Metric.infDist x (Set.range γ) := Metric.infDist_nonneg
    nlinarith
  have hint1 := integrable_of_cont uniformTriMeasure (f := fun x : unitDisk2 ↦ dist x (γ 0) ^ 2)
    ((continuous_id.dist continuous_const).pow 2)
  have hint2 := integrable_of_cont uniformTriMeasure
    (f := fun x : unitDisk2 ↦ Metric.infDist x (Set.range γ) ^ 2)
    ((Metric.continuous_infDist_pt (Set.range γ)).pow 2)
  have hdiff : ppcFit uniformTriMeasure (ContinuousMap.const I (γ 0)) -
      ppcFit uniformTriMeasure γ ≤ 4 * L := by
    have hrange : Set.range (ContinuousMap.const I (γ 0)) = {γ 0} := by ext y; simp [eq_comm]
    have heq : (fun x : unitDisk2 ↦
        Metric.infDist x (Set.range (ContinuousMap.const I (γ 0))) ^ 2) =
        fun x : unitDisk2 ↦ dist x (γ 0) ^ 2 := by
      ext x; rw [hrange, Metric.infDist_singleton]
    rw [ppcFit_def, ppcFit_def, heq, ← integral_sub hint1 hint2]
    calc ∫ x : unitDisk2, (dist x (γ 0) ^ 2 - Metric.infDist x (Set.range γ) ^ 2)
          ∂(uniformTriMeasure : Measure unitDisk2)
        ≤ ∫ _ : unitDisk2, (4 * L) ∂(uniformTriMeasure : Measure unitDisk2) :=
          integral_mono (hint1.sub hint2) (integrable_const _) hpt
      _ = 4 * L := by simp [probReal_univ]
  have hconst_eq : ppcFit uniformTriMeasure (ContinuousMap.const I (γ 0)) =
      ppc uniformTriMeasure β (ContinuousMap.const I diskOrigin) + ‖(γ 0 : E2)‖ ^ 2 := by
    rw [ppcFit_const, ppc_def, ppcFit_const_diskOrigin, curveLen_const, mul_zero, add_zero]
  rw [ppc_def uniformTriMeasure β γ]
  linarith

theorem unique_minimizer_of_four_lt_beta {β : ℝ} (hβ : 4 < β) :
    IsPPCMinimizer uniformTriMeasure β (ContinuousMap.const I diskOrigin) ∧
      ∀ γ : C(I, unitDisk2), IsPPCMinimizer uniformTriMeasure β γ ↔
        γ = ContinuousMap.const I diskOrigin := by
  have hge : ∀ γ : C(I, unitDisk2), IsACCurve γ →
      ppc uniformTriMeasure β (ContinuousMap.const I diskOrigin) ≤ ppc uniformTriMeasure β γ := by
    intro γ hγ
    have h1 := ppc_large_beta_ge β hγ
    have h2 : 0 ≤ ‖(γ 0 : E2)‖ ^ 2 + (β - 4) * curveLen γ :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hβ.le) (curveLen_nonneg γ))
    linarith
  have hmin0 : IsPPCMinimizer uniformTriMeasure β (ContinuousMap.const I diskOrigin) :=
    (isPPCMinimizer_iff _ _ _).mpr ⟨isACCurve_const _, hge⟩
  refine ⟨hmin0, fun γ ↦ ⟨fun hγ ↦ ?_, fun h0 ↦ h0 ▸ hmin0⟩⟩
  rw [isPPCMinimizer_iff] at hγ
  have heq : ppc uniformTriMeasure β γ =
      ppc uniformTriMeasure β (ContinuousMap.const I diskOrigin) :=
    le_antisymm (hγ.2 _ (isACCurve_const _)) (hge γ hγ.1)
  have h1 := ppc_large_beta_ge β hγ.1
  have hnorm0 : ‖(γ 0 : E2)‖ ^ 2 = 0 := by
    have hb : 0 ≤ (β - 4) * curveLen γ := mul_nonneg (sub_nonneg.mpr hβ.le) (curveLen_nonneg γ)
    linarith [sq_nonneg ‖(γ 0 : E2)‖]
  have hlen0 : curveLen γ = 0 := by
    have hb : 0 ≤ (β - 4) * curveLen γ := mul_nonneg (sub_nonneg.mpr hβ.le) (curveLen_nonneg γ)
    have hprod0 : (β - 4) * curveLen γ = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_left (by linarith)
  have hg0 : γ 0 = diskOrigin := Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  ext t
  have hdt : dist (γ t) (γ 0) ≤ 0 := hlen0 ▸ dist_le_curveLen hγ.1 t 0
  have hpt : γ t = γ 0 := dist_eq_zero.mp (le_antisymm hdt dist_nonneg)
  simp [hpt, hg0]

/-- Erratum counterexample (`prop:r2-nonuniqueness` fails for large `β`, e.g. `β = 5 > 4`):
the constant curve at `0` is the strictly unique minimizer of `PPC(uniformTriMeasure; 5)`. -/
theorem unique_minimizer_large_beta :
    IsPPCMinimizer uniformTriMeasure 5 (ContinuousMap.const I diskOrigin) ∧
      (∀ γ : C(I, unitDisk2), IsACCurve γ →
        ppc uniformTriMeasure 5 (ContinuousMap.const I diskOrigin) ≤ ppc uniformTriMeasure 5 γ ∧
          (ppc uniformTriMeasure 5 (ContinuousMap.const I diskOrigin) =
            ppc uniformTriMeasure 5 γ ↔ γ = ContinuousMap.const I diskOrigin)) ∧
      (∀ γ : C(I, unitDisk2), IsPPCMinimizer uniformTriMeasure 5 γ ↔
        γ = ContinuousMap.const I diskOrigin) := by
  have h4 := unique_minimizer_of_four_lt_beta (by norm_num : (4 : ℝ) < 5)
  refine ⟨h4.1, fun γ hγ ↦ ⟨((isPPCMinimizer_iff _ _ _).mp h4.1).2 γ hγ, ?_⟩, h4.2⟩
  constructor
  · intro heq
    refine (h4.2 γ).mp ((isPPCMinimizer_iff _ _ _).mpr ⟨hγ, fun η hη ↦ ?_⟩)
    rw [← heq]
    exact ((isPPCMinimizer_iff _ _ _).mp h4.1).2 η hη
  · rintro rfl; rfl

end ErratumLargeBeta

end Papers.arxiv_2505_04168
