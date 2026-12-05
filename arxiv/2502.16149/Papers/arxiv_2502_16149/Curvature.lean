module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar, Hemangi Madhusudan Shah,
   Bankteshwar Tiwari, "The Funk-Finsler Structure in the Constant Curvature Spaces",
   arXiv:2502.16149, https://arxiv.org/abs/2502.16149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_16149/README.md.
-/

public import Papers.arxiv_2502_16149.Defs
public import Papers.arxiv_2502_16149.SphericalFunk
public import PaperLib.Geometry.Finsler.RandersCurvature
public import PaperLib.Geometry.Finsler.ProjectiveFlatness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Riemann, Ricci, and Flag Curvature of the Constant-Curvature Funk–Finsler Metric

Formalization of §4.2 (`thm4.2`, `eqn 4.4.2A`, `eqnn 4.3.70`–`4.3.77`), §4.3 (`thm1.2`,
`eq (K)`), and Remark 1.4 (`main.tex:106-114, 533-652`) of Kumar–Shah–Tiwari
(`arXiv:2502.16149v1`): constant sectional curvature `-1` of `alphaMat r`, explicit second
covariant derivatives and skew vector `tauVec`, closed-drift Randers curvature formulas for
`funkFinsler ε r`, sign classification in Euclidean/hyperbolic/spherical cases, and hyperbolic
radial completeness/incompleteness behavior.

## Main declarations

- **Underlying Riemannian curvature**: `alpha_isConstSectionalCurvatureRiemannianOn`.
- **Second covariant derivatives & skew vector**: `randersCovDeriv2_alphaMat_betaVec_self`,
  `psi_errata_counterexample`, `randersCovDeriv2_alphaMat_betaVec_skew`.
- **Theorem 4.2 & Theorem 1.2**: `thm4_2_riemann`, `thm4_2_ricci_and_flag`,
  `flagCurvature_add_one_fourth_funkFinsler`, `eq_K_errata_counterexample`, `thm1_2_euclidean`,
  `thm1_2_hyperbolic`, `thm1_2_spherical`.
- **Remark 1.4**: `remark1_4_hyperbolic_negative_curvature_and_radial_completeness`.

## Source correspondence

- `main.tex` (`arXiv:2502.16149v1`):
  `\label{thm1.2}`, Remark (`main.tex:111-114`), Theorem 4.2 (`main.tex:533-608`, `\label{eqnn
  4.3.710}`–`\label{eqnn 4.3.77}`), and `\label{sb4}`.

## Formalization Notes

- `main.tex:586, 617, 627`: `(1 + |x|^2)` omits `ε` in `(1 + ε |x|^2)` (see
  `psi_errata_counterexample`; repaired in `psiFn`).
- `main.tex:635`: `1` omits `|ξ|^2` in `|ξ|^2 + ε(|x|^2 |ξ|^2 - ⟨x, ξ⟩^2)` (see
  `eq_K_errata_counterexample`; repaired in `flagCurvature_add_one_fourth_funkFinsler`).
- `main.tex:111-114`: the hyperbolic disc `(diskE r, funkFinsler (-1) r)` has flag curvature
  `< -1/4 < 0` and forward radial divergence on `0 < r ≤ 1`, but is backward radially finite
  (backward-incomplete) when `0 < r < 1` (see
  `remark1_4_hyperbolic_negative_curvature_and_radial_completeness`).
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2502_16149

/-! ### Private Helpers -/

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma fderiv_congr_nhds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G} {f' : E →L[ℝ] G} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hg : HasFDerivAt g f' x) (heq : ∀ z ∈ s, f z = g z) : fderiv ℝ f x = f' :=
  (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hs heq)).trans hg.fderiv

private lemma hasFDerivAt_norm_sq_euc (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
  (hasFDerivAt_id x).norm_sq.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply ℝ, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, id_eq]

private lemma eqOn_sprayCoeff_of_eqOn {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.sprayCoeff F₁ x y = FinslerGeometry.sprayCoeff F₂ x y := by
  have hFx : F₁ x = F₂ x := funext (heq x hx)
  have hvel : ∀ z ∈ U, ∀ w,
      FinslerGeometry.velDerivHalfSq F₁ z w = FinslerGeometry.velDerivHalfSq F₂ z w := by
    intro z hz w
    have hFz : F₁ z = F₂ z := funext (heq z hz)
    simp only [FinslerGeometry.velDerivHalfSq_def, FinslerGeometry.halfSq_def, hFz]
  have hpos : FinslerGeometry.posDerivHalfSq F₁ x y = FinslerGeometry.posDerivHalfSq F₂ x y := by
    have hev : (fun z ↦ FinslerGeometry.halfSq (F₁ z) y) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.halfSq (F₂ z) y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by
        simp only [FinslerGeometry.halfSq_apply, heq z hz y]
    exact hev.fderiv_eq
  have hrhs : FinslerGeometry.sprayRHS F₁ x y = FinslerGeometry.sprayRHS F₂ x y := by
    have hev : (fun z ↦ FinslerGeometry.velDerivHalfSq F₁ z y) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.velDerivHalfSq F₂ z y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hvel z hz y
    simp only [FinslerGeometry.sprayRHS_def, hev.fderiv_eq, hpos]
  simp only [FinslerGeometry.sprayCoeff_def, hFx, hrhs]

private lemma eqOn_riemannCurvature_of_eqOn {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.riemannCurvature F₁ x ξ = FinslerGeometry.riemannCurvature F₂ x ξ := by
  have hsp : ∀ z ∈ U, FinslerGeometry.sprayCoeff F₁ z = FinslerGeometry.sprayCoeff F₂ z :=
    fun z hz ↦ funext fun w ↦ eqOn_sprayCoeff_of_eqOn hU heq hz w
  have hN : ∀ z ∈ U, ∀ w,
      FinslerGeometry.nonlinearConn F₁ z w = FinslerGeometry.nonlinearConn F₂ z w :=
    fun z hz w ↦ by simp only [FinslerGeometry.nonlinearConn_def, hsp z hz]
  have hB : FinslerGeometry.berwaldConn F₁ x ξ = FinslerGeometry.berwaldConn F₂ x ξ := by
    have hNx : FinslerGeometry.nonlinearConn F₁ x = FinslerGeometry.nonlinearConn F₂ x :=
      funext (hN x hx)
    simp only [FinslerGeometry.berwaldConn_def, hNx]
  have hGx_fd : fderiv ℝ (fun z ↦ FinslerGeometry.sprayCoeff F₁ z ξ) x =
      fderiv ℝ (fun z ↦ FinslerGeometry.sprayCoeff F₂ z ξ) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      eqOn_sprayCoeff_of_eqOn hU heq hz ξ)
  have hNx_fd : fderiv ℝ (fun z ↦ FinslerGeometry.nonlinearConn F₁ z ξ) x =
      fderiv ℝ (fun z ↦ FinslerGeometry.nonlinearConn F₂ z ξ) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hN z hz ξ)
  simp only [FinslerGeometry.riemannCurvature_def, hGx_fd, hNx_fd, hB,
    eqOn_sprayCoeff_of_eqOn hU heq hx ξ, hN x hx ξ]

private lemma eqOn_ricciCurvature_of_eqOn {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.ricciCurvature F₁ x ξ = FinslerGeometry.ricciCurvature F₂ x ξ := by
  simp only [FinslerGeometry.ricciCurvature_def, eqOn_riemannCurvature_of_eqOn hU heq hx ξ]

private lemma alphaMat_bil {r : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ diskE r)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    u.ofLp ⬝ᵥ (alphaMat r z *ᵥ v.ofLp) =
      (r ^ 2 - ‖z‖ ^ 2)⁻¹ * ⟪u, v⟫ + ((r ^ 2 - ‖z‖ ^ 2) ^ 2)⁻¹ * ⟪z, u⟫ * ⟪z, v⟫ := by
  have hd : (r ^ 2 - ‖z‖ ^ 2) ≠ 0 := (sub_norm_sq_pos hz).ne'
  simp only [dotProduct, mulVec, Fin.sum_univ_two, alphaMat_apply, norm_sq_fin2, inner_fin2]
  norm_num; field_simp [hd, (norm_sq_fin2 z ▸ hd)]; ring

private lemma sprayCoeff_alphaMat {r : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.sprayCoeff (fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w) x ξ =
      (⟪x, ξ⟫ / (r ^ 2 - ‖x‖ ^ 2)) • ξ := by
  let U := diskE r
  have hU : IsOpen U := isOpen_diskE r
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r ^ 2 - ‖z‖ ^ 2
  have hs_pos : ∀ z ∈ U, 0 < s z := fun z hz ↦ sub_norm_sq_pos hz
  have hs_fd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt s ((-2 : ℝ) • innerSL ℝ z) z :=
    fun z ↦ ((hasFDerivAt_const (r ^ 2) z).sub (hasFDerivAt_norm_sq_euc z)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul]; ring)
  have hs_inv_d : ∀ z ∈ U, HasFDerivAt (fun q ↦ (s q)⁻¹)
      (((2 : ℝ) * ((s z) ^ 2)⁻¹) • innerSL ℝ z) z := fun z hz ↦
    ((hasDerivAt_inv (hs_pos z hz).ne').comp_hasFDerivAt z (hs_fd z)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]; ring)
  have hs_inv2_d : HasFDerivAt (fun q ↦ ((s q) ^ 2)⁻¹)
      (((4 : ℝ) * ((s x) ^ 3)⁻¹) • innerSL ℝ x) x :=
    ((hasDerivAt_inv (sq_pos_of_pos (hs_pos x hx)).ne').comp_hasFDerivAt x
      ((hs_fd x).pow 2)).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [(hs_pos x hx).ne']; ring
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w
  have hF := FinslerGeometry.isSmoothFinslerMetricOn_riemannianMetric (contDiffOn_alphaMat r)
    fun _ hz ↦ alphaMat_posDef hz
  have hFx := hF.2 x hx
  have hhs_eq : ∀ z ∈ U, ∀ w : EuclideanSpace ℝ (Fin 2), FinslerGeometry.halfSq (F z) w =
      (1 / 2 : ℝ) * ((s z)⁻¹ * ‖w‖ ^ 2 + ((s z) ^ 2)⁻¹ * ⟪z, w⟫ ^ 2) := fun z hz w ↦ by
    rw [FinslerGeometry.halfSq_apply,
      FinslerGeometry.sq_riemannianNorm (alphaMat_posDef hz).posSemidef w, alphaMat_bil hz,
      real_inner_self_eq_norm_sq]; ring
  have hg_val : ∀ z ∈ U, ∀ w u v : EuclideanSpace ℝ (Fin 2),
      FinslerGeometry.fundamentalTensor (F z) w u v =
        (s z)⁻¹ * ⟪u, v⟫ + ((s z) ^ 2)⁻¹ * ⟪z, u⟫ * ⟪z, v⟫ := fun z hz w u v ↦ by
    rw [← alphaMat_bil hz u v, ← FinslerGeometry.fundamentalMatrix_riemannianNorm
      (alphaMat_posDef hz) w, FinslerGeometry.dotProduct_mulVec_fundamentalMatrix_bilinear,
      WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hpos_eq : ∀ w : EuclideanSpace ℝ (Fin 2), FinslerGeometry.posDerivHalfSq F x ξ w =
      ((s x) ^ 2)⁻¹ * ⟪x, w⟫ * ‖ξ‖ ^ 2 + 2 * ((s x) ^ 3)⁻¹ * ⟪x, w⟫ * ⟪x, ξ⟫ ^ 2 +
        ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪w, ξ⟫ := fun w ↦ by
    have hiz : HasFDerivAt (fun z ↦ ⟪ξ, z⟫ ^ 2) ((2 * ⟪x, ξ⟫) • innerSL ℝ ξ) x :=
      (((innerSL ℝ ξ).hasFDerivAt (x := x)).pow 2).congr_fderiv <| by
        ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        change 2 * ⟪ξ, x⟫ ^ (2 - 1) * (innerSL ℝ ξ v) = _; rw [real_inner_comm x ξ]; ring
    rw [FinslerGeometry.posDerivHalfSq_apply, fderiv_congr_nhds (hU.mem_nhds hx)
      ((((hs_inv_d x hx).mul_const (‖ξ‖ ^ 2)).add (hs_inv2_d.mul hiz)).const_mul (1 / 2 : ℝ))
      fun z hz ↦ by simp only [Pi.add_apply, Pi.mul_apply, hhs_eq z hz ξ, real_inner_comm z ξ]]
    simp only [smul_apply, add_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (‖ξ‖ ^ 2 * (2 * (s x ^ 2)⁻¹ * ⟪x, w⟫) + ((s x ^ 2)⁻¹ *
      (2 * ⟪x, ξ⟫ * ⟪ξ, w⟫) + ⟪ξ, x⟫ ^ 2 * (4 * (s x ^ 3)⁻¹ * ⟪x, w⟫))) = _
    rw [real_inner_comm ξ x, real_inner_comm ξ w]; ring
  have hvel_eq : ∀ z ∈ U, FinslerGeometry.velDerivHalfSq F z ξ =
      (s z)⁻¹ • innerSL ℝ ξ + (((s z) ^ 2)⁻¹ * ⟪ξ, z⟫) • innerSL ℝ z := fun z hz ↦ by
    have hfd := (((((hasFDerivAt_id ξ).norm_sq).const_mul (s z)⁻¹).add
      ((((innerSL ℝ z).hasFDerivAt (x := ξ)).pow 2).const_mul ((s z) ^ 2)⁻¹)).const_mul
      (1 / 2 : ℝ)).fderiv
    rw [FinslerGeometry.velDerivHalfSq_def, show FinslerGeometry.halfSq (F z) = fun w ↦
      (1 / 2 : ℝ) * ((s z)⁻¹ * ‖w‖ ^ 2 + ((s z) ^ 2)⁻¹ * ⟪z, w⟫ ^ 2) from funext (hhs_eq z hz)]
    refine hfd.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
    change (1 / 2 : ℝ) * ((s z)⁻¹ * (2 * ⟪ξ, v⟫) +
      (s z ^ 2)⁻¹ * (2 * ⟪z, ξ⟫ ^ (2 - 1) * ⟪z, v⟫)) = _; rw [real_inner_comm z ξ]; simp; ring
  have hDx_vel : ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z ξ) x ξ w =
      3 * ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪ξ, w⟫ + 4 * ((s x) ^ 3)⁻¹ * ⟪x, ξ⟫ ^ 2 * ⟪x, w⟫ +
        ((s x) ^ 2)⁻¹ * ‖ξ‖ ^ 2 * ⟪x, w⟫ := fun w ↦ by
    rw [fderiv_congr_nhds (hU.mem_nhds hx) (((hs_inv_d x hx).smul_const (innerSL ℝ ξ)).add
      ((hs_inv2_d.mul ((innerSL ℝ ξ).hasFDerivAt (x := x))).smul
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := x))))
      fun z hz ↦ hvel_eq z hz]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    change 2 * (s x ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪ξ, w⟫ + (((s x ^ 2)⁻¹ * ⟪ξ, x⟫) * ⟪ξ, w⟫ +
      ((s x ^ 2)⁻¹ * ⟪ξ, ξ⟫ + ⟪ξ, x⟫ * (4 * (s x ^ 3)⁻¹ * ⟪x, ξ⟫)) * ⟪x, w⟫) = _
    rw [real_inner_self_eq_norm_sq, real_inner_comm ξ x]; ring
  let P : EuclideanSpace ℝ (Fin 2) := (⟪x, ξ⟫ / s x) • ξ
  have hrhs : ∀ w : EuclideanSpace ℝ (Fin 2), FinslerGeometry.sprayRHS F x ξ w =
      FinslerGeometry.fundamentalTensor (F x) ξ ((2 : ℝ) • P) w := fun w ↦ by
    rw [FinslerGeometry.sprayRHS_apply, hDx_vel w, hpos_eq w]
    simp only [map_smul, smul_apply, smul_eq_mul, hg_val x hx ξ ξ w, P, real_inner_comm w ξ]
    field_simp [(hs_pos x hx).ne']; ring
  have hdiff : (2 : ℝ) • FinslerGeometry.sprayCoeff F x ξ - (2 : ℝ) • P = 0 := by_contra fun h0 ↦
    (hFx.fundamentalTensor_pos hξ h0).ne' <| by
      have hsp := FinslerGeometry.fundamentalTensor_two_smul_sprayCoeff (F := F) hFx hξ
      change FinslerGeometry.fundamentalTensor (F x) ξ ((2 : ℝ) • FinslerGeometry.sprayCoeff F x ξ -
          (2 : ℝ) • P) ((2 : ℝ) • FinslerGeometry.sprayCoeff F x ξ - (2 : ℝ) • P) = 0
      simp only [map_sub, sub_apply, hsp, hrhs, sub_self]
  have h1 := congrArg ((1 / 2 : ℝ) • ·) (sub_eq_zero.mp hdiff)
  conv at h1 => lhs; rw [smul_smul]
  conv at h1 => rhs; rw [smul_smul]
  rwa [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at h1

private lemma riemannianChristoffel_alphaMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (u v : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.riemannianChristoffel (alphaMat r) x u v =
      (r ^ 2 - ‖x‖ ^ 2)⁻¹ • (⟪x, u⟫ • v + ⟪x, v⟫ • u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hN := FinslerGeometry.nonlinearConn_riemannianMetric (isOpen_diskE r)
      (contDiffOn_alphaMat r) (fun _ hz ↦ alphaMat_posDef hz) hx hu
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, w⟫ / (r ^ 2 - ‖x‖ ^ 2)) • w)
        ((r ^ 2 - ‖x‖ ^ 2)⁻¹ • ((innerSL ℝ x).smulRight u +
          ⟪x, u⟫ • ContinuousLinearMap.id ℝ _)) u := by
      have h1 : HasFDerivAt (fun w ↦ ⟪x, w⟫ / (r ^ 2 - ‖x‖ ^ 2))
          ((r ^ 2 - ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) u := by
        rw [show (fun w ↦ ⟪x, w⟫ / (r ^ 2 - ‖x‖ ^ 2)) =
            fun w ↦ (r ^ 2 - ‖x‖ ^ 2)⁻¹ * (innerSL ℝ x w) from
          funext fun w ↦ by rw [div_eq_inv_mul]; rfl]
        exact (innerSL ℝ x).hasFDerivAt.const_mul (r ^ 2 - ‖x‖ ^ 2)⁻¹
      refine (h1.smul (hasFDerivAt_id u)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply ℝ, smul_eq_mul, id_eq]
      rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, add_comm]
    rw [← hN, FinslerGeometry.nonlinearConn_def, fderiv_congr_nhds
      (isOpen_compl_singleton.mem_nhds hu) hfd fun w hw ↦ sprayCoeff_alphaMat hx hw]
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply ℝ, smul_add, smul_smul, add_comm]

private lemma covDerivOneForm_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (u v : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x u v =
      (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ⟪u, v⟫ - 2 * ε * ⟪x, u⟫ * ⟪x, v⟫) /
        ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) := by
  have hd1 := sub_norm_sq_pos hx
  have hd2 := one_add_eps_norm_sq_pos hεr hx
  let D1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r ^ 2 - ‖z‖ ^ 2
  let D2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 + ε * ‖z‖ ^ 2
  have hnorm := hasFDerivAt_norm_sq_euc x
  have hD1 : HasFDerivAt D1 ((-2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (r ^ 2) x).sub hnorm).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp)
  have hD2 : HasFDerivAt D2 ((2 * ε) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (1 : ℝ) x).add (hnorm.const_mul ε)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
  have hden_fd : HasFDerivAt (fun z ↦ D1 z * D2 z)
      ((2 * (ε * D1 x - D2 x)) • innerSL ℝ x) x := by
    refine (hD1.mul hD2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hc_fd : HasFDerivAt (fun z ↦ (1 + ε * r ^ 2) / (D1 z * D2 z))
      ((-((1 + ε * r ^ 2) * (2 * (ε * D1 x - D2 x)) / (D1 x ^ 2 * D2 x ^ 2))) •
        innerSL ℝ x) x := by
    have hinv := (hasDerivAt_inv (mul_pos hd1 hd2).ne').comp_hasFDerivAt x hden_fd
    refine (hinv.const_mul (1 + ε * r ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, smul_eq_mul]; rw [mul_pow]; ring
  have hbeta_fd := (hc_fd.smul (hasFDerivAt_id x)).fderiv
  rw [show ((fun z ↦ (1 + ε * r ^ 2) / (D1 z * D2 z)) • id) = betaVec ε r from
    funext fun z ↦ (betaVec_def ε r z).symm] at hbeta_fd
  rw [FinslerGeometry.covDerivOneForm_apply, hbeta_fd, riemannianChristoffel_alphaMat hx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply ℝ, id_eq, smul_eq_mul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, betaVec_def,
    real_inner_comm v u]
  dsimp only [D1, D2]
  field_simp [hd1.ne', hd2.ne']; ring

private lemma randersCovDeriv2_alphaMat_betaVec_eq {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (u v w : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.randersCovDeriv2 (alphaMat r) (betaVec ε r) x u v w =
      (-2 * ε * (1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2)) *
          ⟪x, w⟫ * ⟪u, v⟫ -
        ((1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) + 2 * ε * (r ^ 2 - ‖x‖ ^ 2)) /
          ((r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2)) *
          (⟪x, u⟫ * ⟪v, w⟫ + ⟪x, v⟫ * ⟪u, w⟫) +
        (4 * ε * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) + 2 * ε * (r ^ 2 - ‖x‖ ^ 2)) /
          ((r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 3)) *
          ⟪x, u⟫ * ⟪x, v⟫ * ⟪x, w⟫ := by
  have hd1 := sub_norm_sq_pos hx
  have hd2 := one_add_eps_norm_sq_pos hεr hx
  let C : ℝ := 1 + ε * r ^ 2
  let D1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r ^ 2 - ‖z‖ ^ 2
  let D2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 + ε * ‖z‖ ^ 2
  have hnorm := hasFDerivAt_norm_sq_euc x
  have hD1 : HasFDerivAt D1 ((-2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (r ^ 2) x).sub hnorm).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp)
  have hD2 : HasFDerivAt D2 ((2 * ε) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (1 : ℝ) x).add (hnorm.const_mul ε)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul]; ring)
  have hg1 : HasFDerivAt (fun z ↦ C / (D1 z * D2 z))
      ((-(C * (2 * (ε * D1 x - D2 x)) / (D1 x * D2 x) ^ 2)) • innerSL ℝ x) x := by
    have hden : HasFDerivAt (fun z ↦ D1 z * D2 z) ((2 * (ε * D1 x - D2 x)) • innerSL ℝ x) x := by
      refine (hD1.mul hD2).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    refine ((hasDerivAt_inv (mul_pos hd1 hd2).ne').comp_hasFDerivAt x
      hden |>.const_mul C).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, smul_eq_mul]; ring
  have hg2 : HasFDerivAt (fun z ↦ -2 * ε * C / (D1 z * D2 z ^ 2))
      ((4 * ε * C * (2 * ε * D1 x - D2 x) / (D1 x ^ 2 * D2 x ^ 3)) • innerSL ℝ x) x := by
    have hden2 : HasFDerivAt (fun z ↦ D1 z * D2 z ^ 2)
        ((2 * D2 x * (2 * ε * D1 x - D2 x)) • innerSL ℝ x) x := by
      refine (hD1.mul (hD2.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [pow_one]; ring
    refine ((hasDerivAt_inv (mul_pos hd1 (sq_pos_of_pos hd2)).ne').comp_hasFDerivAt x
      hden2 |>.const_mul (-2 * ε * C)).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    have h1 : D1 x ≠ 0 := hd1.ne'; have h2 : D2 x ≠ 0 := hd2.ne'
    field_simp [h1, h2]; ring
  have hcov_ev : (fun z ↦ FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) z u v) =ᶠ[𝓝 x]
      fun z ↦ (C / (D1 z * D2 z)) * ⟪u, v⟫ +
        (-2 * ε * C / (D1 z * D2 z ^ 2)) * ⟪z, u⟫ * ⟪z, v⟫ := by
    filter_upwards [(isOpen_diskE r).mem_nhds hx] with z hz
    have hz1 := sub_norm_sq_pos hz; have hz2 := one_add_eps_norm_sq_pos hεr hz
    rw [covDerivOneForm_alphaMat_betaVec hεr hz]
    dsimp only [C, D1, D2]; field_simp [hz1.ne', hz2.ne']; ring
  have hu_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, u⟫) (innerSL ℝ u) x :=
    ((innerSL ℝ u).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply ℝ, real_inner_comm])
  have hv_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, v⟫) (innerSL ℝ v) x :=
    ((innerSL ℝ v).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply ℝ, real_inner_comm])
  have hfull := ((hg1.mul_const ⟪u, v⟫).add ((hg2.mul hu_fd).mul hv_fd)).fderiv
  change fderiv ℝ (fun z ↦ C / (D1 z * D2 z) * ⟪u, v⟫ +
    -2 * ε * C / (D1 z * D2 z ^ 2) * ⟪z, u⟫ * ⟪z, v⟫) x = _ at hfull
  rw [FinslerGeometry.randersCovDeriv2_apply, hcov_ev.fderiv_eq, hfull,
    riemannianChristoffel_alphaMat hx u w, riemannianChristoffel_alphaMat hx v w,
    covDerivOneForm_alphaMat_betaVec hεr hx, covDerivOneForm_alphaMat_betaVec hεr hx]
  simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul, innerSL_apply_apply ℝ,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u x, real_inner_comm v x, real_inner_comm w x, real_inner_comm v u,
    real_inner_comm w u, real_inner_comm w v]
  dsimp only [C, D1, D2]
  field_simp [hd1.ne', hd2.ne']; ring

private lemma isClosedOneFormOn_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    FinslerGeometry.IsClosedOneFormOn (betaVec ε r) (diskE r) := by
  intro x hx u v
  have hcd := ((contDiffOn_betaVec ε r hεr).contDiffAt
    ((isOpen_diskE r).mem_nhds hx)).differentiableAt (by simp)
  have heq : ∀ w z', fderiv ℝ (fun z ↦ betaForm ε r z w) x z' =
      ⟪fderiv ℝ (betaVec ε r) x z', w⟫ := fun w z' ↦ by
    have hf : (fun z ↦ betaForm ε r z w) = (innerSL ℝ w) ∘ betaVec ε r :=
      funext fun z ↦ by
        simp only [betaForm_apply, Function.comp_apply, innerSL_apply_apply ℝ, real_inner_comm]
    rw [hf, ((innerSL ℝ w).hasFDerivAt.comp x hcd.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ]
    exact real_inner_comm _ _
  have hcl := betaForm_closed hεr hx u v
  rw [heq v u, heq u v] at hcl
  exact hcl.symm

private lemma alphaNorm_sq_add_inner_sq_pos {r : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    0 < (r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2 :=
  add_pos_of_pos_of_nonneg
    (mul_pos (sub_norm_sq_pos hx) (sq_pos_of_pos (norm_pos_iff.mpr hξ))) (sq_nonneg _)

private lemma funkFinsler_eq_div_D {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    let A := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
    let D := (1 + ε * ‖x‖ ^ 2) * A + (1 + ε * r ^ 2) * ⟪x, ξ⟫
    funkFinsler ε r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by
  intro A D
  have hd1 := sub_norm_sq_pos hx
  have hd2 := one_add_eps_norm_sq_pos hεr hx
  rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_eq]
  dsimp only [A, D]
  rw [eq_div_iff (mul_ne_zero hd1.ne' hd2.ne'), add_mul, ← mul_assoc, div_mul_cancel₀ _ hd1.ne',
    div_mul_cancel₀ _ (mul_ne_zero hd1.ne' hd2.ne')]
  ring

/-! ### 1. Constant Sectional Curvature `-1` of `alphaMat r` -/

/-- For `0 < r`, the underlying Riemannian metric `alphaMat r` on `diskE r` has constant sectional
curvature `-1` (`eqnn 4.3.710`, `eqnn 4.3.711`), with explicit Riemann curvature endomorphism,
radial fundamental tensor, and Ricci curvature `-(alphaNorm r x ξ ^ 2)`. -/
theorem alpha_isConstSectionalCurvatureRiemannianOn {r : ℝ} (hr : 0 < r) :
    FinslerGeometry.IsConstantSectionalCurvatureRiemannianOn (alphaMat r) (diskE r) (-1) ∧
      (∀ x ∈ diskE r, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
        FinslerGeometry.riemannCurvature (alphaNorm r) x ξ u =
          -(alphaNorm r x ξ ^ 2 • u -
            FinslerGeometry.fundamentalTensor (alphaNorm r x) ξ ξ u • ξ)) ∧
      (∀ x ∈ diskE r, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
        FinslerGeometry.fundamentalTensor (alphaNorm r x) ξ ξ u =
          alphaNorm r x ξ * fderiv ℝ (alphaNorm r x) ξ u) ∧
      (∀ x ∈ diskE r, ∀ ξ ≠ 0,
        FinslerGeometry.ricciCurvature (alphaNorm r) x ξ = -(alphaNorm r x ξ ^ 2)) := by
  let U := diskE r
  have hU : IsOpen U := isOpen_diskE r
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w
  have hF : FinslerGeometry.IsSmoothFinslerMetricOn F U :=
    FinslerGeometry.isSmoothFinslerMetricOn_riemannianMetric (contDiffOn_alphaMat r)
      fun _ hz ↦ alphaMat_posDef hz
  have hF_eucl : FinslerGeometry.IsSmoothFinslerMetricOn
      (fun (_ y : EuclideanSpace ℝ (Fin 2)) ↦ ‖y‖) U :=
    ⟨FinslerGeometry.isSmoothFinslerMetric_euclidean.1.mono (prod_subset_prod_left (subset_univ U)),
      fun _ _ ↦ FinslerGeometry.isMinkowskiNorm_norm⟩
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r ^ 2 - ‖z‖ ^ 2
  have hs_pos : ∀ z ∈ U, 0 < s z := fun z hz ↦ by
    have hlt := (mem_diskE_sq_iff hr.le).mp hz
    dsimp only [s]; linarith
  have hs_cd : ContDiffOn ℝ ∞ s U := contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun z ξ ↦ ⟪z, ξ⟫ / s z
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry P) (U ×ˢ ({0}ᶜ : Set _)) :=
    (contDiff_inner (𝕜 := ℝ)).contDiffOn.div (hs_cd.comp contDiffOn_fst fun _ hp ↦ hp.1)
      fun _ hp ↦ (hs_pos _ hp.1).ne'
  have hP_hom : ∀ z ∈ U, PaperLib.LorentzFinsler.IsPosHomogeneousOn 1 ({0}ᶜ : Set _) (P z) :=
    fun _ _ _ _ _ _ ↦ by simp only [P, real_inner_smul_right, Real.rpow_one, smul_eq_mul]; ring
  have hR_F : ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
      FinslerGeometry.riemannCurvature F x ξ u =
        (-1 : ℝ) • (F x ξ ^ 2 • u - FinslerGeometry.fundamentalTensor (F x) ξ ξ u • ξ) := by
    intro x hx ξ hξ u
    have hrc := FinslerGeometry.riemannCurvature_of_spray_add_smul hU hF_eucl hF hP_cd hP_hom
      (fun z hz w hw ↦ by
        rw [FinslerGeometry.sprayCoeff_euclidean, zero_add, sprayCoeff_alphaMat hz hw])
      hx hξ u
    rw [FinslerGeometry.riemannCurvature_euclidean, zero_apply, sub_zero,
      FinslerGeometry.nonlinearConn_euclidean] at hrc
    simp only [zero_apply, map_zero, sub_zero] at hrc
    have hs_fd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt s ((-2 : ℝ) • innerSL ℝ z) z :=
      fun z ↦ ((hasFDerivAt_const (r ^ 2) z).sub (hasFDerivAt_norm_sq_euc z)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul]; ring)
    have hs_inv_d : ∀ z ∈ U, HasFDerivAt (fun q ↦ (s q)⁻¹)
        (((2 : ℝ) * ((s z) ^ 2)⁻¹) • innerSL ℝ z) z := fun z hz ↦
      ((hasDerivAt_inv (hs_pos z hz).ne').comp_hasFDerivAt z (hs_fd z)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]; ring)
    have hPx : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun z ↦ P z ξ) x v =
        ⟪v, ξ⟫ * (s x)⁻¹ + 2 * ⟪x, ξ⟫ * ⟪x, v⟫ * ((s x) ^ 2)⁻¹ := fun v ↦ by
      rw [show (fun z ↦ P z ξ) = fun z ↦ (innerSL ℝ ξ z) * (s z)⁻¹ from funext fun z ↦ by
        simp [P, div_eq_mul_inv, real_inner_comm]]
      refine (DFunLike.congr_fun ((((innerSL ℝ ξ).hasFDerivAt (x := x)).mul
        (hs_inv_d x hx)).fderiv) v).trans ?_
      change ⟪ξ, x⟫ * (2 * (s x ^ 2)⁻¹ * ⟪x, v⟫) + (s x)⁻¹ * ⟪ξ, v⟫ = _
      rw [real_inner_comm ξ x, real_inner_comm ξ v]; ring
    have hPy : ∀ z ∈ U, fderiv ℝ (P z) ξ = (s z)⁻¹ • innerSL ℝ z := fun z _ ↦ by
      rw [show P z = fun w ↦ (s z)⁻¹ * ((innerSL ℝ z) w) from funext fun w ↦ by
        dsimp only [P]; rw [div_eq_mul_inv, mul_comm]; rfl]
      exact (((innerSL ℝ z).hasFDerivAt (x := ξ)).const_mul (s z)⁻¹).fderiv.trans
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_apply])
    have hDxy : fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ =
        2 * ⟪x, ξ⟫ * ⟪x, u⟫ * ((s x) ^ 2)⁻¹ + ⟪ξ, u⟫ * (s x)⁻¹ := by
      rw [fderiv_congr_nhds (hU.mem_nhds hx) ((hs_inv_d x hx).mul
        ((innerSL ℝ u).hasFDerivAt (x := x))) fun z hz ↦ by
          change fderiv ℝ (P z) ξ u = (s z)⁻¹ * ⟪u, z⟫; rw [hPy z hz, real_inner_comm]; rfl]
      change (s x)⁻¹ * ⟪u, ξ⟫ + ⟪u, x⟫ * (2 * (s x ^ 2)⁻¹ * ⟪x, ξ⟫) = _
      rw [real_inner_comm u ξ, real_inner_comm u x]; ring
    have hFsq : F x ξ ^ 2 = (s x)⁻¹ * ‖ξ‖ ^ 2 + ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ ^ 2 := by
      rw [FinslerGeometry.sq_riemannianNorm (alphaMat_posDef hx).posSemidef ξ, alphaMat_bil hx,
        real_inner_self_eq_norm_sq]; ring
    have hg_val : FinslerGeometry.fundamentalTensor (F x) ξ ξ u =
        (s x)⁻¹ * ⟪ξ, u⟫ + ((s x) ^ 2)⁻¹ * ⟪x, ξ⟫ * ⟪x, u⟫ := by
      rw [← alphaMat_bil hx ξ u, ← FinslerGeometry.fundamentalMatrix_riemannianNorm
        (alphaMat_posDef hx) ξ, FinslerGeometry.dotProduct_mulVec_fundamentalMatrix_bilinear,
        WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    rw [hrc, hPx ξ, hPx u, hDxy, show fderiv ℝ (P x) ξ u = (s x)⁻¹ * ⟪x, u⟫ by rw [hPy x hx]; rfl,
      real_inner_self_eq_norm_sq, hFsq, hg_val, real_inner_comm u ξ]
    simp only [P, div_eq_mul_inv, neg_smul, smul_sub, sub_smul, add_smul, ← inv_pow]
    ext i; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hα_csc : FinslerGeometry.IsConstantSectionalCurvatureRiemannianOn (alphaMat r) U (-1) :=
    hR_F
  have hα_eq : ∀ z ∈ U, ∀ w, alphaNorm r z w = F z w := fun z _ w ↦ alphaNorm_def r z w
  have hR_α : ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
      FinslerGeometry.riemannCurvature (alphaNorm r) x ξ u =
        -(alphaNorm r x ξ ^ 2 • u -
          FinslerGeometry.fundamentalTensor (alphaNorm r x) ξ ξ u • ξ) := by
    intro x hx ξ hξ u
    rw [eqOn_riemannCurvature_of_eqOn hU hα_eq hx ξ, hR_F x hx ξ hξ u, neg_one_smul,
      show alphaNorm r x = F x from funext (alphaNorm_def r x)]
  have hft : ∀ x ∈ U, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
      FinslerGeometry.fundamentalTensor (alphaNorm r x) ξ ξ u =
        alphaNorm r x ξ * fderiv ℝ (alphaNorm r x) ξ u := by
    intro x hx ξ hξ u
    have hαx := (isSmoothFinslerMetricOn_alphaNorm r).2 x hx
    have hd : DifferentiableAt ℝ (alphaNorm r x) ξ :=
      (hαx.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
    have hhs : fderiv ℝ (FinslerGeometry.halfSq (alphaNorm r x)) ξ =
        alphaNorm r x ξ • fderiv ℝ (alphaNorm r x) ξ := by
      have hfd := ((hd.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
      change fderiv ℝ (FinslerGeometry.halfSq (alphaNorm r x)) ξ = _ at hfd
      ext w; rw [hfd]; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [pow_one]; ring
    rw [hαx.fundamentalTensor_apply_self_left hξ, hhs, smul_apply, smul_eq_mul]
  have hric : ∀ x ∈ U, ∀ ξ ≠ 0,
      FinslerGeometry.ricciCurvature (alphaNorm r) x ξ = -(alphaNorm r x ξ ^ 2) := by
    intro x hx ξ hξ
    have hK : FinslerGeometry.IsScalarFlagCurvatureOn F U (fun _ _ ↦ -1) := hα_csc
    rw [eqOn_ricciCurvature_of_eqOn hU hα_eq hx ξ, hK.ricciCurvature_eq (hF.2 x hx) hx hξ]
    dsimp only [F]; rw [← alphaNorm_def]; norm_num
  exact ⟨hα_csc, hR_α, hft, hric⟩

/-! ### 2. Second Covariant Derivative and Skew Vector (`eqnn 4.3.74`–`4.3.77`) -/

/-- Exact formula `b_{i|j|k} ξ^i ξ^j ξ^k = ψ(x, ξ)` (`eqnn 4.3.75` repaired) on `diskE r`. -/
theorem randersCovDeriv2_alphaMat_betaVec_self {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.randersCovDeriv2 (alphaMat r) (betaVec ε r) x ξ ξ ξ = psiFn ε r x ξ := by
  have hd1 := (sub_norm_sq_pos hx).ne'
  have hd2 := (one_add_eps_norm_sq_pos hεr hx).ne'
  rw [randersCovDeriv2_alphaMat_betaVec_eq hεr hx, psiFn_apply, real_inner_self_eq_norm_sq]
  field_simp [hd1, hd2]; ring

/-- Counterexample witnessing the omitted `ε` in `(1 + |x|^2)` in the displayed `ψ` expression
(`main.tex:586, 617, 627`): at `ε = -1`, `r = 1 / 2`, `x = !₂[1 / 4, 0]`, `ξ = !₂[1, 0]` (where
`⟨x, ξ⟩ = 1 / 4 ≠ 0`), the literal expression evaluates to `-4096 / 675` whereas
`randersCovDeriv2 (alphaMat r) (betaVec ε r) x ξ ξ ξ = psiFn ε r x ξ = -2048 / 375`. -/
theorem psi_errata_counterexample :
    let ε : ℝ := -1
    let r : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let psiLiteral : ℝ :=
      -2 * (1 + ε * r ^ 2) * ⟪x, ξ⟫ / ((1 + ε * ‖x‖ ^ 2) ^ 3 * (r ^ 2 - ‖x‖ ^ 2) ^ 2) *
        ((1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 * (3 * ε * r ^ 2 - 2 * ε * ‖x‖ ^ 2 + 1) -
          2 * ε * ⟪x, ξ⟫ ^ 2 * (1 - ε * ‖x‖ ^ 2 + 2 * ε * r ^ 2))
    IsAdmissibleRadius ε r ∧ x ∈ diskE r ∧ ξ ≠ 0 ∧
      psiLiteral = -(4096 / 675 : ℝ) ∧ psiFn ε r x ξ = -(2048 / 375 : ℝ) ∧
      FinslerGeometry.randersCovDeriv2 (alphaMat r) (betaVec ε r) x ξ ξ ξ = psiFn ε r x ξ ∧
      psiLiteral ≠ psiFn ε r x ξ := by
  intro ε r x ξ psiLiteral
  have hx_norm : ‖x‖ ^ 2 = (1 / 16 : ℝ) := by simp [x, norm_sq_fin2]; norm_num
  have hξ_norm : ‖ξ‖ ^ 2 = (1 : ℝ) := by simp [ξ, norm_sq_fin2]
  have hxξ : ⟪x, ξ⟫ = (1 / 4 : ℝ) := by simp [x, ξ, inner_fin2]
  have hεr : IsAdmissibleRadius ε r := by
    rw [isAdmissibleRadius_iff]; exact ⟨Or.inl rfl, by norm_num, fun _ ↦ by norm_num⟩
  have hx : x ∈ diskE r := by
    rw [mem_diskE_sq_iff (by norm_num : (0 : ℝ) ≤ r), hx_norm]; norm_num
  have hξ : ξ ≠ 0 := fun h0 ↦ by have := congrArg (fun v ↦ v 0) h0; simp [ξ] at this
  have hlit : psiLiteral = -(4096 / 675 : ℝ) := by
    dsimp only [psiLiteral]; rw [hx_norm, hξ_norm, hxξ]; dsimp only [ε, r]; norm_num
  have hpsi : psiFn ε r x ξ = -(2048 / 375 : ℝ) := by
    rw [psiFn_apply, hx_norm, hξ_norm, hxξ]; dsimp only [ε, r]; norm_num
  refine ⟨hεr, hx, hξ, hlit, hpsi, randersCovDeriv2_alphaMat_betaVec_self hεr hx ξ, ?_⟩
  rw [hlit, hpsi]; norm_num

/-- Skew covariant-derivative identity (`eqnn 4.3.76`–`4.3.77`):
`F⁻¹ (b_{i|j|k} - b_{i|k|j}) ξ^i ξ^j u^k = ⟨tauVec ε r x ξ, u⟩` and `⟨tauVec ε r x ξ, ξ⟩ = 0`. -/
theorem randersCovDeriv2_alphaMat_betaVec_skew {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (funkFinsler ε r x ξ)⁻¹ *
        (FinslerGeometry.randersCovDeriv2 (alphaMat r) (betaVec ε r) x ξ ξ u -
          FinslerGeometry.randersCovDeriv2 (alphaMat r) (betaVec ε r) x ξ u ξ) =
      ⟪tauVec ε r x ξ, u⟫ ∧ ⟪tauVec ε r x ξ, ξ⟫ = 0 := by
  have hd1 := (sub_norm_sq_pos hx).ne'
  have hd2 := (one_add_eps_norm_sq_pos hεr hx).ne'
  have hF_ne := (funkFinsler_pos hεr hx hξ).ne'
  refine ⟨?_, inner_tauVec_right ε r x ξ⟩
  rw [randersCovDeriv2_alphaMat_betaVec_eq hεr hx ξ ξ u,
    randersCovDeriv2_alphaMat_betaVec_eq hεr hx ξ u ξ, tauVec_def, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm u ξ]
  field_simp [hd1, hd2, hF_ne]; ring

/-! ### 3. Theorem 4.2 (`thm4.2`, `eqn 4.4.2A`) -/

/-- **Theorem 4.2, Riemann Curvature (`thm4.2`, `main.tex:533-608`)**: exact closed-drift Randers
decomposition of `FinslerGeometry.riemannCurvature (funkFinsler ε r)` on `diskE r`. -/
theorem thm4_2_riemann {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.riemannCurvature (funkFinsler ε r) x ξ u =
      -(alphaNorm r x ξ ^ 2 • u -
          FinslerGeometry.fundamentalTensor (alphaNorm r x) ξ ξ u • ξ) +
        (3 * (phiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) ^ 2 -
          psiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) •
          (u - (fderiv ℝ (funkFinsler ε r x) ξ u / funkFinsler ε r x ξ) • ξ) +
        ⟪tauVec ε r x ξ, u⟫ • ξ := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  have hFeq : ∀ z ∈ diskE r, ∀ w,
      funkFinsler ε r z w = FinslerGeometry.randersMetric (alphaMat r) (betaVec ε r) z w :=
    fun z hz w ↦ by
      rw [funkFinsler_eq hz w, FinslerGeometry.randersMetric_apply,
        FinslerGeometry.randersNorm_apply, ← alphaNorm_def, ← betaForm_def]
  have hFx_eq :
      funkFinsler ε r x = FinslerGeometry.randersMetric (alphaMat r) (betaVec ε r) x :=
    funext (hFeq x hx)
  have hR_eq := eqOn_riemannCurvature_of_eqOn (isOpen_diskE r) hFeq hx ξ
  have hrc := FinslerGeometry.riemannCurvature_randersMetric_of_closed (isOpen_diskE r)
    (contDiffOn_alphaMat r) (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
    (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz) (isClosedOneFormOn_betaVec hεr)
    hx hξ u
  have hRα := (alpha_isConstSectionalCurvatureRiemannianOn hr).2.1 x hx ξ hξ u
  have hα_eq : alphaNorm r = fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w :=
    funext₂ (alphaNorm_def r)
  have hφ : FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x ξ ξ = phiFn ε r x ξ := by
    rw [covDerivOneForm_alphaMat_betaVec hεr hx ξ ξ, real_inner_self_eq_norm_sq, phiFn_apply]; ring
  have hψ := randersCovDeriv2_alphaMat_betaVec_self hεr hx ξ
  have hτ := (randersCovDeriv2_alphaMat_betaVec_skew hεr hx hξ u).1
  rw [hR_eq, hrc, ← hα_eq, hRα, hφ, hψ, ← hFx_eq, hτ]

/-- **Theorem 4.2, Ricci & Flag Curvature (`thm4.2`, `eqn 4.4.2A`, `main.tex:538-608`)**:
explicit Ricci and flag curvature formulas for `funkFinsler ε r` on `diskE r`. -/
theorem thm4_2_ricci_and_flag {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.ricciCurvature (funkFinsler ε r) x ξ =
        (3 * (phiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) ^ 2 -
          psiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) - alphaNorm r x ξ ^ 2 ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), (∀ c : ℝ, u ≠ c • ξ) →
        FinslerGeometry.flagCurvature (funkFinsler ε r) x ξ u =
          ((3 * (phiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) ^ 2 -
            psiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) - alphaNorm r x ξ ^ 2) /
            funkFinsler ε r x ξ ^ 2 := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  have hFeq : ∀ z ∈ diskE r, ∀ w,
      funkFinsler ε r z w = FinslerGeometry.randersMetric (alphaMat r) (betaVec ε r) z w :=
    fun z hz w ↦ by
      rw [funkFinsler_eq hz w, FinslerGeometry.randersMetric_apply,
        FinslerGeometry.randersNorm_apply, ← alphaNorm_def, ← betaForm_def]
  have hRic_eq := eqOn_ricciCurvature_of_eqOn (isOpen_diskE r) hFeq hx ξ
  have hric := FinslerGeometry.ricciCurvature_randersMetric_of_closed (isOpen_diskE r)
    (contDiffOn_alphaMat r) (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
    (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz) (isClosedOneFormOn_betaVec hεr)
    hx hξ
  have hRα := (alpha_isConstSectionalCurvatureRiemannianOn hr).2.2.2 x hx ξ hξ
  have hα_eq : alphaNorm r = fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w :=
    funext₂ (alphaNorm_def r)
  have hφ : FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x ξ ξ = phiFn ε r x ξ := by
    rw [covDerivOneForm_alphaMat_betaVec hεr hx ξ ξ, real_inner_self_eq_norm_sq, phiFn_apply]; ring
  have hψ := randersCovDeriv2_alphaMat_betaVec_self hεr hx ξ
  have hRic_res : FinslerGeometry.ricciCurvature (funkFinsler ε r) x ξ =
      (3 * (phiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) ^ 2 -
        psiFn ε r x ξ / (2 * funkFinsler ε r x ξ)) - alphaNorm r x ξ ^ 2 := by
    rw [hRic_eq, hric, ← hα_eq, hRα, hφ, hψ, ← hFeq x hx ξ]; norm_num; ring
  refine ⟨hRic_res, fun u hu ↦ ?_⟩
  rw [FinslerGeometry.flagCurvature_eq_ricciCurvature_div_sq (isOpen_diskE r)
    (isSmoothFinslerMetricOn_funkFinsler hεr) hx hξ hu, hRic_res]

/-! ### 4. Theorem 1.2 (`thm1.2`) and `eq (K)` Repair + Counterexample -/

/-- **Repaired `eq (K)` identity (`main.tex:635`)**: for `IsAdmissibleRadius ε r`, `x ∈ diskE r`,
`ξ ≠ 0`, and transverse `u`, `flagCurvature (funkFinsler ε r) x ξ u + 1 / 4` factors with
`‖ξ‖ ^ 2 + ε * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)` in place of `1 + ε * (...)`. -/
theorem flagCurvature_add_one_fourth_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ u : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    (hu : ∀ c : ℝ, u ≠ c • ξ) :
    let A := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
    let D := (1 + ε * ‖x‖ ^ 2) * A + (1 + ε * r ^ 2) * ⟪x, ξ⟫
    FinslerGeometry.flagCurvature (funkFinsler ε r) x ξ u + (1 / 4 : ℝ) =
      (3 * ε * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (‖ξ‖ ^ 2 + ε * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)) /
        (4 * D ^ 4)) *
        ((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) * (A + ⟪x, ξ⟫) ^ 2 + D ^ 2) := by
  intro A D
  have hd1 := sub_norm_sq_pos hx
  have hd2 := one_add_eps_norm_sq_pos hεr hx
  have hF_pos := funkFinsler_pos hεr hx hξ
  have hF_eq : funkFinsler ε r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) :=
    funkFinsler_eq_div_D hεr hx ξ
  have hD_ne : D ≠ 0 := by
    intro h0; rw [h0, zero_div] at hF_eq; exact hF_pos.ne' hF_eq
  have hA2 : A ^ 2 = (r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2 :=
    Real.sq_sqrt (alphaNorm_sq_add_inner_sq_pos hx hξ).le
  have hterm1 : 3 * (phiFn ε r x ξ / (2 * (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))))) ^ 2 /
      (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) ^ 2 =
      3 * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * r ^ 2) ^ 2 *
        ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) ^ 2 / (4 * D ^ 4) := by
    rw [phiFn_apply]; field_simp [hd1.ne', hd2.ne', hD_ne]; ring
  have hterm2 : psiFn ε r x ξ / (2 * (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)))) /
      (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) ^ 2 =
      -((1 + ε * r ^ 2) * (r ^ 2 - ‖x‖ ^ 2) * ⟪x, ξ⟫ *
        ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 * (3 * ε * r ^ 2 - 2 * ε * ‖x‖ ^ 2 + 1) -
          2 * ε * ⟪x, ξ⟫ ^ 2 * (1 - ε * ‖x‖ ^ 2 + 2 * ε * r ^ 2))) / D ^ 3 := by
    rw [psiFn_apply]; field_simp [hd1.ne', hd2.ne', hD_ne]
  have hterm3 : (A / (r ^ 2 - ‖x‖ ^ 2)) ^ 2 /
      (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) ^ 2 =
      (1 + ε * ‖x‖ ^ 2) ^ 2 * A ^ 2 / D ^ 2 := by
    field_simp [hd1.ne', hd2.ne', hD_ne]
  rw [(thm4_2_ricci_and_flag hεr hx hξ).2 u hu, hF_eq, alphaNorm_eq hx ξ]
  change ((3 * (phiFn ε r x ξ / (2 * (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))))) ^ 2 -
    psiFn ε r x ξ / (2 * (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))))) -
    (A / (r ^ 2 - ‖x‖ ^ 2)) ^ 2) /
    (D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) ^ 2 + (1 / 4 : ℝ) = _
  rw [sub_div, sub_div, hterm1, hterm2, hterm3, neg_div, sub_neg_eq_add]
  field_simp [hD_ne]
  dsimp only [D]
  linear_combination
    (-3 * (1 + ε * ‖x‖ ^ 2) ^ 4 * A ^ 2 -
      4 * ⟪x, ξ⟫ * (1 + ε * ‖x‖ ^ 2) ^ 3 * (1 + ε * r ^ 2) * A +
      (1 + ε * ‖x‖ ^ 2) * (1 + ε * r ^ 2) *
        (-3 * ε ^ 2 * ‖x‖ ^ 4 * ⟪x, ξ⟫ ^ 2 + 3 * ε ^ 2 * ‖x‖ ^ 4 * r ^ 2 * ‖ξ‖ ^ 2 -
          ε ^ 2 * ‖x‖ ^ 2 * ⟪x, ξ⟫ ^ 2 * r ^ 2 - 3 * ε ^ 2 * ‖x‖ ^ 2 * r ^ 4 * ‖ξ‖ ^ 2 +
          3 * ε ^ 2 * ⟪x, ξ⟫ ^ 2 * r ^ 4 + 3 * ε * ‖x‖ ^ 4 * ‖ξ‖ ^ 2 -
          7 * ε * ‖x‖ ^ 2 * ⟪x, ξ⟫ ^ 2 + 5 * ε * ⟪x, ξ⟫ ^ 2 * r ^ 2 -
          3 * ε * r ^ 4 * ‖ξ‖ ^ 2 + 3 * ‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2 -
          3 * r ^ 2 * ‖ξ‖ ^ 2)) * hA2

/-- Counterexample witnessing the missing `‖ξ‖ ^ 2` factor in `eq (K)` (`main.tex:635`): at
`ε = 1`, `r = 1`, `x = 0`, `ξ = !₂[2, 0]`, `u = !₂[0, 1]`, the literal `eq (K)` expression with `1`
gives `9 / 16` whereas `flagCurvature (funkFinsler 1 1) x ξ u + 1 / 4 = 9 / 4`. -/
theorem eq_K_errata_counterexample :
    let ε : ℝ := 1
    let r : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let A : ℝ := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
    let D : ℝ := (1 + ε * ‖x‖ ^ 2) * A + (1 + ε * r ^ 2) * ⟪x, ξ⟫
    let kAddOneFourthLiteral : ℝ :=
      (3 * ε * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)) /
        (4 * D ^ 4)) * ((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) * (A + ⟪x, ξ⟫) ^ 2 + D ^ 2)
    IsAdmissibleRadius ε r ∧ x ∈ diskE r ∧ ξ ≠ 0 ∧ (∀ c : ℝ, u ≠ c • ξ) ∧
      kAddOneFourthLiteral = (9 / 16 : ℝ) ∧
      FinslerGeometry.flagCurvature (funkFinsler ε r) x ξ u + (1 / 4 : ℝ) = (9 / 4 : ℝ) ∧
      kAddOneFourthLiteral ≠
        FinslerGeometry.flagCurvature (funkFinsler ε r) x ξ u + (1 / 4 : ℝ) := by
  intro ε r x ξ u A D kAddOneFourthLiteral
  have hεr : IsAdmissibleRadius ε r := by
    rw [isAdmissibleRadius_iff]; exact ⟨Or.inr (Or.inr rfl), one_pos, fun _ ↦ le_rfl⟩
  have hx : x ∈ diskE r := by rw [mem_diskE_iff]; simp [x, r]
  have hξ : ξ ≠ 0 := fun h0 ↦ by have := congrArg (fun v ↦ v 0) h0; simp [ξ] at this
  have hu : ∀ c : ℝ, u ≠ c • ξ := fun c hc ↦ by
    have := congrArg (fun v ↦ v 1) hc; simp [u, ξ] at this
  have hx_norm : ‖x‖ ^ 2 = (0 : ℝ) := by simp [x]
  have hξ_norm : ‖ξ‖ ^ 2 = (4 : ℝ) := by simp [ξ, norm_sq_fin2]; norm_num
  have hxξ : ⟪x, ξ⟫ = (0 : ℝ) := by simp [x]
  have hA : A = 2 := by
    dsimp only [A]; rw [hx_norm, hξ_norm, hxξ]; dsimp only [r]
    rw [show ((1 : ℝ) ^ 2 - 0) * 4 + 0 ^ 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hD : D = 2 := by dsimp only [D]; rw [hA, hx_norm, hxξ]; dsimp only [ε, r]; norm_num
  have hlit : kAddOneFourthLiteral = (9 / 16 : ℝ) := by
    dsimp only [kAddOneFourthLiteral]; rw [hA, hD, hx_norm, hξ_norm, hxξ]; dsimp only [ε, r]
    norm_num
  have hrep :
      FinslerGeometry.flagCurvature (funkFinsler ε r) x ξ u + (1 / 4 : ℝ) = (9 / 4 : ℝ) := by
    rw [flagCurvature_add_one_fourth_funkFinsler hεr hx hξ hu]
    change (3 * ε * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (‖ξ‖ ^ 2 + ε * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)) /
      (4 * D ^ 4)) * ((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) * (A + ⟪x, ξ⟫) ^ 2 + D ^ 2) = _
    rw [hA, hD, hx_norm, hξ_norm, hxξ]; dsimp only [ε, r]; norm_num
  refine ⟨hεr, hx, hξ, hu, hlit, hrep, ?_⟩
  rw [hlit, hrep]; norm_num

/-- **Theorem 1.2 (Euclidean case, `thm1.2`, `main.tex:106-108, 639-642`)**: for `ε = 0` and
`0 < r`, `flagCurvature (funkFinsler 0 r) x ξ u = -(1 / 4 : ℝ)` on `diskE r`. -/
theorem thm1_2_euclidean {r : ℝ} (hr : 0 < r) {x ξ u : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hξ : ξ ≠ 0) (hu : ∀ c : ℝ, u ≠ c • ξ) :
    FinslerGeometry.flagCurvature (funkFinsler 0 r) x ξ u = -(1 / 4 : ℝ) := by
  have hεr : IsAdmissibleRadius 0 r :=
    isAdmissibleRadius_iff.mpr ⟨Or.inr (Or.inl rfl), hr, fun h ↦ by cases h <;> norm_num at *⟩
  have hK := flagCurvature_add_one_fourth_funkFinsler hεr hx hξ hu
  simp only [zero_mul, add_zero, mul_zero, zero_div] at hK
  linarith

/-- **Theorem 1.2 (Hyperbolic case, `thm1.2`, `main.tex:106-108, 643-646`)**: for `ε = -1` and
`0 < r ≤ 1`, `flagCurvature (funkFinsler (-1) r) x ξ u < -(1 / 4 : ℝ)` on `diskE r`. -/
theorem thm1_2_hyperbolic {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x ξ u : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    (hu : ∀ c : ℝ, u ≠ c • ξ) :
    FinslerGeometry.flagCurvature (funkFinsler (-1) r) x ξ u < -(1 / 4 : ℝ) := by
  have hεr : IsAdmissibleRadius (-1) r :=
    isAdmissibleRadius_iff.mpr ⟨Or.inl rfl, hr0, fun _ ↦ hr1⟩
  have hK := flagCurvature_add_one_fourth_funkFinsler hεr hx hξ hu
  set A := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
  set D := (1 + (-1 : ℝ) * ‖x‖ ^ 2) * A + (1 + (-1 : ℝ) * r ^ 2) * ⟪x, ξ⟫
  have hF_pos := funkFinsler_pos hεr hx hξ
  have hF_eq : funkFinsler (-1) r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + (-1 : ℝ) * ‖x‖ ^ 2)) :=
    funkFinsler_eq_div_D hεr hx ξ
  have hD_pos : 0 < D := by
    have hden : 0 < (r ^ 2 - ‖x‖ ^ 2) * (1 + (-1 : ℝ) * ‖x‖ ^ 2) :=
      mul_pos (sub_norm_sq_pos hx) (one_add_eps_norm_sq_pos hεr hx)
    have : 0 < D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + (-1 : ℝ) * ‖x‖ ^ 2)) := hF_eq ▸ hF_pos
    exact (div_pos_iff_of_pos_right hden).mp this
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by
    have hlt := (mem_diskE_iff.mp hx).trans_le hr1; nlinarith [norm_nonneg x]
  have hξ_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hmid : 0 < ‖ξ‖ ^ 2 + (-1 : ℝ) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2) := by
    nlinarith [mul_pos h1x hξ_sq, sq_nonneg ⟪x, ξ⟫]
  have hfac1 : 3 * (-1 : ℝ) * (r ^ 2 - ‖x‖ ^ 2) ^ 2 *
      (‖ξ‖ ^ 2 + (-1 : ℝ) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)) / (4 * D ^ 4) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
        (sq_pos_of_pos (sub_norm_sq_pos hx))) hmid)
      (mul_pos (by norm_num) (pow_pos hD_pos 4))
  have hfac2 : 0 < (1 + (-1 : ℝ) * r ^ 2) * (1 + (-1 : ℝ) * ‖x‖ ^ 2) * (A + ⟪x, ξ⟫) ^ 2 + D ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (one_add_eps_r_sq_nonneg hεr)
      (one_add_eps_norm_sq_pos hεr hx).le) (sq_nonneg _)) (sq_pos_of_pos hD_pos)
  linarith [mul_neg_of_neg_of_pos hfac1 hfac2]

/-- **Theorem 1.2 (Spherical case, `thm1.2`, `main.tex:106-108, 647-651`)**: for `ε = 1` and
`0 < r ≤ 1`, `-(1 / 4 : ℝ) < flagCurvature (funkFinsler 1 r) x ξ u` on `diskE r`. -/
theorem thm1_2_spherical {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x ξ u : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    (hu : ∀ c : ℝ, u ≠ c • ξ) :
    -(1 / 4 : ℝ) < FinslerGeometry.flagCurvature (funkFinsler 1 r) x ξ u := by
  have hεr : IsAdmissibleRadius 1 r :=
    isAdmissibleRadius_iff.mpr ⟨Or.inr (Or.inr rfl), hr0, fun _ ↦ hr1⟩
  have hK := flagCurvature_add_one_fourth_funkFinsler hεr hx hξ hu
  set A := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
  set D := (1 + (1 : ℝ) * ‖x‖ ^ 2) * A + (1 + (1 : ℝ) * r ^ 2) * ⟪x, ξ⟫
  have hF_pos := funkFinsler_pos hεr hx hξ
  have hF_eq : funkFinsler 1 r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + (1 : ℝ) * ‖x‖ ^ 2)) :=
    funkFinsler_eq_div_D hεr hx ξ
  have hD_pos : 0 < D := by
    have hden : 0 < (r ^ 2 - ‖x‖ ^ 2) * (1 + (1 : ℝ) * ‖x‖ ^ 2) :=
      mul_pos (sub_norm_sq_pos hx) (one_add_eps_norm_sq_pos hεr hx)
    have : 0 < D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + (1 : ℝ) * ‖x‖ ^ 2)) := hF_eq ▸ hF_pos
    exact (div_pos_iff_of_pos_right hden).mp this
  have hcs : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
  have hξ_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hmid : 0 < ‖ξ‖ ^ 2 + (1 : ℝ) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2) := by linarith
  have hfac1 : 0 < 3 * (1 : ℝ) * (r ^ 2 - ‖x‖ ^ 2) ^ 2 *
      (‖ξ‖ ^ 2 + (1 : ℝ) * (‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2)) / (4 * D ^ 4) :=
    div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_norm_sq_pos hx))) hmid)
      (mul_pos (by norm_num) (pow_pos hD_pos 4))
  have hfac2 : 0 < (1 + (1 : ℝ) * r ^ 2) * (1 + (1 : ℝ) * ‖x‖ ^ 2) * (A + ⟪x, ξ⟫) ^ 2 + D ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (one_add_eps_r_sq_nonneg hεr)
      (one_add_eps_norm_sq_pos hεr hx).le) (sq_nonneg _)) (sq_pos_of_pos hD_pos)
  linarith [mul_pos hfac1 hfac2]

/-! ### 5. Remark 1.4 (`main.tex:111–114`) -/

/-- **Remark 1.4 (`main.tex:111-114`)**: in the hyperbolic case `ε = -1`, `0 < r ≤ 1`:
(i) `flagCurvature (funkFinsler (-1) r) < -1/4 < 0` on `diskE r`;
(ii) the forward radial distance from `0` to `t • u` (`‖u‖ = 1`, `0 < t < r`) equals
`log (r / (r - t)) + (1 / 2) log (1 - t ^ 2)` and diverges to `+∞` as `t → r⁻` (even at `r = 1`);
(iii) when `0 < r < 1`, the backward radial distance from `t • u` to `0` (`0 < t < r`) equals
`log ((r + t) / r) - (1 / 2) log (1 - t ^ 2)` and stays bounded by `log (2 / √(1 - r ^ 2))` on
`[0, r)`, documenting backward-incompleteness for `r < 1`. -/
theorem remark1_4_hyperbolic_negative_curvature_and_radial_completeness
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∀ x ∈ diskE r, ∀ ξ ≠ 0, ∀ u : EuclideanSpace ℝ (Fin 2), (∀ c : ℝ, u ≠ c • ξ) →
      FinslerGeometry.flagCurvature (funkFinsler (-1) r) x ξ u < -(1 / 4 : ℝ) ∧
        FinslerGeometry.flagCurvature (funkFinsler (-1) r) x ξ u < 0) ∧
      (∀ {u : EuclideanSpace ℝ (Fin 2)}, ‖u‖ = 1 →
        (∀ t ∈ Set.Ioo (0 : ℝ) r,
          papadopoulosYamadaFunkDist (-1) r 0 (t • u) =
            Real.log (r / (r - t)) + (1 / 2 : ℝ) * Real.log (1 - t ^ 2)) ∧
        Filter.Tendsto (fun t ↦ papadopoulosYamadaFunkDist (-1) r 0 (t • u))
          (𝓝[<] r) Filter.atTop) ∧
      (r < 1 → ∀ {u : EuclideanSpace ℝ (Fin 2)}, ‖u‖ = 1 →
        (∀ t ∈ Set.Ioo (0 : ℝ) r,
          papadopoulosYamadaFunkDist (-1) r (t • u) 0 =
            Real.log ((r + t) / r) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2)) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) r,
          papadopoulosYamadaFunkDist (-1) r (t • u) 0 ≤
            Real.log (2 / Real.sqrt (1 - r ^ 2))) := by
  refine ⟨fun x hx ξ hξ u hu ↦ ?_, fun {u} hu ↦ ?_, fun hr1_lt {u} hu ↦ ?_⟩
  · have hk := thm1_2_hyperbolic hr0 hr1 hx hξ hu
    exact ⟨hk, by linarith⟩
  · have hfwd : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        papadopoulosYamadaFunkDist (-1) r 0 (t • u) =
          Real.log (r / (r - t)) + (1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by
      intro t ⟨ht0, htr⟩
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diskE r := by simp [hr0]
      have htu_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ t • u := fun h0 ↦ by
        have h1 : ‖t • u‖ = 0 := by rw [← h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one] at h1; linarith
      have hb : Convex.boundaryExitPt (diskE r) 0 (t • u) = r • u := by
        rw [boundaryExitPt_diskE hr0 h0_mem htu_ne]
        simp only [sub_zero, zero_add, inner_zero_left, neg_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one,
          show r ^ 2 * t ^ 2 + 0 = (r * t) ^ 2 by ring,
          Real.sqrt_sq (mul_pos hr0 ht0).le, smul_smul]
        congr 1; field_simp [ht0.ne']
      have hn1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - r • u‖ = r := by
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      have hn2 : ‖t • u - r • u‖ = r - t := by
        rw [← sub_smul, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr htr.le), hu, mul_one,
          neg_sub]
      have htu_norm : ‖t • u‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]
      rw [papadopoulosYamadaFunkDist_of_ne htu_ne, hb, hn1, hn2, htu_norm, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        div_one]
      ring_nf
    refine ⟨hfwd, ?_⟩
    let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (r ^ 2 / (r - t))
    have hsub : Filter.Tendsto (fun t : ℝ ↦ r - t) (𝓝[<] r) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ r - t) r :=
          continuousAt_const.sub continuousAt_id
        simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ sub_pos.mpr ht)
    have hinv : Filter.Tendsto (fun t : ℝ ↦ r ^ 2 / (r - t)) (𝓝[<] r) Filter.atTop := by
      convert (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (sq_pos_of_pos hr0) using 1
      ext t; simp [div_eq_mul_inv]
    have hf : Filter.Tendsto f (𝓝[<] r) Filter.atTop :=
      (Real.tendsto_log_atTop.comp hinv).const_mul_atTop (by norm_num)
    have hle : ∀ᶠ t in 𝓝[<] r, f t ≤ papadopoulosYamadaFunkDist (-1) r 0 (t • u) := by
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      rcases ht with ⟨ht0, htr⟩
      have hrt : 0 < r - t := sub_pos.mpr htr
      have ht1 : t < 1 := htr.trans_le hr1
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
      have hq1 : 0 < r ^ 2 / (r - t) := div_pos (sq_pos_of_pos hr0) hrt
      have hlog_eq : Real.log (r / (r - t)) + (1 / 2 : ℝ) * Real.log (1 - t ^ 2) =
          (1 / 2 : ℝ) * Real.log (r ^ 2 * (1 - t ^ 2) / (r - t) ^ 2) := by
        rw [show Real.log (r / (r - t)) + (1 / 2 : ℝ) * Real.log (1 - t ^ 2) =
            (1 / 2 : ℝ) * (Real.log ((r / (r - t)) ^ 2) + Real.log (1 - t ^ 2)) by
          rw [Real.log_pow, Nat.cast_ofNat]; ring]
        rw [← Real.log_mul (pow_ne_zero 2 (div_pos hr0 hrt).ne') h1t2.ne', div_pow]
        congr 2; ring
      have hcmp : r - t ≤ 1 - t ^ 2 := by nlinarith
      have hle_arg : r ^ 2 / (r - t) ≤ r ^ 2 * (1 - t ^ 2) / (r - t) ^ 2 := by
        rw [div_le_div_iff₀ hrt (sq_pos_of_pos hrt)]
        have hmul : 0 ≤ r ^ 2 * (r - t) := mul_nonneg (sq_nonneg r) hrt.le
        calc r ^ 2 * (r - t) ^ 2 = (r ^ 2 * (r - t)) * (r - t) := by ring
          _ ≤ (r ^ 2 * (r - t)) * (1 - t ^ 2) := mul_le_mul_of_nonneg_left hcmp hmul
          _ = r ^ 2 * (1 - t ^ 2) * (r - t) := by ring
      rw [hfwd t ⟨ht0, htr⟩, hlog_eq]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hq1 hle_arg) (by norm_num)
    exact tendsto_atTop_mono' (𝓝[<] r) hle hf
  · have hbwd : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        papadopoulosYamadaFunkDist (-1) r (t • u) 0 =
          Real.log ((r + t) / r) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by
      intro t ⟨ht0, htr⟩
      have htu_ne : t • u ≠ 0 := fun h0 ↦ by
        have h1 : ‖t • u‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one] at h1; linarith
      have htu_mem : t • u ∈ diskE r :=
        mem_diskE_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]; exact htr)
      have hb : Convex.boundaryExitPt (diskE r) (t • u) 0 = (-r) • u := by
        rw [boundaryExitPt_diskE hr0 htu_mem htu_ne, zero_sub]
        have htu_norm : ‖t • u‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]
        have hneg_norm : ‖-(t • u)‖ = t := by rw [norm_neg, htu_norm]
        have hip : ⟪t • u, -(t • u)⟫ = -t ^ 2 := by
          rw [inner_neg_right, real_inner_self_eq_norm_sq, htu_norm]
        rw [htu_norm, hneg_norm, hip,
          show (r ^ 2 - t ^ 2) * t ^ 2 + (-t ^ 2) ^ 2 = (r * t) ^ 2 by ring,
          Real.sqrt_sq (mul_pos hr0 ht0).le, smul_neg, ← neg_smul, smul_smul, ← add_smul]
        congr 1; field_simp [ht0.ne']; ring
      have hn1 : ‖t • u - (-r) • u‖ = r + t := by
        rw [neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
          Real.norm_of_nonneg (by linarith), hu, mul_one]; ring
      have hn2 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - (-r) • u‖ = r := by
        rw [zero_sub, neg_smul, neg_neg, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      have htu_norm : ‖t • u‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu, mul_one]
      rw [papadopoulosYamadaFunkDist_of_ne htu_ne, hb, hn1, hn2, htu_norm, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      rw [show (1 : ℝ) / (1 + -1 * t ^ 2) = (1 - t ^ 2)⁻¹ by ring, Real.log_inv]
      ring
    refine ⟨hbwd, fun t ⟨ht0, htr⟩ ↦ ?_⟩
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hlog_rhs : Real.log (2 / Real.sqrt (1 - r ^ 2)) =
        Real.log 2 - (1 / 2 : ℝ) * Real.log (1 - r ^ 2) := by
      rw [Real.log_div two_ne_zero (Real.sqrt_pos.mpr h1r2).ne', Real.log_sqrt h1r2.le, one_div]
      ring
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [zero_smul, papadopoulosYamadaFunkDist_self]
      have hsq_lt : Real.sqrt (1 - r ^ 2) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      exact Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr h1r2)).mpr hsq_lt)
    · rw [hbwd t ⟨ht_pos, htr⟩, hlog_rhs]
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
      have hlog1 : Real.log ((r + t) / r) ≤ Real.log 2 :=
        Real.log_le_log (div_pos (by linarith) hr0) ((div_le_iff₀ hr0).mpr (by linarith))
      have hlog2 : Real.log (1 - r ^ 2) ≤ Real.log (1 - t ^ 2) :=
        Real.log_le_log h1r2 (by nlinarith)
      linarith

end Papers.arxiv_2502_16149
end
