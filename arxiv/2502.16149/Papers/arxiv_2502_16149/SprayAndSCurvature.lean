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
public import PaperLib.Geometry.Finsler.RandersSpray
public import PaperLib.Geometry.Finsler.RandersRigidity

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spray Coefficients, S-Curvature, and Rigidity of the Funk–Finsler Metric

Formalization of Section 4.1 of Kumar–Shah–Tiwari
(`arXiv:2502.16149v1`) on `diskE r` for `IsAdmissibleRadius ε r`:

- Riemannian Christoffel symbols `\bar{\Gamma}^k_{ij}`,
  `1`-form covariant calculus `b_{i|j}`, `s_{ij}`, `r_{ij}`, `e_{ij}` (`\label{eqnA1}`–
  `\label{eqnA4}`), and spray coefficients (`\label{eqnA7}`–`\label{eqnA9}`) for `alphaNorm r`
  and `funkFinsler ε r`, proving projective flatness.
- Repaired `\rho`, `\rho_0` and Theorem 4.1,
  paired with rational counterexamples to the printed `1 - \epsilon r^2 |x|^2` and
  `-2\langle x,\xi\rangle^2` typos (`main.tex:427,480`).
- Repaired `\eqref{S}` identity for `S_\epsilon - (3/2) F_\epsilon`, proofs of Theorem 1.3 in
  the Euclidean (`\epsilon = 0`) and hyperbolic (`\epsilon = -1`) cases,
  explicit rational Case-2 disproofs in the spherical case (`\epsilon = 1`) at both `r = 1` and
  `r = 5/6 < 1`, and a non-vacuity witness at `x = 0`.
- Proposition 4.2 (`main.tex:520-532`) under the missing hypothesis `1 + \epsilon r^2 \ne 0`,
  together with a sharpness witness showing `funkFinsler (-1) 1` on `diskE 1` is Berwald.

## Main declarations

- **Christoffel, `1`-form calculus & sprays**: `riemannianChristoffel_alphaMat`, `fderiv_betaVec`,
  `isClosedOneFormOn_betaVec`, `covDerivOneForm_alphaMat_betaVec`,
  `covDerivOneForm_alphaMat_betaVec_self`, `randersS_alphaMat_betaVec`,
  `randersSSharp_alphaMat_betaVec`, `randersSVec_alphaMat_betaVec`, `randersE_alphaMat_betaVec`,
  `sprayCoeff_alphaNorm`, `sprayCoeff_funkFinsler`, `isProjectivelyFlatOn_alphaNorm`,
  `isProjectivelyFlatOn_funkFinsler`.
- **Theorem 4.1 & errata witnesses**: `fderiv_half_log_zermeloC`, `rho_errata_counterexample`,
  `sCurvature_funkFinsler`, `thm4_1`, `thm4_1_errata_counterexample`.
- **Theorem 1.3 & spherical disproofs**: `sCurvature_sub_three_halves_funkFinsler`,
  `thm1_3_euclidean`, `thm1_3_hyperbolic`, `thm1_3_spherical_disproof`,
  `thm1_3_spherical_disproof_lt_one`, `thm1_3_spherical_nonvacuity`.
- **Proposition 4.2 & sharpness witness**: `isDouglasMetricOn_funkFinsler`, `prop4_2`,
  `prop4_2_errata_berwald_at_negOne_one`.

## Source correspondence

- `main.tex` (`arXiv:2502.16149v1`):
  - Equations `\label{eqn0}`, `\label{eqn01}` (lines 434–439): `riemannianChristoffel_alphaMat`.
  - Equations `\label{eqnA1}`–`\label{eqnA4}` (lines 442–455): `fderiv_betaVec`,
    `covDerivOneForm_alphaMat_betaVec`, `randersS_alphaMat_betaVec`,
    `randersSSharp_alphaMat_betaVec`, `randersSVec_alphaMat_betaVec`, `randersE_alphaMat_betaVec`.
  - Equations `\label{eqnA7}`–`\label{eqnA9}` (lines 468–475): `sprayCoeff_alphaNorm`,
    `sprayCoeff_funkFinsler`, `isProjectivelyFlatOn_funkFinsler`.
  - Equations `\label{rho}`, `\label{rho0}` and Theorem 4.1 (`\label{thm4.1}`, lines 424–430,
    478–490): `fderiv_half_log_zermeloC`, `rho_errata_counterexample`, `thm4_1`,
    `thm4_1_errata_counterexample`.
  - Theorem 1.3 (`\label{thm1.3}`, lines 102–104, 492–518) and `\label{S}` (lines 506–510):
    `sCurvature_sub_three_halves_funkFinsler`, `thm1_3_euclidean`, `thm1_3_hyperbolic`,
    `thm1_3_spherical_disproof`, `thm1_3_spherical_disproof_lt_one`, `thm1_3_spherical_nonvacuity`.
  - Proposition 4.2 (lines 520–532): `isDouglasMetricOn_funkFinsler`, `prop4_2`,
    `prop4_2_errata_berwald_at_negOne_one`.

## Formalization Notes

- `main.tex:480`: prints `(1 - \epsilon r^2 |x|^2)` in place of
  `(1 - \epsilon^2 r^2 |x|^2)` (`rho_errata_counterexample`).
- `main.tex:427`: prints `-2\langle x,\xi\rangle^2` in place of
  `-2\epsilon\langle x,\xi\rangle^2` (`thm4_1_errata_counterexample`).
- `main.tex:507-510`: omits the `3/2` factor
  (`sCurvature_sub_three_halves_funkFinsler`).
- `main.tex:102-104, 515-517` (`\label{thm1.3}`, spherical case `\epsilon = 1`): the claimed
  lower bound `S_1 \ge 3/2` (`S_1 > (3/2) F_1`) is false on `diskE r` for both `r = 1` and
  `0 < r < 1` (`thm1_3_spherical_disproof`, `thm1_3_spherical_disproof_lt_one`).
- `main.tex:520-532` (Proposition 4.2): claims `F_\epsilon` is always non-Berwald, overlooking
  `1 + \epsilon r^2 = 0` at `\epsilon = -1, r = 1` (`prop4_2`,
  `prop4_2_errata_berwald_at_negOne_one`).
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2502_16149

/-! ### Private Helpers and Congruence Transfers -/

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma r_pos_of_mem_diskE {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    0 < r := lt_of_le_of_lt (norm_nonneg x) (mem_diskE_iff.mp hx)

private lemma hasFDerivAt_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ from
    funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply ℝ, smul_eq_mul, real_inner_comm w x, id_eq]; ring

private lemma sprayCoeff_eq_of_eqOn {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.sprayCoeff F₁ x y = FinslerGeometry.sprayCoeff F₂ x y := by
  have hFx : F₁ x = F₂ x := funext (heq x hx)
  have hpos : FinslerGeometry.posDerivHalfSq F₁ x y = FinslerGeometry.posDerivHalfSq F₂ x y := by
    have hev : (fun z ↦ FinslerGeometry.halfSq (F₁ z) y) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.halfSq (F₂ z) y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by
        simp [FinslerGeometry.halfSq_apply, heq z hz y]
    exact hev.fderiv_eq
  have hvel : (fun z ↦ FinslerGeometry.velDerivHalfSq F₁ z y) =ᶠ[𝓝 x]
      fun z ↦ FinslerGeometry.velDerivHalfSq F₂ z y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by
      simp only [FinslerGeometry.velDerivHalfSq_def]; congr 1; ext w
      simp [FinslerGeometry.halfSq_apply, heq z hz w]
  have hrhs : FinslerGeometry.sprayRHS F₁ x y = FinslerGeometry.sprayRHS F₂ x y := by
    simp only [FinslerGeometry.sprayRHS_def, hvel.fderiv_eq, hpos]
  simp only [FinslerGeometry.sprayCoeff_def, hFx, hrhs]

private lemma sCurvature_eq_of_eqOn {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    FinslerGeometry.sCurvature F₁ x y = FinslerGeometry.sCurvature F₂ x y := by
  have hτ : Function.uncurry (FinslerGeometry.distortion F₁) =ᶠ[𝓝 (x, y)]
      Function.uncurry (FinslerGeometry.distortion F₂) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩] with p hp
    have hp1 : F₁ p.1 = F₂ p.1 := funext (heq p.1 hp.1)
    simp [Function.uncurry, FinslerGeometry.distortion_def, hp1]
  rw [FinslerGeometry.sCurvature_def, FinslerGeometry.sCurvature_def, hτ.fderiv_eq,
    sprayCoeff_eq_of_eqOn hU heq hx y]

private lemma isProjectivelyFlatOn_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) :
    FinslerGeometry.IsProjectivelyFlatOn F₁ U ↔ FinslerGeometry.IsProjectivelyFlatOn F₂ U := by
  have hgeo : ∀ γ I, (∀ t ∈ I, γ t ∈ U ∧ deriv γ t ≠ 0) →
      (FinslerGeometry.IsFinslerGeodesic F₁ γ I ↔ FinslerGeometry.IsFinslerGeodesic F₂ γ I) := by
    intro γ I hγ
    refine forall₂_congr fun t ht ↦ and_congr Iff.rfl ?_
    rw [sprayCoeff_eq_of_eqOn hU heq (hγ t ht).1 (deriv γ t)]
  exact ⟨fun h γ I hI hγ hg ↦ h γ I hI hγ ((hgeo γ I hγ).mpr hg),
    fun h γ I hI hγ hg ↦ h γ I hI hγ ((hgeo γ I hγ).mp hg)⟩

private lemma isDouglasMetricOn_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) :
    FinslerGeometry.IsDouglasMetricOn F₁ U ↔ FinslerGeometry.IsDouglasMetricOn F₂ U := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦ exists_congr fun c ↦
    forall₂_congr fun ξ _ ↦ ?_
  rw [sprayCoeff_eq_of_eqOn hU heq hx ξ]

private lemma isBerwaldMetricOn_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (heq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) :
    FinslerGeometry.IsBerwaldMetricOn F₁ U ↔ FinslerGeometry.IsBerwaldMetricOn F₂ U := by
  refine exists_congr fun Γ ↦ forall₂_congr fun x hx ↦ and_congr Iff.rfl
    (forall₂_congr fun y _ ↦ ?_)
  rw [sprayCoeff_eq_of_eqOn hU heq hx y]

private lemma funkFinsler_eq_randersMetric {ε r : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ diskE r) (w : EuclideanSpace ℝ (Fin 2)) :
    funkFinsler ε r z w = FinslerGeometry.randersMetric (alphaMat r) (betaVec ε r) z w := by
  rw [funkFinsler_eq hz w, alphaNorm_def, betaForm_def, FinslerGeometry.randersMetric_apply,
    FinslerGeometry.randersNorm_apply]

/-! ### 1. Christoffel Symbols, 1-Form Covariant Calculus, and Sprays -/

private lemma dotProduct_mulVec_alphaMat {r : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ diskE r) (u v : EuclideanSpace ℝ (Fin 2)) :
    u.ofLp ⬝ᵥ (alphaMat r z *ᵥ v.ofLp) =
      ⟪u, v⟫ / (r ^ 2 - ‖z‖ ^ 2) + ⟪z, u⟫ * ⟪z, v⟫ / (r ^ 2 - ‖z‖ ^ 2) ^ 2 := by
  have hd := sub_norm_sq_pos hz
  have hdz : r ^ 2 - (z 0 ^ 2 + z 1 ^ 2) ≠ 0 := (norm_sq_fin2 z ▸ hd).ne'
  simp only [dotProduct, mulVec, Fin.sum_univ_two, alphaMat_apply, norm_sq_fin2, inner_fin2]
  norm_num; field_simp [hd.ne', hdz]; ring

private lemma fderiv_bil_alphaMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ u.ofLp ⬝ᵥ (alphaMat r z *ᵥ v.ofLp)) x w =
      (2 * ⟪u, v⟫ * ⟪x, w⟫ + ⟪w, u⟫ * ⟪x, v⟫ + ⟪x, u⟫ * ⟪w, v⟫) / (r ^ 2 - ‖x‖ ^ 2) ^ 2 +
        4 * ⟪x, u⟫ * ⟪x, v⟫ * ⟪x, w⟫ / (r ^ 2 - ‖x‖ ^ 2) ^ 3 := by
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r ^ 2 - ‖z‖ ^ 2
  have hd_pos : 0 < d x := sub_norm_sq_pos hx
  have hd_fd : HasFDerivAt d ((-2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (r ^ 2) x).sub (hasFDerivAt_norm_sq x)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp)
  have hd_inv : HasFDerivAt (fun z ↦ (d z)⁻¹) ((2 / d x ^ 2) • innerSL ℝ x) x := by
    refine ((hasDerivAt_inv hd_pos.ne').comp_hasFDerivAt x hd_fd).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]
    field_simp [hd_pos.ne']
  have hd_inv2 : HasFDerivAt (fun z ↦ (d z ^ 2)⁻¹) ((4 / d x ^ 3) • innerSL ℝ x) x := by
    refine ((hasDerivAt_inv (pow_pos hd_pos 2).ne').comp_hasFDerivAt x
      (hd_fd.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hd_pos.ne']; ring
  have hinner_prod : HasFDerivAt (fun z ↦ ⟪u, z⟫ * ⟪v, z⟫)
      (⟪v, x⟫ • innerSL ℝ u + ⟪u, x⟫ • innerSL ℝ v) x := by
    refine ((innerSL ℝ u).hasFDerivAt.mul (innerSL ℝ v).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [add_apply, smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]; ring
  have hsum := ((hd_inv.const_mul ⟪u, v⟫).add (hinner_prod.mul hd_inv2))
  have heq : (fun z ↦ u.ofLp ⬝ᵥ (alphaMat r z *ᵥ v.ofLp)) =ᶠ[𝓝 x]
      fun z ↦ ⟪u, v⟫ * (d z)⁻¹ + (⟪u, z⟫ * ⟪v, z⟫) * (d z ^ 2)⁻¹ :=
    Filter.eventually_of_mem ((isOpen_diskE r).mem_nhds hx) fun z hz ↦ by
      dsimp only
      rw [dotProduct_mulVec_alphaMat hz, div_eq_mul_inv, div_eq_mul_inv,
        real_inner_comm z u, real_inner_comm z v]
  have hsum_fd := hsum.fderiv
  change fderiv ℝ (fun z ↦ ⟪u, v⟫ * (d z)⁻¹ + (⟪u, z⟫ * ⟪v, z⟫) * (d z ^ 2)⁻¹) x = _ at hsum_fd
  rw [heq.fderiv_eq, hsum_fd]
  simp only [add_apply, smul_apply, innerSL_apply_apply ℝ, smul_eq_mul,
    real_inner_comm u x, real_inner_comm v x, real_inner_comm u w, real_inner_comm v w]
  rw [show r ^ 2 - ‖x‖ ^ 2 = d x from rfl]
  field_simp [hd_pos.ne']; ring

/-- Levi–Civita Christoffel symbol operator `\bar{\Gamma}(x)(u, v)` of `alphaMat r` on
`diskE r`. -/
theorem riemannianChristoffel_alphaMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.riemannianChristoffel (alphaMat r) x u v =
      (r ^ 2 - ‖x‖ ^ 2)⁻¹ • (⟪x, u⟫ • v + ⟪x, v⟫ • u) := by
  have hd : r ^ 2 - ‖x‖ ^ 2 ≠ 0 := (sub_norm_sq_pos hx).ne'
  let Γ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p q ↦ (r ^ 2 - ‖x‖ ^ 2)⁻¹ • (⟪x, p⟫ • q + ⟪x, q⟫ • p)
  have hΓ₀_symm : ∀ p q, Γ₀ p q = Γ₀ q p := fun p q ↦ by simp only [Γ₀, add_comm]
  have hbil_symm : ∀ p q : EuclideanSpace ℝ (Fin 2),
      p.ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp) = q.ofLp ⬝ᵥ (alphaMat r x *ᵥ p.ofLp) := fun p q ↦ by
    rw [dotProduct_mulVec_alphaMat hx, dotProduct_mulVec_alphaMat hx, real_inner_comm p q,
      mul_comm ⟪x, p⟫ ⟪x, q⟫]
  have hΓ₀_compat : ∀ p q s : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun z ↦ p.ofLp ⬝ᵥ (alphaMat r z *ᵥ q.ofLp)) x s =
        (Γ₀ p s).ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp) +
          p.ofLp ⬝ᵥ (alphaMat r x *ᵥ (Γ₀ q s).ofLp) := fun p q s ↦ by
    have hΓps : (Γ₀ p s).ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp) =
        (r ^ 2 - ‖x‖ ^ 2)⁻¹ * (⟪x, p⟫ * (s.ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp)) +
          ⟪x, s⟫ * (p.ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp))) := by
      simp only [Γ₀, WithLp.ofLp_smul, WithLp.ofLp_add, smul_dotProduct, add_dotProduct,
        smul_eq_mul]
    have hΓqs : p.ofLp ⬝ᵥ (alphaMat r x *ᵥ (Γ₀ q s).ofLp) =
        (r ^ 2 - ‖x‖ ^ 2)⁻¹ * (⟪x, q⟫ * (p.ofLp ⬝ᵥ (alphaMat r x *ᵥ s.ofLp)) +
          ⟪x, s⟫ * (p.ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp))) := by
      simp only [Γ₀, WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_add, dotProduct_smul,
        dotProduct_add, smul_eq_mul]
    rw [fderiv_bil_alphaMat hx, hΓps, hΓqs, dotProduct_mulVec_alphaMat hx,
      dotProduct_mulVec_alphaMat hx, dotProduct_mulVec_alphaMat hx, real_inner_comm p s]
    field_simp [hd]; ring
  let Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p q ↦ FinslerGeometry.riemannianChristoffel (alphaMat r) x p q - Γ₀ p q
  have hΔ_symm : ∀ p q, Δ p q = Δ q p := fun p q ↦ by
    simp only [Δ, FinslerGeometry.riemannianChristoffel_symm, hΓ₀_symm]
  have hΔ_compat : ∀ p q s,
      (Δ p s).ofLp ⬝ᵥ (alphaMat r x *ᵥ q.ofLp) +
        (Δ q s).ofLp ⬝ᵥ (alphaMat r x *ᵥ p.ofLp) = 0 := fun p q s ↦ by
    have h1 := FinslerGeometry.metricCompat_riemannianChristoffel (isOpen_diskE r)
      (contDiffOn_alphaMat r) (fun _ hz ↦ alphaMat_posDef hz) hx p q s
    have h2 := hΓ₀_compat p q s
    have hp1 : p.ofLp ⬝ᵥ (alphaMat r x *ᵥ (FinslerGeometry.riemannianChristoffel
        (alphaMat r) x q s).ofLp) =
        (FinslerGeometry.riemannianChristoffel (alphaMat r) x q s).ofLp ⬝ᵥ
          (alphaMat r x *ᵥ p.ofLp) := hbil_symm p _
    have hp2 : p.ofLp ⬝ᵥ (alphaMat r x *ᵥ (Γ₀ q s).ofLp) =
        (Γ₀ q s).ofLp ⬝ᵥ (alphaMat r x *ᵥ p.ofLp) := hbil_symm p _
    rw [hp1] at h1; rw [hp2] at h2
    simp only [Δ, WithLp.ofLp_sub, sub_dotProduct]
    linarith
  have hΔ0 : ∀ w : EuclideanSpace ℝ (Fin 2), (Δ u v).ofLp ⬝ᵥ (alphaMat r x *ᵥ w.ofLp) = 0 :=
    fun w ↦ by
      have h1 := hΔ_compat u w v
      have h2 := hΔ_compat v w u
      have h3 := hΔ_compat u v w
      rw [hΔ_symm w v] at h1
      rw [hΔ_symm v u, hΔ_symm w u] at h2
      linarith
  have hpos := hΔ0 (Δ u v)
  have hzero : Δ u v = 0 := by
    by_contra hne
    have hof : (Δ u v).ofLp ≠ 0 := fun h0 ↦ hne (WithLp.ofLp_injective 2 h0)
    have hpd := (alphaMat_posDef hx).dotProduct_mulVec_pos hof
    rw [star_trivial] at hpd; linarith
  exact sub_eq_zero.mp hzero

/-- Exact Fréchet derivative `fderiv ℝ (betaVec ε r) x v` on `diskE r`. -/
theorem fderiv_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (betaVec ε r) x v =
      ((1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) •
        (v + (2 * (1 - ε * r ^ 2 + 2 * ε * ‖x‖ ^ 2) * ⟪x, v⟫ /
          ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) • x) := by
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (r ^ 2 - ‖z‖ ^ 2) * (1 + ε * ‖z‖ ^ 2)
  have hD_pos : 0 < D x := mul_pos h2 h1
  have hD1 : HasFDerivAt (fun z ↦ r ^ 2 - ‖z‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (r ^ 2) x).sub (hasFDerivAt_norm_sq x)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp)
  have hD2 : HasFDerivAt (fun z ↦ 1 + ε * ‖z‖ ^ 2) ((2 * ε) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_norm_sq x).const_mul ε)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul]; ring)
  have hD_fd : HasFDerivAt D
      ((-2 * (1 - ε * r ^ 2 + 2 * ε * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    refine (hD1.mul hD2).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [add_apply, smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]; ring
  have hc_fd : HasFDerivAt (fun z ↦ (1 + ε * r ^ 2) * (D z)⁻¹)
      ((2 * (1 + ε * r ^ 2) * (1 - ε * r ^ 2 + 2 * ε * ‖x‖ ^ 2) / D x ^ 2) • innerSL ℝ x) x := by
    refine (((hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt x hD_fd).const_mul
      (1 + ε * r ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]
    field_simp [hD_pos.ne']
  have hbeta_eq : betaVec ε r = fun z ↦ ((1 + ε * r ^ 2) * (D z)⁻¹) • z := by
    ext z i; simp only [betaVec_apply, PiLp.smul_apply, smul_eq_mul, D, div_eq_mul_inv]
  have hprod := (hc_fd.smul (hasFDerivAt_id x)).fderiv
  change fderiv ℝ (fun z ↦ ((1 + ε * r ^ 2) * (D z)⁻¹) • z) x = _ at hprod
  rw [hbeta_eq, hprod]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply ℝ, smul_eq_mul, id_eq]
  rw [smul_add, smul_smul, show (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) = D x from rfl]
  congr 1
  congr 1; field_simp [hD_pos.ne']

/-- Closedness of the `1`-form `betaVec ε r` on `diskE r`. -/
theorem isClosedOneFormOn_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    FinslerGeometry.IsClosedOneFormOn (betaVec ε r) (diskE r) := by
  intro x hx u v
  rw [fderiv_betaVec hεr hx v, fderiv_betaVec hεr hx u]
  simp only [real_inner_smul_left, inner_add_left, real_inner_comm v u]; ring

/-- Exact covariant derivative `covDerivOneForm (alphaMat r) (betaVec ε r) x u v` on `diskE r`. -/
theorem covDerivOneForm_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (u v : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x u v =
      ((1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) *
        (⟪u, v⟫ - 2 * ε * ⟪x, u⟫ * ⟪x, v⟫ / (1 + ε * ‖x‖ ^ 2)) := by
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  rw [FinslerGeometry.covDerivOneForm_apply, fderiv_betaVec hεr hx v,
    riemannianChristoffel_alphaMat hx u v, betaVec_def]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_comm v u]
  field_simp [h1.ne', h2.ne']; ring

/-- Diagonal evaluation `covDerivOneForm (alphaMat r) (betaVec ε r) x ξ ξ = phiFn ε r x ξ`. -/
theorem covDerivOneForm_alphaMat_betaVec_self {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x ξ ξ = phiFn ε r x ξ := by
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  rw [covDerivOneForm_alphaMat_betaVec hεr hx ξ ξ, phiFn_apply, real_inner_self_eq_norm_sq]
  field_simp [h1.ne', h2.ne']

/-- Vanishing of the skew tensor `randersS (alphaMat r) (betaVec ε r)` on `diskE r`. -/
theorem randersS_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    FinslerGeometry.randersS (alphaMat r) (betaVec ε r) x = 0 := by
  ext u v
  rw [FinslerGeometry.randersS_apply, zero_apply, zero_apply]
  have h := (FinslerGeometry.isClosedOneFormOn_iff_randersS_eq_zero (alphaMat r)).mp
    (isClosedOneFormOn_betaVec hεr) x hx u v
  rwa [FinslerGeometry.randersS_apply] at h

/-- Vanishing of the raised skew operator `randersSSharp (alphaMat r) (betaVec ε r)` on
`diskE r`. -/
theorem randersSSharp_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    FinslerGeometry.randersSSharp (alphaMat r) (betaVec ε r) x = 0 := by
  ext v i; simp [FinslerGeometry.randersSSharp_apply, randersS_alphaMat_betaVec hεr hx]

/-- Vanishing of the contraction covector `randersSVec (alphaMat r) (betaVec ε r)` on `diskE r`. -/
theorem randersSVec_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    FinslerGeometry.randersSVec (alphaMat r) (betaVec ε r) x = 0 := by
  ext j; simp [FinslerGeometry.randersSVec_apply, randersS_alphaMat_betaVec hεr hx]

/-- Identification `randersE (alphaMat r) (betaVec ε r) = covDerivOneForm (alphaMat r)
(betaVec ε r)` on `diskE r`. -/
theorem randersE_alphaMat_betaVec {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    FinslerGeometry.randersE (alphaMat r) (betaVec ε r) x =
      FinslerGeometry.covDerivOneForm (alphaMat r) (betaVec ε r) x := by
  ext u v
  rw [FinslerGeometry.randersE_apply, FinslerGeometry.randersR_apply,
    randersSVec_alphaMat_betaVec hεr hx]
  simp only [inner_zero_left, mul_zero, add_zero]
  rw [covDerivOneForm_alphaMat_betaVec hεr hx u v, covDerivOneForm_alphaMat_betaVec hεr hx v u,
    real_inner_comm v u]
  ring

/-- Exact spray coefficients of `alphaNorm r` on `diskE r`. -/
theorem sprayCoeff_alphaNorm {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.sprayCoeff (alphaNorm r) x ξ = (⟪x, ξ⟫ / (r ^ 2 - ‖x‖ ^ 2)) • ξ := by
  have heq : alphaNorm r = fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w :=
    funext₂ (alphaNorm_def r)
  rw [heq, FinslerGeometry.sprayCoeff_riemannianMetric (isOpen_diskE r) (contDiffOn_alphaMat r)
    (fun _ hz ↦ alphaMat_posDef hz) hx ξ, riemannianChristoffel_alphaMat hx ξ ξ]
  module

/-- Exact spray coefficients of `funkFinsler ε r` on `diskE r` for `ξ ≠ 0`. -/
theorem sprayCoeff_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.sprayCoeff (funkFinsler ε r) x ξ =
      ((⟪x, ξ⟫ + phiFn ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) / (2 * funkFinsler ε r x ξ)) /
        (r ^ 2 - ‖x‖ ^ 2)) • ξ := by
  have hd : r ^ 2 - ‖x‖ ^ 2 ≠ 0 := (sub_norm_sq_pos hx).ne'
  rw [sprayCoeff_eq_of_eqOn (isOpen_diskE r) (fun _ hz ↦ funkFinsler_eq_randersMetric hz) hx ξ,
    FinslerGeometry.sprayCoeff_randersMetric (isOpen_diskE r) (contDiffOn_alphaMat r)
      (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
      (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz) hx hξ]
  dsimp only
  rw [← funkFinsler_eq_randersMetric hx ξ,
    show (fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w) = alphaNorm r from
      (funext₂ (alphaNorm_def r)).symm,
    sprayCoeff_alphaNorm hx ξ, randersE_alphaMat_betaVec hεr hx,
    covDerivOneForm_alphaMat_betaVec_self hεr hx ξ, randersSVec_alphaMat_betaVec hεr hx,
    randersSSharp_alphaMat_betaVec hεr hx, inner_zero_left, sub_zero,
    zero_apply, smul_zero, add_zero, ← add_smul]
  congr 1; field_simp [hd]

/-- Projective flatness of `alphaNorm r` on `diskE r`. -/
theorem isProjectivelyFlatOn_alphaNorm {r : ℝ} :
    FinslerGeometry.IsProjectivelyFlatOn (alphaNorm r) (diskE r) := by
  refine (FinslerGeometry.isProjectivelyFlatOn_iff_sprayCoeff_collinear (isOpen_diskE r)
    (isSmoothFinslerMetricOn_alphaNorm r)).mpr ⟨fun x ξ ↦ ⟪x, ξ⟫ / (r ^ 2 - ‖x‖ ^ 2), ?_⟩
  intro x hx ξ _
  exact sprayCoeff_alphaNorm hx ξ

/-- Projective flatness of `funkFinsler ε r` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem isProjectivelyFlatOn_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    FinslerGeometry.IsProjectivelyFlatOn (funkFinsler ε r) (diskE r) := by
  rw [isProjectivelyFlatOn_congr (isOpen_diskE r) (fun _ hz ↦ funkFinsler_eq_randersMetric hz),
    FinslerGeometry.isProjectivelyFlatOn_randersMetric_iff (isOpen_diskE r)
      (contDiffOn_alphaMat r) (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
      (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz)]
  refine ⟨?_, isClosedOneFormOn_betaVec hεr⟩
  simpa only [show (fun z w ↦ FinslerGeometry.riemannianNorm (alphaMat r z) w) = alphaNorm r from
    (funext₂ (alphaNorm_def r)).symm] using isProjectivelyFlatOn_alphaNorm

/-! ### 2. Repaired `ρ`, `ρ₀`, and Theorem 4.1 -/

/-- Exact directional derivative `ρ₀ = fderiv ℝ ((1/2) * log (1 - ‖β_ε‖²_α)) x ξ` on `diskE r`. -/
theorem fderiv_half_log_zermeloC {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) *
        Real.log (1 - FinslerGeometry.covectorNormSq (alphaMat r z) (betaVec ε r z))) x ξ =
      -((1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) * ⟪x, ξ⟫) /
        ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by
  have hr : 0 < r := r_pos_of_mem_diskE hx
  have hd_pos : 0 < r ^ 2 - ‖x‖ ^ 2 := sub_norm_sq_pos hx
  have h1_pos : 0 < 1 + ε * ‖x‖ ^ 2 := one_add_eps_norm_sq_pos hεr hx
  have h2_pos : 0 < 1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hx
  have heq : (fun z ↦ (1 / 2 : ℝ) *
      Real.log (1 - FinslerGeometry.covectorNormSq (alphaMat r z) (betaVec ε r z))) =ᶠ[𝓝 x]
      fun z ↦ (1 / 2 : ℝ) * (Real.log (r ^ 2 - ‖z‖ ^ 2) +
        Real.log (1 - ε ^ 2 * r ^ 2 * ‖z‖ ^ 2) - Real.log (r ^ 2) -
        2 * Real.log (1 + ε * ‖z‖ ^ 2)) := by
    filter_upwards [(isOpen_diskE r).mem_nhds hx] with z hz
    have hzd := sub_norm_sq_pos hz
    have hz1 := one_add_eps_norm_sq_pos hεr hz
    have hz2 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hz
    rw [one_sub_covectorNormSq_alphaMat_betaVec hεr hz, zermeloC_apply,
      Real.log_div (mul_pos hzd hz2).ne' (mul_pos (pow_pos hr 2) (pow_pos hz1 2)).ne',
      Real.log_mul hzd.ne' hz2.ne',
      Real.log_mul (pow_pos hr 2).ne' (pow_pos hz1 2).ne']
    simp_rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hf1 : HasFDerivAt (fun z ↦ Real.log (r ^ 2 - ‖z‖ ^ 2))
      ((-2 / (r ^ 2 - ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    have hsub := (hasFDerivAt_const (r ^ 2) x).sub (hasFDerivAt_norm_sq x)
    refine ((Real.hasDerivAt_log hd_pos.ne').comp_hasFDerivAt x hsub).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply ℝ, smul_eq_mul,
      div_eq_mul_inv]
    ring
  have hf2 : HasFDerivAt (fun z ↦ Real.log (1 - ε ^ 2 * r ^ 2 * ‖z‖ ^ 2))
      ((-2 * ε ^ 2 * r ^ 2 / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    have hsub := (hasFDerivAt_const (1 : ℝ) x).sub
      ((hasFDerivAt_norm_sq x).const_mul (ε ^ 2 * r ^ 2))
    refine ((Real.hasDerivAt_log h2_pos.ne').comp_hasFDerivAt x hsub).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply ℝ, smul_eq_mul,
      div_eq_mul_inv]
    ring
  have hf3 : HasFDerivAt (fun z ↦ Real.log (1 + ε * ‖z‖ ^ 2))
      ((2 * ε / (1 + ε * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    have hadd := (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_norm_sq x).const_mul ε)
    refine ((Real.hasDerivAt_log h1_pos.ne').comp_hasFDerivAt x hadd).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [smul_apply, add_apply, zero_apply, innerSL_apply_apply ℝ, smul_eq_mul,
      div_eq_mul_inv]
    ring
  have htot := (((hf1.add hf2).sub (hasFDerivAt_const (Real.log (r ^ 2)) x)).sub
    (hf3.const_mul (2 : ℝ))).const_mul (1 / 2 : ℝ)
  have htot_fd := htot.fderiv
  change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * (Real.log (r ^ 2 - ‖z‖ ^ 2) +
    Real.log (1 - ε ^ 2 * r ^ 2 * ‖z‖ ^ 2) - Real.log (r ^ 2) -
    2 * Real.log (1 + ε * ‖z‖ ^ 2))) x = _ at htot_fd
  rw [heq.fderiv_eq, htot_fd]
  simp only [add_apply, sub_apply, zero_apply, smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]
  set d₁ := r ^ 2 - ‖x‖ ^ 2
  set d₂ := 1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2
  set d₃ := 1 + ε * ‖x‖ ^ 2
  have h1' : d₁ ≠ 0 := hd_pos.ne'
  have h2' : d₂ ≠ 0 := h2_pos.ne'
  have h3' : d₃ ≠ 0 := h1_pos.ne'
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1' h2') h3')]
  field_simp [h1', h2', h3']
  dsimp only [d₁, d₂, d₃]
  ring

/-- Rational counterexample at `ε = -1`, `r = 1 / 2`, `x = (1 / 4, 0)` refuting the printed
`(1 - ε r² |x|²)` factor in `ρ`. -/
theorem rho_errata_counterexample :
    let ε : ℝ := -1
    let r : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
    IsAdmissibleRadius ε r ∧ x ∈ diskE r ∧
      1 - FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) ≠
        (r ^ 2 - ‖x‖ ^ 2) * (1 - ε * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2) ∧
      (1 / 2 : ℝ) * Real.log (1 - FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x)) ≠
        (1 / 2 : ℝ) * Real.log
          ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2)) := by
  intro ε r x
  have hx_sq : ‖x‖ ^ 2 = (1 / 16 : ℝ) := by
    rw [norm_sq_fin2]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hεr : IsAdmissibleRadius ε r := by rw [isAdmissibleRadius_iff]; norm_num [ε, r]
  have hx : x ∈ diskE r := by rw [mem_diskE_sq_iff (by norm_num [r]), hx_sq]; norm_num [r]
  have htrue : 1 - FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) = 21 / 25 := by
    rw [one_sub_covectorNormSq_alphaMat_betaVec hεr hx, zermeloC_apply, hx_sq]; norm_num [ε, r]
  have hlit : (r ^ 2 - ‖x‖ ^ 2) * (1 - ε * r ^ 2 * ‖x‖ ^ 2) /
      (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2) = 13 / 15 := by
    rw [hx_sq]; norm_num [ε, r]
  refine ⟨hεr, hx, ?_, ?_⟩
  · rw [htrue, hlit]; norm_num
  · rw [htrue, hlit]
    intro h
    have hlog : Real.log (21 / 25 : ℝ) = Real.log (13 / 15 : ℝ) := by linarith
    have heq := (Real.log_injOn_pos (by norm_num) (by norm_num) hlog)
    norm_num at heq

/-- Closed-form `S`-curvature of `funkFinsler ε r` on `diskE r` for `ξ ≠ 0`. -/
theorem sCurvature_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.sCurvature (funkFinsler ε r) x ξ = sCurvatureFormula ε r x ξ := by
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  have h3 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hx
  have hF := funkFinsler_pos hεr hx hξ
  rw [sCurvature_eq_of_eqOn (isOpen_diskE r) (fun _ hz ↦ funkFinsler_eq_randersMetric hz) hx ξ,
    FinslerGeometry.sCurvature_randersMetric (n := 2) (by omega) (isOpen_diskE r)
      (contDiffOn_alphaMat r) (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
      (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz) hx hξ]
  rw [← funkFinsler_eq_randersMetric hx ξ, randersE_alphaMat_betaVec hεr hx,
    covDerivOneForm_alphaMat_betaVec_self hεr hx ξ, randersSVec_alphaMat_betaVec hεr hx,
    inner_zero_left, fderiv_half_log_zermeloC hεr hx ξ, phiFn_apply, sCurvatureFormula_apply]
  field_simp [hF.ne', h1.ne', h2.ne', h3.ne']; ring

/-- Repaired Theorem 4.1: `funkFinsler ε r` is projectively flat on `diskE r` and its
`S`-curvature equals `sCurvatureFormula ε r x ξ` for `ξ ≠ 0`. -/
theorem thm4_1 {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    (∀ x ∈ diskE r, ∀ ξ ≠ 0,
        FinslerGeometry.sCurvature (funkFinsler ε r) x ξ = sCurvatureFormula ε r x ξ) ∧
      FinslerGeometry.IsProjectivelyFlatOn (funkFinsler ε r) (diskE r) :=
  ⟨fun _ hx _ hξ ↦ sCurvature_funkFinsler hεr hx hξ, isProjectivelyFlatOn_funkFinsler hεr⟩

/-- Rational counterexample at `ε = 0`, `r = 1`, `x = (1 / 2, 0)`, `ξ = (1, 0)` refuting the
printed `-2 * ⟪x, ξ⟫²` term in Theorem 4.1 (`sCurvatureErrataLiteral`). -/
theorem thm4_1_errata_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsAdmissibleRadius 0 1 ∧ x ∈ diskE 1 ∧ ξ ≠ 0 ∧
      sCurvatureErrataLiteral 0 1 x ξ ≠ FinslerGeometry.sCurvature (funkFinsler 0 1) x ξ := by
  intro x ξ
  have hx_sq : ‖x‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [norm_sq_fin2]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hξ_sq : ‖ξ‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_fin2]; simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinner : ⟪x, ξ⟫ = (1 / 2 : ℝ) := by
    rw [inner_fin2]; simp only [x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hεr : IsAdmissibleRadius 0 1 := by rw [isAdmissibleRadius_iff]; norm_num
  have hx : x ∈ diskE 1 := by rw [mem_diskE_sq_iff zero_le_one, hx_sq]; norm_num
  have hξ_ne : ξ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [ξ] at h
  have hF : funkFinsler 0 1 x ξ = 2 := by
    rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_apply, betaVec_def,
      real_inner_smul_left, hx_sq, hξ_sq, hinner]
    norm_num
  have hS : FinslerGeometry.sCurvature (funkFinsler 0 1) x ξ = 3 := by
    rw [sCurvature_funkFinsler hεr hx hξ_ne, sCurvatureFormula_apply, hF, hx_sq, hξ_sq, hinner]
    norm_num
  have hlit : sCurvatureErrataLiteral 0 1 x ξ = 5 / 2 := by
    rw [sCurvatureErrataLiteral_apply, hF, hx_sq, hξ_sq, hinner]; norm_num
  refine ⟨hεr, hx, hξ_ne, ?_⟩
  rw [hlit, hS]; norm_num

/-! ### 3. Theorem 1.3: Repaired `(S)`, True Cases, Case-2 Disproofs, and Non-Vacuity -/

private lemma funkFinsler_eq_div_D {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    let D := (1 + ε * ‖x‖ ^ 2) * Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) +
      (1 + ε * r ^ 2) * ⟪x, ξ⟫
    funkFinsler ε r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  have hden : (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ≠ 0 := mul_ne_zero h2.ne' h1.ne'
  rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_apply, betaVec_def, real_inner_smul_left,
    eq_div_iff hden, add_mul]
  rw [show Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r ^ 2 - ‖x‖ ^ 2) *
        ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) =
      (1 + ε * ‖x‖ ^ 2) * Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) by
    rw [← mul_assoc, div_mul_cancel₀ _ h2.ne']
    ring]
  rw [show (1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) * ⟪x, ξ⟫ *
        ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) = (1 + ε * r ^ 2) * ⟪x, ξ⟫ by
    rw [mul_right_comm, div_mul_cancel₀ _ hden]]

/-- Repaired algebraic factorization of `S_ε - (3 / 2) * F_ε` on `diskE r` for `ξ ≠ 0`. -/
theorem sCurvature_sub_three_halves_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    let D := (1 + ε * ‖x‖ ^ 2) * Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) +
      (1 + ε * r ^ 2) * ⟪x, ξ⟫
    FinslerGeometry.sCurvature (funkFinsler ε r) x ξ - (3 / 2 : ℝ) * funkFinsler ε r x ξ =
      (3 * ε / (2 * (1 + ε * ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * D)) *
        (D ^ 2 + ε * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) *
          (⟪x, ξ⟫ ^ 2 - ‖x‖ ^ 2 * ‖ξ‖ ^ 2)) := by
  intro D
  have h1 := one_add_eps_norm_sq_pos hεr hx
  have h2 := sub_norm_sq_pos hx
  have h3 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hx
  have hF_pos := funkFinsler_pos hεr hx hξ
  have hF_eq : funkFinsler ε r x ξ = D / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) :=
    funkFinsler_eq_div_D hεr hx ξ
  have hD_pos : 0 < D := by
    have hmul : D = funkFinsler ε r x ξ * ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by
      rw [hF_eq, div_mul_cancel₀ _ (mul_ne_zero h2.ne' h1.ne')]
    rw [hmul]; positivity
  set A := Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2)
  have hA_sq : A ^ 2 = (r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hD_A : D = (1 + ε * ‖x‖ ^ 2) * A + (1 + ε * r ^ 2) * ⟪x, ξ⟫ := rfl
  rw [sCurvature_funkFinsler hεr hx hξ, sCurvatureFormula_apply, hF_eq]
  field_simp [h1.ne', h2.ne', h3.ne', hD_pos.ne']
  rw [hD_A]
  ring_nf
  rw [hA_sq]
  ring

/-- Euclidean case (`ε = 0`) of Theorem 1.3: `S_0 = (3 / 2) * F_0` on `diskE r`. -/
theorem thm1_3_euclidean {r : ℝ} (hr : 0 < r) {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.sCurvature (funkFinsler 0 r) x ξ = (3 / 2 : ℝ) * funkFinsler 0 r x ξ := by
  have h0r : IsAdmissibleRadius 0 r :=
    isAdmissibleRadius_iff.mpr ⟨Or.inr (Or.inl rfl), hr, fun h ↦ by cases h <;> norm_num at *⟩
  have hsub := sCurvature_sub_three_halves_funkFinsler h0r hx hξ
  simp only [mul_zero, zero_div, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Hyperbolic case (`ε = -1`) of Theorem 1.3: `S_{-1} < (3 / 2) * F_{-1}` on `diskE r` for
`0 < r ≤ 1`. -/
theorem thm1_3_hyperbolic {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.sCurvature (funkFinsler (-1) r) x ξ < (3 / 2 : ℝ) * funkFinsler (-1) r x ξ := by
  have h1r : IsAdmissibleRadius (-1) r := isAdmissibleRadius_iff.mpr ⟨Or.inl rfl, hr0, fun _ ↦ hr1⟩
  have hsub := sCurvature_sub_three_halves_funkFinsler h1r hx hξ
  dsimp only at hsub
  set D := (1 + (-1) * ‖x‖ ^ 2) * Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) +
    (1 + (-1) * r ^ 2) * ⟪x, ξ⟫
  have h1 := one_add_eps_norm_sq_pos h1r hx
  have h2 := sub_norm_sq_pos hx
  have h3 := one_sub_eps_sq_r_sq_norm_sq_pos h1r hx
  have hF_pos := funkFinsler_pos h1r hx hξ
  have hD_pos : 0 < D := by
    have hmul : D = funkFinsler (-1) r x ξ * ((r ^ 2 - ‖x‖ ^ 2) * (1 + (-1) * ‖x‖ ^ 2)) := by
      rw [funkFinsler_eq_div_D h1r hx ξ, div_mul_cancel₀ _ (mul_ne_zero h2.ne' h1.ne')]
    rw [hmul]; positivity
  have hcs : ⟪x, ξ⟫ ^ 2 - ‖x‖ ^ 2 * ‖ξ‖ ^ 2 ≤ 0 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
    rw [sq_abs, mul_pow] at h; linarith
  have hb : 0 ≤ 1 + (-1 : ℝ) * r ^ 2 := one_add_eps_r_sq_nonneg h1r
  have hnum_pos : 0 < D ^ 2 + (-1 : ℝ) * (r ^ 2 - ‖x‖ ^ 2) * (1 + (-1 : ℝ) * r ^ 2) *
      (1 + (-1 : ℝ) * ‖x‖ ^ 2) * (⟪x, ξ⟫ ^ 2 - ‖x‖ ^ 2 * ‖ξ‖ ^ 2) := by
    have hnonneg : 0 ≤ (-1 : ℝ) * (r ^ 2 - ‖x‖ ^ 2) * (1 + (-1 : ℝ) * r ^ 2) *
        (1 + (-1 : ℝ) * ‖x‖ ^ 2) * (⟪x, ξ⟫ ^ 2 - ‖x‖ ^ 2 * ‖ξ‖ ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg h2.le hb) h1.le]
    linarith [sq_pos_of_pos hD_pos]
  have hfac_neg : 3 * (-1 : ℝ) / (2 * (1 + (-1 : ℝ) * ‖x‖ ^ 2) *
      (1 - (-1 : ℝ) ^ 2 * r ^ 2 * ‖x‖ ^ 2) * D) < 0 := by
    refine div_neg_of_neg_of_pos (by norm_num) ?_
    exact mul_pos (mul_pos (mul_pos two_pos h1) h3) hD_pos
  have hlt : FinslerGeometry.sCurvature (funkFinsler (-1) r) x ξ -
      (3 / 2 : ℝ) * funkFinsler (-1) r x ξ < 0 := by
    rw [hsub]; exact mul_neg_of_neg_of_pos hfac_neg hnum_pos
  linarith

/-- Explicit rational Case-2 disproof of the spherical lower bound (`ε = 1`) in Theorem 1.3 at
`r = 1`, `x = (4 / 5, 0)`, `ξ = (-4, 5)`, and unit-normalized `ξ₀ = (41 / 125) • ξ`. -/
theorem thm1_3_spherical_disproof :
    let r : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 5]
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := (41 / 125 : ℝ) • ξ
    IsAdmissibleRadius 1 r ∧ x ∈ diskE r ∧ ξ ≠ 0 ∧ ξ₀ ≠ 0 ∧
      funkFinsler 1 r x ξ = 125 / 41 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = -2155 / 123 ∧
      funkFinsler 1 r x ξ₀ = 1 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ = -431 / 75 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ < 3 / 2 ∧
      ¬ (∀ r : ℝ, IsAdmissibleRadius 1 r → ∀ x ∈ diskE r, ∀ ξ ≠ 0,
          (3 / 2 : ℝ) * funkFinsler 1 r x ξ ≤ FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ) ∧
      ¬ (∀ r : ℝ, IsAdmissibleRadius 1 r → ∀ x ∈ diskE r, ∀ ξ : EuclideanSpace ℝ (Fin 2),
          funkFinsler 1 r x ξ = 1 →
            (3 / 2 : ℝ) ≤ FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ) := by
  intro r x ξ ξ₀
  have hx_sq : ‖x‖ ^ 2 = (16 / 25 : ℝ) := by
    rw [norm_sq_fin2]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hξ_sq : ‖ξ‖ ^ 2 = (41 : ℝ) := by
    rw [norm_sq_fin2]; simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinner : ⟪x, ξ⟫ = (-16 / 5 : ℝ) := by
    rw [inner_fin2]; simp only [x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h1r : IsAdmissibleRadius 1 r := by rw [isAdmissibleRadius_iff]; norm_num [r]
  have hx : x ∈ diskE r := by rw [mem_diskE_sq_iff (by norm_num [r]), hx_sq]; norm_num [r]
  have hξ_ne : ξ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [ξ] at h
  have hξ₀_ne : ξ₀ ≠ 0 := smul_ne_zero (by norm_num) hξ_ne
  have hF : funkFinsler 1 r x ξ = 125 / 41 := by
    have hsqrt : Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) = 5 := by
      rw [hx_sq, hξ_sq, hinner, show (r ^ 2 - 16 / 25) * 41 + (-16 / 5) ^ 2 = 5 ^ 2 by
        norm_num [r], Real.sqrt_sq (by norm_num)]
    rw [funkFinsler_eq_div_D h1r hx ξ, hsqrt, hx_sq, hinner]; norm_num [r]
  have hS : FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = -2155 / 123 := by
    rw [sCurvature_funkFinsler h1r hx hξ_ne, sCurvatureFormula_apply, hF, hx_sq, hξ_sq, hinner]
    norm_num [r]
  have hF₀ : funkFinsler 1 r x ξ₀ = 1 := by
    have hm := isMinkowskiNorm_funkFinsler h1r hx
    rw [show ξ₀ = (41 / 125 : ℝ) • ξ from rfl, hm.smul_pos (by norm_num), hF]; norm_num
  have hS₀ : FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ = -431 / 75 := by
    have hsm := isSmoothFinslerMetricOn_funkFinsler h1r
    rw [show ξ₀ = (41 / 125 : ℝ) • ξ from rfl,
      hsm.sCurvature_smul_pos (isOpen_diskE r) hx hξ_ne (by norm_num), hS]
    norm_num
  refine ⟨h1r, hx, hξ_ne, hξ₀_ne, hF, hS, hF₀, hS₀, by rw [hS₀]; norm_num, ?_, ?_⟩
  · intro hall
    have hle := hall r h1r x hx ξ hξ_ne
    rw [hF, hS] at hle; norm_num at hle
  · intro hall
    have hle := hall r h1r x hx ξ₀ hF₀
    rw [hS₀] at hle; norm_num at hle

/-- Rational Case-2 disproof of the spherical lower bound (`ε = 1`) for strict radius `r < 1` at
`r = 5 / 6`, `x = (2 / 3, 0)`, `ξ = (-6, 24)`. -/
theorem thm1_3_spherical_disproof_lt_one :
    let r : ℝ := 5 / 6
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-6, 24]
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := (13 / 432 : ℝ) • ξ
    (0 < r ∧ r < 1) ∧ IsAdmissibleRadius 1 r ∧ x ∈ diskE r ∧ ξ ≠ 0 ∧ ξ₀ ≠ 0 ∧
      funkFinsler 1 r x ξ = 432 / 13 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = 4392 / 91 ∧
      funkFinsler 1 r x ξ₀ = 1 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ = 61 / 42 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ < (3 / 2 : ℝ) * funkFinsler 1 r x ξ ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ < 3 / 2 ∧
      ¬ (∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ diskE r, ∀ ξ ≠ 0,
          (3 / 2 : ℝ) * funkFinsler 1 r x ξ ≤ FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ) ∧
      ¬ (∀ r : ℝ, 0 < r → r < 1 → ∀ x ∈ diskE r, ∀ ξ : EuclideanSpace ℝ (Fin 2),
          funkFinsler 1 r x ξ = 1 →
            (3 / 2 : ℝ) ≤ FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ) := by
  intro r x ξ ξ₀
  have hx_sq : ‖x‖ ^ 2 = (4 / 9 : ℝ) := by
    rw [norm_sq_fin2]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hξ_sq : ‖ξ‖ ^ 2 = (612 : ℝ) := by
    rw [norm_sq_fin2]; simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinner : ⟪x, ξ⟫ = (-4 : ℝ) := by
    rw [inner_fin2]; simp only [x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h1r : IsAdmissibleRadius 1 r := by rw [isAdmissibleRadius_iff]; norm_num [r]
  have hx : x ∈ diskE r := by rw [mem_diskE_sq_iff (by norm_num [r]), hx_sq]; norm_num [r]
  have hξ_ne : ξ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [ξ] at h
  have hξ₀_ne : ξ₀ ≠ 0 := smul_ne_zero (by norm_num) hξ_ne
  have hF : funkFinsler 1 r x ξ = 432 / 13 := by
    have hsqrt : Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) = 13 := by
      rw [hx_sq, hξ_sq, hinner, show (r ^ 2 - 4 / 9) * 612 + (-4) ^ 2 = 13 ^ 2 by norm_num [r],
        Real.sqrt_sq (by norm_num)]
    rw [funkFinsler_eq_div_D h1r hx ξ, hsqrt, hx_sq, hinner]; norm_num [r]
  have hS : FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = 4392 / 91 := by
    rw [sCurvature_funkFinsler h1r hx hξ_ne, sCurvatureFormula_apply, hF, hx_sq, hξ_sq, hinner]
    norm_num [r]
  have hF₀ : funkFinsler 1 r x ξ₀ = 1 := by
    have hm := isMinkowskiNorm_funkFinsler h1r hx
    rw [show ξ₀ = (13 / 432 : ℝ) • ξ from rfl, hm.smul_pos (by norm_num), hF]; norm_num
  have hS₀ : FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ₀ = 61 / 42 := by
    have hsm := isSmoothFinslerMetricOn_funkFinsler h1r
    rw [show ξ₀ = (13 / 432 : ℝ) • ξ from rfl,
      hsm.sCurvature_smul_pos (isOpen_diskE r) hx hξ_ne (by norm_num), hS]
    norm_num
  refine ⟨⟨by norm_num [r], by norm_num [r]⟩, h1r, hx, hξ_ne, hξ₀_ne, hF, hS, hF₀, hS₀,
    by rw [hF, hS]; norm_num, by rw [hS₀]; norm_num, ?_, ?_⟩
  · intro hall
    have hle := hall r (by norm_num [r]) (by norm_num [r]) x hx ξ hξ_ne
    rw [hF, hS] at hle; norm_num at hle
  · intro hall
    have hle := hall r (by norm_num [r]) (by norm_num [r]) x hx ξ₀ hF₀
    rw [hS₀] at hle; norm_num at hle

/-- Non-vacuity witness for the spherical Funk–Finsler metric: at `r = 1`, `x = 0`, `ξ = (1, 0)`,
`S_1(0, ξ) = 3 > 3 / 2 = (3 / 2) * F_1(0, ξ)`. -/
theorem thm1_3_spherical_nonvacuity :
    let r : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsAdmissibleRadius 1 r ∧ x ∈ diskE r ∧ ξ ≠ 0 ∧
      funkFinsler 1 r x ξ = 1 ∧
      FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = 3 ∧
      (3 / 2 : ℝ) * funkFinsler 1 r x ξ < FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ := by
  intro r x ξ
  have h1r : IsAdmissibleRadius 1 r := by rw [isAdmissibleRadius_iff]; norm_num [r]
  have hx : x ∈ diskE r := by simp [x, r]
  have hξ_ne : ξ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [ξ] at h
  have hξ_sq : ‖ξ‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_fin2]; simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hF : funkFinsler 1 r x ξ = 1 := by
    rw [funkFinsler_eq_div_D h1r hx ξ]; simp [x, r, hξ_sq]
  have hS : FinslerGeometry.sCurvature (funkFinsler 1 r) x ξ = 3 := by
    rw [sCurvature_funkFinsler h1r hx hξ_ne, sCurvatureFormula_apply, hF]
    simp [x, r, hξ_sq]; norm_num
  refine ⟨h1r, hx, hξ_ne, hF, hS, ?_⟩
  rw [hF, hS]; norm_num

/-! ### 4. Proposition 4.2: Douglas and Non-Berwald Characterization -/

/-- For every `IsAdmissibleRadius ε r`, `funkFinsler ε r` is a Douglas metric on `diskE r`. -/
theorem isDouglasMetricOn_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    FinslerGeometry.IsDouglasMetricOn (funkFinsler ε r) (diskE r) := by
  rw [isDouglasMetricOn_congr (isOpen_diskE r) (fun _ hz ↦ funkFinsler_eq_randersMetric hz),
    FinslerGeometry.isDouglasMetricOn_randersMetric_iff (isOpen_diskE r) (contDiffOn_alphaMat r)
      (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
      (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz)]
  exact isClosedOneFormOn_betaVec hεr

/-- Repaired Proposition 4.2: under `IsAdmissibleRadius ε r` and `1 + ε * r ^ 2 ≠ 0`,
`funkFinsler ε r` is a non-Berwaldian Douglas metric on `diskE r`. -/
theorem prop4_2 {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) (hneq : 1 + ε * r ^ 2 ≠ 0) :
    FinslerGeometry.IsDouglasMetricOn (funkFinsler ε r) (diskE r) ∧
      ¬ FinslerGeometry.IsBerwaldMetricOn (funkFinsler ε r) (diskE r) := by
  refine ⟨isDouglasMetricOn_funkFinsler hεr, fun hB ↦ ?_⟩
  rw [isBerwaldMetricOn_congr (isOpen_diskE r) (fun _ hz ↦ funkFinsler_eq_randersMetric hz),
    FinslerGeometry.isBerwaldMetricOn_randersMetric_iff (isOpen_diskE r) (contDiffOn_alphaMat r)
      (contDiffOn_betaVec ε r hεr) (fun _ hz ↦ alphaMat_posDef hz)
      (fun _ hz ↦ covectorNormSq_alphaMat_betaVec_lt_one hεr hz)] at hB
  have hr : 0 < r := ((isAdmissibleRadius_iff).mp hεr).2.1
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diskE r := by simp [hr]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_sq : ‖e₀‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_fin2]; simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hcov := hB 0 h0 e₀ e₀
  rw [covDerivOneForm_alphaMat_betaVec hεr h0 e₀ e₀, real_inner_self_eq_norm_sq, he₀_sq] at hcov
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_zero, add_zero, mul_one, inner_zero_left, zero_div] at hcov
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  exact hneq ((div_eq_zero_iff.mp hcov).resolve_right hr2)

/-- Sharpness witness for Proposition 4.2: when `ε = -1` and `r = 1` (`1 + ε * r ^ 2 = 0`),
`betaVec (-1) 1 = 0`, `funkFinsler (-1) 1 = alphaNorm 1`, and `funkFinsler (-1) 1` is Berwald
on `diskE 1`. -/
theorem prop4_2_errata_berwald_at_negOne_one :
    IsAdmissibleRadius (-1) 1 ∧ (1 + (-1 : ℝ) * 1 ^ 2 = 0) ∧ betaVec (-1) 1 = 0 ∧
      funkFinsler (-1) 1 = (fun x ξ ↦ alphaNorm 1 x ξ) ∧
      FinslerGeometry.IsBerwaldMetricOn (funkFinsler (-1) 1) (diskE 1) := by
  have h1r : IsAdmissibleRadius (-1) 1 := by rw [isAdmissibleRadius_iff]; norm_num
  have hbeta : betaVec (-1) 1 = 0 := by ext x i; simp [betaVec_apply]
  have hF : funkFinsler (-1) 1 = fun x ξ ↦ alphaNorm 1 x ξ := by
    ext x ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp [alphaNorm_apply]
    · simp only [funkFinsler_apply, hξ, ↓reduceIte, hbeta, Pi.zero_apply, inner_zero_left,
        zero_div, add_zero, mul_one, alphaNorm_apply]
  refine ⟨h1r, by norm_num, hbeta, hF, ?_⟩
  rw [hF, show (fun x ξ ↦ alphaNorm 1 x ξ) =
      fun x ξ ↦ FinslerGeometry.riemannianNorm (alphaMat 1 x) ξ from funext₂ (alphaNorm_def 1)]
  exact FinslerGeometry.isBerwaldMetricOn_riemannianMetric (isOpen_diskE 1) (contDiffOn_alphaMat 1)
    (fun _ hx ↦ alphaMat_posDef hx)

end Papers.arxiv_2502_16149
end
