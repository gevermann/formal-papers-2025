module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Papers.arxiv_2503_09818.FunctionSpaces

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Spherical Harmonic Completeness and Euclidean Polar Mode Synthesis

Laplace–Beltrami eigenvalues and `L²(volume.toSphere)` completeness of spherical harmonics on
`S^{N-1}`, together with Euclidean polar harmonic calculus and forward mode synthesis into
`WeightedC0Space N p` and `WeightedC1ZeroSpace N p` for `L_t^κ` (`κ = ±p`).

## Main declarations

- `Papers.arxiv_2503_09818.sphereEigenvalue`,
  `Papers.arxiv_2503_09818.le_sphereEigenvalue_of_one_le`,
  `Papers.arxiv_2503_09818.integral_sphericalHarmonic_eq_zero_of_one_le`,
  `Papers.arxiv_2503_09818.exists_eq_const_of_mem_sphericalHarmonicSubmodule_zero`,
  `Papers.arxiv_2503_09818.eq_zero_of_forall_integral_sphericalHarmonic_mul_eq_zero`,
  `Papers.arxiv_2503_09818.exists_eq_const_of_forall_one_le_sphericalHarmonic_ort`.
- `Papers.arxiv_2503_09818.polarHarmonicFun`, `Papers.arxiv_2503_09818.polarHarmonicC0`,
  `Papers.arxiv_2503_09818.polarHarmonicC1`,
  `Papers.arxiv_2503_09818.inner_gradient_polarHarmonicFun_of_ne`,
  `Papers.arxiv_2503_09818.neg_laplacian_polarHarmonicFun_of_ne`,
  `Papers.arxiv_2503_09818.solvesLt_polarHarmonicC1`.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)
private noncomputable abbrev UnitS (N : ℕ) := sphere (0 : Euc N) 1
private noncomputable abbrev sphMeas (N : ℕ) : Measure (UnitS N) :=
  (volume : Measure (Euc N)).toSphere

/-! ### 1. Spherical Harmonic Eigenvalues & Completeness on $S^{N-1}$ -/

/-- The `k`-th Laplace-Beltrami eigenvalue `k * (k + N - 2)` on the unit sphere in `ℝ^N`. -/
noncomputable def sphereEigenvalue (N k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + (N : ℝ) - 2)

/-- Definitional expansion of `sphereEigenvalue`. -/
theorem sphereEigenvalue_def (N k : ℕ) :
    sphereEigenvalue N k = (k : ℝ) * ((k : ℝ) + (N : ℝ) - 2) := by rfl

@[simp, grind =]
theorem sphereEigenvalue_zero (N : ℕ) : sphereEigenvalue N 0 = 0 := by simp [sphereEigenvalue]

@[simp, grind =]
theorem sphereEigenvalue_one (N : ℕ) : sphereEigenvalue N 1 = (N : ℝ) - 1 := by
  simp [sphereEigenvalue]; ring

/-- At degree `k = 2`, `sphereEigenvalue N 2 = 2 * N`. -/
theorem sphereEigenvalue_two (N : ℕ) : sphereEigenvalue N 2 = 2 * (N : ℝ) := by
  simp [sphereEigenvalue]

/-- For `2 ≤ N`, every eigenvalue `sphereEigenvalue N k` is nonnegative. -/
theorem sphereEigenvalue_nonneg {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : 0 ≤ sphereEigenvalue N k := by
  have hN' : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  rw [sphereEigenvalue_def]; exact mul_nonneg (Nat.cast_nonneg k) (by linarith)

/-- For `1 ≤ N` and `1 ≤ k`, `N - 1 ≤ sphereEigenvalue N k`. -/
theorem le_sphereEigenvalue_of_one_le {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (N : ℝ) - 1 ≤ sphereEigenvalue N k := by
  have hN' : (1 : ℝ) ≤ N := mod_cast hN; have hk' : (1 : ℝ) ≤ k := mod_cast hk
  rw [sphereEigenvalue_def]; nlinarith

/-- Spherical harmonics of degree `1 ≤ k` have zero integral over `S^{N-1}`. -/
theorem integral_sphericalHarmonic_eq_zero_of_one_le {N k : ℕ} (hk : 1 ≤ k)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, Y θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0 := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have h1 : (1 : MvPolynomial (Fin N) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ 0 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨MvPolynomial.isHomogeneous_one (Fin N) ℝ, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
  simpa using MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hP h1 (by omega)

/-- Every degree-`0` spherical harmonic on `S^{N-1}` is constant. -/
theorem exists_eq_const_of_mem_sphericalHarmonicSubmodule_zero {N : ℕ}
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) 0) :
    ∃ c : ℝ, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, Y θ = c := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  refine ⟨MvPolynomial.eval 0 P, fun θ ↦ ?_⟩; rw [MvPolynomial.sphereEval_apply]
  simpa using ((MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.eval_smul
    0 (fun i ↦ (θ : Euc N) i)).symm

/-- **Completeness of spherical harmonics on `S^{N-1}`**: a continuous function on the unit sphere
whose `L²(volume.toSphere)` pairing with every spherical harmonic vanishes is identically zero. -/
theorem eq_zero_of_forall_integral_sphericalHarmonic_mul_eq_zero {N : ℕ}
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hg : ∀ (k : ℕ) (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k →
        ∫ θ, g θ * Y θ ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0) : g = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext θ; exact IsEmpty.elim ⟨fun u ↦ by
      simpa [Subsingleton.elim (u : Euc 0) 0] using norm_eq_of_mem_sphere u⟩ θ
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hint (Z : C(UnitS N, ℝ)) : Integrable (fun θ ↦ g θ * Z θ) (sphMeas N) :=
      (g.continuous.mul Z.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    let K : Submodule ℝ C(UnitS N, ℝ) :=
      { carrier := {Z | ∫ θ, g θ * Z θ ∂sphMeas N = 0}
        zero_mem' := by simp
        add_mem' := fun {Z₁ Z₂} h₁ h₂ ↦ by
          change ∫ θ, g θ * (Z₁ θ + Z₂ θ) ∂sphMeas N = 0
          simp_rw [mul_add]; rw [integral_add (hint Z₁) (hint Z₂), h₁, h₂, add_zero]
        smul_mem' := fun c {Z} hZ ↦ by
          change ∫ θ, g θ * (c * Z θ) ∂sphMeas N = 0
          simp_rw [mul_left_comm _ c]; rw [integral_const_mul, hZ, mul_zero] }
    have hK_closed : IsClosed (K : Set C(UnitS N, ℝ)) := by
      refine isClosed_singleton.preimage (LipschitzWith.of_dist_le_mul
        (K := ⟨(sphMeas N).real univ * ‖g‖, mul_nonneg measureReal_nonneg (norm_nonneg g)⟩)
        fun Z₁ Z₂ ↦ ?_).continuous
      rw [Real.dist_eq, ← integral_sub (hint Z₁) (hint Z₂), ← Real.norm_eq_abs]
      calc ‖∫ θ, (g θ * Z₁ θ - g θ * Z₂ θ) ∂sphMeas N‖ ≤ ∫ _θ, (‖g‖ * dist Z₁ Z₂) ∂sphMeas N :=
            norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun θ ↦ by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]; exact mul_le_mul
                (ContinuousMap.norm_coe_le_norm g θ)
                (by simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (Z₁ - Z₂) θ)
                (abs_nonneg _) (norm_nonneg g))
        _ = ((sphMeas N).real univ * ‖g‖) * dist Z₁ Z₂ := by
          rw [integral_const, smul_eq_mul, mul_assoc]
    have hle := Submodule.topologicalClosure_minimal
      (⨆ k : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
      (iSup_le fun k Y hY ↦ hg k Y hY) hK_closed
    rw [MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule] at hle
    have hae : (fun θ ↦ g θ * g θ) =ᵐ[sphMeas N] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun θ ↦ mul_self_nonneg (g θ)) (hint g)).mp
        (hle Submodule.mem_top)
    ext θ; exact mul_self_eq_zero.mp (congrFun
      (((g.continuous.mul g.continuous).ae_eq_iff_eq (sphMeas N) continuous_const).mp hae) θ)

/-- A continuous function orthogonal to all spherical harmonics of degree `1 ≤ k` is constant. -/
theorem exists_eq_const_of_forall_one_le_sphericalHarmonic_ort {N : ℕ}
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hg : ∀ (k : ℕ), 1 ≤ k → ∀ (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k →
        ∫ θ, g θ * Y θ ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0) :
    ∃ c : ℝ, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, g θ = c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun θ ↦ IsEmpty.elim ⟨fun u ↦ by
      simpa [Subsingleton.elim (u : Euc 0) 0] using norm_eq_of_mem_sphere u⟩ θ⟩
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have : Nontrivial (Euc N) := inferInstance
    have : NeZero (sphMeas N) := ⟨(volume : Measure (Euc N)).toSphere_ne_zero⟩
    let c : ℝ := ((sphMeas N).real univ)⁻¹ * ∫ θ, g θ ∂sphMeas N
    let constC : C(UnitS N, ℝ) := ContinuousMap.const _ c
    have hdiff : g - constC = 0 := by
      refine eq_zero_of_forall_integral_sphericalHarmonic_mul_eq_zero fun k Y hY ↦ ?_
      have hsub : ∀ θ, (g - constC) θ * Y θ = g θ * Y θ - c * Y θ := fun θ ↦ by
        change (g θ - c) * Y θ = _; ring
      have hI1 : Integrable (fun θ ↦ g θ * Y θ) (sphMeas N) :=
        (g.continuous.mul Y.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hI2 : Integrable (fun θ ↦ c * Y θ) (sphMeas N) :=
        (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul c
      simp_rw [hsub]; rw [integral_sub hI1 hI2]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨d, hd⟩ := exists_eq_const_of_mem_sphericalHarmonicSubmodule_zero hY
        simp_rw [hd, integral_mul_const, integral_const, smul_eq_mul]; dsimp [c]
        have hμ : (sphMeas N).real univ ≠ 0 := measureReal_univ_ne_zero
        field_simp [hμ]; ring
      · rw [hg k hk Y hY, integral_const_mul, integral_sphericalHarmonic_eq_zero_of_one_le hk hY,
          mul_zero, sub_zero]
    exact ⟨c, fun θ ↦ sub_eq_zero.mp (congrArg (· θ) hdiff)⟩

/-! ### 2. Euclidean Polar Harmonic Calculus & Forward Mode Synthesis -/

/-- Polar synthesis `x ↦ a ‖x‖ * Y (x / ‖x‖)` away from `0` and `0` at the origin. -/
noncomputable def polarHarmonicFun {N : ℕ} (a : ℝ → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if hx : x = 0 then 0
  else a ‖x‖ * Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩

/-- Definitional expansion of `polarHarmonicFun`. -/
theorem polarHarmonicFun_def {N : ℕ} (a : ℝ → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) (x : EuclideanSpace ℝ (Fin N)) :
    polarHarmonicFun a Y x = if hx : x = 0 then 0
      else a ‖x‖ * Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by rfl

@[simp, grind =]
theorem polarHarmonicFun_zero {N : ℕ} (a : ℝ → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) : polarHarmonicFun a Y 0 = 0 := by
  simp [polarHarmonicFun]

/-- Away from the origin, `polarHarmonicFun a Y x = a ‖x‖ * Y ⟨‖x‖⁻¹ • x, _⟩`. -/
theorem polarHarmonicFun_of_ne_zero {N : ℕ} (a : ℝ → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    polarHarmonicFun a Y x =
      a ‖x‖ * Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  simp [polarHarmonicFun, hx]

@[simp, grind =]
theorem polarHarmonicFun_smul_sphere {N : ℕ} (a : ℝ → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    polarHarmonicFun a Y (r • (θ : EuclideanSpace ℝ (Fin N))) = a r * Y θ := by
  have hnorm : ‖r • (θ : Euc N)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]
  rw [polarHarmonicFun_of_ne_zero a Y (norm_ne_zero_iff.mp (by linarith))]
  congr 1; · exact congrArg a hnorm
  · congr 1; ext; simp [hnorm, inv_smul_smul₀ hr.ne']

private lemma contDiff_eval_poly {N : ℕ} (P : MvPolynomial (Fin N) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Euc N ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap P).contDiff

private lemma inner_self_gradient_eval_poly {N k : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous k) (x : Euc N) :
    ⟪x, ∇ (fun y : Euc N ↦ MvPolynomial.eval y P) x⟫_ℝ = (k : ℝ) * MvPolynomial.eval x P := by
  rw [real_inner_comm, inner_gradient_left, MvPolynomial.fderiv_eval_euclidean_apply]
  have heuler := congrArg (MvPolynomial.eval x) hP.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
  simpa only [mul_comm] using heuler

private lemma norm_gradient_eval_poly_bound {N k : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous k) : ∃ C_P ≥ 0, ∀ x : Euc N, x ≠ 0 →
      (‖x‖ ^ k)⁻¹ * ‖∇ (fun y : Euc N ↦ MvPolynomial.eval y P) x‖ ≤ C_P / ‖x‖ := by
  set v : Euc N → ℝ := fun y ↦ MvPolynomial.eval y P
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    have hv : v = fun _ ↦ MvPolynomial.eval 0 P :=
      funext fun y ↦ by dsimp [v]; simpa using (hP.eval_smul 0 (fun i ↦ y i)).symm
    simp [hv, gradient]
  · obtain ⟨C₀, hC₀⟩ := isCompact_sphere (0 : Euc N) 1 |>.exists_bound_of_continuousOn
      ((toDual ℝ (Euc N)).symm.continuous.comp
        ((contDiff_eval_poly (n := 1) P).continuous_fderiv one_ne_zero)).continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    set r := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx; set u := r⁻¹ • x
    have hgrad_eq : r • ∇ v (r • u) = (r ^ k) • ∇ v u := by
      apply ext_inner_right ℝ; intro w
      have hsc : (fun y ↦ v (r • y)) = fun y ↦ r ^ k * v y := funext fun y ↦ by
        simpa [v, show (r • y).ofLp = r • fun i ↦ y i from rfl, smul_eq_mul] using
          hP.eval_smul r (fun i ↦ y i)
      have h1' : HasFDerivAt (fun y ↦ r ^ k * v y)
          ((fderiv ℝ v (r • u)).comp (r • ContinuousLinearMap.id ℝ (Euc N))) u := by
        rw [← hsc]; exact ((contDiff_eval_poly (n := 1) P).differentiable one_ne_zero
          (r • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul r)
      have h2 := ((contDiff_eval_poly (n := 1) P).differentiable one_ne_zero u).hasFDerivAt
        |>.const_mul (r ^ k)
      simpa [inner_smul_left, inner_gradient_left, smul_eq_mul, mul_comm r] using
        congrArg (fun L ↦ L w) (h1'.unique h2)
    have hk1 : r ^ k = r * r ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hgrad_x : ∇ v x = (r ^ (k - 1)) • ∇ v u := smul_right_injective (Euc N) hr.ne'
      (by calc r • ∇ v x = r • ∇ v (r • u) := by rw [smul_inv_smul₀ hr.ne' x]
        _ = (r ^ k) • ∇ v u := hgrad_eq
        _ = r • ((r ^ (k - 1)) • ∇ v u) := by rw [hk1, mul_smul])
    rw [hgrad_x, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
    have hpow : (r ^ k)⁻¹ * (r ^ (k - 1) * ‖∇ v u‖) = ‖∇ v u‖ / r := by
      rw [hk1]; have hr' := hr.ne'; have hp' : r ^ (k - 1) ≠ 0 := pow_ne_zero _ hr'; field_simp
    rw [hpow]; exact div_le_div_of_nonneg_right
      ((hC₀ u (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx))).trans (le_max_left _ _)) hr.le

private lemma polarHarmonicFun_eq_radial_mul_eval_of_ne {N k : ℕ} (a : ℝ → ℝ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous k) {x : Euc N} (hx : x ≠ 0) :
    polarHarmonicFun a (MvPolynomial.sphereEval P) x =
      (a ‖x‖ * (‖x‖ ^ k)⁻¹) * MvPolynomial.eval x P := by
  have hr : ‖x‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hx)
  rw [polarHarmonicFun_of_ne_zero _ _ hx, hP.eval_eq_norm_pow_mul_sphereEval hx]; field_simp [hr]

private lemma radialQuot_derivs (k : ℕ) {a : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {r : ℝ}
    (hrU : r ∈ U) (hr0 : 0 < r) :
    (ContDiffOn ℝ 1 a U → HasDerivAt (fun s ↦ a s * (s ^ k)⁻¹)
      ((deriv a r - (k : ℝ) * a r / r) * (r ^ k)⁻¹) r) ∧
    (ContDiffOn ℝ 2 a U → deriv (deriv (fun s ↦ a s * (s ^ k)⁻¹)) r =
      (deriv (deriv a) r - 2 * (k : ℝ) * deriv a r / r +
        (k : ℝ) * ((k : ℝ) + 1) * a r / r ^ 2) * (r ^ k)⁻¹) := by
  have hzk : ∀ {s : ℝ}, s ≠ 0 → s ^ (-(k : ℤ) - 1) = (s ^ k)⁻¹ / s := fun {s} hs ↦ by
    rw [sub_eq_add_neg, zpow_add₀ hs, zpow_neg, zpow_natCast, zpow_neg_one, div_eq_mul_inv]
  have h1_s : ∀ {s}, s ∈ U → 0 < s → ContDiffOn ℝ 1 a U → HasDerivAt (fun t ↦ a t * (t ^ k)⁻¹)
      ((deriv a s - (k : ℝ) * a s / s) * (s ^ k)⁻¹) s := fun {s} hsU hs0 ha1 ↦ by
    have heqs : ∀ᶠ t in 𝓝 s, a t * (t ^ k)⁻¹ = a t * t ^ (-(k : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs0] with t _; rw [zpow_neg, zpow_natCast]
    have had := ((ha1.contDiffAt (hU.mem_nhds hsU)).differentiableAt one_ne_zero).hasDerivAt
    refine ((had.mul (hasDerivAt_zpow (-(k : ℤ)) s (Or.inl hs0.ne'))).congr_of_eventuallyEq
      heqs).congr_deriv ?_
    rw [zpow_neg, zpow_natCast, hzk hs0.ne', Int.cast_neg, Int.cast_natCast]; ring
  refine ⟨fun ha1 ↦ h1_s hrU hr0 ha1, fun ha2 ↦ ?_⟩; have ha1 := ha2.of_le one_le_two
  have hderiv_ev : deriv (fun s ↦ a s * (s ^ k)⁻¹) =ᶠ[𝓝 r]
      fun s ↦ deriv a s * s ^ (-(k : ℤ)) - (k : ℝ) * (a s * s ^ (-(k : ℤ) - 1)) := by
    filter_upwards [hU.mem_nhds hrU, isOpen_Ioi.mem_nhds hr0] with s hsU hs0
    rw [(h1_s hsU hs0 ha1).deriv, zpow_neg, zpow_natCast, hzk hs0.ne']; ring
  have had := ((ha1.contDiffAt (hU.mem_nhds hrU)).differentiableAt one_ne_zero).hasDerivAt
  have hdad := (((ha2.contDiffAt (hU.mem_nhds hrU)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hp12 : HasDerivAt (fun s ↦ deriv a s * s ^ (-(k : ℤ)) -
      (k : ℝ) * (a s * s ^ (-(k : ℤ) - 1))) _ r :=
    ((hdad.mul (hasDerivAt_zpow (-(k : ℤ)) r (Or.inl hr0.ne'))).sub ((had.mul
      (hasDerivAt_zpow (-(k : ℤ) - 1) r (Or.inl hr0.ne'))).const_mul (k : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hzk2 : r ^ (-(k : ℤ) - 1 - 1) = (r ^ k)⁻¹ / r ^ 2 := by
    rw [sub_sub, show (1 : ℤ) + 1 = 2 by rfl, sub_eq_add_neg, zpow_add₀ hr0.ne', zpow_neg,
      zpow_natCast, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, div_eq_mul_inv]
  rw [hderiv_ev.deriv_eq, hp12.deriv, zpow_neg, zpow_natCast, hzk hr0.ne', hzk2]; push_cast; ring

/-- If `a` is `C^n` on an open set `U ⊆ (0, ∞)` and `Y` is a spherical harmonic, then
`polarHarmonicFun a Y` is `C^n` on `{x | x ≠ 0 ∧ ‖x‖ ∈ U}`. -/
theorem contDiffOn_polarHarmonicFun {N k : ℕ} {n : WithTop ℕ∞} {a : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ n a U)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) :
    ContDiffOn ℝ n (polarHarmonicFun a Y) {x : EuclideanSpace ℝ (Fin N) | x ≠ 0 ∧ ‖x‖ ∈ U} := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have hP_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  have hS : IsOpen {x : Euc N | x ≠ 0 ∧ ‖x‖ ∈ U} :=
    isOpen_compl_singleton.inter (hU.preimage continuous_norm)
  intro x hx
  have hrad := ((ha.contDiffAt (hU.mem_nhds hx.2)).mul
    ((contDiffAt_id.pow k).inv (pow_ne_zero k (norm_pos_iff.mpr hx.1).ne'))).comp x
      (contDiffAt_norm ℝ hx.1)
  refine ((hrad.mul (contDiff_eval_poly P).contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hS.mem_nhds hx] with y hy using
    polarHarmonicFun_eq_radial_mul_eval_of_ne a hP_hom hy.1

private lemma continuousOn_polarHarmonicFun {N : ℕ} {a : ℝ → ℝ} (Y : C(UnitS N, ℝ))
    {S : Set (Euc N)} (hS0 : ∀ x ∈ S, x ≠ 0) (ha : ContinuousOn a (norm '' S)) :
    ContinuousOn (polarHarmonicFun a Y) S := by
  have ha_comp : ContinuousOn (fun x : Euc N ↦ a ‖x‖) S :=
    ha.comp continuous_norm.continuousOn fun x hx ↦ mem_image_of_mem norm hx
  let g : Euc N → ℝ := fun x ↦
    if hx : x = 0 then 0 else Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  have hdirS : Continuous (fun x : S ↦ ‖(x : Euc N)‖⁻¹ • (x : Euc N)) :=
    (continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hS0 x x.2)).smul
      continuous_subtype_val
  have hg_cont : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp := Y.continuous.comp (hdirS.subtype_mk fun x ↦
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hS0 x x.2)))
    have heq : S.domRestrict g = fun x : S ↦ Y ⟨‖(x : Euc N)‖⁻¹ • (x : Euc N),
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hS0 x x.2))⟩ := by
      ext x; simp [g, domRestrict_apply, hS0 x x.2]
    rwa [heq]
  exact (ha_comp.mul hg_cont).congr fun x hx ↦ by
    simp [polarHarmonicFun_of_ne_zero a Y (hS0 x hx), g, hS0 x hx]

private lemma gradient_polarHarmonicFun_eq {N k : ℕ} {a : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ 1 a U) {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous k)
    {x : Euc N} (hx : x ≠ 0) (hxU : ‖x‖ ∈ U) :
    ∇ (polarHarmonicFun a (MvPolynomial.sphereEval P)) x =
      (((deriv a ‖x‖ - (k : ℝ) * a ‖x‖ / ‖x‖) * MvPolynomial.sphereEval P
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ / ‖x‖) • x) +
      ((a ‖x‖ * (‖x‖ ^ k)⁻¹) • ∇ (fun y : Euc N ↦ MvPolynomial.eval y P) x) := by
  set g : ℝ → ℝ := fun s ↦ a s * (s ^ k)⁻¹; set v : Euc N → ℝ := fun y ↦ MvPolynomial.eval y P
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hg_d := (radialQuot_derivs k hU hxU hr).1 ha
  have hu_grad : HasGradientAt (fun y : Euc N ↦ g ‖y‖) ((deriv g ‖x‖ / ‖x‖) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hg_d.differentiableAt.hasDerivAt.comp_hasFDerivAt x
      (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_
    ext w; simp [smul_eq_mul, div_eq_mul_inv]; ring
  have hv_grad := ((contDiff_eval_poly (n := 1) P).differentiable one_ne_zero x).hasGradientAt
  have hev : polarHarmonicFun a (MvPolynomial.sphereEval P) =ᶠ[𝓝 x] fun y ↦ g ‖y‖ * v y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using
      polarHarmonicFun_eq_radial_mul_eval_of_ne a hP hy
  have hmul_grad : ∇ (fun y ↦ g ‖y‖ * v y) x = v x • ((deriv g ‖x‖ / ‖x‖) • x) + g ‖x‖ • ∇ v x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((hu_grad.hasFDerivAt.mul hv_grad.hasFDerivAt).congr_fderiv ?_)).gradient
    ext w; simp only [toDual_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      add_apply, smul_apply, smul_eq_mul]; ring
  rw [hev.gradient_eq, hmul_grad, hg_d.deriv, show v x = ‖x‖ ^ k * MvPolynomial.sphereEval P
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ from
        hP.eval_eq_norm_pow_mul_sphereEval hx, smul_smul]
  congr 1; have hpk : ‖x‖ ^ k ≠ 0 := pow_ne_zero k hr.ne'; congr 1; field_simp [hpk]

/-- Euler radial gradient identity for `polarHarmonicFun a Y` away from the origin:
`⟪x, ∇ (polarHarmonicFun a Y) x⟫_ℝ = ‖x‖ * deriv a ‖x‖ * Y (x / ‖x‖)`. -/
theorem inner_gradient_polarHarmonicFun_of_ne {N k : ℕ} {a : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) (hxU : ‖x‖ ∈ U) :
    ⟪x, ∇ (polarHarmonicFun a Y) x⟫_ℝ = ‖x‖ * deriv a ‖x‖ *
      Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have hP_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  rw [gradient_polarHarmonicFun_eq hU ha hP_hom hx hxU, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, inner_self_gradient_eval_poly hP_hom x,
    hP_hom.eval_eq_norm_pow_mul_sphereEval hx]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; have hpk : ‖x‖ ^ k ≠ 0 := pow_ne_zero k hr
  field_simp [hr, hpk]; ring

/-- Euclidean polar Laplacian formula for `polarHarmonicFun a Y` away from the origin:
`-Δ (polarHarmonicFun a Y) x = (-a''(r) - (N - 1) * a'(r) / r + λ_k * a(r) / r ^ 2) * Y (x / r)`. -/
theorem neg_laplacian_polarHarmonicFun_of_ne {N k : ℕ} {a : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ 2 a U) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) (hxU : ‖x‖ ∈ U) :
    -Δ (polarHarmonicFun a Y) x = (-deriv (deriv a) ‖x‖ - ((N : ℝ) - 1) * deriv a ‖x‖ / ‖x‖ +
      sphereEigenvalue N k * a ‖x‖ / ‖x‖ ^ 2) *
      Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have hP_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  set g : ℝ → ℝ := fun s ↦ a s * (s ^ k)⁻¹; set v : Euc N → ℝ := fun y ↦ MvPolynomial.eval y P
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg_c2 : ContDiffAt ℝ 2 g ‖x‖ :=
    (ha.contDiffAt (hU.mem_nhds hxU)).mul ((contDiffAt_id.pow k).inv (pow_ne_zero k hr.ne'))
  have hu_c2 : ContDiffAt ℝ 2 (fun y : Euc N ↦ g ‖y‖) x := hg_c2.comp x (contDiffAt_norm ℝ hx)
  have hv_c2 : ContDiffAt ℝ 2 v x := (contDiff_eval_poly (n := 2) P).contDiffAt
  have hev : polarHarmonicFun a (MvPolynomial.sphereEval P) =ᶠ[𝓝 x] fun y ↦ g ‖y‖ * v y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using
      polarHarmonicFun_eq_radial_mul_eval_of_ne a hP_hom hy
  have hu_grad : ∇ (fun y : Euc N ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((((hg_c2.of_le one_le_two).differentiableAt
      one_ne_zero).hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv
      ?_)).gradient
    ext w; simp [smul_eq_mul, div_eq_mul_inv]; ring
  have hΔv : Δ v x = 0 := by
    have hΔ := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).2; simp [v, hΔ]
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hu_c2.laplacian_fun_mul hv_c2, hΔv]; dsimp only [g, v]
  rw [hu_grad, inner_smul_left, RCLike.conj_to_real, inner_self_gradient_eval_poly hP_hom x,
    hg_c2.laplacian_comp_norm hx, finrank_euclideanSpace_fin,
    ((radialQuot_derivs k hU hxU hr).1 (ha.of_le one_le_two)).deriv,
    (radialQuot_derivs k hU hxU hr).2 ha, hP_hom.eval_eq_norm_pow_mul_sphereEval hx,
    sphereEigenvalue_def]
  have hr' := hr.ne'; have hpk : ‖x‖ ^ k ≠ 0 := pow_ne_zero k hr'; field_simp [hr', hpk]; ring

section PolarModeSpaces
variable {N k : ℕ} {p M Mb : ℝ}

section PolarC0
variable (b : ℝ → ℝ) (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ))
  (hb_cont : ContinuousOn b (Ioo 0 1)) (hMb : 0 ≤ Mb)
  (hb_bdd : ∀ r ∈ Ioo 0 1, r ^ (sigmaParam p + 2) * |b r| ≤ Mb)

/-- Construct an element of `WeightedC0Space N p` from a radial profile `b` on `(0, 1)` and
continuous angular mode `Y` on `S^{N-1}`. -/
noncomputable def polarHarmonicC0 : WeightedC0Space N p :=
  WeightedC0Space.ofContinuousOn (polarHarmonicFun b Y)
    (continuousOn_polarHarmonicFun Y (fun _ hx ↦ (mem_puncturedBall_iff.mp hx).2) (hb_cont.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2, (mem_puncturedBall_iff.mp hx).1⟩)))
    (mul_nonneg (norm_nonneg Y) hMb) fun x hx ↦ by
      obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
      rw [polarHarmonicFun_of_ne_zero b Y hx0, abs_mul]
      calc ‖x‖ ^ (sigmaParam p + 2) * (|b ‖x‖| * |Y _|)
          = |Y _| * (‖x‖ ^ (sigmaParam p + 2) * |b ‖x‖|) := by ring
        _ ≤ ‖Y‖ * Mb := mul_le_mul (ContinuousMap.norm_coe_le_norm Y _)
            (hb_bdd ‖x‖ ⟨norm_pos_iff.mpr hx0, hx1⟩)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)) (norm_nonneg Y)

/-- Definitional expansion of `polarHarmonicC0`. -/
theorem polarHarmonicC0_def :
    ((polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd : WeightedC0Space N p) :
      EuclideanSpace ℝ (Fin N) → ℝ) = (puncturedBall N 1).indicator (polarHarmonicFun b Y) :=
  WeightedC0Space.ofContinuousOn_def (p := p) (polarHarmonicFun b Y) _ _ _

@[simp, grind =]
theorem polarHarmonicC0_apply_of_mem_puncturedBall
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd x = polarHarmonicFun b Y x :=
  WeightedC0Space.ofContinuousOn_apply_of_mem (polarHarmonicFun b Y) _ _ _ hx

/-- Norm bound `‖polarHarmonicC0 b Y ...‖ ≤ ‖Y‖ * Mb`. -/
theorem norm_polarHarmonicC0_le :
    ‖polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd‖ ≤ ‖Y‖ * Mb :=
  WeightedC0Space.norm_ofContinuousOn_le (polarHarmonicFun b Y) _ _ _

end PolarC0

/-- Any `polarHarmonicC0` mode of degree `1 ≤ k` belongs to `zeroMeanC0Subspace N p`. -/
theorem polarHarmonicC0_mem_zeroMeanC0Subspace (hk : 1 ≤ k) (b : ℝ → ℝ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    (hb_cont : ContinuousOn b (Ioo 0 1)) (hMb : 0 ≤ Mb)
    (hb_bdd : ∀ r ∈ Ioo 0 1, r ^ (sigmaParam p + 2) * |b r| ≤ Mb) :
    polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd ∈ zeroMeanC0Subspace N p := by
  rw [mem_zeroMeanC0Subspace_iff, hasZeroSphericalMeanOn_def]; intro r hr0 hr1
  have hr_lt := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    (by simpa [ENNReal.ofReal_one] using hr1)
  have heq : ∀ θ : UnitS N, polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd (r • (θ : Euc N)) =
      b r * Y θ := fun θ ↦ by
    have hnorm : ‖r • (θ : Euc N)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
    rw [polarHarmonicC0_apply_of_mem_puncturedBall _ _ _ _ _
        (mem_puncturedBall_iff.mpr ⟨hnorm.trans_lt hr_lt, norm_ne_zero_iff.mp (by linarith)⟩),
      polarHarmonicFun_smul_sphere b Y hr0 θ]
  simp_rw [heq, integral_const_mul, integral_sphericalHarmonic_eq_zero_of_one_le hk hY, mul_zero]

private lemma exists_polarHarmonic_weighted_bound (k : ℕ) {p M : ℝ} (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ 1 a (Ioo 0 1)) {Y : C(UnitS N, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) (hM : 0 ≤ M)
    (ha_bdd : ∀ r ∈ Ioo 0 1, r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ M) :
    ∃ C ≥ 0, ∀ x ∈ puncturedBall N 1, ‖x‖ ^ sigmaParam p * |polarHarmonicFun a Y x| +
      ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (polarHarmonicFun a Y) x‖ ≤ C := by
  obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have hP_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  obtain ⟨C_P, hCP0, hCP⟩ := norm_gradient_eval_poly_bound hP_hom
  set Ys := MvPolynomial.sphereEval P
  refine ⟨((2 + (k : ℝ)) * ‖Ys‖ + C_P) * M,
    mul_nonneg (add_nonneg (mul_nonneg (by positivity) (norm_nonneg Ys)) hCP0) hM, fun x hx ↦ ?_⟩
  obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
  set r := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx0
  have hM_bound := ha_bdd r ⟨hr0, hx1⟩
  have h01 : 0 ≤ r ^ sigmaParam p * |a r| := mul_nonneg (Real.rpow_nonneg hr0.le _) (abs_nonneg _)
  have h02 : 0 ≤ r ^ (sigmaParam p + 1) * |deriv a r| :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) (abs_nonneg _)
  have h_val_r : r ^ sigmaParam p * |a r| ≤ M := by linarith
  have h_der_r : r ^ (sigmaParam p + 1) * |deriv a r| ≤ M := by linarith
  set u : UnitS N := ⟨r⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  have hYs_u : |Ys u| ≤ ‖Ys‖ := ContinuousMap.norm_coe_le_norm Ys u
  have hval : r ^ sigmaParam p * |polarHarmonicFun a Ys x| ≤ ‖Ys‖ * M := by
    rw [polarHarmonicFun_of_ne_zero a Ys hx0, abs_mul]
    calc r ^ sigmaParam p * (|a r| * |Ys u|) = |Ys u| * (r ^ sigmaParam p * |a r|) := by ring
      _ ≤ ‖Ys‖ * M := mul_le_mul hYs_u h_val_r h01 (norm_nonneg Ys)
  have hgrad : r ^ (sigmaParam p + 1) * ‖∇ (polarHarmonicFun a Ys) x‖ ≤
      ((1 + (k : ℝ)) * ‖Ys‖ + C_P) * M := by
    rw [gradient_polarHarmonicFun_eq isOpen_Ioo ha hP_hom hx0 ⟨hr0, hx1⟩]
    have h1 : ‖((deriv a r - (k : ℝ) * a r / r) * Ys u / r) • x‖ ≤
        (|deriv a r| + (k : ℝ) * |a r| / r) * ‖Ys‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr0, div_mul_cancel₀ _ hr0.ne']
      refine mul_le_mul ((abs_sub _ _).trans_eq ?_) hYs_u (abs_nonneg _) (by positivity)
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), abs_of_pos hr0,
        mul_div_assoc]
    have h2 : ‖(a r * (r ^ k)⁻¹) • ∇ (fun y : Euc N ↦ MvPolynomial.eval y P) x‖ ≤
        |a r| * (C_P / r) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le _)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCP x hx0) (abs_nonneg _)
    calc r ^ (sigmaParam p + 1) * ‖_‖
        ≤ r ^ (sigmaParam p + 1) *
            ((|deriv a r| + (k : ℝ) * |a r| / r) * ‖Ys‖ + |a r| * (C_P / r)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
            (Real.rpow_nonneg hr0.le _)
      _ = (r ^ (sigmaParam p + 1) * |deriv a r| + (k : ℝ) * (r ^ sigmaParam p * |a r|)) * ‖Ys‖ +
            C_P * (r ^ sigmaParam p * |a r|) := by
          rw [Real.rpow_add_one hr0.ne']; field_simp [hr0.ne']
      _ ≤ (M + (k : ℝ) * M) * ‖Ys‖ + C_P * M := by gcongr
      _ = ((1 + (k : ℝ)) * ‖Ys‖ + C_P) * M := by ring
  linarith

section PolarC1
variable (a : ℝ → ℝ) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
  (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
  (ha_cd : ContDiffOn ℝ 1 a (Ioo 0 1)) (ha_cont : ContinuousOn a (Ioc 0 1)) (ha1 : a 1 = 0)
  (hM : 0 ≤ M)
  (ha_bdd : ∀ r ∈ Ioo 0 1, r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ M)

/-- Construct an element of `WeightedC1ZeroSpace N p` from a radial profile `a` on `(0, 1]`
vanishing at `1` and a spherical harmonic `Y` of degree `k`. -/
noncomputable def polarHarmonicC1 : WeightedC1ZeroSpace N p :=
  let hspec := Classical.choose_spec (exists_polarHarmonic_weighted_bound k a ha_cd hY hM ha_bdd)
  WeightedC1ZeroSpace.ofBoundaryZero (polarHarmonicFun a Y)
    ((contDiffOn_polarHarmonicFun isOpen_Ioo ha_cd hY).mono fun x hx ↦
      ⟨(mem_puncturedBall_iff.mp hx).2, norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2,
        (mem_puncturedBall_iff.mp hx).1⟩)
    (continuousOn_polarHarmonicFun Y (fun _ hx ↦ (mem_puncturedClosedBall_iff.mp hx).2)
      (ha_cont.mono (by rintro _ ⟨x, hx, rfl⟩; exact
        ⟨norm_pos_iff.mpr (mem_puncturedClosedBall_iff.mp hx).2,
          (mem_puncturedClosedBall_iff.mp hx).1⟩)))
    (fun x hx ↦ by
      have hx1 : ‖x‖ = 1 := by simpa using hx
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [polarHarmonicFun_of_ne_zero a Y hx0]; simp [hx1, ha1])
    hspec.1 hspec.2

/-- Definitional expansion of `polarHarmonicC1`. -/
theorem polarHarmonicC1_def :
    ((polarHarmonicC1 (p := p) a hY ha_cd ha_cont ha1 hM ha_bdd : WeightedC1ZeroSpace N p) :
      EuclideanSpace ℝ (Fin N) → ℝ) = (puncturedBall N 1).indicator (polarHarmonicFun a Y) :=
  WeightedC1ZeroSpace.ofBoundaryZero_def (p := p) (polarHarmonicFun a Y) _ _ _ _ _

@[simp, grind =]
theorem polarHarmonicC1_apply_of_mem_puncturedBall
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    polarHarmonicC1 (p := p) a hY ha_cd ha_cont ha1 hM ha_bdd x = polarHarmonicFun a Y x :=
  WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedBall _ _ _ _ _ _ hx

private theorem polarHarmonicC1_apply_of_mem_puncturedClosedBall
    {x : Euc N} (hx : x ∈ puncturedClosedBall N 1) :
    polarHarmonicC1 (p := p) a hY ha_cd ha_cont ha1 hM ha_bdd x = polarHarmonicFun a Y x :=
  WeightedC1ZeroSpace.ofBoundaryZero_apply_of_mem_puncturedClosedBall _ _ _ _ _ _ hx

end PolarC1

/-- Any `polarHarmonicC1` mode of degree `1 ≤ k` belongs to `zeroMeanC1Subspace N p`. -/
theorem polarHarmonicC1_mem_zeroMeanC1Subspace (hk : 1 ≤ k) (a : ℝ → ℝ)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    (ha_cd : ContDiffOn ℝ 1 a (Ioo 0 1)) (ha_cont : ContinuousOn a (Ioc 0 1)) (ha1 : a 1 = 0)
    (hM : 0 ≤ M)
    (ha_bdd : ∀ r ∈ Ioo 0 1, r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ M) :
    polarHarmonicC1 (p := p) a hY ha_cd ha_cont ha1 hM ha_bdd ∈ zeroMeanC1Subspace N p := by
  rw [mem_zeroMeanC1Subspace_iff]; intro r hr
  have heq : ∀ θ : UnitS N, polarHarmonicC1 (p := p) a hY ha_cd ha_cont ha1 hM ha_bdd
      (r • (θ : Euc N)) = a r * Y θ := fun θ ↦ by
    have hnorm : ‖r • (θ : Euc N)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
    rw [polarHarmonicC1_apply_of_mem_puncturedClosedBall a hY ha_cd ha_cont ha1 hM ha_bdd
        (mem_puncturedClosedBall_iff.mpr ⟨hnorm.trans_le hr.2,
          norm_ne_zero_iff.mp (by linarith [hr.1])⟩),
      polarHarmonicFun_smul_sphere a Y hr.1 θ]
  simp_rw [heq, integral_const_mul, integral_sphericalHarmonic_eq_zero_of_one_le hk hY, mul_zero]

/-- If `a` solves the `k`-th radial mode ODE on `(0, 1)` with `a 1 = 0`, then `polarHarmonicC1 a Y`
solves `L_t^κ φ = f` weakly on `B_1 \ {0}` with right-hand side `polarHarmonicC0 b Y`. -/
theorem solvesLt_polarHarmonicC1 {t κ : ℝ} (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (ht : 0 ≤ t) {a b : ℝ → ℝ} {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    (ha_cd : ContDiffOn ℝ 2 a (Ioo 0 1)) (ha_cont : ContinuousOn a (Ioc 0 1)) (ha1 : a 1 = 0)
    (hb_cont : ContinuousOn b (Ioo 0 1)) (hM : 0 ≤ M)
    (ha_bdd : ∀ r ∈ Ioo 0 1, r ^ sigmaParam p * |a r| + r ^ (sigmaParam p + 1) * |deriv a r| ≤ M)
    (hMb : 0 ≤ Mb) (hb_bdd : ∀ r ∈ Ioo 0 1, r ^ (sigmaParam p + 2) * |b r| ≤ Mb)
    (hode : ∀ r ∈ Ioo 0 1, -deriv (deriv a) r - ((N : ℝ) - 1) * deriv a r / r +
      sphereEigenvalue N k * a r / r ^ 2 +
      κ * deriv a r / (betaParam N p * r + t * r ^ xiParam N p) = b r) :
    solvesLt N p t κ (polarHarmonicC1 (p := p) a hY (ha_cd.of_le one_le_two) ha_cont ha1 hM ha_bdd)
      (polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd) := by
  let φ := polarHarmonicC1 (p := p) a hY (ha_cd.of_le one_le_two) ha_cont ha1 hM ha_bdd
  let f := polarHarmonicC0 (p := p) b Y hb_cont hMb hb_bdd
  have hφ_eq : Set.EqOn (φ : Euc N → ℝ) (polarHarmonicFun a Y) (puncturedBallOpens N 1) :=
    fun x hx ↦ polarHarmonicC1_apply_of_mem_puncturedBall a hY _ ha_cont ha1 hM ha_bdd
      (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))
  have hf_eq : Set.EqOn (f : Euc N → ℝ) (polarHarmonicFun b Y) (puncturedBallOpens N 1) :=
    fun x hx ↦ polarHarmonicC0_apply_of_mem_puncturedBall b Y hb_cont hMb hb_bdd
      (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx))
  have hφ_c2 : ContDiffOn ℝ 2 (φ : Euc N → ℝ) (puncturedBallOpens N 1) :=
    ((contDiffOn_polarHarmonicFun isOpen_Ioo ha_cd hY).mono fun x hx ↦
      ⟨(mem_puncturedBallOpens_iff.mp hx).2, norm_pos_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2,
        (mem_puncturedBallOpens_iff.mp hx).1⟩).congr hφ_eq
  have hgrad_cont : ContinuousOn (∇ (φ : Euc N → ℝ)) (puncturedBallOpens N 1) :=
    (toDual ℝ (Euc N)).symm.continuous.comp_continuousOn ((hφ_c2.of_le
      one_le_two).continuousOn_fderiv_of_isOpen (puncturedBallOpens N 1).isOpen le_rfl)
  have hβ := betaParam_pos hN hp_lo
  have hden_ne : ∀ x ∈ (puncturedBallOpens N 1 : Set (Euc N)),
      t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p ≠ 0 := fun x hx ↦ by
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2
    have h1 : 0 ≤ t * ‖x‖ ^ (xiParam N p - 1) := mul_nonneg ht (Real.rpow_nonneg hr.le _)
    linarith
  have hg_cont : ContinuousOn (fun x ↦ f x - (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
      (⟪x, ∇ (φ : Euc N → ℝ) x⟫_ℝ / ‖x‖ ^ 2)) (puncturedBallOpens N 1) :=
    (f.continuousOn_puncturedBall.mono fun _ hx ↦
      mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx)).sub
      ((continuousOn_const.div ((continuousOn_const.mul (continuous_norm.continuousOn.rpow_const
        fun x hx ↦ Or.inl (norm_pos_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2).ne')).add
        continuousOn_const) hden_ne).mul ((continuousOn_id.inner hgrad_cont).div
        ((continuous_norm.pow 2).continuousOn) fun x hx ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2)))
  rw [solvesLt_def, solvesNegLaplacianOn_iff_classical hφ_c2 hg_cont]; intro x hx
  obtain ⟨hx1, hx0⟩ := mem_puncturedBallOpens_iff.mp hx; have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hev := hφ_eq.eventuallyEq_of_mem ((puncturedBallOpens N 1).isOpen.mem_nhds hx)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hev.gradient_eq,
    neg_laplacian_polarHarmonicFun_of_ne isOpen_Ioo ha_cd hY hx0 ⟨hr, hx1⟩,
    inner_gradient_polarHarmonicFun_of_ne isOpen_Ioo (ha_cd.of_le one_le_two) hY hx0 ⟨hr, hx1⟩,
    hf_eq hx, polarHarmonicFun_of_ne_zero b Y hx0]
  have hr_xi : ‖x‖ ^ xiParam N p = ‖x‖ * ‖x‖ ^ (xiParam N p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hden1 := hden_ne x hx
  set Yval := Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
  have hr' : ‖x‖ ≠ 0 := hr.ne'
  rw [show (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (‖x‖ * deriv a ‖x‖ * Yval / ‖x‖ ^ 2) =
      (κ * deriv a ‖x‖ / (betaParam N p * ‖x‖ + t * ‖x‖ ^ xiParam N p)) * Yval from by
        rw [hr_xi]; field_simp [hr', hden1]; ring]
  rw [← hode ‖x‖ ⟨hr, hx1⟩]; ring

end PolarModeSpaces


end Papers.arxiv_2503_09818
