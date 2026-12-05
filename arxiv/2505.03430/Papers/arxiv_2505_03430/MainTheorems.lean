module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim, Habin Yim, "Exact solutions
   of fluid equations on a sphere", arXiv:2505.03430, https://arxiv.org/abs/2505.03430v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sun-Chul Kim and Habin Yim,
"Exact solutions of fluid equations on a sphere", arXiv:2505.03430 (v1),
https://arxiv.org/abs/2505.03430v1. Original paper copyright (c) 2025 Sun-Chul Kim and Habin Yim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_03430/README.md.
-/

public import Papers.arxiv_2505_03430.ConformalRigidity
public import Papers.arxiv_2505_03430.HarmonicConjugate
public import Papers.arxiv_2505_03430.Setup
public import Papers.arxiv_2505_03430.ZonalBasicSolution

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville

/-!
# Classification of Simultaneous Euler and Navier–Stokes Flows on the Sphere (`Section 3`)

This module formalizes the main classification theorems of Sun-Chul Kim and Habin Yim,
*Exact solutions of fluid equations on a sphere* (`arXiv:2505.03430v1`), Section 3:
every non-trivial stationary solution `(ψ, ω)` of the Euler and Navier–Stokes vorticity-stream
equations on the unit `2`-sphere satisfying a functional relation `ψ = F(ω)` (`Theorem 1`) or
`ω = G(ψ)` (`Theorem 2`), together with the Gauss zero-total-vorticity constraint and global
pole regularity, is necessarily a zonal basic flow
`ω(θ, φ) = K₁ log(tan(θ / 2))`, `ψ(θ, φ) = basicStreamfunction K₁ θ + C`, and
`u(θ, φ) = (-K₁ * basicAzimuthalSpeed θ) e_φ`.

## Main declarations

* `Papers.arxiv_2505_03430.eq_const_of_harmonicOnNhd_univ_of_bounded`: Liouville rigidity for
  bounded global harmonic functions on `ℂ` via holomorphic exponential lifting.
* `Papers.arxiv_2505_03430.eq_add_const_of_colatLaplacian_eq`: uniqueness up to an additive
  constant for bounded `C²` solutions of the spherical Poisson equation on `(0, π) × ℝ`.
* `Papers.arxiv_2505_03430.exists_zonalVorticity_of_streamfunction_eq_comp_vorticity`,
  `Papers.arxiv_2505_03430.exists_basicSolution_of_streamfunction_eq_comp_vorticity`:
  Section 3, Theorem 1 (`ψ = F(ω)`), proving first `ω(θ, φ) = K₁ log(tan(θ / 2)) + K₂` via
  conformal Mercator rigidity and then `K₂ = 0`, `ψ(θ, φ) = basicStreamfunction K₁ θ + C`, and
  `streamVelocity 1 ψ θ φ = (-K₁ * basicAzimuthalSpeed θ) • colatUnitPhi φ` under the Gauss
  constraint.
* `Papers.arxiv_2505_03430.exists_zonalVorticity_of_vorticity_eq_comp_streamfunction`,
  `Papers.arxiv_2505_03430.exists_basicSolution_of_vorticity_eq_comp_streamfunction`:
  Section 3, Theorem 2 (`ω = G(ψ)`), reducing locally via the inverse function theorem to
  conformal Mercator rigidity and obtaining the same unique zonal basic flow family.
* `Papers.arxiv_2505_03430.conformal_log_laplacian_rhs_ne_sin_sq`: disproof of the Section 3
  display equation (`main.tex` line 307) writing `sin² θ` instead of the constant `2` for
  `(Φ' / Φ)' * Φ`.

## Source correspondence

* `main.tex` (`arXiv:2505.03430v1`), Section 3, lines 217–325:
  - Theorem 1 (`ψ = F(ω)`): `exists_zonalVorticity_of_streamfunction_eq_comp_vorticity`,
    `exists_basicSolution_of_streamfunction_eq_comp_vorticity`.
  - Theorem 2 (`ω = G(ψ)`): `exists_zonalVorticity_of_vorticity_eq_comp_streamfunction`,
    `exists_basicSolution_of_vorticity_eq_comp_streamfunction`.

## Formalization Notes

* In Section 3 (`main.tex` line 307, `arXiv:2505.03430v1`), the conformal identity obtained by
  applying `Δ_{ℂ}` to `log ‖W'‖²` is written with right-hand side `sin² θ`; as established in
  `ConformalRigidity.lean` and `conformal_log_laplacian_rhs_ne_sin_sq`, the exact right-hand
  side is the constant `2` (`2 ≠ sin²(π / 6) = 1 / 4`).
-/

@[expose] public section

open Complex Filter Geometry.Sphere InnerProductSpace MeasureTheory Metric Set
open scoped Laplacian Topology

namespace Papers.arxiv_2505_03430

/-! ### Liouville Uniqueness for Bounded Global Harmonic Functions and Spherical Poisson -/

/-- Any globally harmonic function `h : ℂ → ℝ` bounded on `ℂ` is constant, proved by lifting `h`
to an entire function `H` with `(H z).re = h z` and applying Liouville's theorem to `exp ∘ H`. -/
theorem eq_const_of_harmonicOnNhd_univ_of_bounded {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h univ) (hb : ∃ M : ℝ, ∀ z : ℂ, |h z| ≤ M) (z : ℂ) :
    h z = h 0 := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨H, hH_diff, hH_re⟩ := exists_differentiable_re_eq_of_harmonicOnNhd_univ hh
  let E : ℂ → ℂ := fun w ↦ Complex.exp (H w)
  have hE_diff : Differentiable ℂ E := Complex.differentiable_exp.comp hH_diff
  have hE_bdd : Bornology.IsBounded (range E) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.exp M, ?_⟩
    rintro _ ⟨w, rfl⟩
    dsimp [E]
    rw [Complex.norm_exp, hH_re w]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self (h w)) (hM w))
  have hE_eq : E z = E 0 := hE_diff.apply_eq_apply_of_bounded hE_bdd z 0
  have hnorm_eq : ‖E z‖ = ‖E 0‖ := congr_arg norm hE_eq
  dsimp [E] at hnorm_eq
  rw [Complex.norm_exp, Complex.norm_exp, hH_re z, hH_re 0] at hnorm_eq
  exact Real.exp_injective hnorm_eq

/-- Two `C²` functions on `(0, π) × ℝ` with equal spherical Laplace–Beltrami operator and bounded
difference differ by a global constant on `(0, π) × ℝ`. -/
theorem eq_add_const_of_colatLaplacian_eq {ψ₁ ψ₂ : ℝ → ℝ → ℝ}
    (hψ₁ : ContDiffOn ℝ 2 (Function.uncurry ψ₁) (Ioo 0 Real.pi ×ˢ univ))
    (hψ₂ : ContDiffOn ℝ 2 (Function.uncurry ψ₂) (Ioo 0 Real.pi ×ˢ univ))
    (hlap : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, colatLaplacian ψ₁ θ φ = colatLaplacian ψ₂ θ φ)
    (hb : ∃ M : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, |ψ₁ θ φ - ψ₂ θ φ| ≤ M) :
    ∃ C : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ₁ θ φ = ψ₂ θ φ + C := by
  let d : ℝ → ℝ → ℝ := fun θ φ ↦ ψ₁ θ φ - ψ₂ θ φ
  have hd_c2 : ContDiffOn ℝ 2 (Function.uncurry d) (Ioo 0 Real.pi ×ˢ univ) :=
    hψ₁.sub hψ₂
  have hd_harm : HarmonicOnNhd (mercatorPullback d) univ := by
    rw [harmonicOnNhd_univ_mercatorPullback_iff hd_c2]
    intro θ hθ φ
    have hopen : IsOpen (Ioo (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have h1 : ContDiffAt ℝ 2 (Function.uncurry ψ₁) (θ, φ) :=
      hψ₁.contDiffAt (hopen.mem_nhds ⟨hθ, trivial⟩)
    have h2 : ContDiffAt ℝ 2 (Function.uncurry ψ₂) (θ, φ) :=
      hψ₂.contDiffAt (hopen.mem_nhds ⟨hθ, trivial⟩)
    have h1_θ : ContDiffAt ℝ 2 (fun θ' ↦ ψ₁ θ' φ) θ :=
      h1.comp θ (contDiffAt_id.prodMk contDiffAt_const)
    have h2_θ : ContDiffAt ℝ 2 (fun θ' ↦ ψ₂ θ' φ) θ :=
      h2.comp θ (contDiffAt_id.prodMk contDiffAt_const)
    have h1_φ : ContDiffAt ℝ 2 (fun φ' ↦ ψ₁ θ φ') φ :=
      h1.comp φ (contDiffAt_const.prodMk contDiffAt_id)
    have h2_φ : ContDiffAt ℝ 2 (fun φ' ↦ ψ₂ θ φ') φ :=
      h2.comp φ (contDiffAt_const.prodMk contDiffAt_id)
    have hθ_eq : deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ d s φ) θ') θ =
        deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ ψ₁ s φ) θ') θ -
          deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ ψ₂ s φ) θ') θ := by
      have hev : (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ d s φ) θ') =ᶠ[𝓝 θ]
          fun θ' ↦ Real.sin θ' * deriv (fun s ↦ ψ₁ s φ) θ' -
            Real.sin θ' * deriv (fun s ↦ ψ₂ s φ) θ' := by
        filter_upwards [(h1_θ.eventually (by simp)).and (h2_θ.eventually (by simp))] with θ' h'
        have hd1 : DifferentiableAt ℝ (fun s ↦ ψ₁ s φ) θ' := h'.1.differentiableAt two_ne_zero
        have hd2 : DifferentiableAt ℝ (fun s ↦ ψ₂ s φ) θ' := h'.2.differentiableAt two_ne_zero
        have hdsub : deriv (fun s ↦ d s φ) θ' =
            deriv (fun s ↦ ψ₁ s φ) θ' - deriv (fun s ↦ ψ₂ s φ) θ' :=
          (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
        rw [hdsub]
        ring
      have hprod1 : DifferentiableAt ℝ (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ ψ₁ s φ) θ') θ := by
        have hf : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ ψ₁ s φ)) θ :=
          (h1_θ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact Real.differentiableAt_sin.mul
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp θ hf)
      have hprod2 : DifferentiableAt ℝ (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ ψ₂ s φ) θ') θ := by
        have hf : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ ψ₂ s φ)) θ :=
          (h2_θ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact Real.differentiableAt_sin.mul
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp θ hf)
      rw [hev.deriv_eq]
      exact (hprod1.hasDerivAt.sub hprod2.hasDerivAt).deriv
    have hφ_eq : deriv (fun φ' ↦ deriv (fun s ↦ d θ s) φ') φ =
        deriv (fun φ' ↦ deriv (fun s ↦ ψ₁ θ s) φ') φ -
          deriv (fun φ' ↦ deriv (fun s ↦ ψ₂ θ s) φ') φ := by
      have hev : (fun φ' ↦ deriv (fun s ↦ d θ s) φ') =ᶠ[𝓝 φ]
          fun φ' ↦ deriv (fun s ↦ ψ₁ θ s) φ' - deriv (fun s ↦ ψ₂ θ s) φ' := by
        filter_upwards [(h1_φ.eventually (by simp)).and (h2_φ.eventually (by simp))] with φ' h'
        have hd1 : DifferentiableAt ℝ (fun s ↦ ψ₁ θ s) φ' := h'.1.differentiableAt two_ne_zero
        have hd2 : DifferentiableAt ℝ (fun s ↦ ψ₂ θ s) φ' := h'.2.differentiableAt two_ne_zero
        exact (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
      have hd1 : DifferentiableAt ℝ (deriv (fun s ↦ ψ₁ θ s)) φ := by
        have hf : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ ψ₁ θ s)) φ :=
          (h1_φ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp φ hf
      have hd2 : DifferentiableAt ℝ (deriv (fun s ↦ ψ₂ θ s)) φ := by
        have hf : DifferentiableAt ℝ (fderiv ℝ (fun s ↦ ψ₂ θ s)) φ :=
          (h2_φ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp φ hf
      rw [hev.deriv_eq]
      exact (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
    have h0 := hlap θ hθ φ
    rw [colatLaplacian_def] at h0 ⊢
    rw [colatLaplacian_def] at h0
    rw [hθ_eq, hφ_eq]
    linear_combination h0
  obtain ⟨M, hM⟩ := hb
  have hd_bdd : ∃ M : ℝ, ∀ z : ℂ, |mercatorPullback d z| ≤ M :=
    ⟨M, fun z ↦ hM (mercatorTheta z.re) (mercatorTheta_mem_Ioo z.re) z.im⟩
  refine ⟨mercatorPullback d 0, fun θ hθ φ ↦ ?_⟩
  have hval := eq_const_of_harmonicOnNhd_univ_of_bounded hd_harm hd_bdd
    (↑(mercatorChi θ) + ↑φ * Complex.I)
  rw [← eq_mercatorPullback_of_mem_Ioo hθ d φ] at hval
  dsimp [d] at hval
  linarith

/-! ### Non-Degeneracy Lift to Mercator Coordinates and Zonal Streamfunction Regularity -/

private lemma deriv_holomorphicLift_ne_zero_of_fderiv_ne_zero {ω : ℝ → ℝ → ℝ} {W : ℂ → ℂ}
    (hW : Differentiable ℂ W) (hW_re : ∀ z : ℂ, (W z).re = mercatorPullback ω z)
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hω_c1 : ContDiffAt ℝ 1 (Function.uncurry ω) (θ₀, φ₀))
    (hω_grad : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) ≠ 0) :
    deriv W (↑(mercatorChi θ₀) + ↑φ₀ * Complex.I) ≠ 0 := by
  let z₀ : ℂ := ↑(mercatorChi θ₀) + ↑φ₀ * Complex.I
  have hz₀_re : z₀.re = mercatorChi θ₀ := by simp [z₀]
  have hz₀_im : z₀.im = φ₀ := by simp [z₀]
  have hθ_eq : mercatorTheta z₀.re = θ₀ := by rw [hz₀_re, mercatorTheta_mercatorChi hθ₀]
  have hU_c1 : ContDiffAt ℝ 1 (mercatorPullback ω) z₀ :=
    contDiffAt_mercatorPullback (by simpa [hθ_eq, hz₀_im] using hω_c1)
  have hU_diff : DifferentiableAt ℝ (mercatorPullback ω) z₀ := hU_c1.differentiableAt one_ne_zero
  intro hdW0
  have hsq0 : (fderiv ℝ (mercatorPullback ω) z₀ 1) ^ 2 +
      (fderiv ℝ (mercatorPullback ω) z₀ Complex.I) ^ 2 = 0 := by
    rw [← norm_deriv_sq_eq_grad_sq_of_re_eq hW hW_re z₀, hdW0, norm_zero, sq, zero_mul]
  have hf1 : fderiv ℝ (mercatorPullback ω) z₀ 1 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ (mercatorPullback ω) z₀ 1),
      sq_nonneg (fderiv ℝ (mercatorPullback ω) z₀ Complex.I)]
  have hfI : fderiv ℝ (mercatorPullback ω) z₀ Complex.I = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ (mercatorPullback ω) z₀ 1),
      sq_nonneg (fderiv ℝ (mercatorPullback ω) z₀ Complex.I)]
  have hω_diff : DifferentiableAt ℝ (Function.uncurry ω) (θ₀, φ₀) :=
    hω_c1.differentiableAt one_ne_zero
  have hd_χ : HasDerivAt (fun s : ℝ ↦ mercatorPullback ω (↑s + ↑φ₀ * Complex.I))
      (fderiv ℝ (mercatorPullback ω) z₀ 1) (mercatorChi θ₀) := by
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + ↑φ₀ * Complex.I) 1 (mercatorChi θ₀) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := mercatorChi θ₀)).add_const
        (↑φ₀ * Complex.I)
    simpa [z₀, Function.comp_def] using hU_diff.hasFDerivAt.comp_hasDerivAt (mercatorChi θ₀) hline
  have hω_θ : DifferentiableAt ℝ (fun θ' ↦ ω θ' φ₀) θ₀ := by
    have hc : DifferentiableAt ℝ (Function.uncurry ω ∘ fun θ' : ℝ ↦ (θ', φ₀)) θ₀ :=
      hω_diff.comp θ₀ (differentiableAt_id.prodMk (differentiableAt_const φ₀))
    simpa [Function.comp_def] using hc
  have hd_χ₂ : HasDerivAt (fun s : ℝ ↦ mercatorPullback ω (↑s + ↑φ₀ * Complex.I))
      (deriv (fun θ' ↦ ω θ' φ₀) θ₀ * (Real.cosh (mercatorChi θ₀))⁻¹) (mercatorChi θ₀) := by
    have heq : (fun s : ℝ ↦ mercatorPullback ω (↑s + ↑φ₀ * Complex.I)) =
        (fun θ' ↦ ω θ' φ₀) ∘ mercatorTheta := by
      ext s; simp [mercatorPullback_mk]
    rw [heq]
    have hθ_at : HasDerivAt (fun θ' ↦ ω θ' φ₀)
        (deriv (fun θ' ↦ ω θ' φ₀) (mercatorTheta (mercatorChi θ₀)))
        (mercatorTheta (mercatorChi θ₀)) := by
      rw [mercatorTheta_mercatorChi hθ₀]
      exact hω_θ.hasDerivAt
    have hc := hθ_at.comp (mercatorChi θ₀) (hasDerivAt_mercatorTheta (mercatorChi θ₀))
    rw [mercatorTheta_mercatorChi hθ₀] at hc
    exact hc
  have hcosh_ne : Real.cosh (mercatorChi θ₀) ≠ 0 := (Real.cosh_pos _).ne'
  have hd_theta : deriv (fun θ' ↦ ω θ' φ₀) θ₀ = 0 := by
    have heq := hd_χ₂.unique hd_χ
    rw [hf1] at heq
    exact (mul_eq_zero.mp heq).resolve_right (inv_ne_zero hcosh_ne)
  have hd_φ : HasDerivAt (fun s : ℝ ↦ mercatorPullback ω (↑(mercatorChi θ₀) + ↑s * Complex.I))
      (fderiv ℝ (mercatorPullback ω) z₀ Complex.I) φ₀ := by
    have hline : HasDerivAt (fun s : ℝ ↦ (↑(mercatorChi θ₀) : ℂ) + ↑s * Complex.I)
        Complex.I φ₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 φ₀ := Complex.ofRealCLM.hasDerivAt (x := φ₀)
      simpa using (h1.mul_const Complex.I).const_add (↑(mercatorChi θ₀) : ℂ)
    simpa [z₀, Function.comp_def] using hU_diff.hasFDerivAt.comp_hasDerivAt φ₀ hline
  have hω_φ : DifferentiableAt ℝ (fun φ' ↦ ω θ₀ φ') φ₀ := by
    have hc : DifferentiableAt ℝ (Function.uncurry ω ∘ fun φ' : ℝ ↦ (θ₀, φ')) φ₀ :=
      hω_diff.comp φ₀ ((differentiableAt_const θ₀).prodMk differentiableAt_id)
    simpa [Function.comp_def] using hc
  have hd_phi : deriv (fun φ' ↦ ω θ₀ φ') φ₀ = 0 := by
    have heq : (fun s : ℝ ↦ mercatorPullback ω (↑(mercatorChi θ₀) + ↑s * Complex.I)) =
        fun s ↦ ω θ₀ s := by
      ext s; rw [mercatorPullback_mk, mercatorTheta_mercatorChi hθ₀]
    rw [heq] at hd_φ
    rw [hω_φ.hasDerivAt.unique hd_φ, hfI]
  apply hω_grad
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨v₁, v₂⟩
  have hpair : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have he1 : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) (1, 0) = deriv (fun θ' ↦ ω θ' φ₀) θ₀ := by
    have hline : HasDerivAt (fun θ' : ℝ ↦ (θ', φ₀)) (1, 0) θ₀ :=
      (hasDerivAt_id θ₀).prodMk (hasDerivAt_const θ₀ φ₀)
    simpa [Function.comp_def] using (hω_diff.hasFDerivAt.comp_hasDerivAt θ₀ hline).deriv.symm
  have he2 : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) (0, 1) = deriv (fun φ' ↦ ω θ₀ φ') φ₀ := by
    have hline : HasDerivAt (fun φ' : ℝ ↦ (θ₀, φ')) (0, 1) φ₀ :=
      (hasDerivAt_const φ₀ θ₀).prodMk (hasDerivAt_id φ₀)
    simpa [Function.comp_def] using (hω_diff.hasFDerivAt.comp_hasDerivAt φ₀ hline).deriv.symm
  rw [he1, he2, hd_theta, hd_phi]
  simp

private lemma contDiffOn_basicStreamfunction_2d (K₁ : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry fun θ (_ : ℝ) ↦ basicStreamfunction K₁ θ)
      (Ioo 0 Real.pi ×ˢ univ) := by
  have h1d : ContDiffOn ℝ 2 (basicStreamfunction K₁) (Ioo 0 Real.pi) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by decide,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun θ hθ ↦
        (hasDerivAt_basicStreamfunction K₁ hθ).differentiableAt.differentiableWithinAt,
      fun htop ↦ absurd htop (by decide), ?_⟩
    have hev : EqOn (deriv (basicStreamfunction K₁))
        (fun θ ↦ K₁ * basicAzimuthalSpeed θ) (Ioo 0 Real.pi) :=
      fun _ hθ ↦ (hasDerivAt_basicStreamfunction K₁ hθ).deriv
    exact ((contDiffOn_const.mul contDiffOn_basicAzimuthalSpeed).congr hev).of_le (by decide)
  exact h1d.comp contDiff_fst.contDiffOn fun _ h ↦ h.1

private lemma bounded_basicStreamfunction (K₁ : ℝ) :
    ∃ M : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ∀ _ : ℝ, |basicStreamfunction K₁ θ| ≤ M := by
  have hc : ContinuousOn (fun t ↦ K₁ * basicAzimuthalSpeed t) (Icc 0 Real.pi) :=
    continuousOn_const.mul continuousOn_basicAzimuthalSpeed
  have hprim : ContinuousOn (fun x ↦ ∫ t in Ioc (0 : ℝ) x, K₁ * basicAzimuthalSpeed t)
      (Icc 0 Real.pi) :=
    intervalIntegral.continuousOn_primitive hc.integrableOn_Icc
  have hcont : ContinuousOn (basicStreamfunction K₁) (Icc 0 Real.pi) := by
    have heq : EqOn (basicStreamfunction K₁)
        (fun x ↦ (∫ t in Ioc (0 : ℝ) x, K₁ * basicAzimuthalSpeed t) -
          ∫ t in (0 : ℝ)..(Real.pi / 2), K₁ * basicAzimuthalSpeed t) (Icc 0 Real.pi) := by
      intro x hx
      have h1 : IntervalIntegrable (fun t ↦ K₁ * basicAzimuthalSpeed t) volume 0 (Real.pi / 2) :=
        (hc.mono (uIcc_subset_Icc ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩)).intervalIntegrable
      have h2 : IntervalIntegrable (fun t ↦ K₁ * basicAzimuthalSpeed t) volume (Real.pi / 2) x :=
        (hc.mono (uIcc_subset_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩ hx)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [intervalIntegral.integral_of_le hx.1] at hadd
      rw [basicStreamfunction_def]
      linarith
    exact (hprim.sub continuousOn_const).congr heq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨M, fun θ hθ _ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hM θ ⟨hθ.1.le, hθ.2.le⟩

/-! ### Section 3, Theorem 1: Classification under `ψ = F(ω)` -/

/-- **Section 3, Theorem 1 (Vorticity Classification, `ψ = F(ω)`)**:
If `(ψ, ω)` is a `C²` stationary solution of both the Euler and Navier–Stokes vorticity-stream
equations on `S²` with `ψ = F(ω)` for a `C⁴` function `F` on an open set `U` containing
`ω '' (Ioo 0 π ×ˢ univ)` and `ω` non-degenerate (`∇ω(θ₀, φ₀) ≠ 0`, `ω(θ₀, φ₀) ≠ 0`), then
`ω(θ, φ) = K₁ log(tan(θ / 2)) + K₂` for some `K₁ ≠ 0` and `K₂ : ℝ`. -/
theorem exists_zonalVorticity_of_streamfunction_eq_comp_vorticity {ψ ω : ℝ → ℝ → ℝ}
    {U : Set ℝ} {F : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo 0 Real.pi ×ˢ univ))
    (hω : ContDiffOn ℝ 2 (Function.uncurry ω) (Ioo 0 Real.pi ×ˢ univ))
    (hsol : IsCommonEulerNavierStokesSolution ψ ω)
    (hU : IsOpen U) (hF : ContDiffOn ℝ 4 F U)
    (hωU : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ ∈ U)
    (hrel : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ = F (ω θ φ))
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hω_grad : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) ≠ 0)
    (hω_ne : ω θ₀ φ₀ ≠ 0) :
    ∃ K₁ K₂ : ℝ, K₁ ≠ 0 ∧ ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = zonalVorticity K₁ K₂ θ := by
  have hharm_ω : HarmonicOnNhd (mercatorPullback ω) univ :=
    (harmonicOnNhd_univ_mercatorPullback_iff hω).mpr fun θ hθ φ ↦ (hsol θ hθ φ).2.2
  obtain ⟨W, hW_diff, hW_re⟩ := exists_differentiable_re_eq_of_harmonicOnNhd_univ hharm_ω
  let z₀ : ℂ := ↑(mercatorChi θ₀) + ↑φ₀ * Complex.I
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hω_c1 : ContDiffAt ℝ 1 (Function.uncurry ω) (θ₀, φ₀) :=
    (hω.contDiffAt (hopen.mem_nhds ⟨hθ₀, trivial⟩)).of_le (by decide)
  have hdW : deriv W z₀ ≠ 0 :=
    deriv_holomorphicLift_ne_zero_of_fderiv_ne_zero hW_diff hW_re hθ₀ hω_c1 hω_grad
  have hWre_z₀ : (W z₀).re ≠ 0 := by
    rw [hW_re, mercatorPullback_mk, mercatorTheta_mercatorChi hθ₀]
    exact hω_ne
  have hWU : ∀ z ∈ ball z₀ 1, (W z).re ∈ U := fun z _ ↦ by
    rw [hW_re, mercatorPullback_def]
    exact hωU (mercatorTheta z.re) (mercatorTheta_mem_Ioo z.re) z.im
  have hlap : ∀ z ∈ ball z₀ 1,
      Δ (fun w ↦ F (W w).re) z = -(Real.cosh z.re)⁻¹ ^ 2 * (W z).re := by
    intro z _
    have heq : (fun w ↦ F (W w).re) = mercatorPullback ψ := by
      ext w
      rw [hW_re, mercatorPullback_def, mercatorPullback_def,
        hrel (mercatorTheta w.re) (mercatorTheta_mem_Ioo w.re) w.im]
    rw [heq]
    have hψ_at : ContDiffAt ℝ 2 (Function.uncurry ψ) (mercatorTheta z.re, z.im) :=
      hψ.contDiffAt (hopen.mem_nhds ⟨mercatorTheta_mem_Ioo z.re, trivial⟩)
    have hlap_ψ :=
      colatLaplacian_mercatorTheta_eq_cosh_sq_mul_laplacian (χ := z.re) (φ := z.im) hψ_at
    have hz_eq : (↑z.re + ↑z.im * Complex.I : ℂ) = z := Complex.re_add_im z
    rw [hz_eq] at hlap_ψ
    have hpoiss := (hsol (mercatorTheta z.re) (mercatorTheta_mem_Ioo z.re) z.im).1
    have hcosh_ne : Real.cosh z.re ≠ 0 := (Real.cosh_pos z.re).ne'
    rw [hW_re, mercatorPullback_def]
    field_simp [hcosh_ne] at hlap_ψ ⊢
    linarith
  obtain ⟨K₁, K₂, hK₁, hW_lin⟩ := re_linear_of_harmonic_functional_relation_on_ball
    hW_diff zero_lt_one hU hF hdW hWre_z₀ hWU hlap
  refine ⟨K₁, K₂, hK₁, fun θ hθ φ ↦ ?_⟩
  rw [eq_mercatorPullback_of_mem_Ioo hθ ω φ, ← hW_re, hW_lin]
  simp [zonalVorticity_def, mercatorChi_def]

/-- **Section 3, Theorem 1 (Full Flow Uniqueness, `ψ = F(ω)`)**:
Under the hypotheses of `exists_zonalVorticity_of_streamfunction_eq_comp_vorticity`, together with
the Gauss zero-total-vorticity constraint `colatSurfaceIntegral ω = 0` and boundedness of `ψ` on
`(0, π) × ℝ`, the flow is uniquely determined up to a constant streamfunction shift `C`:
`ω(θ, φ) = K₁ log(tan(θ / 2))`, `ψ(θ, φ) = basicStreamfunction K₁ θ + C`, and
`streamVelocity 1 ψ θ φ = (-K₁ * basicAzimuthalSpeed θ) • colatUnitPhi φ` (`K₁ ≠ 0`). -/
theorem exists_basicSolution_of_streamfunction_eq_comp_vorticity {ψ ω : ℝ → ℝ → ℝ}
    {U : Set ℝ} {F : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo 0 Real.pi ×ˢ univ))
    (hω : ContDiffOn ℝ 2 (Function.uncurry ω) (Ioo 0 Real.pi ×ˢ univ))
    (hsol : IsCommonEulerNavierStokesSolution ψ ω)
    (hgauss : colatSurfaceIntegral ω = 0)
    (hψ_bdd : ∃ M : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, |ψ θ φ| ≤ M)
    (hU : IsOpen U) (hF : ContDiffOn ℝ 4 F U)
    (hωU : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ ∈ U)
    (hrel : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ = F (ω θ φ))
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hω_grad : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) ≠ 0)
    (hω_ne : ω θ₀ φ₀ ≠ 0) :
    ∃ K₁ C : ℝ, K₁ ≠ 0 ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = basicVorticity K₁ θ) ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ = basicStreamfunction K₁ θ + C) ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ,
        streamVelocity 1 ψ θ φ = (-K₁ * basicAzimuthalSpeed θ) • colatUnitPhi φ) := by
  obtain ⟨K₁, K₂, hK₁, hω_zonal⟩ := exists_zonalVorticity_of_streamfunction_eq_comp_vorticity
    hψ hω hsol hU hF hωU hrel hθ₀ hω_grad hω_ne
  have hsurf_eq : colatSurfaceIntegral ω =
      colatSurfaceIntegral (fun θ _ ↦ zonalVorticity K₁ K₂ θ) := by
    simp only [colatSurfaceIntegral_def]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le Real.pi_pos.le]
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    by_cases hθ_pi : θ = Real.pi
    · subst hθ_pi; simp
    · have hθ_ioo : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ_pi⟩
      congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [hω_zonal θ hθ_ioo φ]
  rw [hsurf_eq, colatSurfaceIntegral_zonalVorticity_eq_zero_iff] at hgauss
  subst hgauss
  have hω_basic : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = basicVorticity K₁ θ :=
    fun θ hθ φ ↦ hω_zonal θ hθ φ
  obtain ⟨M₁, hM₁⟩ := hψ_bdd
  obtain ⟨M₂, hM₂⟩ := bounded_basicStreamfunction K₁
  obtain ⟨C, hψ_eq⟩ := eq_add_const_of_colatLaplacian_eq hψ (contDiffOn_basicStreamfunction_2d K₁)
    (fun θ hθ φ ↦ by
      have h1 := (hsol θ hθ φ).1
      have h2 := neg_colatLaplacian_basicStreamfunction K₁ hθ φ
      rw [hω_basic θ hθ φ] at h1
      linarith)
    ⟨M₁ + M₂, fun θ hθ φ ↦
      le_trans (abs_sub _ _) (add_le_add (hM₁ θ hθ φ) (hM₂ θ hθ φ))⟩
  refine ⟨K₁, C, hK₁, hω_basic, hψ_eq, fun θ hθ φ ↦ ?_⟩
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hev : Function.uncurry ψ =ᶠ[𝓝 (θ, φ)]
      fun p : ℝ × ℝ ↦ basicStreamfunction K₁ p.1 + C := by
    filter_upwards [hopen.mem_nhds ⟨hθ, trivial⟩] with p hp
    exact hψ_eq p.1 hp.1 p.2
  have hc_θ : ContinuousAt (fun θ' : ℝ ↦ (θ', φ)) θ := by fun_prop
  have hc_φ : ContinuousAt (fun φ' : ℝ ↦ (θ, φ')) φ := by fun_prop
  have hev_θ : (fun θ' ↦ ψ θ' φ) =ᶠ[𝓝 θ] fun θ' ↦ basicStreamfunction K₁ θ' + C :=
    hc_θ.eventually hev
  have hev_φ : (fun φ' ↦ ψ θ φ') =ᶠ[𝓝 φ] fun _ ↦ basicStreamfunction K₁ θ + C :=
    hc_φ.eventually hev
  have hd_θ : deriv (fun θ' ↦ ψ θ' φ) θ = K₁ * basicAzimuthalSpeed θ := by
    rw [hev_θ.deriv_eq, deriv_add_const, (hasDerivAt_basicStreamfunction K₁ hθ).deriv]
  have hd_φ : deriv (fun φ' ↦ ψ θ φ') φ = 0 := by
    rw [hev_φ.deriv_eq, deriv_const]
  rw [streamVelocity_eq, hd_θ, hd_φ]
  simp [neg_mul]

/-! ### Section 3, Theorem 2: Classification under `ω = G(ψ)` -/

/-- **Section 3, Theorem 2 (Vorticity Classification, `ω = G(ψ)`)**:
If `(ψ, ω)` is a `C²` stationary solution of both the Euler and Navier–Stokes vorticity-stream
equations on `S²` with `ω = G(ψ)` for a `C⁴` function `G` on an open set `V` containing
`ψ '' (Ioo 0 π ×ˢ univ)` and `deriv G (ψ θ₀ φ₀) ≠ 0`, `∇ψ(θ₀, φ₀) ≠ 0`, `ω(θ₀, φ₀) ≠ 0`, then
`ω(θ, φ) = K₁ log(tan(θ / 2)) + K₂` for some `K₁ ≠ 0` and `K₂ : ℝ`. -/
theorem exists_zonalVorticity_of_vorticity_eq_comp_streamfunction {ψ ω : ℝ → ℝ → ℝ}
    {V : Set ℝ} {G : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo 0 Real.pi ×ˢ univ))
    (hω : ContDiffOn ℝ 2 (Function.uncurry ω) (Ioo 0 Real.pi ×ˢ univ))
    (hsol : IsCommonEulerNavierStokesSolution ψ ω)
    (hV : IsOpen V) (hG : ContDiffOn ℝ 4 G V)
    (hψV : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ ∈ V)
    (hrel : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = G (ψ θ φ))
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hG_deriv : deriv G (ψ θ₀ φ₀) ≠ 0)
    (hψ_grad : fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) ≠ 0)
    (hω_ne : ω θ₀ φ₀ ≠ 0) :
    ∃ K₁ K₂ : ℝ, K₁ ≠ 0 ∧ ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = zonalVorticity K₁ K₂ θ := by
  have hharm_ω : HarmonicOnNhd (mercatorPullback ω) univ :=
    (harmonicOnNhd_univ_mercatorPullback_iff hω).mpr fun θ hθ φ ↦ (hsol θ hθ φ).2.2
  obtain ⟨W, hW_diff, hW_re⟩ := exists_differentiable_re_eq_of_harmonicOnNhd_univ hharm_ω
  let z₀ : ℂ := ↑(mercatorChi θ₀) + ↑φ₀ * Complex.I
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  -- Step 1: Non-degeneracy of `W' z₀` from `ω = G ∘ ψ`, `G'(ψ₀) ≠ 0`, and `∇ψ(θ₀, φ₀) ≠ 0`.
  have hω_grad : fderiv ℝ (Function.uncurry ω) (θ₀, φ₀) ≠ 0 := by
    have hev : Function.uncurry ω =ᶠ[𝓝 (θ₀, φ₀)] G ∘ Function.uncurry ψ := by
      filter_upwards [hopen.mem_nhds ⟨hθ₀, trivial⟩] with p hp
      exact hrel p.1 hp.1 p.2
    have hψ_at : DifferentiableAt ℝ (Function.uncurry ψ) (θ₀, φ₀) :=
      (hψ.contDiffAt (hopen.mem_nhds ⟨hθ₀, trivial⟩)).differentiableAt two_ne_zero
    have hG_at : DifferentiableAt ℝ G (ψ θ₀ φ₀) :=
      (hG.contDiffAt (hV.mem_nhds (hψV θ₀ hθ₀ φ₀))).differentiableAt (by decide)
    rw [hev.fderiv_eq, fderiv_comp (θ₀, φ₀) hG_at hψ_at]
    intro h0
    have hpt : fderiv ℝ G (ψ θ₀ φ₀) (fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) (1, 0)) = 0 :=
      congr_fun (congr_arg DFunLike.coe h0) (1, 0)
    have hpt2 : fderiv ℝ G (ψ θ₀ φ₀) (fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) (0, 1)) = 0 :=
      congr_fun (congr_arg DFunLike.coe h0) (0, 1)
    have hfG_eq : fderiv ℝ G (ψ θ₀ φ₀) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv G (ψ θ₀ φ₀)) := by
      simpa using hG_at.hasDerivAt.hasFDerivAt.fderiv
    have hmul : ∀ v : ℝ × ℝ,
        fderiv ℝ G (ψ θ₀ φ₀) (fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) v) =
          deriv G (ψ θ₀ φ₀) * fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) v := fun v ↦ by
      rw [hfG_eq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [hmul] at hpt hpt2
    have hv1 : fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) (1, 0) = 0 :=
      (mul_eq_zero.mp hpt).resolve_left hG_deriv
    have hv2 : fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) (0, 1) = 0 :=
      (mul_eq_zero.mp hpt2).resolve_left hG_deriv
    apply hψ_grad
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨a, b⟩
    have hpair : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hpair, map_add, map_smul, map_smul, hv1, hv2]
    simp
  have hω_c1 : ContDiffAt ℝ 1 (Function.uncurry ω) (θ₀, φ₀) :=
    (hω.contDiffAt (hopen.mem_nhds ⟨hθ₀, trivial⟩)).of_le (by decide)
  have hdW : deriv W z₀ ≠ 0 :=
    deriv_holomorphicLift_ne_zero_of_fderiv_ne_zero hW_diff hW_re hθ₀ hω_c1 hω_grad
  have hWre_z₀ : (W z₀).re ≠ 0 := by
    rw [hW_re, mercatorPullback_mk, mercatorTheta_mercatorChi hθ₀]
    exact hω_ne
  -- Step 2: Construct a local `C⁴` inverse `F` of `G` near `ω₀ = G (ψ θ₀ φ₀)`.
  let s₀ : ℝ := ψ θ₀ φ₀
  let ω₀ : ℝ := G s₀
  have hG_c4 : ContDiffAt ℝ 4 G s₀ := hG.contDiffAt (hV.mem_nhds (hψV θ₀ hθ₀ φ₀))
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv G s₀) hG_deriv)
  have hG_fderiv : HasFDerivAt G (f' : ℝ →L[ℝ] ℝ) s₀ := by
    convert (hG_c4.differentiableAt (by decide)).hasDerivAt.hasFDerivAt using 1
    ext
    simp [f', mul_comm]
  let e : OpenPartialHomeomorph ℝ ℝ := hG_c4.toOpenPartialHomeomorph G hG_fderiv (by decide)
  have hs₀_src : s₀ ∈ e.source := hG_c4.mem_toOpenPartialHomeomorph_source hG_fderiv (by decide)
  have hF_at : ContDiffAt ℝ 4 e.symm ω₀ := hG_c4.to_localInverse hG_fderiv (by decide)
  obtain ⟨δ, hδ_pos, hF_ball⟩ : ∃ δ > 0, ContDiffOn ℝ 4 e.symm (ball ω₀ δ) := by
    obtain ⟨U₀, hU₀_nhds, hU₀_c4⟩ := hF_at.contDiffOn (m := 4) le_rfl (by decide)
    obtain ⟨δ, hδ_pos, hsub⟩ := Metric.mem_nhds_iff.mp hU₀_nhds
    exact ⟨δ, hδ_pos, hU₀_c4.mono hsub⟩
  -- Step 3: Pull back `e.source` and `ball ω₀ δ` to a ball `ball z₀ r` in Mercator coordinates.
  have hΨ_cont : Continuous (mercatorPullback ψ) := by
    have hmap : Continuous (fun z : ℂ ↦ (mercatorTheta z.re, z.im)) :=
      ((contDiff_mercatorTheta (n := 0)).continuous.comp Complex.reCLM.continuous).prodMk
        Complex.imCLM.continuous
    exact continuous_iff_continuousAt.mpr fun z ↦
      ((hψ.contDiffAt (hopen.mem_nhds ⟨mercatorTheta_mem_Ioo z.re, trivial⟩)).continuousAt).comp
        hmap.continuousAt
  have hΩ_cont : Continuous (fun z : ℂ ↦ (W z).re) :=
    Complex.reCLM.continuous.comp hW_diff.continuous
  have hΨ_z₀ : mercatorPullback ψ z₀ = s₀ := by
    dsimp [s₀]
    rw [mercatorPullback_mk, mercatorTheta_mercatorChi hθ₀]
  have hΩ_z₀ : (W z₀).re = ω₀ := by
    dsimp [ω₀, s₀]
    rw [hW_re, mercatorPullback_mk, mercatorTheta_mercatorChi hθ₀, hrel θ₀ hθ₀ φ₀]
  obtain ⟨r, hr_pos, hr_sub⟩ :
      ∃ r > 0, ball z₀ r ⊆
        (mercatorPullback ψ) ⁻¹' e.source ∩ (fun z ↦ (W z).re) ⁻¹' ball ω₀ δ := by
    have h1 : (mercatorPullback ψ) ⁻¹' e.source ∈ 𝓝 z₀ :=
      hΨ_cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hΨ_z₀ ▸ hs₀_src))
    have h2 : (fun z : ℂ ↦ (W z).re) ⁻¹' ball ω₀ δ ∈ 𝓝 z₀ :=
      hΩ_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hΩ_z₀ ▸ mem_ball_self hδ_pos))
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
  have hlap : ∀ z ∈ ball z₀ r,
      Δ (fun w ↦ e.symm (W w).re) z = -(Real.cosh z.re)⁻¹ ^ 2 * (W z).re := by
    intro z hz
    have hev : (fun w ↦ e.symm (W w).re) =ᶠ[𝓝 z] mercatorPullback ψ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      obtain ⟨hw_src, _⟩ := hr_sub hw
      have hW_G : (W w).re = e (mercatorPullback ψ w) := by
        rw [hW_re, mercatorPullback_def, mercatorPullback_def,
          hrel (mercatorTheta w.re) (mercatorTheta_mem_Ioo w.re) w.im,
          hG_c4.toOpenPartialHomeomorph_coe hG_fderiv (by decide)]
      rw [hW_G]
      exact e.left_inv hw_src
    rw [(laplacian_congr_nhds hev).self_of_nhds]
    have hψ_at : ContDiffAt ℝ 2 (Function.uncurry ψ) (mercatorTheta z.re, z.im) :=
      hψ.contDiffAt (hopen.mem_nhds ⟨mercatorTheta_mem_Ioo z.re, trivial⟩)
    have hlap_ψ :=
      colatLaplacian_mercatorTheta_eq_cosh_sq_mul_laplacian (χ := z.re) (φ := z.im) hψ_at
    have hz_eq : (↑z.re + ↑z.im * Complex.I : ℂ) = z := Complex.re_add_im z
    rw [hz_eq] at hlap_ψ
    have hpoiss := (hsol (mercatorTheta z.re) (mercatorTheta_mem_Ioo z.re) z.im).1
    have hcosh_ne : Real.cosh z.re ≠ 0 := (Real.cosh_pos z.re).ne'
    rw [hW_re, mercatorPullback_def]
    field_simp [hcosh_ne] at hlap_ψ ⊢
    linarith
  obtain ⟨K₁, K₂, hK₁, hW_lin⟩ := re_linear_of_harmonic_functional_relation_on_ball
    hW_diff hr_pos isOpen_ball hF_ball hdW hWre_z₀ (fun z hz ↦ (hr_sub hz).2) hlap
  refine ⟨K₁, K₂, hK₁, fun θ hθ φ ↦ ?_⟩
  rw [eq_mercatorPullback_of_mem_Ioo hθ ω φ, ← hW_re, hW_lin]
  simp [zonalVorticity_def, mercatorChi_def]

/-- **Section 3, Theorem 2 (Full Flow Uniqueness, `ω = G(ψ)`)**:
Under the hypotheses of `exists_zonalVorticity_of_vorticity_eq_comp_streamfunction`, together with
the Gauss zero-total-vorticity constraint `colatSurfaceIntegral ω = 0` and boundedness of `ψ` on
`(0, π) × ℝ`, the flow is uniquely determined up to a constant streamfunction shift `C`:
`ω(θ, φ) = K₁ log(tan(θ / 2))`, `ψ(θ, φ) = basicStreamfunction K₁ θ + C`, and
`streamVelocity 1 ψ θ φ = (-K₁ * basicAzimuthalSpeed θ) • colatUnitPhi φ` (`K₁ ≠ 0`). -/
theorem exists_basicSolution_of_vorticity_eq_comp_streamfunction {ψ ω : ℝ → ℝ → ℝ}
    {V : Set ℝ} {G : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo 0 Real.pi ×ˢ univ))
    (hω : ContDiffOn ℝ 2 (Function.uncurry ω) (Ioo 0 Real.pi ×ˢ univ))
    (hsol : IsCommonEulerNavierStokesSolution ψ ω)
    (hgauss : colatSurfaceIntegral ω = 0)
    (hψ_bdd : ∃ M : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, |ψ θ φ| ≤ M)
    (hV : IsOpen V) (hG : ContDiffOn ℝ 4 G V)
    (hψV : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ ∈ V)
    (hrel : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = G (ψ θ φ))
    {θ₀ φ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hG_deriv : deriv G (ψ θ₀ φ₀) ≠ 0)
    (hψ_grad : fderiv ℝ (Function.uncurry ψ) (θ₀, φ₀) ≠ 0)
    (hω_ne : ω θ₀ φ₀ ≠ 0) :
    ∃ K₁ C : ℝ, K₁ ≠ 0 ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = basicVorticity K₁ θ) ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ψ θ φ = basicStreamfunction K₁ θ + C) ∧
      (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ,
        streamVelocity 1 ψ θ φ = (-K₁ * basicAzimuthalSpeed θ) • colatUnitPhi φ) := by
  obtain ⟨K₁, K₂, hK₁, hω_zonal⟩ := exists_zonalVorticity_of_vorticity_eq_comp_streamfunction
    hψ hω hsol hV hG hψV hrel hθ₀ hG_deriv hψ_grad hω_ne
  have hsurf_eq : colatSurfaceIntegral ω =
      colatSurfaceIntegral (fun θ _ ↦ zonalVorticity K₁ K₂ θ) := by
    simp only [colatSurfaceIntegral_def]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le Real.pi_pos.le]
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    by_cases hθ_pi : θ = Real.pi
    · subst hθ_pi; simp
    · have hθ_ioo : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ_pi⟩
      congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [hω_zonal θ hθ_ioo φ]
  rw [hsurf_eq, colatSurfaceIntegral_zonalVorticity_eq_zero_iff] at hgauss
  subst hgauss
  have hω_basic : ∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ, ω θ φ = basicVorticity K₁ θ :=
    fun θ hθ φ ↦ hω_zonal θ hθ φ
  obtain ⟨M₁, hM₁⟩ := hψ_bdd
  obtain ⟨M₂, hM₂⟩ := bounded_basicStreamfunction K₁
  obtain ⟨C, hψ_eq⟩ := eq_add_const_of_colatLaplacian_eq hψ (contDiffOn_basicStreamfunction_2d K₁)
    (fun θ hθ φ ↦ by
      have h1 := (hsol θ hθ φ).1
      have h2 := neg_colatLaplacian_basicStreamfunction K₁ hθ φ
      rw [hω_basic θ hθ φ] at h1
      linarith)
    ⟨M₁ + M₂, fun θ hθ φ ↦
      le_trans (abs_sub _ _) (add_le_add (hM₁ θ hθ φ) (hM₂ θ hθ φ))⟩
  refine ⟨K₁, C, hK₁, hω_basic, hψ_eq, fun θ hθ φ ↦ ?_⟩
  have hopen : IsOpen (Ioo (0 : ℝ) Real.pi ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hev : Function.uncurry ψ =ᶠ[𝓝 (θ, φ)]
      fun p : ℝ × ℝ ↦ basicStreamfunction K₁ p.1 + C := by
    filter_upwards [hopen.mem_nhds ⟨hθ, trivial⟩] with p hp
    exact hψ_eq p.1 hp.1 p.2
  have hc_θ : ContinuousAt (fun θ' : ℝ ↦ (θ', φ)) θ := by fun_prop
  have hc_φ : ContinuousAt (fun φ' : ℝ ↦ (θ, φ')) φ := by fun_prop
  have hev_θ : (fun θ' ↦ ψ θ' φ) =ᶠ[𝓝 θ] fun θ' ↦ basicStreamfunction K₁ θ' + C :=
    hc_θ.eventually hev
  have hev_φ : (fun φ' ↦ ψ θ φ') =ᶠ[𝓝 φ] fun _ ↦ basicStreamfunction K₁ θ + C :=
    hc_φ.eventually hev
  have hd_θ : deriv (fun θ' ↦ ψ θ' φ) θ = K₁ * basicAzimuthalSpeed θ := by
    rw [hev_θ.deriv_eq, deriv_add_const, (hasDerivAt_basicStreamfunction K₁ hθ).deriv]
  have hd_φ : deriv (fun φ' ↦ ψ θ φ') φ = 0 := by
    rw [hev_φ.deriv_eq, deriv_const]
  rw [streamVelocity_eq, hd_θ, hd_φ]
  simp [neg_mul]

/-! ### Section 3 Erratum Counterexample (`main.tex` line 307) -/

/-- Disproof of the Section 3 display equation (`main.tex` line 307, `arXiv:2505.03430v1`) writing
`sin² θ` instead of the constant `2` for `(Φ' / Φ)' * Φ`: for `Φ(s) = cosh² s`,
`(Φ' / Φ)'(0) * Φ(0) = 2 ≠ 1 / 4 = sin²(π / 6)`. -/
theorem conformal_log_laplacian_rhs_ne_sin_sq :
    deriv (fun t ↦ deriv (fun s ↦ Real.cosh s ^ 2) t / Real.cosh t ^ 2) 0 *
      Real.cosh 0 ^ 2 ≠ Real.sin (Real.pi / 6) ^ 2 := by
  have hode : deriv (fun t ↦ deriv (fun s ↦ Real.cosh s ^ 2) t / Real.cosh t ^ 2) 0 *
      Real.cosh 0 ^ 2 = 2 := by
    simpa [inv_one, one_mul, sub_zero] using log_deriv_ode_cosh_sq (β := 1) one_ne_zero 0 0
  rw [hode, Real.sin_pi_div_six]
  norm_num

end Papers.arxiv_2505_03430
