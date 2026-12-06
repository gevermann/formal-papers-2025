module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arina Oberoi, "Solving the Laplace Equation
   and Applications in Imaging", arXiv:2508.11896, https://arxiv.org/abs/2508.11896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2508_11896.DiscPoisson
public import Papers.arxiv_2508_11896.HolomorphicMeanValue
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Variational Dirichlet Principle, Harmonic Imaging, and Maximum Principle Proofs

This file formalizes under standard Lean axioms:
1. **Section 4, Step 1 (Noise Reduction, `main.tex` lines 676–688)**: the classical and Sobolev
   Dirichlet energy functionals `E(u) = ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ`, Gâteaux first variation,
   Euler–Lagrange characterization `Δ u = 0`, strict energy minimization with uniqueness (both
   for `C^2` variations via Green's first identity and for `W^{1,2}_0` variations via the
   Poincaré inequality), and oscillation/noise damping `osc_{closure Ω} u = osc_{frontier Ω} u`.
2. **Section 4, Step 2 (Data Interpolation, `main.tex` lines 690–707)**: the 2D circle
   arc-length mean value formula `(2πr)⁻¹ ∫_0^{2π} u(x₀ + polarPoint r θ) * r dθ = u(x₀)` and
   existence/uniqueness of smooth harmonic reconstructions on planar discs.
3. **Section 4, Step 3 (Improving Resolution, `main.tex` lines 709–725)**: real-analytic and
   `C^∞` interior regularity of harmonic interpolants and dynamic-range preservation
   `sInf (g '' frontier Ω) ≤ u x ≤ sSup (g '' frontier Ω)`.
4. **Section 1.2.1 (Proof of the Maximum Principle, `main.tex` lines 218–298)**: exact errata
   witnesses for the sign/concavity slips in `v(x) = w(x) ± ε ‖x‖^2` (`ε < 0`) and the repaired
   quadratic-perturbation proof of the weak maximum and minimum principles on bounded open sets.
5. **Section 2.3(i) (`main.tex` lines 512–516)**: unbounded-domain counterexample on the upper
   half-plane showing why boundedness of `U` is required for `sup_U u = sup_{∂U} u`.
6. **Joint intended-domain non-vacuity witness**: verification of all standing hypotheses and
   conclusions jointly on the unit disc with boundary data `f(θ) = cos θ + sin(2θ)`.

## Main declarations

- `Papers.arxiv_2508_11896.dirichletEnergy`,
  `Papers.arxiv_2508_11896.hasDerivAt_dirichletEnergy`,
  `Papers.arxiv_2508_11896.harmonicOnNhd_of_dirichletEnergy_critical`,
  `Papers.arxiv_2508_11896.dirichletEnergy_le_of_harmonicOnNhd`,
  `Papers.arxiv_2508_11896.sobolevDirichletEnergy`,
  `Papers.arxiv_2508_11896.eq_of_isWeakHarmonic_le_sobolevDirichletEnergy`:
  classical and Sobolev Dirichlet energy functionals, Gâteaux variation, Euler–Lagrange
  equivalence, and unique energy minimization.
- `Papers.arxiv_2508_11896.oscillation`,
  `Papers.arxiv_2508_11896.oscillation_closure_eq_oscillation_frontier`,
  `Papers.arxiv_2508_11896.arcLength_circle_mean_value`,
  `Papers.arxiv_2508_11896.discInterpolant`,
  `Papers.arxiv_2508_11896.discInterpolant_dirichlet_unique`,
  `Papers.arxiv_2508_11896.analyticOnNhd_of_harmonicOnNhd`,
  `Papers.arxiv_2508_11896.contDiffOn_top_of_harmonicOnNhd`,
  `Papers.arxiv_2508_11896.mem_Icc_sInf_sSup_frontier`:
  noise oscillation damping, 2D arc-length mean value interpolation, disc reconstruction,
  arbitrary-order smoothness, and dynamic-range bounds.
- `Papers.arxiv_2508_11896.section121_case1_sign_and_extremum_witness`,
  `Papers.arxiv_2508_11896.section121_case2_harmonicity_and_sign_witness`,
  `Papers.arxiv_2508_11896.weak_max_principle_via_quadratic_perturbation`,
  `Papers.arxiv_2508_11896.section23_unbounded_sup_counterexample`,
  `Papers.arxiv_2508_11896.intended_domain_unit_disc_witness`:
  Section 1.2.1 errata witnesses and repaired quadratic-perturbation maximum principle, Section
  2.3(i) half-plane counterexample, and joint unit-disc witness.

## Source correspondence

- `main.tex`, Section 1.2.1 (lines 218–298), Section 2.3(i)
  (lines 512–516), and Section 4 (lines 660–725).

## Formalization Notes

1. **Quadratic perturbation sign/extremum slips in `main.tex` lines 225–297**
   (`arXiv:2508.11896v1`): in Case 1, for `ε < 0`, `v(x) = w(x) - ε ‖x‖^2` satisfies
   `Δ v = Δ w - 4 ε = -4 ε > 0` (not `4 ε < 0`) and on `w ≡ 0` has a strict local minimum at `0`
   rather than a local maximum (`section121_case1_sign_and_extremum_witness`). In Case 2, for
   `ε < 0`, `v(x) = w(x) + ε ‖x‖^2` satisfies `Δ v = Δ w + 4 ε = 4 ε < 0` (neither harmonic nor
   `-4 ε < 0`) and on `w ≡ 0` has a strict local maximum at `0` rather than a local minimum
   (`section121_case2_harmonicity_and_sign_witness`). Using `w(x) ± δ ‖x‖^2` with `δ > 0` repairs
   the proof (`weak_max_principle_via_quadratic_perturbation`).
2. **Omitted boundedness hypothesis in `main.tex` line 512** (`arXiv:2508.11896v1`): on the
   unbounded upper half-plane `U = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}`, `u(x) = x 1` is
   harmonic on `U`, continuous on `closure U`, and zero on `frontier U`, yet unbounded above on `U`
   (`section23_unbounded_sup_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_11896

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Gradient Real RealInnerProductSpace Interval

/-! ### 1. Section 4, Step 1: Dirichlet Energy, Euler–Lagrange Equation, and Minimization -/

section DirichletEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- Classical Dirichlet energy functional `E(u) = ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ` on `Ω ⊆ E`. -/
def dirichletEnergy (μ : Measure E) (Ω : Set E) (u : E → ℝ) : ℝ :=
  ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ

theorem dirichletEnergy_def (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    dirichletEnergy μ Ω u = ∫ x in Ω, ‖∇ u x‖ ^ 2 ∂μ := by
  rfl

/-- Nonnegativity of the Dirichlet energy functional. -/
theorem dirichletEnergy_nonneg (μ : Measure E) (Ω : Set E) (u : E → ℝ) :
    0 ≤ dirichletEnergy μ Ω u := by
  rw [dirichletEnergy_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic expansion of the Dirichlet energy along a directional variation `u + t • φ`. -/
theorem dirichletEnergy_add_smul {Ω : Set E} (hΩ : MeasurableSet Ω) {u φ : E → ℝ}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hφ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ φ x)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    (hcross_int : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ)
    (hφ_int : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) Ω μ) (t : ℝ) :
    dirichletEnergy μ Ω (u + t • φ) =
      dirichletEnergy μ Ω u + 2 * t * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ +
        t ^ 2 * dirichletEnergy μ Ω φ := by
  rw [dirichletEnergy_def, dirichletEnergy_def, dirichletEnergy_def]
  have hpt : EqOn (fun x ↦ ‖∇ (u + t • φ) x‖ ^ 2)
      (fun x ↦ ‖∇ u x‖ ^ 2 + 2 * t * ⟪∇ u x, ∇ φ x⟫_ℝ + t ^ 2 * ‖∇ φ x‖ ^ 2) Ω := by
    intro x hx
    have hgrad : ∇ (u + t • φ) x = ∇ u x + t • ∇ φ x := by
      rw [TauCeti.gradient_add (hu_diff x hx) ((hφ_diff x hx).const_smul t),
        TauCeti.gradient_const_smul, conj_trivial]
    dsimp only
    rw [hgrad, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [MeasureTheory.setIntegral_congr_fun hΩ hpt]
  have h1 : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2 + 2 * t * ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ :=
    hu_int.add (hcross_int.const_mul (2 * t))
  rw [integral_add h1 (hφ_int.const_mul (t ^ 2)),
    integral_add hu_int (hcross_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul]

/-- **Gâteaux first variation of Dirichlet energy:**
`d/dt|_{t=0} E(u + t φ) = 2 ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ`. -/
theorem hasDerivAt_dirichletEnergy {Ω : Set E} (hΩ : MeasurableSet Ω) {u φ : E → ℝ}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hφ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ φ x)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    (hcross_int : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ)
    (hφ_int : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) Ω μ) :
    HasDerivAt (fun t : ℝ ↦ dirichletEnergy μ Ω (u + t • φ))
      (2 * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ) 0 := by
  have heq : (fun t : ℝ ↦ dirichletEnergy μ Ω (u + t • φ)) =
      fun t : ℝ ↦ dirichletEnergy μ Ω u + 2 * t * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ +
        t ^ 2 * dirichletEnergy μ Ω φ :=
    funext (dirichletEnergy_add_smul hΩ hu_diff hφ_diff hu_int hcross_int hφ_int)
  rw [heq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ)
      (2 * 1 * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const _
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * dirichletEnergy μ Ω φ)
      ((2 : ℝ) * (0 : ℝ) ^ (2 - 1) * dirichletEnergy μ Ω φ) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  have hd := ((hasDerivAt_const (0 : ℝ) (dirichletEnergy μ Ω u)).add hd1).add hd2
  exact hd.congr_deriv (by ring)

omit [MeasurableSpace E] in
private lemma gradient_eq_of_eventuallyEq {u v : E → ℝ} {x : E} (h : u =ᶠ[nhds x] v) :
    ∇ u x = ∇ v x := by
  simp only [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, h.fderiv_eq]

omit [MeasurableSpace E] in
private lemma laplacian_eq_of_eventuallyEq {u v : E → ℝ} {x : E} (h : u =ᶠ[nhds x] v) :
    Δ u x = Δ v x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, h.fderiv.fderiv_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
private lemma contDiff_sub_of_contDiffOn_tsupport {Ω : Set E} {u v : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hsupp : tsupport (v - u) ⊆ Ω) :
    ContDiff ℝ 2 (v - u) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact (hv.sub hu).contDiffAt (hΩ.mem_nhds hx)
  · have hnot : x ∉ tsupport (v - u) := fun h ↦ hx (hsupp h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)

private lemma integrableOn_inner_gradient_of_contDiffOn [BorelSpace E] [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) Ω μ := by
  obtain ⟨u', hu'_cd, _, _, _, heq⟩ :=
    hu.exists_contDiff_eventuallyEq_on_isCompact hφ_cs.isCompact hΩ hφ_supp
  have hcross_eq : (fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ) = fun x ↦ ⟪∇ u' x, ∇ φ x⟫_ℝ := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · rw [gradient_eq_of_eventuallyEq (heq x hx).symm]
    · rw [TauCeti.gradient_of_notMem_tsupport hx, inner_zero_right, inner_zero_right]
  have hcross_cs : HasCompactSupport (fun x ↦ ⟪∇ u' x, ∇ φ x⟫_ℝ) :=
    hφ_cs.mono_of_forall_gradient fun x _ hgx ↦ by rw [hgx, inner_zero_right]
  rw [hcross_eq]
  exact ((hu'_cd.continuous_gradient two_ne_zero).inner
    (hφ.continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      hcross_cs |>.integrableOn

private lemma setIntegral_inner_gradient_eq_neg_laplacian [BorelSpace E] [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) :
    ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = -∫ x in Ω, φ x * Δ u x ∂μ := by
  obtain ⟨u', hu'_cd, _, _, _, heq⟩ :=
    hu.exists_contDiff_eventuallyEq_on_isCompact hφ_cs.isCompact hΩ hφ_supp
  have h1 : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = ∫ x, ⟪∇ u' x, ∇ φ x⟫_ℝ ∂μ := by
    have hΩ_eq : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = ∫ x, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport φ := fun h ↦ hx (hφ_supp h)
      rw [TauCeti.gradient_of_notMem_tsupport hnot, inner_zero_right]
    rw [hΩ_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [gradient_eq_of_eventuallyEq (heq x hx).symm]
    · rw [TauCeti.gradient_of_notMem_tsupport hx, inner_zero_right, inner_zero_right]
  have h2 : ∫ x in Ω, φ x * Δ u x ∂μ = ∫ x, φ x * Δ u' x ∂μ := by
    have hΩ_eq : ∫ x in Ω, φ x * Δ u x ∂μ = ∫ x, φ x * Δ u x ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport φ := fun h ↦ hx (hφ_supp h)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    rw [hΩ_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [laplacian_eq_of_eventuallyEq (heq x hx).symm]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [h1, h2]
  exact TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hu'_cd hφ hφ_cs

/-- **Euler–Lagrange forward direction:** if `u ∈ C^2(Ω)` satisfies `Δ u = 0` on an open set `Ω`,
then `u` is a critical point of `dirichletEnergy μ Ω` under all compactly supported `C^1` variations
inside `Ω`. -/
theorem isCriticalPoint_dirichletEnergy_of_laplacian_eq_zero [BorelSpace E] [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hlap : ∀ x ∈ Ω, Δ u x = 0)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) :
    HasDerivAt (fun t : ℝ ↦ dirichletEnergy μ Ω (u + t • φ)) 0 0 := by
  have hcross_zero : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = 0 := by
    rw [setIntegral_inner_gradient_eq_neg_laplacian hΩ hu hφ hφ_cs hφ_supp]
    have hzero : EqOn (fun x ↦ φ x * Δ u x) (fun _ ↦ 0) Ω := fun x hx ↦ by simp [hlap x hx]
    rw [MeasureTheory.setIntegral_congr_fun hΩ.measurableSet hzero, integral_zero, neg_zero]
  have hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero
  have hφ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ φ x :=
    fun x _ ↦ hφ.differentiable one_ne_zero x
  have hφ_sq_cs : HasCompactSupport (fun x ↦ ‖∇ φ x‖ ^ 2) :=
    hφ_cs.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx]
  have hφ_sq_cont : Continuous (fun x ↦ ‖∇ φ x‖ ^ 2) :=
    Continuous.pow (Continuous.norm (hφ.continuous_gradient one_ne_zero)) 2
  have hd := hasDerivAt_dirichletEnergy hΩ.measurableSet hu_diff hφ_diff hu_int
    (integrableOn_inner_gradient_of_contDiffOn hΩ hu hφ hφ_cs hφ_supp)
    (hφ_sq_cont.integrable_of_hasCompactSupport hφ_sq_cs).integrableOn
  rwa [hcross_zero, mul_zero] at hd

private lemma bump_mul_integral_eq_zero_contradiction [BorelSpace E]
    [μ.IsAddHaarMeasure] {Ω : Set E} {f : E → ℝ} (hΩ : IsOpen Ω) (hf_cont : Continuous f)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hf_pos : 0 < f x₀)
    (hint : ∀ b : ContDiffBump x₀, tsupport b ⊆ Ω → ∫ x in Ω, b x * f x ∂μ = 0) : False := by
  obtain ⟨r, hr, hball_f⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (f x₀ / 2) (half_pos hf_pos)
  obtain ⟨δ, hδ, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let R : ℝ := min (r / 2) (δ / 2)
  have hR : 0 < R := lt_min (half_pos hr) (half_pos hδ)
  have hRr : R < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hRδ : R < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hb_supp : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    change Metric.closedBall x₀ R ⊆ Ω
    intro y hy
    exact hball_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hRδ))
  have hnonneg : ∀ x : E, 0 ≤ b x * f x := by
    intro x
    by_cases hxR : x ∈ Metric.closedBall x₀ R
    · have hdist : dist x x₀ < r := (Metric.mem_closedBall.mp hxR).trans_lt hRr
      have hfx : f x₀ / 2 ≤ f x := by
        have h1 := abs_sub_lt_iff.mp (hball_f hdist)
        linarith
      exact mul_nonneg b.nonneg (by linarith)
    · have hx_not : x ∉ tsupport b := by rwa [b.tsupport_eq]
      have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      simp [hb0]
  have hsub : Metric.ball x₀ (R / 2) ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self hR.le))).trans
      (by rwa [← b.tsupport_eq])
  have hle_int : ∫ x in Metric.ball x₀ (R / 2), b x * f x ∂μ ≤ ∫ x in Ω, b x * f x ∂μ :=
    setIntegral_mono_set
      ((b.continuous.mul hf_cont).integrable_of_hasCompactSupport
        (b.hasCompactSupport.mul_right)).integrableOn
      (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall fun x hx ↦ hsub hx)
  have hlower : ∫ x in Metric.ball x₀ (R / 2), (f x₀ / 2) ∂μ ≤
      ∫ x in Metric.ball x₀ (R / 2), b x * f x ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      ((b.continuous.mul hf_cont).integrable_of_hasCompactSupport
        (b.hasCompactSupport.mul_right)).integrableOn
      measurableSet_ball fun x hx ↦ ?_
    have hx_cl : x ∈ Metric.closedBall x₀ (R / 2) := Metric.ball_subset_closedBall hx
    have hbx : b x = 1 := b.one_of_mem_closedBall hx_cl
    have hdist : dist x x₀ < r := (Metric.mem_ball.mp hx).trans ((half_lt_self hR).trans hRr)
    have hfx : f x₀ / 2 ≤ f x := by
      have h1 := abs_sub_lt_iff.mp (hball_f hdist)
      linarith
    rw [hbx, one_mul]
    exact hfx
  rw [setIntegral_const, smul_eq_mul] at hlower
  have hvol_pos : 0 < μ.real (Metric.ball x₀ (R / 2)) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (half_pos hR))).ne'
      measure_ball_lt_top.ne
  have hpos_int : 0 < μ.real (Metric.ball x₀ (R / 2)) * (f x₀ / 2) :=
    mul_pos hvol_pos (half_pos hf_pos)
  linarith [hint b hb_supp]

/-- **Euler–Lagrange converse:** if `u ∈ C^2(Ω)` has finite Dirichlet energy on an open set `Ω`
and is a critical point of `dirichletEnergy μ Ω` for every smooth compactly supported test function
`φ` with `tsupport φ ⊆ Ω`, then `Δ u = 0` on `Ω` and `u` is harmonic on `Ω`. -/
theorem harmonicOnNhd_of_dirichletEnergy_critical [BorelSpace E]
    [μ.IsAddHaarMeasure] {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    (hcrit : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      HasDerivAt (fun t : ℝ ↦ dirichletEnergy μ Ω (u + t • φ)) 0 0) :
    (∀ x ∈ Ω, Δ u x = 0) ∧ InnerProductSpace.HarmonicOnNhd u Ω := by
  have horth : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, φ x * Δ u x ∂μ = 0 := by
    intro φ hφ hφ_cs hφ_supp
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_sq_cs : HasCompactSupport (fun x ↦ ‖∇ φ x‖ ^ 2) :=
      hφ_cs.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx]
    have hφ_sq_int : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) Ω μ :=
      (Continuous.pow (Continuous.norm
        (hφ1.continuous_gradient one_ne_zero)) 2).integrable_of_hasCompactSupport
          hφ_sq_cs |>.integrableOn
    have hd := hasDerivAt_dirichletEnergy hΩ.measurableSet
      (fun x hx ↦ (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero)
      (fun x _ ↦ hφ1.differentiable one_ne_zero x) hu_int
      (integrableOn_inner_gradient_of_contDiffOn hΩ hu hφ1 hφ_cs hφ_supp) hφ_sq_int
    have hderiv_zero : 2 * ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = 0 :=
      hd.unique (hcrit φ hφ hφ_cs hφ_supp)
    have hinner_zero : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = 0 := by linarith
    rw [setIntegral_inner_gradient_eq_neg_laplacian hΩ hu hφ1 hφ_cs hφ_supp] at hinner_zero
    linarith
  have hlap : ∀ x₀ ∈ Ω, Δ u x₀ = 0 := by
    intro x₀ hx₀
    by_contra hne
    obtain ⟨δ, hδ, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    have hcl_sub : Metric.closedBall x₀ (δ / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_Ω
    obtain ⟨u', hu'_cd, _, _, _, heq⟩ :=
      hu.exists_contDiff_eventuallyEq_on_isCompact (isCompact_closedBall x₀ (δ / 2)) hΩ hcl_sub
    have hlap_eq_ball : ∀ x ∈ Metric.ball x₀ (δ / 2), Δ u' x = Δ u x := fun x hx ↦
      laplacian_eq_of_eventuallyEq (heq x (Metric.ball_subset_closedBall hx))
    have hlap_x0 : Δ u' x₀ = Δ u x₀ :=
      hlap_eq_ball x₀ (Metric.mem_ball_self (half_pos hδ))
    have hbump_orth : ∀ b : ContDiffBump x₀, tsupport b ⊆ Metric.ball x₀ (δ / 2) →
        ∫ x in Metric.ball x₀ (δ / 2), b x * Δ u' x ∂μ = 0 := by
      intro b hb_supp
      have hb_Ω : tsupport b ⊆ Ω := hb_supp.trans (Metric.ball_subset_closedBall.trans hcl_sub)
      have h0 := horth b b.contDiff b.hasCompactSupport hb_Ω
      have hfun : ∀ x, b x * Δ u' x = b x * Δ u x := by
        intro x
        by_cases hx : x ∈ tsupport b
        · rw [hlap_eq_ball x (hb_supp hx)]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
      have hset1 : ∫ x in Metric.ball x₀ (δ / 2), b x * Δ u' x ∂μ = ∫ x, b x * Δ u x ∂μ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact integral_congr_ae (Eventually.of_forall hfun)
        · intro x hx
          have hnot : x ∉ tsupport b := fun h ↦ hx (hb_supp h)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      have hset2 : ∫ x in Ω, b x * Δ u x ∂μ = ∫ x, b x * Δ u x ∂μ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hnot : x ∉ tsupport b := fun h ↦ hx (hb_Ω h)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      rw [hset1, ← hset2, h0]
    rcases lt_or_gt_of_ne (hlap_x0.symm ▸ hne) with hneg | hpos
    · refine bump_mul_integral_eq_zero_contradiction (μ := μ) Metric.isOpen_ball
        hu'_cd.continuous_laplacian.neg (Metric.mem_ball_self (half_pos hδ))
        (neg_pos.mpr hneg) fun b hb_supp ↦ ?_
      have h0 := hbump_orth b hb_supp
      have hneg_eq : (fun x ↦ b x * (-Δ u') x) = fun x ↦ -(b x * Δ u' x) := by
        ext x; simp [mul_neg]
      rw [hneg_eq, integral_neg, h0, neg_zero]
    · exact bump_mul_integral_eq_zero_contradiction (μ := μ) Metric.isOpen_ball
        hu'_cd.continuous_laplacian (Metric.mem_ball_self (half_pos hδ)) hpos hbump_orth
  exact ⟨hlap, fun x hx ↦
    ⟨hu.contDiffAt (hΩ.mem_nhds hx), Filter.eventually_of_mem (hΩ.mem_nhds hx) hlap⟩⟩

/-- **Dirichlet's principle (classical `C^2` minimization):** if `u ∈ C^2(Ω)` satisfies
`Δ u = 0` on an open set `Ω` with finite Dirichlet energy, then `u` minimizes `dirichletEnergy μ Ω`
among all `v ∈ C^2(Ω)` whose difference `v - u` is compactly supported inside `Ω`. -/
theorem dirichletEnergy_le_of_harmonicOnNhd [BorelSpace E] [μ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hlap : ∀ x ∈ Ω, Δ u x = 0)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    (hv : ContDiffOn ℝ 2 v Ω)
    (hcs : HasCompactSupport (v - u)) (hsupp : tsupport (v - u) ⊆ Ω) :
    dirichletEnergy μ Ω v = dirichletEnergy μ Ω u + dirichletEnergy μ Ω (v - u) ∧
      dirichletEnergy μ Ω u ≤ dirichletEnergy μ Ω v := by
  let φ : E → ℝ := v - u
  have hφ : ContDiff ℝ 2 φ := contDiff_sub_of_contDiffOn_tsupport hΩ hu hv hsupp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hφ_sq_cs : HasCompactSupport (fun x ↦ ‖∇ φ x‖ ^ 2) :=
    hcs.mono_of_forall_gradient fun x _ hgx ↦ by
      change ‖∇ (v - u) x‖ ^ 2 = 0
      simp [hgx]
  have hφ_sq_int : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) Ω μ :=
    (Continuous.pow (Continuous.norm
      (hφ1.continuous_gradient one_ne_zero)) 2).integrable_of_hasCompactSupport
        hφ_sq_cs |>.integrableOn
  have hv_eq : v = u + (1 : ℝ) • φ := by
    ext x; simp [φ]
  have hexp := dirichletEnergy_add_smul hΩ.measurableSet
    (fun x hx ↦ (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero)
    (fun x _ ↦ hφ.differentiable two_ne_zero x) hu_int
    (integrableOn_inner_gradient_of_contDiffOn hΩ hu hφ1 hcs hsupp) hφ_sq_int 1
  rw [← hv_eq] at hexp
  have horth : ∫ x in Ω, ⟪∇ u x, ∇ φ x⟫_ℝ ∂μ = 0 := by
    rw [setIntegral_inner_gradient_eq_neg_laplacian hΩ hu hφ1 hcs hsupp]
    have hzero : EqOn (fun x ↦ φ x * Δ u x) (fun _ ↦ 0) Ω := fun x hx ↦ by simp [hlap x hx]
    rw [MeasureTheory.setIntegral_congr_fun hΩ.measurableSet hzero, integral_zero, neg_zero]
  rw [horth] at hexp
  have hid : dirichletEnergy μ Ω v = dirichletEnergy μ Ω u + dirichletEnergy μ Ω (v - u) := by
    linarith
  exact ⟨hid, by linarith [dirichletEnergy_nonneg μ Ω (v - u)]⟩

/-- **Dirichlet's principle (classical `C^2` uniqueness):** on a proper connected open set
`Ω ⊂ E`, any minimizer `v ∈ C^2(Ω)` achieving `dirichletEnergy μ Ω v = dirichletEnergy μ Ω u`
with `tsupport (v - u) ⊆ Ω` coincides with `u` on `closure Ω`. -/
theorem eqOn_closure_of_harmonicOnNhd_dirichletEnergy_eq [BorelSpace E]
    [μ.IsAddHaarMeasure] {Ω : Set E} {u v : E → ℝ} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hne_univ : Ω ≠ Set.univ) (hu : ContDiffOn ℝ 2 u Ω) (hlap : ∀ x ∈ Ω, Δ u x = 0)
    (hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω μ)
    (hv : ContDiffOn ℝ 2 v Ω)
    (hcs : HasCompactSupport (v - u)) (hsupp : tsupport (v - u) ⊆ Ω)
    (heq : dirichletEnergy μ Ω v = dirichletEnergy μ Ω u) :
    Set.EqOn v u (closure Ω) := by
  have hdiff_energy : dirichletEnergy μ Ω (v - u) = 0 := by
    linarith [(dirichletEnergy_le_of_harmonicOnNhd hΩ hu hlap hu_int hv hcs hsupp).1]
  have hφ_cd : ContDiff ℝ 2 (v - u) := contDiff_sub_of_contDiffOn_tsupport hΩ hu hv hsupp
  have hφ_cont : Continuous (fun x ↦ ‖∇ (v - u) x‖ ^ 2) :=
    Continuous.pow (Continuous.norm (hφ_cd.continuous_gradient two_ne_zero)) 2
  have hφ_sq_cs : HasCompactSupport (fun x ↦ ‖∇ (v - u) x‖ ^ 2) :=
    hcs.mono_of_forall_gradient fun x _ hgx ↦ by simp [hgx]
  have hgrad0 : ∀ x ∈ Ω, ∇ (v - u) x = 0 := by
    intro x hx
    by_contra hne
    have hpos0 : 0 < ‖∇ (v - u) x‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
    obtain ⟨r₁, hr₁, hball_f⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (‖∇ (v - u) x‖ ^ 2 / 2)
        (half_pos hpos0)
    obtain ⟨r₂, hr₂, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x hx
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub : Metric.ball x r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hball_Ω
    have hint_Ω : IntegrableOn (fun z ↦ ‖∇ (v - u) z‖ ^ 2) Ω μ :=
      (hφ_cont.integrable_of_hasCompactSupport hφ_sq_cs).integrableOn
    have h1 : ∫ z in Metric.ball x r, ‖∇ (v - u) z‖ ^ 2 ∂μ ≤
        ∫ z in Ω, ‖∇ (v - u) z‖ ^ 2 ∂μ :=
      setIntegral_mono_set hint_Ω (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun z hz ↦ hsub hz)
    have h2 : ∫ z in Metric.ball x r, (‖∇ (v - u) x‖ ^ 2 / 2) ∂μ ≤
        ∫ z in Metric.ball x r, ‖∇ (v - u) z‖ ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_Ω.mono_set hsub) measurableSet_ball fun z hz ↦ ?_
      have hd : dist z x < r₁ := (Metric.mem_ball.mp hz).trans_le (min_le_left r₁ r₂)
      have h3 := abs_sub_lt_iff.mp (hball_f hd)
      linarith
    rw [setIntegral_const, smul_eq_mul] at h2
    have hvol : 0 < μ.real (Metric.ball x r) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)).ne'
        measure_ball_lt_top.ne
    have hpos_int : 0 < μ.real (Metric.ball x r) * (‖∇ (v - u) x‖ ^ 2 / 2) :=
      mul_pos hvol (half_pos hpos0)
    rw [dirichletEnergy_def] at hdiff_energy
    linarith
  have hfderiv0 : ∀ x ∈ Ω, fderiv ℝ (v - u) x = 0 :=
    fun x hx ↦ TauCeti.gradient_eq_zero_iff.mp (hgrad0 x hx)
  have hconst : ∀ x ∈ Ω, ∀ y ∈ Ω, (v - u) x = (v - u) y :=
    fun x hx y hy ↦ hΩ.is_const_of_fderiv_eq_zero hconn.isPreconnected
      (hφ_cd.differentiable two_ne_zero).differentiableOn hfderiv0 hx hy
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hcl_eq : closure Ω = Ω := by
      rw [closure_eq_interior_union_frontier, hΩ.interior_eq, hempty, Set.union_empty]
    have hclopen : IsClopen Ω := ⟨hcl_eq ▸ isClosed_closure, hΩ⟩
    exact hne_univ (hclopen.eq_univ hconn.nonempty)
  obtain ⟨y₀, hy₀_fr⟩ := hfr_ne
  have hy₀_not_Ω : y₀ ∉ Ω := by
    rw [frontier, hΩ.interior_eq] at hy₀_fr
    exact hy₀_fr.2
  have hy₀_zero : (v - u) y₀ = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy₀_not_Ω (hsupp h)
  have hzero_Ω : ∀ x ∈ Ω, (v - u) x = 0 := by
    intro x hx
    have hlim : Tendsto (v - u) (𝓝[Ω] y₀) (𝓝 ((v - u) x)) := by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hconst z hz x hx
    have hlim' : Tendsto (v - u) (𝓝[Ω] y₀) (𝓝 ((v - u) y₀)) :=
      (hφ_cd.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hne_nhds : (𝓝[Ω] y₀).NeBot := _root_.mem_closure_iff_nhdsWithin_neBot.mp hy₀_fr.1
    exact (tendsto_nhds_unique hlim hlim').trans hy₀_zero
  have hzero_cl : Set.EqOn (v - u) 0 (closure Ω) :=
    Set.EqOn.of_subset_closure hzero_Ω hφ_cd.continuous.continuousOn continuousOn_const
      subset_closure Subset.rfl
  exact fun x hx ↦ sub_eq_zero.mp (hzero_cl hx)

end DirichletEnergy

section SobolevDirichlet

variable {n : ℕ}

/-- Sobolev `W^{1,2}(Ω)` Dirichlet energy `∫ x in Ω, ‖W1p.gradient u x‖ ^ 2`. -/
def sobolevDirichletEnergy {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2

theorem sobolevDirichletEnergy_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : TauCeti.W1p volume Ω 2) :
    sobolevDirichletEnergy u = ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  rfl

@[simp]
theorem sobolevDirichletEnergy_eq_norm_sq {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : TauCeti.W1p volume Ω 2) :
    sobolevDirichletEnergy u = ‖TauCeti.W1p.gradient u‖ ^ 2 :=
  TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u

/-- Weak harmonicity in `W^{1,2}(Ω)`: `u` is orthogonal in `W^{1,2}` gradient inner product to
every homogeneous-trace test function `φ ∈ W^{1,2}_0(Ω)`. -/
def IsWeakHarmonic {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : TauCeti.W1p volume Ω 2) : Prop :=
  ∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2, ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ = 0

theorem isWeakHarmonic_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : TauCeti.W1p volume Ω 2) :
    IsWeakHarmonic u =
      ∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2,
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ = 0 := by
  rfl

@[simp, grind =]
theorem isWeakHarmonic_iff {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : TauCeti.W1p volume Ω 2} :
    IsWeakHarmonic u ↔
      ∀ φ ∈ TauCeti.w1p0Submodule volume Ω 2,
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient φ⟫_ℝ = 0 := by
  rfl

/-- **Sobolev `W^{1,2}_0` Dirichlet minimization:** if `u ∈ W^{1,2}(Ω)` is weakly harmonic and
`v - u ∈ W^{1,2}_0(Ω)`, then `E(v) = E(u) + E(v - u) ≥ E(u)`. -/
theorem sobolevDirichletEnergy_le_of_isWeakHarmonic
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u v : TauCeti.W1p volume Ω 2} (hu : IsWeakHarmonic u)
    (hvu : v - u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    sobolevDirichletEnergy v = sobolevDirichletEnergy u + sobolevDirichletEnergy (v - u) ∧
      sobolevDirichletEnergy u ≤ sobolevDirichletEnergy v := by
  rw [sobolevDirichletEnergy_eq_norm_sq, sobolevDirichletEnergy_eq_norm_sq,
    sobolevDirichletEnergy_eq_norm_sq]
  have hgrad : TauCeti.W1p.gradient v =
      TauCeti.W1p.gradient u + TauCeti.W1p.gradient (v - u) := by
    rw [TauCeti.W1p.gradient_sub, add_sub_cancel]
  have horth : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (v - u)⟫_ℝ = 0 := hu (v - u) hvu
  have hpyth : ‖TauCeti.W1p.gradient v‖ ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖TauCeti.W1p.gradient (v - u)‖ ^ 2 := by
    rw [hgrad, norm_add_sq_real, horth]
    ring
  exact ⟨hpyth, by linarith [sq_nonneg ‖TauCeti.W1p.gradient (v - u)‖]⟩

/-- **Sobolev `W^{1,2}_0` uniqueness via Poincaré inequality:** on a bounded open set
`Ω ⊆ Metric.ball c R`, a weakly harmonic function `u` is the unique minimizer of
`sobolevDirichletEnergy` in its boundary-trace class `u + W^{1,2}_0(Ω)`. -/
theorem eq_of_isWeakHarmonic_le_sobolevDirichletEnergy
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {u v : TauCeti.W1p volume Ω 2} (hu : IsWeakHarmonic u)
    (hvu : v - u ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hle : sobolevDirichletEnergy v ≤ sobolevDirichletEnergy u) :
    v = u := by
  have hpyth := (sobolevDirichletEnergy_le_of_isWeakHarmonic hu hvu).1
  rw [sobolevDirichletEnergy_eq_norm_sq, sobolevDirichletEnergy_eq_norm_sq,
    sobolevDirichletEnergy_eq_norm_sq] at hpyth
  rw [sobolevDirichletEnergy_eq_norm_sq, sobolevDirichletEnergy_eq_norm_sq] at hle
  have hgrad_sq : ‖TauCeti.W1p.gradient (v - u)‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (v - u)‖]
  have hgrad_zero : TauCeti.W1p.gradient (v - u) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad_sq)
  have hpoincare := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hvu
  rw [hgrad_zero, norm_zero, mul_zero] at hpoincare
  have hval_zero : TauCeti.W1p.value (v - u) = 0 :=
    norm_le_zero_iff.mp hpoincare
  have hval_eq : TauCeti.W1p.value v = TauCeti.W1p.value u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [TauCeti.W1p.value_sub_ae v u,
      MeasureTheory.Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))] with x hx1 hx2
    have h0 : TauCeti.W1p.value (v - u) x = 0 := by
      rw [hval_zero, hx2, Pi.zero_apply]
    have hdiff : TauCeti.W1p.value v x - TauCeti.W1p.value u x = 0 := by
      linarith [show TauCeti.W1p.value (v - u) x =
        TauCeti.W1p.value v x - TauCeti.W1p.value u x from hx1]
    exact sub_eq_zero.mp hdiff
  have hgrad_eq : TauCeti.W1p.gradient v = TauCeti.W1p.gradient u := by
    apply sub_eq_zero.mp
    rw [← TauCeti.W1p.gradient_sub]
    exact hgrad_zero
  exact TauCeti.W1p.ext hval_eq hgrad_eq

end SobolevDirichlet

section NoiseOscillation

/-- Oscillation `osc_S(u) = sSup (u '' S) - sInf (u '' S)` of `u : E → ℝ` on a set `S`. -/
def oscillation {E : Type*} (S : Set E) (u : E → ℝ) : ℝ :=
  sSup (u '' S) - sInf (u '' S)

theorem oscillation_def {E : Type*} (S : Set E) (u : E → ℝ) :
    oscillation S u = sSup (u '' S) - sInf (u '' S) := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Oscillation / noise damping:** on a nonempty bounded open domain `Ω`, the oscillation of a
harmonic function on `closure Ω` and on `Ω` equals its oscillation on `frontier Ω` (eliminating
interior spikes). -/
theorem oscillation_closure_eq_oscillation_frontier [Nontrivial E] {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : InnerProductSpace.HarmonicOnNhd u Ω) :
    oscillation (closure Ω) u = oscillation (frontier Ω) u ∧
      oscillation Ω u = oscillation (frontier Ω) u := by
  rw [oscillation_def, oscillation_def, oscillation_def,
    sSup_image_closure_eq_sSup_image_frontier hΩ hbdd hne hcont hu,
    sInf_image_closure_eq_sInf_image_frontier hΩ hbdd hne hcont hu,
    sSup_image_eq_sSup_image_frontier hΩ hbdd hne hcont hu,
    sInf_image_eq_sInf_image_frontier hΩ hbdd hne hcont hu]
  exact ⟨rfl, rfl⟩

/-- Harmonic smoothing never increases oscillation: if `w` is a noisy continuous function on
`closure Ω` agreeing with the harmonic reconstruction `u` on `frontier Ω`, then
`oscillation (closure Ω) u ≤ oscillation (closure Ω) w`. -/
theorem oscillation_le_of_eqOn_frontier [Nontrivial E] {Ω : Set E} {u w : E → ℝ}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hu_cont : ContinuousOn u (closure Ω)) (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hw_cont : ContinuousOn w (closure Ω)) (hbdry : Set.EqOn u w (frontier Ω)) :
    oscillation (closure Ω) u ≤ oscillation (closure Ω) w := by
  rw [(oscillation_closure_eq_oscillation_frontier hΩ hbdd hne hu_cont hu).1,
    oscillation_def, oscillation_def, hbdry.image_eq]
  have hbdd_cl : BddAbove (w '' closure Ω) := hbdd.isCompact_closure.bddAbove_image hw_cont
  have hbdd_below_cl : BddBelow (w '' closure Ω) := hbdd.isCompact_closure.bddBelow_image hw_cont
  have hne_fr : (w '' frontier Ω).Nonempty := (nonempty_frontier_of_isBounded hbdd hne).image w
  exact sub_le_sub (csSup_le_csSup hbdd_cl hne_fr (image_mono frontier_subset_closure))
    (csInf_le_csInf hbdd_below_cl hne_fr (image_mono frontier_subset_closure))

end NoiseOscillation

/-! ### 2. Section 4, Step 2: Harmonic Data Interpolation and 2D Circle Arc-Length Mean Value -/

/-- **2D circle arc-length mean value property (`main.tex` line 701):** for `u` harmonic on
`Ω ⊆ ℝ²` and `closedBall x₀ r ⊆ Ω` (`0 < r`), integrating `u` against the circular arc-length
element `r dθ` and dividing by the circumference `2πr` recovers `u(x₀)`. -/
theorem arcLength_circle_mean_value {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ Ω) :
    (2 * Real.pi * r)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (x₀ + polarPoint r θ) * r = u x₀ := by
  have hmean := integral_angle_eq_of_harmonicOnNhd_euclideanTwo hu hr hball
  have hpt : ∀ θ : ℝ, polarPoint r θ = r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    intro θ
    ext i
    fin_cases i <;> simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_mul_const]
  have hr0 : r ≠ 0 := hr.ne'
  calc
    (2 * Real.pi * r)⁻¹ *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (x₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) * r) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u (x₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by
      field_simp [hr0]
    _ = u x₀ := hmean

/-- Harmonic data interpolant on the planar disc `Metric.ball x₀ R` extending continuous
`2π`-periodic boundary intensity `g` from `Metric.sphere x₀ R`. -/
def discInterpolant (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if x ∈ Metric.sphere x₀ R then discBoundaryLift g (x - x₀)
    else discSeparationCartesian R g (x - x₀)

theorem discInterpolant_def (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    discInterpolant x₀ R g x = by
      classical
      exact if x ∈ Metric.sphere x₀ R then discBoundaryLift g (x - x₀)
        else discSeparationCartesian R g (x - x₀) := by
  rfl

theorem discInterpolant_apply_of_mem_sphere {x₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (g : ℝ → ℝ) (hx : x ∈ Metric.sphere x₀ R) :
    discInterpolant x₀ R g x = discBoundaryLift g (x - x₀) := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

theorem discInterpolant_apply_of_mem_ball {x₀ x : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (g : ℝ → ℝ) (hx : x ∈ Metric.ball x₀ R) :
    discInterpolant x₀ R g x = discSeparationCartesian R g (x - x₀) := by
  classical
  have hnot : x ∉ Metric.sphere x₀ R := Set.disjoint_right.mp Metric.sphere_disjoint_ball hx
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot

/-- Interior harmonicity of `discInterpolant x₀ R g` on `Metric.ball x₀ R`. -/
theorem harmonicOnNhd_discInterpolant {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) :
    InnerProductSpace.HarmonicOnNhd (discInterpolant x₀ R g) (Metric.ball x₀ R) := by
  have hharm0 : InnerProductSpace.HarmonicOnNhd (discSeparationCartesian R g) (Metric.ball 0 R) :=
    harmonicOnNhd_discSeparationCartesian hR hg_per (hg_cont.intervalIntegrable _ _)
  have hshift : InnerProductSpace.HarmonicOnNhd (fun x ↦ discSeparationCartesian R g (x + (-x₀)))
      ((fun x ↦ x + (-x₀)) ⁻¹' Metric.ball 0 R) :=
    (TauCeti.harmonicOnNhd_comp_add_right_iff (-x₀)).mpr hharm0
  have hpre : (fun x ↦ x + (-x₀)) ⁻¹' Metric.ball 0 R = Metric.ball x₀ R := by
    ext x
    simp [sub_eq_add_neg, dist_eq_norm]
  rw [hpre] at hshift
  intro x hx
  have hev : discInterpolant x₀ R g =ᶠ[𝓝 x] fun y ↦ discSeparationCartesian R g (y + (-x₀)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [discInterpolant_apply_of_mem_ball g hy, sub_eq_add_neg]
  exact (harmonicAt_congr_nhds hev).mpr (hshift x hx)

/-- Closed-disc continuity of `discInterpolant x₀ R g` on `Metric.closedBall x₀ R`. -/
theorem continuousOn_discInterpolant {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) :
    ContinuousOn (discInterpolant x₀ R g) (Metric.closedBall x₀ R) := by
  have hball_cont : ContinuousOn (discInterpolant x₀ R g) (Metric.ball x₀ R) :=
    (harmonicOnNhd_discInterpolant hR hg_cont hg_per).continuousOn
  have hsphere_cont : ContinuousOn (discInterpolant x₀ R g) (Metric.sphere x₀ R) := by
    refine ((continuousOn_discBoundaryLift_sphere hg_cont hg_per hR).comp
      (continuous_sub_right x₀).continuousOn ?_).congr ?_
    · intro x hx
      simpa [mem_sphere_zero_iff_norm, dist_eq_norm] using hx
    · intro x hx
      change discInterpolant x₀ R g x = discBoundaryLift g (x - x₀)
      exact discInterpolant_apply_of_mem_sphere g hx
  rw [← Metric.ball_union_sphere]
  intro x hx
  rcases hx with hx_ball | hx_sph
  · exact (hball_cont.continuousAt (isOpen_ball.mem_nhds hx_ball)).continuousWithinAt
  · refine ContinuousWithinAt.union ?_ (hsphere_cont x hx_sph)
    rw [ContinuousWithinAt, discInterpolant_apply_of_mem_sphere g hx_sph]
    have hx_sph0 : x - x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [mem_sphere_zero_iff_norm, dist_eq_norm] using hx_sph
    have htend0 := tendsto_discSeparationCartesian_boundary hR hg_cont hg_per hx_sph0
    have hmap : Tendsto (fun y ↦ y - x₀) (𝓝[Metric.ball x₀ R] x) (𝓝[Metric.ball 0 R] (x - x₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_sub_right x₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [mem_ball_zero_iff, dist_eq_norm] using hy
    refine (htend0.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (discInterpolant_apply_of_mem_ball g hy).symm

/-- **Existence and uniqueness of smooth disc data interpolation:** for `0 < R` and continuous
`2π`-periodic boundary intensity `g`, `discInterpolant x₀ R g` is the unique function continuous on
`closedBall x₀ R` and harmonic on `ball x₀ R` matching `discBoundaryLift g (· - x₀)` on
`sphere x₀ R`. -/
theorem discInterpolant_dirichlet_unique {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi)) :
    InnerProductSpace.HarmonicOnNhd (discInterpolant x₀ R g) (Metric.ball x₀ R) ∧
      ContinuousOn (discInterpolant x₀ R g) (Metric.closedBall x₀ R) ∧
      (∀ x ∈ Metric.sphere x₀ R, discInterpolant x₀ R g x = discBoundaryLift g (x - x₀)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        InnerProductSpace.HarmonicOnNhd v (Metric.ball x₀ R) →
        ContinuousOn v (Metric.closedBall x₀ R) →
        (∀ x ∈ Metric.sphere x₀ R, v x = discBoundaryLift g (x - x₀)) →
        Set.EqOn v (discInterpolant x₀ R g) (Metric.closedBall x₀ R)) := by
  refine ⟨harmonicOnNhd_discInterpolant hR hg_cont hg_per,
    continuousOn_discInterpolant hR hg_cont hg_per,
    fun x hx ↦ discInterpolant_apply_of_mem_sphere g hx, ?_⟩
  intro v hv_harm hv_cont hv_bdry
  exact eqOn_closedBall_of_harmonicOnNhd_ball_eqOn_sphere hR hv_cont
    (continuousOn_discInterpolant hR hg_cont hg_per) hv_harm
    (harmonicOnNhd_discInterpolant hR hg_cont hg_per)
    fun x hx ↦ by rw [hv_bdry x hx, discInterpolant_apply_of_mem_sphere g hx]

/-! ### 3. Section 4, Step 3: Arbitrary-Resolution Smoothness and Dynamic-Range Preservation -/

section ResolutionSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Real-analytic interior regularity (`main.tex` line 718):** every harmonic function on `Ω` is
real-analytic on `Ω`. -/
theorem analyticOnNhd_of_harmonicOnNhd {Ω : Set E} {u : E → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) :
    AnalyticOnNhd ℝ u Ω :=
  hu.analyticOnNhd

/-- **Arbitrary-resolution `C^ω` / `C^∞` smoothness (`main.tex` line 718):** every harmonic
interpolant on `Ω` is `ContDiffOn ℝ ⊤` (analytic `ω`, hence `C^∞` of every order). -/
theorem contDiffOn_top_of_harmonicOnNhd {Ω : Set E} {u : E → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) :
    ContDiffOn ℝ ⊤ u Ω :=
  fun x hx ↦ (hu x hx).analyticAt.contDiffAt.contDiffWithinAt

/-- **`C^∞` interior smoothness:** every harmonic function on `Ω` is `ContDiffOn ℝ ∞ u Ω`. -/
theorem contDiffOn_infty_of_harmonicOnNhd {Ω : Set E} {u : E → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u Ω) :
    ContDiffOn ℝ ∞ u Ω :=
  fun x hx ↦ (hu x hx).analyticAt.contDiffAt.contDiffWithinAt

/-- **Dynamic-range preservation (`main.tex` lines 714–718):** on a nonempty bounded open domain
`Ω`, a harmonic image reconstruction `u` matching `g` on `frontier Ω` stays everywhere within
`[sInf (g '' frontier Ω), sSup (g '' frontier Ω)]` (no overshoot or undershoot artifacts). -/
theorem mem_Icc_sInf_sSup_frontier [Nontrivial E] {Ω : Set E} {u g : E → ℝ}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hcont : ContinuousOn u (closure Ω)) (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    (hbdry : Set.EqOn u g (frontier Ω)) :
    ∀ x ∈ closure Ω, u x ∈ Set.Icc (sInf (g '' frontier Ω)) (sSup (g '' frontier Ω)) := by
  intro x hx
  have hbdd_above : BddAbove (u '' closure Ω) := hbdd.isCompact_closure.bddAbove_image hcont
  have hbdd_below : BddBelow (u '' closure Ω) := hbdd.isCompact_closure.bddBelow_image hcont
  rw [← hbdry.image_eq,
    ← sInf_image_closure_eq_sInf_image_frontier hΩ hbdd hne hcont hu,
    ← sSup_image_closure_eq_sSup_image_frontier hΩ hbdd hne hcont hu]
  exact ⟨csInf_le hbdd_below (mem_image_of_mem u hx), le_csSup hbdd_above (mem_image_of_mem u hx)⟩

end ResolutionSmoothness

/-! ### 4. Section 1.2.1: Quadratic-Perturbation Maximum Principle and Errata Witnesses -/

/-- Laplacian of `y ↦ ‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` equals `4`. -/
theorem laplacian_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
  rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  norm_num

/-- Laplacian of `y ↦ w y + c * ‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` equals `Δ w x + 4 * c`. -/
theorem laplacian_add_const_mul_norm_sq_fin2 {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (c : ℝ) (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y + c * ‖y‖ ^ 2) x = Δ w x + 4 * c := by
  have h := TauCeti.laplacian_add_const_smul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) c hw
  simp only [smul_eq_mul, finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
  linarith

/-- Laplacian of `y ↦ w y - c * ‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` equals `Δ w x - 4 * c`. -/
theorem laplacian_sub_const_mul_norm_sq_fin2 {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (c : ℝ) (hw : ContDiffAt ℝ 2 w x) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y - c * ‖y‖ ^ 2) x = Δ w x - 4 * c := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y - c * ‖y‖ ^ 2) =
      fun y ↦ w y + (-c) * ‖y‖ ^ 2 := by
    ext y; ring
  rw [heq, laplacian_add_const_mul_norm_sq_fin2 (-c) hw]
  ring

/-- **Source erratum witness for Section 1.2.1 Case 1 (`arXiv:2508.11896v1`, lines 225–261):**
for `ε < 0`, `v(x) = w(x) - ε ‖x‖^2` has `Δ v = Δ w - 4 ε = -4 ε > 0` (NOT `4 ε < 0`), and on
`w ≡ 0` (which attains a local maximum at `0`), `v(x) = -ε ‖x‖^2` has a strict local minimum at `0`
and is NOT a local maximum at `0`. -/
theorem section121_case1_sign_and_extremum_witness {ε : ℝ} (hε : ε < 0) :
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x - ε * ‖x‖ ^ 2
    Δ v 0 = -4 * ε ∧ 0 < Δ v 0 ∧ Δ v 0 ≠ 4 * ε ∧
      IsLocalMax w 0 ∧ ¬ IsLocalMax v 0 ∧ IsLocalMin v 0 := by
  intro w v
  have hlap : Δ v 0 = -4 * ε := by
    have h := laplacian_sub_const_mul_norm_sq_fin2 (w := w) (x := 0) ε contDiffAt_const
    have hw0 : Δ w 0 = 0 := by simp [w]
    linarith
  have hpos : 0 < Δ v 0 := by linarith
  have hne : Δ v 0 ≠ 4 * ε := by linarith
  have hw_max : IsLocalMax w 0 := isLocalMax_const
  have hv_not_max : ¬ IsLocalMax v 0 :=
    TauCeti.not_isLocalMax_of_laplacian_pos
      (contDiffAt_const.sub (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt))) hpos
  have hv_min : IsLocalMin v 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change v 0 ≤ v x
    simp only [v, w, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_sub]
    have hneg_eps : 0 ≤ -ε := by linarith
    nlinarith [sq_nonneg ‖x‖]
  exact ⟨hlap, hpos, hne, hw_max, hv_not_max, hv_min⟩

/-- **Source erratum witness for Section 1.2.1 Case 2 (`arXiv:2508.11896v1`, lines 266–297):**
for `ε < 0`, `v(x) = w(x) + ε ‖x‖^2` has `Δ v = Δ w + 4 ε = 4 ε < 0` (neither harmonic nor
`-4 ε < 0`), and on `w ≡ 0` (which attains a local minimum at `0`), `v(x) = ε ‖x‖^2` has a strict
local maximum at `0` and is NOT a local minimum at `0`. -/
theorem section121_case2_harmonicity_and_sign_witness {ε : ℝ} (hε : ε < 0) :
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x + ε * ‖x‖ ^ 2
    Δ v 0 = 4 * ε ∧ Δ v 0 < 0 ∧ Δ v 0 ≠ 0 ∧ Δ v 0 ≠ -4 * ε ∧
      IsLocalMin w 0 ∧ ¬ IsLocalMin v 0 ∧ IsLocalMax v 0 := by
  intro w v
  have hlap : Δ v 0 = 4 * ε := by
    have h := laplacian_add_const_mul_norm_sq_fin2 (w := w) (x := 0) ε contDiffAt_const
    have hw0 : Δ w 0 = 0 := by simp [w]
    linarith
  have hneg : Δ v 0 < 0 := by linarith
  have hne0 : Δ v 0 ≠ 0 := by linarith
  have hne_neg : Δ v 0 ≠ -4 * ε := by linarith
  have hw_min : IsLocalMin w 0 := isLocalMin_const
  have hv_not_min : ¬ IsLocalMin v 0 :=
    TauCeti.not_isLocalMin_of_laplacian_neg
      (contDiffAt_const.add (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt))) hneg
  have hv_max : IsLocalMax v 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change v x ≤ v 0
    simp only [v, w, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    nlinarith [sq_nonneg ‖x‖]
  exact ⟨hlap, hneg, hne0, hne_neg, hw_min, hv_not_min, hv_max⟩

/-- Repaired quadratic perturbation (upper): for `δ > 0` and `0 ≤ Δ w x` (subharmonic/harmonic),
`w y + δ * ‖y‖ ^ 2` cannot have a local maximum at `x`. -/
theorem not_isLocalMax_add_pos_mul_norm_sq {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hw : ContDiffAt ℝ 2 w x) (hlap : 0 ≤ Δ w x)
    (hδ : 0 < δ) :
    ¬ IsLocalMax (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y + δ * ‖y‖ ^ 2) x := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y + δ * ‖y‖ ^ 2) x :=
    hw.add (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt))
  have hpos : 0 < Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y + δ * ‖y‖ ^ 2) x := by
    rw [laplacian_add_const_mul_norm_sq_fin2 δ hw]
    linarith
  exact TauCeti.not_isLocalMax_of_laplacian_pos hcd hpos

/-- Repaired quadratic perturbation (lower): for `δ > 0` and `Δ w x ≤ 0` (superharmonic/harmonic),
`w y - δ * ‖y‖ ^ 2` cannot have a local minimum at `x`. -/
theorem not_isLocalMin_sub_pos_mul_norm_sq {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hw : ContDiffAt ℝ 2 w x) (hlap : Δ w x ≤ 0)
    (hδ : 0 < δ) :
    ¬ IsLocalMin (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y - δ * ‖y‖ ^ 2) x := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y - δ * ‖y‖ ^ 2) x :=
    hw.sub (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt))
  have hneg : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ w y - δ * ‖y‖ ^ 2) x < 0 := by
    rw [laplacian_sub_const_mul_norm_sq_fin2 δ hw]
    linarith
  exact TauCeti.not_isLocalMin_of_laplacian_neg hcd hneg

/-- **Repaired Section 1.2.1 Weak Maximum Principle via quadratic perturbation `w(x) + δ ‖x‖^2`:**
on a bounded open set `U ⊆ EuclideanSpace ℝ (Fin 2)`, if `w` is continuous on `closure U`, `C^2`
with `0 ≤ Δ w` (subharmonic, in particular harmonic) on `U`, and `w ≤ M` on `frontier U`, then
`w ≤ M` on `closure U`. -/
theorem weak_max_principle_via_quadratic_perturbation {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn w (closure U)) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (hlap : ∀ x ∈ U, 0 ≤ Δ w x) (hbdry : ∀ y ∈ frontier U, w y ≤ M) :
    ∀ x ∈ closure U, w x ≤ M := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨R, hR_sub⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hR_cl : closure U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
    closure_minimal hR_sub Metric.isClosed_closedBall
  let C : ℝ := (max R 0) ^ 2
  have hnorm_le : ∀ y ∈ closure U, ‖y‖ ^ 2 ≤ C := by
    intro y hy
    have h1 : ‖y‖ ≤ R := by simpa [dist_zero_right] using hR_cl hy
    have h2 : ‖y‖ ≤ max R 0 := h1.trans (le_max_left R 0)
    exact pow_le_pow_left₀ (norm_nonneg y) h2 2
  have hdelta_bound : ∀ δ : ℝ, 0 < δ → ∀ x ∈ closure U, w x ≤ M + δ * C := by
    intro δ hδ x hx
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ w y + δ * ‖y‖ ^ 2
    have hv_cont : ContinuousOn v (closure U) :=
      hcont.add (continuousOn_const.mul (contDiff_norm_sq ℝ (n := 2)).continuous.continuousOn)
    obtain ⟨x_max, hx_max_cl, hmax⟩ :=
      hbdd.isCompact_closure.exists_isMaxOn (hne.mono subset_closure) hv_cont
    have hx_max_not_U : x_max ∉ U := by
      intro hx_in
      have hloc : IsLocalMax v x_max :=
        hmax.isLocalMax (mem_nhds_iff.mpr ⟨U, subset_closure, hU, hx_in⟩)
      exact not_isLocalMax_add_pos_mul_norm_sq (hcd x_max hx_in) (hlap x_max hx_in) hδ hloc
    have hx_max_fr : x_max ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hx_max_cl, hx_max_not_U⟩
    calc
      w x ≤ v x := by
        dsimp [v]
        nlinarith [sq_nonneg ‖x‖]
      _ ≤ v x_max := hmax hx
      _ = w x_max + δ * ‖x_max‖ ^ 2 := rfl
      _ ≤ M + δ * C := add_le_add (hbdry x_max hx_max_fr)
        (mul_le_mul_of_nonneg_left (hnorm_le x_max hx_max_cl) hδ.le)
  intro x hx
  have htend : Tendsto (fun k : ℕ ↦ M + ((k : ℝ) + 1)⁻¹ * C) atTop (𝓝 M) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hinv.mul_const C)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
    hdelta_bound ((k : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity)) x hx)

/-- **Repaired Section 1.2.1 Weak Minimum Principle via quadratic perturbation:** on a bounded
open set `U ⊆ EuclideanSpace ℝ (Fin 2)`, if `w` is continuous on `closure U`, `C^2` with `Δ w ≤ 0`
(superharmonic, in particular harmonic) on `U`, and `m ≤ w` on `frontier U`, then `m ≤ w` on
`closure U`. -/
theorem weak_min_principle_via_quadratic_perturbation {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℝ}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn w (closure U)) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 w x)
    (hlap : ∀ x ∈ U, Δ w x ≤ 0) (hbdry : ∀ y ∈ frontier U, m ≤ w y) :
    ∀ x ∈ closure U, m ≤ w x := by
  intro x hx
  have h := weak_max_principle_via_quadratic_perturbation (w := -w) (M := -m) hU hbdd
    hcont.neg (fun y hy ↦ (hcd y hy).neg)
    (fun y hy ↦ by simp only [laplacian_neg, Pi.neg_apply]; linarith [hlap y hy])
    (fun y hy ↦ neg_le_neg (hbdry y hy)) x hx
  simp only [Pi.neg_apply] at h
  linarith

/-! ### 5. Section 2.3(i): Unbounded-Domain Counterexample on the Upper Half-Plane -/

/-- The open upper half-plane `{x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}`. -/
def upperHalfPlaneFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 1}

theorem upperHalfPlaneFin2_def :
    upperHalfPlaneFin2 = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
  rfl

@[simp, grind =]
theorem mem_upperHalfPlaneFin2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ upperHalfPlaneFin2 ↔ 0 < x 1 := by
  rfl

/-- Height coordinate `u(x) = x 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def halfPlaneHeight (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1

theorem halfPlaneHeight_def (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneHeight x = x 1 := by
  rfl

@[simp, grind =]
theorem halfPlaneHeight_apply (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneHeight x = x 1 := by
  rfl

theorem isOpen_upperHalfPlaneFin2 : IsOpen upperHalfPlaneFin2 :=
  isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous

theorem closure_upperHalfPlaneFin2 :
    closure upperHalfPlaneFin2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 1 < 0} :=
      isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const
    obtain ⟨y, hy_lt, hy_pos⟩ := _root_.mem_closure_iff.mp hx _ hopen hlt
    have hy1 : y 1 < 0 := hy_lt
    have hy2 : 0 < y 1 := hy_pos
    linarith
  · rw [_root_.mem_closure_iff]
    intro o ho hxo
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hxo
    let y : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1 + r / 2]
    refine ⟨y, hball ?_, ?_⟩
    · rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
      have hsum : ∑ i : Fin 2, dist (y i) (x i) ^ 2 = (r / 2) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [y, abs_of_pos hr]
      rw [hsum]
      nlinarith
    · simp only [mem_upperHalfPlaneFin2_iff, y, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [half_pos hr]

theorem frontier_upperHalfPlaneFin2 :
    frontier upperHalfPlaneFin2 = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
  rw [frontier, isOpen_upperHalfPlaneFin2.interior_eq, closure_upperHalfPlaneFin2]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_upperHalfPlaneFin2_iff]
  constructor
  · rintro ⟨hge, hnot⟩
    linarith
  · intro heq
    exact ⟨heq.ge, by linarith⟩

/-- `halfPlaneHeight` is smooth and harmonic everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem harmonicOnNhd_halfPlaneHeight :
    InnerProductSpace.HarmonicOnNhd halfPlaneHeight Set.univ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hlin : halfPlaneHeight = ⇑L := rfl
  have hcd : ContDiff ℝ 2 halfPlaneHeight := by
    rw [hlin]
    exact L.contDiff
  intro x _
  refine ⟨hcd.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [TauCeti.laplacian_eq_traceL, hlin]
  have hf1 : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun y ↦ (L.hasFDerivAt).fderiv
  rw [hf1, fderiv_const_apply]
  simp

/-- **Section 2.3(i) unbounded-domain counterexample (`arXiv:2508.11896v1`, lines 512–516):**
on the open upper half-plane `upperHalfPlaneFin2`, `halfPlaneHeight` is `C^∞` and harmonic,
continuous on `closure upperHalfPlaneFin2`, and vanishes identically on
`frontier upperHalfPlaneFin2`, yet `halfPlaneHeight` is unbounded above on `upperHalfPlaneFin2`
(and its `EReal` supremum on `upperHalfPlaneFin2` is `⊤ ≠ 0`). -/
theorem section23_unbounded_sup_counterexample :
    ContDiff ℝ ⊤ halfPlaneHeight ∧
      InnerProductSpace.HarmonicOnNhd halfPlaneHeight upperHalfPlaneFin2 ∧
      ContinuousOn halfPlaneHeight (closure upperHalfPlaneFin2) ∧
      (∀ y ∈ frontier upperHalfPlaneFin2, halfPlaneHeight y = 0) ∧
      (∀ M : ℝ, ∃ x ∈ upperHalfPlaneFin2, M < halfPlaneHeight x) ∧
      (⨆ x : upperHalfPlaneFin2, (halfPlaneHeight x : EReal)) ≠
        (⨆ y : frontier upperHalfPlaneFin2, (halfPlaneHeight y : EReal)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hcd : ContDiff ℝ ⊤ halfPlaneHeight := L.contDiff
  have hharm : InnerProductSpace.HarmonicOnNhd halfPlaneHeight upperHalfPlaneFin2 :=
    harmonicOnNhd_halfPlaneHeight.mono (subset_univ _)
  have hfr : ∀ y ∈ frontier upperHalfPlaneFin2, halfPlaneHeight y = 0 := by
    intro y hy
    rw [frontier_upperHalfPlaneFin2, Set.mem_ofPred_eq] at hy
    exact hy
  have hunbdd : ∀ M : ℝ, ∃ x ∈ upperHalfPlaneFin2, M < halfPlaneHeight x := by
    intro M
    let t : ℝ := max M 0 + 1
    refine ⟨!₂[0, t], ?_, ?_⟩
    · simp only [mem_upperHalfPlaneFin2_iff, Matrix.cons_val_one, Matrix.cons_val_zero, t]
      linarith [le_max_right M 0]
    · simp only [halfPlaneHeight_apply, Matrix.cons_val_one, Matrix.cons_val_zero, t]
      linarith [le_max_left M 0]
  have hsup_top : (⨆ x : upperHalfPlaneFin2, (halfPlaneHeight x : EReal)) = ⊤ := by
    rw [iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      obtain ⟨x, hx, _⟩ := hunbdd 0
      exact ⟨⟨x, hx⟩, EReal.bot_lt_coe _⟩
    | top => exact absurd hb (lt_irrefl _)
    | coe r =>
      obtain ⟨x, hx, hlt⟩ := hunbdd r
      exact ⟨⟨x, hx⟩, EReal.coe_lt_coe_iff.mpr hlt⟩
  have hsup_fr : (⨆ y : frontier upperHalfPlaneFin2, (halfPlaneHeight y : EReal)) = 0 := by
    have hne_fr : Nonempty (frontier upperHalfPlaneFin2) :=
      ⟨⟨0, by rw [frontier_upperHalfPlaneFin2, Set.mem_ofPred_eq]; simp⟩⟩
    have hzero : ∀ y : frontier upperHalfPlaneFin2, (halfPlaneHeight y : EReal) = 0 := by
      rintro ⟨y, hy⟩
      change ((halfPlaneHeight y : ℝ) : EReal) = 0
      rw [hfr y hy]
      rfl
    rw [iSup_congr hzero, iSup_const]
  refine ⟨hcd, hharm, hcd.continuous.continuousOn, hfr, hunbdd, ?_⟩
  rw [hsup_top, hsup_fr]
  simp

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness on the Unit Disc -/

/-- Smooth `2π`-periodic boundary intensity `f(θ) = cos θ + sin(2θ)` on the unit circle. -/
def sampleBoundaryData (θ : ℝ) : ℝ :=
  Real.cos θ + Real.sin (2 * θ)

theorem sampleBoundaryData_def (θ : ℝ) :
    sampleBoundaryData θ = Real.cos θ + Real.sin (2 * θ) := by
  rfl

@[simp, grind =]
theorem sampleBoundaryData_apply (θ : ℝ) :
    sampleBoundaryData θ = Real.cos θ + Real.sin (2 * θ) := by
  rfl

/-- Exact harmonic solution `u(x₀, x₁) = x₀ + 2 x₀ x₁ = r cos θ + r^2 sin(2θ)` on the unit
disc `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def sampleDiscHarmonic (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + 2 * x 0 * x 1

theorem sampleDiscHarmonic_def (x : EuclideanSpace ℝ (Fin 2)) :
    sampleDiscHarmonic x = x 0 + 2 * x 0 * x 1 := by
  rfl

@[simp, grind =]
theorem sampleDiscHarmonic_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sampleDiscHarmonic x = x 0 + 2 * x 0 * x 1 := by
  rfl

/-- **Joint intended-domain non-vacuity witness:** on the unit disc `Metric.ball 0 1` with
boundary intensity `sampleBoundaryData θ = cos θ + sin(2θ)`, `sampleDiscHarmonic` satisfies all
standing hypotheses and theorems simultaneously: `C^∞`/real-analytic harmonicity, exact boundary
agreement, equivalence with the separation-of-variables series and Poisson integral, holomorphic
Cauchy–Riemann lift `F(z) = z - i z^2`, circular arc-length mean value property, weak maximum and
minimum bounds, non-degeneracy (`u(1/2, 0) = 1/2 ≠ 0 = u(0)`), and strict Dirichlet energy
positivity and variational minimality. -/
theorem intended_domain_unit_disc_witness :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      ContDiff ℝ ⊤ sampleBoundaryData ∧
      Function.Periodic sampleBoundaryData (2 * Real.pi) ∧
      InnerProductSpace.HarmonicOnNhd sampleDiscHarmonic (Metric.ball 0 1) ∧
      AnalyticOnNhd ℝ sampleDiscHarmonic (Metric.ball 0 1) ∧
      ContDiffOn ℝ ⊤ sampleDiscHarmonic (Metric.ball 0 1) ∧
      ContinuousOn sampleDiscHarmonic (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        sampleDiscHarmonic x = discBoundaryLift sampleBoundaryData x) ∧
      (∀ r θ : ℝ, 0 ≤ r → r < 1 →
        discSeparationPolar 1 sampleBoundaryData r θ = sampleDiscHarmonic (polarPoint r θ) ∧
          discPoissonPolar 1 sampleBoundaryData r θ = sampleDiscHarmonic (polarPoint r θ)) ∧
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), (F (euclidFin2ToComplex x)).re = sampleDiscHarmonic x) ∧
        SatisfiesCauchyRiemannOn (fun z ↦ (F z).re) (fun z ↦ (F z).im) Set.univ) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        (2 * Real.pi * r)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), sampleDiscHarmonic (0 + polarPoint r θ) * r =
            sampleDiscHarmonic 0) ∧
      sSup (sampleDiscHarmonic '' Metric.ball 0 1) =
        sSup (sampleDiscHarmonic '' Metric.sphere 0 1) ∧
      sInf (sampleDiscHarmonic '' Metric.ball 0 1) =
        sInf (sampleDiscHarmonic '' Metric.sphere 0 1) ∧
      sampleDiscHarmonic (polarPoint (1 / 2) 0) ≠ sampleDiscHarmonic 0 ∧
      0 < dirichletEnergy volume (Metric.ball 0 1) sampleDiscHarmonic ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ 2 v (Metric.ball 0 1) →
        HasCompactSupport (v - sampleDiscHarmonic) →
        tsupport (v - sampleDiscHarmonic) ⊆ Metric.ball 0 1 →
        dirichletEnergy volume (Metric.ball 0 1) sampleDiscHarmonic ≤
          dirichletEnergy volume (Metric.ball 0 1) v) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hU_open : IsOpen U := isOpen_ball
  have hU_bdd : Bornology.IsBounded U := isBounded_ball
  have hU_ne : U.Nonempty := Metric.nonempty_ball.mpr zero_lt_one
  have hf_cd : ContDiff ℝ ⊤ sampleBoundaryData := by
    rw [funext sampleBoundaryData_def]
    fun_prop
  have hf_per : Function.Periodic sampleBoundaryData (2 * Real.pi) := by
    intro θ
    simp only [sampleBoundaryData_apply]
    rw [Real.cos_add_two_pi, show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  let F : ℂ → ℂ := fun z ↦ z - Complex.I * z ^ 2
  have hF_diff : Differentiable ℂ F := by
    dsimp [F]; fun_prop
  have hF_re : ∀ x : EuclideanSpace ℝ (Fin 2),
      (F (euclidFin2ToComplex x)).re = sampleDiscHarmonic x := by
    intro x
    simp only [F, sampleDiscHarmonic_apply, sq, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, Complex.mul_im, euclidFin2ToComplex_re,
      euclidFin2ToComplex_im]
    ring
  have hharm_univ : InnerProductSpace.HarmonicOnNhd sampleDiscHarmonic Set.univ := by
    have heq : sampleDiscHarmonic = (fun z : ℂ ↦ (F z).re) ∘ euclidFin2ToComplex :=
      funext fun x ↦ (hF_re x).symm
    rw [heq]
    have hpre : euclidFin2ToComplex ⁻¹' (Set.univ : Set ℂ) = Set.univ := rfl
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff
      euclidFin2ToComplex.toAffineIsometryEquiv).mpr
      fun z _ ↦ (hF_diff.analyticAt z).harmonicAt_re
  have hharm_U : InnerProductSpace.HarmonicOnNhd sampleDiscHarmonic U :=
    hharm_univ.mono (subset_univ _)
  have hpolar : ∀ r θ : ℝ,
      sampleDiscHarmonic (polarPoint r θ) = r * Real.cos θ + r ^ 2 * Real.sin (2 * θ) := by
    intro r θ
    simp only [sampleDiscHarmonic_apply, polarPoint_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sin_two_mul]
    ring
  have hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      sampleDiscHarmonic x = discBoundaryLift sampleBoundaryData x := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hpx : polarPoint 1 (Complex.arg (euclidFin2ToComplex x)) = x := by
      apply euclidFin2ToComplex.injective
      rw [euclidFin2ToComplex_polarPoint, polarComplex_def, Complex.ofReal_one, one_mul]
      have hnorm_c : ‖euclidFin2ToComplex x‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, hx_norm]
      have harg := Complex.norm_mul_exp_arg_mul_I (euclidFin2ToComplex x)
      rw [hnorm_c, Complex.ofReal_one, one_mul] at harg
      exact harg
    calc
      sampleDiscHarmonic x =
          sampleDiscHarmonic (polarPoint 1 (Complex.arg (euclidFin2ToComplex x))) :=
        congrArg sampleDiscHarmonic hpx.symm
      _ = sampleBoundaryData (Complex.arg (euclidFin2ToComplex x)) := by
        rw [hpolar]
        simp [sampleBoundaryData_apply]
      _ = discBoundaryLift sampleBoundaryData x :=
        (discBoundaryLift_def sampleBoundaryData x).symm
  have hsep_pois : ∀ r θ : ℝ, 0 ≤ r → r < 1 →
      discSeparationPolar 1 sampleBoundaryData r θ = sampleDiscHarmonic (polarPoint r θ) ∧
        discPoissonPolar 1 sampleBoundaryData r θ = sampleDiscHarmonic (polarPoint r θ) := by
    intro r θ hr0 hr1
    have h1 : discSeparationPolar 1 sampleBoundaryData r θ =
        sampleDiscHarmonic (polarPoint r θ) := by
      let A : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
      let B : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
      have hsum : Summable (fun k : ℕ ↦
          (1 : ℝ) ^ (k + 1) * (|A (k + 1)| + |B (k + 1)|)) := by
        refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h2' : k + 1 ≠ 2 := by lia
        simp [A, B, hk.1, h2']
      have hmatch : ∀ φ : ℝ,
          (0 : ℝ) + ∑' k : ℕ, (1 : ℝ) ^ (k + 1) *
            (A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) +
              B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * φ)) =
            sampleBoundaryData φ := by
        intro φ
        have hterm : ∀ k : ℕ, (1 : ℝ) ^ (k + 1) *
            (A (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) +
              B (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * φ)) =
            (if k = 0 then Real.cos φ else 0) + (if k = 1 then Real.sin (2 * φ) else 0) := by
          intro k
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [A, B]
          · rcases eq_or_ne k 1 with rfl | hk1
            · norm_num [A, B]
            · have hb : k + 1 ≠ 2 := by lia
              simp [A, B, hk0, hk1, hb]
        simp_rw [hterm]
        rw [Summable.tsum_add
            (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk])
            (summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp at hk; simp [hk]),
          tsum_ite_eq, tsum_ite_eq, zero_add]
        rfl
      obtain ⟨hc0, ha, hb⟩ := fourier_coeff_matching zero_lt_one hsum hmatch
      rw [discSeparationPolar_def, ← hc0, zero_add, hpolar]
      have ha_all : ∀ k : ℕ, fourierCosCoeff sampleBoundaryData (k + 1) =
          if k = 0 then 1 else 0 := by
        intro k
        have h := ha (k + 1) (by lia)
        simp only [one_pow, div_one] at h
        rw [← h]
        by_cases hk : k = 0
        · subst hk; simp [A]
        · simp [A, hk]
      have hb_all : ∀ k : ℕ, fourierSinCoeff sampleBoundaryData (k + 1) =
          if k = 1 then 1 else 0 := by
        intro k
        have h := hb (k + 1) (by lia)
        simp only [one_pow, div_one] at h
        rw [← h]
        by_cases hk : k = 1
        · subst hk; norm_num [B]
        · have hk2 : k + 1 ≠ 2 := by lia
          simp [B, hk, hk2]
      have hterm2 : ∀ k : ℕ, (r / 1) ^ (k + 1) *
          (fourierCosCoeff sampleBoundaryData (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
            fourierSinCoeff sampleBoundaryData (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) =
          (if k = 0 then r * Real.cos θ else 0) +
            (if k = 1 then r ^ 2 * Real.sin (2 * θ) else 0) := by
        intro k
        rw [ha_all k, hb_all k]
        rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · rcases eq_or_ne k 1 with rfl | hk1
          · norm_num
          · simp [hk0, hk1]
      simp_rw [hterm2]
      rw [Summable.tsum_add
          (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk])
          (summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp at hk; simp [hk]),
        tsum_ite_eq, tsum_ite_eq]
    refine ⟨h1, ?_⟩
    rw [discPoissonPolar_eq_discSeparationPolar hr0 hr1
      (hf_cd.continuous.intervalIntegrable _ _), h1]
  have hnondeg : sampleDiscHarmonic (polarPoint (1 / 2) 0) ≠ sampleDiscHarmonic 0 := by
    rw [hpolar]
    simp [sampleDiscHarmonic_apply]
  have hcd_sol : ContDiff ℝ 2 sampleDiscHarmonic := by
    have hana : AnalyticOnNhd ℝ sampleDiscHarmonic Set.univ :=
      analyticOnNhd_of_harmonicOnNhd hharm_univ
    exact contDiffOn_univ.mp (fun x _ ↦ (hana x trivial).contDiffAt.contDiffWithinAt)
  have henergy_pos : 0 < dirichletEnergy volume U sampleDiscHarmonic := by
    rw [dirichletEnergy_def]
    have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ sampleDiscHarmonic x‖ ^ 2) :=
      Continuous.pow (Continuous.norm (hcd_sol.continuous_gradient two_ne_zero)) 2
    have hgrad0 : ‖∇ sampleDiscHarmonic 0‖ ^ 2 ≠ 0 := by
      intro h0
      have hg0 : ∇ sampleDiscHarmonic 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hf0 : fderiv ℝ sampleDiscHarmonic 0 = 0 := TauCeti.gradient_eq_zero_iff.mp hg0
      have hderiv_e0 : HasDerivAt (fun t : ℝ ↦ sampleDiscHarmonic (t • !₂[(1 : ℝ), 0])) 1 0 := by
        have heq : (fun t : ℝ ↦ sampleDiscHarmonic (t • !₂[(1 : ℝ), 0])) = fun t : ℝ ↦ t := by
          ext t
          simp [sampleDiscHarmonic_apply]
        rw [heq]
        exact hasDerivAt_id 0
      have hderiv_e0' : HasDerivAt (fun t : ℝ ↦ sampleDiscHarmonic (t • !₂[(1 : ℝ), 0])) 0 0 := by
        have hu_diff0 : DifferentiableAt ℝ sampleDiscHarmonic 0 :=
          hcd_sol.differentiable two_ne_zero 0
        have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hu_diff0.hasFDerivAt)
          ((hasDerivAt_id (0 : ℝ)).smul_const !₂[(1 : ℝ), 0])
        rw [hf0] at hcomp
        simpa [Function.comp_def] using hcomp
      exact one_ne_zero (hderiv_e0.unique hderiv_e0')
    have hpos0 : 0 < ‖∇ sampleDiscHarmonic 0‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hgrad0.symm
    obtain ⟨r, hr, hball_r⟩ :=
      Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := 0))
        (‖∇ sampleDiscHarmonic 0‖ ^ 2 / 2) (half_pos hpos0)
    let δ : ℝ := min r 1
    have hδ : 0 < δ := lt_min hr zero_lt_one
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ⊆ U :=
      Metric.ball_subset_ball (min_le_right r 1)
    have hcont_g_on : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ sampleDiscHarmonic x‖ ^ 2)
        (Metric.closedBall 0 1) := hcont_g.continuousOn
    have hint_U : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ sampleDiscHarmonic x‖ ^ 2)
        U volume :=
      (hcont_g_on.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).mono_set
        Metric.ball_subset_closedBall
    have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        ‖∇ sampleDiscHarmonic x‖ ^ 2 ≤ ∫ x in U, ‖∇ sampleDiscHarmonic x‖ ^ 2 :=
      setIntegral_mono_set hint_U (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun x hx ↦ hsub hx)
    have h2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        (‖∇ sampleDiscHarmonic 0‖ ^ 2 / 2) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
          ‖∇ sampleDiscHarmonic x‖ ^ 2 := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp))
        (hint_U.mono_set hsub) measurableSet_ball fun x hx ↦ ?_
      have hd : dist x 0 < r := (Metric.mem_ball.mp hx).trans_le (min_le_left r 1)
      have h3 := abs_sub_lt_iff.mp (hball_r hd)
      linarith
    rw [setIntegral_const, smul_eq_mul] at h2
    have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)).ne'
        measure_ball_lt_top.ne
    have hpos_int : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ) *
        (‖∇ sampleDiscHarmonic 0‖ ^ 2 / 2) :=
      mul_pos hvol (half_pos hpos0)
    linarith
  have hfr_eq : frontier U = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_ball 0 one_ne_zero
  have hsup_eq : sSup (sampleDiscHarmonic '' U) =
      sSup (sampleDiscHarmonic '' Metric.sphere 0 1) := by
    rw [← hfr_eq]
    exact sSup_image_eq_sSup_image_frontier hU_open hU_bdd hU_ne
      hcd_sol.continuous.continuousOn hharm_U
  have hinf_eq : sInf (sampleDiscHarmonic '' U) =
      sInf (sampleDiscHarmonic '' Metric.sphere 0 1) := by
    rw [← hfr_eq]
    exact sInf_image_eq_sInf_image_frontier hU_open hU_bdd hU_ne
      hcd_sol.continuous.continuousOn hharm_U
  refine ⟨hU_open, hU_bdd, hU_ne, hf_cd, hf_per, hharm_U,
    analyticOnNhd_of_harmonicOnNhd hharm_U,
    contDiffOn_top_of_harmonicOnNhd hharm_U,
    hcd_sol.continuous.continuousOn,
    hbdry, hsep_pois,
    ⟨F, hF_diff, hF_re,
      satisfiesCauchyRiemannOn_re_im_of_differentiableOn isOpen_univ hF_diff.differentiableOn⟩,
    fun r hr0 hr1 ↦ arcLength_circle_mean_value hharm_U hr0
      ((Metric.closedBall_subset_ball hr1).trans subset_rfl),
    hsup_eq, hinf_eq, hnondeg, henergy_pos, ?_⟩
  intro v hv hcs hsupp
  have hcont_g : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ sampleDiscHarmonic x‖ ^ 2)
      (Metric.closedBall 0 1) :=
    (Continuous.pow (Continuous.norm (hcd_sol.continuous_gradient two_ne_zero)) 2).continuousOn
  exact (dirichletEnergy_le_of_harmonicOnNhd hU_open hcd_sol.contDiffOn
    (fun x _ ↦ (hharm_univ x trivial).2.self_of_nhds)
    ((hcont_g.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).mono_set
      Metric.ball_subset_closedBall)
    hv hcs hsupp).2

end Papers.arxiv_2508_11896

end
