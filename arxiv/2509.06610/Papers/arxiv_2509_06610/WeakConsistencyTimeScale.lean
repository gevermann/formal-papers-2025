module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_06610.EntropyFisher
public import Papers.arxiv_2509_06610.LinearSystem
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Weak Consistency Moment Equations and Relaxation Time Scale Derivation

Sections 4.3 (`\label{subsec:weak-consistency}`, Eqs. (21)–(22)) and 4.5
(`\label{subsec:time-scale}`, Eqs. (26)–(32)) of Montanaro–Netterdon–Torrilhon–Gorji
(`arXiv:2509.06610`, staged 2025-09-08 preprint). All results are proved under standard Lean
axioms.

## Main declarations

- **Weak consistency & coupled system** (Section 4.3): `velPairing_fpOperator`,
  `weakConsistencyRhs`, `velPairing_fpOperator_fefpDrift`, `moment_equation_iff_gramMatrix`,
  `fefpDrift_reconstructCoeffs_weaklyConsistent_and_entropic`.
- **Elliptic Gaussian & time scale** (Section 4.5): `ellipticGaussian3D`,
  `isVelocityProbDensity_ellipticGaussian3D`, `pressureTensor_ellipticGaussian3D`,
  `stressTensor_ellipticGaussian3D`, `entropyFunctional_ellipticGaussian3D`,
  `hasDerivAt_entropyFunctional_ellipticGaussian3D`, `fisherInfoRel_ellipticGaussian3D`,
  `sum_fisher_eq_sum_boltz`, `sum_boltz_pos_of_anisotropic`, `timeScale_eq_two_mul_div_iff`.
- **Source discrepancy counterexamples**: `source_weakConsistencyRhs_sign_counterexample`,
  `source_moment_eq_index_set_omits_phi`, `source_timescale_termwise_sum_counterexample`.

## Source correspondence (`main.tex`)

- `\label{subsec:weak-consistency}` (`350–371`, Eqs. (21)–(22)): `velPairing_fpOperator`,
  `weakConsistencyRhs`, `velPairing_fpOperator_fefpDrift`, `moment_equation_iff_gramMatrix`,
  `fefpDrift_reconstructCoeffs_weaklyConsistent_and_entropic`.
- `\label{subsec:time-scale}` (`526–571`, Eqs. (42)–(47)): `ellipticGaussian3D`,
  `entropyFunctional_ellipticGaussian3D`, `hasDerivAt_entropyFunctional_ellipticGaussian3D`,
  `fisherInfoRel_ellipticGaussian3D`, `sum_fisher_eq_sum_boltz`, `timeScale_eq_two_mul_div_iff`.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### 1. Section 4.3: Weak consistency moment equations (Eqs. (21)–(22)) -/

section WeakConsistency

private lemma contDiff_mvPoly_eval' (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    exact (show (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp (p * MvPolynomial.X j)) = fun w ↦
        MvPolynomial.eval w.ofLp p * EuclideanSpace.proj (𝕜 := ℝ) j w from
      funext fun w ↦ by simp [MvPolynomial.eval_X]) ▸
      (hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma coordPartial_comp_sub' (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordPartial i (fun w ↦ g (w - U)) v = coordPartial i g (v - U) := by
  by_cases hg : DifferentiableAt ℝ g (v - U)
  · have hc : HasFDerivAt (fun w ↦ g (w - U))
        ((fderiv ℝ g (v - U)).comp (ContinuousLinearMap.id ℝ _)) v :=
      hg.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const U)
    rw [coordPartial_apply, hc.fderiv, ContinuousLinearMap.comp_id, coordPartial_apply]
  · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ g (w - U)) v := fun h ↦ hg <| by
      have h' : DifferentiableAt ℝ (fun w ↦ g (w - U)) ((v - U) + U) := by simpa using h
      simpa [Function.comp_def, add_sub_cancel_right] using
        DifferentiableAt.comp (v - U) h' ((differentiableAt_id (𝕜 := ℝ)).add_const U)
    simp [coordPartial_apply, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hnd]

private lemma diff_coordPartial_of_contDiff2' {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin 3) : Differentiable ℝ (coordPartial i f) := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  simpa [coordPartial_def] using hfd.clm_apply (differentiable_const (EuclideanSpace.single i 1))

private lemma diff_mvPoly_eval_sub (P : MvPolynomial (Fin 3) ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P) :=
  ((contDiff_mvPoly_eval' P (m := 1)).differentiable one_ne_zero).comp
    (differentiable_id.sub_const U)

private lemma coordPartial_mvPoly_eval_sub (P : MvPolynomial (Fin 3) ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (w - U).ofLp P) v =
      polyGrad P (v - U) i := by
  rw [coordPartial_comp_sub' (fun z : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval z.ofLp P) U v i,
    ← polyGrad_apply_eq_coordPartial]

private lemma diff_polyGrad_comp (p : MvPolynomial (Fin 3) ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ polyGrad p (w - U)) := by
  have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ polyGrad p (w - U)) = fun w ↦
      ∑ i : Fin 3, (MvPolynomial.eval (w - U).ofLp (MvPolynomial.pderiv i p)) •
        EuclideanSpace.single i (1 : ℝ) := funext fun w ↦ by
    ext j; simp [Finset.sum_apply, Pi.single_apply, polyGrad_apply]
  rw [heq]
  exact Differentiable.fun_sum fun i _ ↦
    (diff_mvPoly_eval_sub (MvPolynomial.pderiv i p) U).smul_const _

private lemma diff_fefpDrift {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ) :
    Differentiable ℝ (fefpDrift τ U H c cd k) := by
  have h1 : Differentiable ℝ (linearFpDrift τ U) :=
    (show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from
      funext fun w ↦ linearFpDrift_def τ U w) ▸
      (differentiable_id.sub_const U).const_smul (-(τ⁻¹))
  have h2 : Differentiable ℝ (fefpGradPotential H c U) := by
    rw [fefpGradPotential_def]
    exact Differentiable.fun_sum fun α _ ↦ (diff_polyGrad_comp (H α) U).const_smul (c α)
  have h3 : Differentiable ℝ (fun w ↦ cd • polyGrad (radialEvenPoly (k + 1)) (w - U)) :=
    (diff_polyGrad_comp (radialEvenPoly (k + 1)) U).const_smul cd
  rw [fefpDrift_def]; exact (h1.fun_add h2).fun_sub h3

/-- **Weak-form integration by parts for the Fokker–Planck operator**: for any polynomial
observable `P` centered at `U`, differentiable drift `A`, constant diffusion `D`, and `C²`
density `f` satisfying boundary-decay integrability hypotheses,
`⟨P(· - U), S^{FP}[f]⟩ = ∫ (⟪∇P(v - U), A(v)⟫ + D (ΔP)(v - U)) f(v) dv`. -/
theorem velPairing_fpOperator (P : MvPolynomial (Fin 3) ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {D : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hA_diff : Differentiable ℝ A) (hf_c2 : ContDiff ℝ 2 f)
    (hPFA_int : ∀ i : Fin 3, Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i))
    (hdPFA_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i)))
    (hPdf_int : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w))
    (hdPdf_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w)))
    (hdPf_int : ∀ i : Fin 3, Integrable (fun w ↦ polyGrad P (w - U) i * f w))
    (hddPf_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ polyGrad P (w - U) i * f w)))
    (hrhs_int : Integrable (fun v ↦
      (⟪polyGrad P (v - U), A v⟫ + D * MvPolynomial.eval (v - U).ofLp (polyLap P)) * f v)) :
    velPairing (fun v ↦ MvPolynomial.eval (v - U).ofLp P) (fpOperator A (fun _ ↦ D) f) =
      ∫ v, (⟪polyGrad P (v - U), A v⟫ + D * MvPolynomial.eval (v - U).ofLp (polyLap P)) * f v := by
  have hf_diff := (hf_c2.of_le (by norm_num)).differentiable one_ne_zero
  have hP_diff := diff_mvPoly_eval_sub P U
  have hpt : ∀ v : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (v - U).ofLp P * fpOperator A (fun _ ↦ D) f v =
        ((⟪polyGrad P (v - U), A v⟫ + D * MvPolynomial.eval (v - U).ofLp (polyLap P)) * f v -
          ∑ i : Fin 3, coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) v) +
        D * (∑ i : Fin 3,
              coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w) v -
            ∑ i : Fin 3, coordPartial i (fun w ↦ polyGrad P (w - U) i * f w) v) := by
    intro v
    have hdrift : ∀ i : Fin 3,
        -(MvPolynomial.eval (v - U).ofLp P * coordPartial i (fun w ↦ (f w • A w) i) v) =
          polyGrad P (v - U) i * A v i * f v -
            coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) v := by
      intro i
      have hAi : DifferentiableAt ℝ (fun w ↦ A w i) v :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp v (hA_diff v)
      have hmul := coordPartial_mul i (hP_diff v) ((hf_diff v).fun_mul hAi)
      rw [coordPartial_mvPoly_eval_sub] at hmul
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [show (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) =
          fun w ↦ MvPolynomial.eval (w - U).ofLp P * (f w * A w i) from funext fun _ ↦ by ring,
        hmul]
      ring
    have hdiff : ∀ i : Fin 3,
        MvPolynomial.eval (v - U).ofLp P * coordPartial i (coordPartial i f) v =
          MvPolynomial.eval (v - U).ofLp (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) * f v +
            coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w) v -
            coordPartial i (fun w ↦ polyGrad P (w - U) i * f w) v := by
      intro i
      have h1 := coordPartial_mul i (hP_diff v) (diff_coordPartial_of_contDiff2' hf_c2 i v)
      rw [coordPartial_mvPoly_eval_sub] at h1
      have h2 := coordPartial_mul i (diff_mvPoly_eval_sub (MvPolynomial.pderiv i P) U v) (hf_diff v)
      rw [coordPartial_mvPoly_eval_sub, polyGrad_apply] at h2
      have hpg : (fun w ↦ polyGrad P (w - U) i * f w) =
          fun w ↦ MvPolynomial.eval (w - U).ofLp (MvPolynomial.pderiv i P) * f w :=
        funext fun w ↦ by simp [polyGrad_apply]
      rw [hpg, h1, h2, polyGrad_apply]; ring
    have hinner : ⟪polyGrad P (v - U), A v⟫ = ∑ i : Fin 3, polyGrad P (v - U) i * A v i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hlap : MvPolynomial.eval (v - U).ofLp (polyLap P) =
        ∑ i : Fin 3, MvPolynomial.eval (v - U).ofLp
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
      rw [polyLap_def, map_sum]
    have hsum1 : -(MvPolynomial.eval (v - U).ofLp P * vecDiv (fun w ↦ f w • A w) v) =
        ⟪polyGrad P (v - U), A v⟫ * f v -
          ∑ i : Fin 3,
            coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) v := by
      rw [vecDiv_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp_rw [hdrift, Finset.sum_sub_distrib, ← Finset.sum_mul, hinner]
    have hsum2 : MvPolynomial.eval (v - U).ofLp P * (D * vecLaplacian f v) =
        D * MvPolynomial.eval (v - U).ofLp (polyLap P) * f v +
          D * (∑ i : Fin 3,
                coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w) v -
              ∑ i : Fin 3, coordPartial i (fun w ↦ polyGrad P (w - U) i * f w) v) := by
      rw [vecLaplacian_apply, mul_left_comm, Finset.mul_sum]
      simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hlap]
      ring
    rw [fpOperator_const_diff, mul_add, mul_neg, hsum1, hsum2]; ring
  have hibp1 : (∑ i : Fin 3,
      ∫ v, coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_coordPartial_eq_zero i
      ((hP_diff.fun_mul hf_diff).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hA_diff))
      (hPFA_int i) (hdPFA_int i)
  have hibp2 : (∑ i : Fin 3,
      ∫ v, coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ integral_coordPartial_eq_zero i
      (hP_diff.fun_mul (diff_coordPartial_of_contDiff2' hf_c2 i)) (hPdf_int i) (hdPdf_int i)
  have hibp3 : (∑ i : Fin 3, ∫ v, coordPartial i (fun w ↦ polyGrad P (w - U) i * f w) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hpg : (fun w ↦ polyGrad P (w - U) i * f w) =
          fun w ↦ MvPolynomial.eval (w - U).ofLp (MvPolynomial.pderiv i P) * f w :=
        funext fun w ↦ by simp [polyGrad_apply]
      exact integral_coordPartial_eq_zero i
        (hpg.symm ▸ (diff_mvPoly_eval_sub (MvPolynomial.pderiv i P) U).fun_mul hf_diff)
        (hdPf_int i) (hddPf_int i)
  have hint1 := integrable_finsetSum Finset.univ fun i _ ↦ hdPFA_int i
  have hint2 := integrable_finsetSum Finset.univ fun i _ ↦ hdPdf_int i
  have hint3 := integrable_finsetSum Finset.univ fun i _ ↦ hddPf_int i
  have h1s : Integrable (fun v ↦
      (⟪polyGrad P (v - U), A v⟫ + D * MvPolynomial.eval (v - U).ofLp (polyLap P)) * f v -
        ∑ i : Fin 3, coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * f w * A w i) v) :=
    hrhs_int.sub hint1
  have h23 : Integrable (fun v ↦
      (∑ i : Fin 3,
          coordPartial i (fun w ↦ MvPolynomial.eval (w - U).ofLp P * coordPartial i f w) v) -
        ∑ i : Fin 3, coordPartial i (fun w ↦ polyGrad P (w - U) i * f w) v) :=
    hint2.sub hint3
  rw [velPairing_def]; simp_rw [hpt]
  rw [integral_add h1s (h23.const_mul D), integral_sub hrhs_int hint1,
    integral_finsetSum Finset.univ (fun i _ ↦ hdPFA_int i), hibp1, sub_zero,
    integral_const_mul, integral_sub hint2 hint3,
    integral_finsetSum Finset.univ (fun i _ ↦ hdPdf_int i), hibp2,
    integral_finsetSum Finset.univ (fun i _ ↦ hddPf_int i), hibp3, sub_self, mul_zero, add_zero]

/-- Repaired weak-consistency right-hand side `g_α(τ, D, c_d)` with the repaired `+ c_d` sign on
the stabilization inner-product term:
`g_P = (1/τ) ∫ ⟪v - U, ∇P(v - U)⟫ f - D ∫ (ΔP)(v - U) f + c_d ∫ ⟪∇‖v - U‖^{2k+2}, ∇P(v - U)⟫ f`. -/
noncomputable def weakConsistencyRhs (τ D cd : ℝ) (k : ℕ) (U : EuclideanSpace ℝ (Fin 3))
    (P : MvPolynomial (Fin 3) ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / τ) * (∫ v, ⟪v - U, polyGrad P (v - U)⟫ * f v) -
    D * (∫ v, MvPolynomial.eval (v - U).ofLp (polyLap P) * f v) +
    cd * (∫ v, ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad P (v - U)⟫ * f v)

theorem weakConsistencyRhs_def :
    weakConsistencyRhs = fun τ D cd k U P f ↦
      (1 / τ) * (∫ v, ⟪v - U, polyGrad P (v - U)⟫ * f v) -
        D * (∫ v, MvPolynomial.eval (v - U).ofLp (polyLap P) * f v) +
        cd * (∫ v, ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad P (v - U)⟫ * f v) := by
  rfl

@[simp, grind =] theorem weakConsistencyRhs_apply (τ D cd : ℝ) (k : ℕ)
    (U : EuclideanSpace ℝ (Fin 3)) (P : MvPolynomial (Fin 3) ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weakConsistencyRhs τ D cd k U P f =
      (1 / τ) * (∫ v, ⟪v - U, polyGrad P (v - U)⟫ * f v) -
        D * (∫ v, MvPolynomial.eval (v - U).ofLp (polyLap P) * f v) +
        cd * (∫ v, ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad P (v - U)⟫ * f v) := by
  rfl

/-- **Exact FE-FP moment pairing formula**:
`⟨H_α(· - U), S^{FP}[f]⟩ = (R[f] *ᵥ c)_α - weakConsistencyRhs τ D cd k U (H α) f`. -/
theorem velPairing_fpOperator_fefpDrift {ι : Type*} [Fintype ι] (τ D cd : ℝ) (k : ℕ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (α : ι) (hf_c2 : ContDiff ℝ 2 f)
    (hPFA_int : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp (H α) * f w *
        fefpDrift τ U H c cd k w i))
    (hdPFA_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H α) * f w * fefpDrift τ U H c cd k w i)))
    (hPdf_int : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp (H α) * coordPartial i f w))
    (hdPdf_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H α) * coordPartial i f w)))
    (hdPf_int : ∀ i : Fin 3, Integrable (fun w ↦ polyGrad (H α) (w - U) i * f w))
    (hddPf_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ polyGrad (H α) (w - U) i * f w)))
    (hlin_int : Integrable (fun v ↦ ⟪v - U, polyGrad (H α) (v - U)⟫ * f v))
    (hR_int : ∀ β : ι, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v))
    (hstab_int : Integrable
      (fun v ↦ ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad (H α) (v - U)⟫ * f v))
    (hlap_int : Integrable (fun v ↦ MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f v)) :
    velPairing (fun v ↦ MvPolynomial.eval (v - U).ofLp (H α))
        (fpOperator (fefpDrift τ U H c cd k) (fun _ ↦ D) f) =
      (gramMatrix H U f *ᵥ c) α - weakConsistencyRhs τ D cd k U (H α) f := by
  have hpt : ∀ v : EuclideanSpace ℝ (Fin 3),
      (⟪polyGrad (H α) (v - U), fefpDrift τ U H c cd k v⟫ +
          D * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) * f v =
        ((∑ β : ι, c β * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) -
          (1 / τ) * (⟪v - U, polyGrad (H α) (v - U)⟫ * f v)) +
        (D * (MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f v) -
          cd * (⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad (H α) (v - U)⟫ * f v)) := by
    intro v
    rw [fefpDrift_def]; dsimp only; rw [linearFpDrift_def, fefpGradPotential_def]; dsimp only
    simp only [inner_sub_right, inner_add_right, inner_sum, inner_smul_right,
      real_inner_comm (polyGrad (H α) (v - U)) (v - U),
      real_inner_comm (polyGrad (H α) (v - U)) (polyGrad (radialEvenPoly (k + 1)) (v - U))]
    rw [add_mul, sub_mul, add_mul, Finset.sum_mul]
    have hsum : (∑ x : ι, c x * ⟪polyGrad (H α) (v - U), polyGrad (H x) (v - U)⟫ * f v) =
        ∑ β : ι, c β * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v) :=
      Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hsum]; ring
  have hgram_int : Integrable (fun v ↦
      ∑ β : ι, c β * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) :=
    integrable_finsetSum Finset.univ fun β _ ↦ (hR_int β).const_mul (c β)
  have hgl_int : Integrable (fun v ↦
      (∑ β : ι, c β * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v)) -
        (1 / τ) * (⟪v - U, polyGrad (H α) (v - U)⟫ * f v)) :=
    hgram_int.sub (hlin_int.const_mul (1 / τ))
  have hls_int : Integrable (fun v ↦
      D * (MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f v) -
        cd * (⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad (H α) (v - U)⟫ * f v)) :=
    (hlap_int.const_mul D).sub (hstab_int.const_mul cd)
  have hrhs_int : Integrable (fun v ↦
      (⟪polyGrad (H α) (v - U), fefpDrift τ U H c cd k v⟫ +
        D * MvPolynomial.eval (v - U).ofLp (polyLap (H α))) * f v) := by
    simp_rw [hpt]; exact hgl_int.add hls_int
  rw [velPairing_fpOperator (H α) U (diff_fefpDrift τ U H c cd k) hf_c2 hPFA_int hdPFA_int
    hPdf_int hdPdf_int hdPf_int hddPf_int hrhs_int]
  simp_rw [hpt]
  rw [integral_add hgl_int hls_int, integral_sub hgram_int (hlin_int.const_mul (1 / τ)),
    integral_sub (hlap_int.const_mul D) (hstab_int.const_mul cd),
    integral_finsetSum Finset.univ (fun β _ ↦ (hR_int β).const_mul (c β)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hmv : (gramMatrix H U f *ᵥ c) α =
      ∑ β : ι, ∫ v, c β * (⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v) := by
    simp only [Matrix.mulVec, dotProduct, gramMatrix_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  rw [← hmv, weakConsistencyRhs_apply]; ring

/-- **Moment equation equivalence (repaired)**:
weak consistency of `H_α` with production term `P_α` is equivalent to the linear row
`(gramMatrix H U f *ᵥ c) α = P_α + weakConsistencyRhs τ D cd k U (H α) f`. -/
theorem moment_equation_iff_gramMatrix {ι : Type*} [Fintype ι] (τ D cd : ℝ) (k : ℕ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (α : ι) (Pα : ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (hPFA_int : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp (H α) * f w *
        fefpDrift τ U H c cd k w i))
    (hdPFA_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H α) * f w * fefpDrift τ U H c cd k w i)))
    (hPdf_int : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp (H α) * coordPartial i f w))
    (hdPdf_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H α) * coordPartial i f w)))
    (hdPf_int : ∀ i : Fin 3, Integrable (fun w ↦ polyGrad (H α) (w - U) i * f w))
    (hddPf_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ polyGrad (H α) (w - U) i * f w)))
    (hlin_int : Integrable (fun v ↦ ⟪v - U, polyGrad (H α) (v - U)⟫ * f v))
    (hR_int : ∀ β : ι, Integrable
      (fun v ↦ ⟪polyGrad (H α) (v - U), polyGrad (H β) (v - U)⟫ * f v))
    (hstab_int : Integrable
      (fun v ↦ ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad (H α) (v - U)⟫ * f v))
    (hlap_int : Integrable (fun v ↦ MvPolynomial.eval (v - U).ofLp (polyLap (H α)) * f v)) :
    velPairing (fun v ↦ MvPolynomial.eval (v - U).ofLp (H α))
        (fpOperator (fefpDrift τ U H c cd k) (fun _ ↦ D) f) = Pα ↔
      (gramMatrix H U f *ᵥ c) α = Pα + weakConsistencyRhs τ D cd k U (H α) f := by
  rw [velPairing_fpOperator_fefpDrift τ D cd k U H c α hf_c2 hPFA_int hdPFA_int hPdf_int
    hdPdf_int hdPf_int hddPf_int hlin_int hR_int hstab_int hlap_int, sub_eq_iff_eq_add]

/-- Augmented FE-FP polynomial basis on `augmentedIndex r`, extending `H₀` on `multiIndexSet 3 r`
by `radialEvenPoly k` (`‖v'‖^{2k}`) at `Sum.inr ()`. -/
noncomputable def augmentedBasis (r k : ℕ) (H₀ : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ) :
    augmentedIndex r → MvPolynomial (Fin 3) ℝ :=
  Sum.elim (fun α : multiIndexSet 3 r ↦ H₀ α.1) (fun _ ↦ radialEvenPoly k)

theorem augmentedBasis_def (r k : ℕ) (H₀ : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ) :
    augmentedBasis r k H₀ =
      Sum.elim (fun α : multiIndexSet 3 r ↦ H₀ α.1) (fun _ ↦ radialEvenPoly k) := by rfl

@[simp, grind =] theorem augmentedBasis_inl (r k : ℕ) (H₀ : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    (α : multiIndexSet 3 r) : augmentedBasis r k H₀ (Sum.inl α) = H₀ α.1 := by rfl

@[simp, grind =] theorem augmentedBasis_inr (r k : ℕ) (H₀ : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    (u : Unit) : augmentedBasis r k H₀ (Sum.inr u) = radialEvenPoly k := by rfl

/-- **Simultaneous weak consistency and Fisher entropic dissipation**:
on `augmentedIndex r` with `H = augmentedBasis r k H₀` (`H (Sum.inr ()) = radialEvenPoly k`),
solving the two linear systems (`hatCoeffs` and `coupledMatrix`) and reconstructing
`c = reconstructCoeffs (Sum.inr ()) c' cHat` yields an FE-FP drift that simultaneously satisfies
weak consistency `IsWeaklyConsistent (multiIndexSet 3 r) H₀` against `sBoltz` and the exact
Fisher entropy decay law `fpEntropyProduction = -(θ / τ) * fisherInfoRel f M_{ρ,U,θ}`. -/
theorem fefpDrift_reconstructCoeffs_weaklyConsistent_and_entropic (r k : ℕ) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (τ cd : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H₀ : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    {f sBoltz : EuclideanSpace ℝ (Fin 3) → ℝ}
    {cHat c' : augmentedIndex r → ℝ}
    (hdet : IsUnit (gramMatrix (augmentedBasis r k H₀) U f).det)
    (hcHat : gramMatrix (augmentedBasis r k H₀) U f *ᵥ cHat =
      laplacianVec (augmentedBasis r k H₀) U f +
        entropyShift (laplacianVec (augmentedBasis r k H₀) U f) (Sum.inr ()))
    (hc' : coupledMatrix (gramMatrix (augmentedBasis r k H₀) U f)
          (laplacianVec (augmentedBasis r k H₀) U f) (Sum.inr ()) *ᵥ
        (c' ∘ basisSplitEquiv (Sum.inr ())) =
      coupledRhs (Sum.inr ())
        (fun α : {α : augmentedIndex r // α ≠ Sum.inr ()} ↦
          velPairing (fun v ↦ MvPolynomial.eval (v - U).ofLp (augmentedBasis r k H₀ α.1)) sBoltz +
            weakConsistencyRhs τ (θ / τ) cd k U (augmentedBasis r k H₀ α.1) f)
        (entropyRhs k cd (centralMomentAt U 0 (2 * k) f)))
    (hf_c2 : ContDiff ℝ 2 f) (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f)
    (hmean : meanVel f = U) (htheta : thetaParam f = θ)
    (hm2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hQ_int : ∀ α : augmentedIndex r,
      Integrable (fun v ↦ MvPolynomial.eval (v - U).ofLp
        (polyLap (augmentedBasis r k H₀ α)) * f v))
    (hm2k_int : Integrable (fun v ↦ ‖v - U‖ ^ (2 * k) * f v))
    (hI_int : Integrable
      (fun v ↦ (∑ i : Fin 3, coordPartial i (fun w ↦ Real.log (f w)) v ^ 2) * f v))
    (hFA_int : ∀ i : Fin 3, Integrable (fun w ↦
      f w * Real.log (f w) * fefpDrift τ U (augmentedBasis r k H₀)
        (reconstructCoeffs (Sum.inr ()) c' cHat) cd k w i))
    (hdFA_int : ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      f w * Real.log (f w) * fefpDrift τ U (augmentedBasis r k H₀)
        (reconstructCoeffs (Sum.inr ()) c' cHat) cd k w i)))
    (hfg_int : ∀ i : Fin 3, Integrable (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w))
    (hdfg_int : ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ (1 + Real.log (f w)) * coordPartial i f w)))
    (hPFA_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3, Integrable (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H₀ α.1) * f w *
        fefpDrift τ U (augmentedBasis r k H₀) (reconstructCoeffs (Sum.inr ()) c' cHat) cd k w i))
    (hdPFA_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3, Integrable (coordPartial i (fun w ↦
      MvPolynomial.eval (w - U).ofLp (H₀ α.1) * f w *
        fefpDrift τ U (augmentedBasis r k H₀) (reconstructCoeffs (Sum.inr ()) c' cHat) cd k w i)))
    (hPdf_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - U).ofLp (H₀ α.1) * coordPartial i f w))
    (hdPdf_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦
        MvPolynomial.eval (w - U).ofLp (H₀ α.1) * coordPartial i f w)))
    (hdPf_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3,
      Integrable (fun w ↦ polyGrad (H₀ α.1) (w - U) i * f w))
    (hddPf_int : ∀ α : multiIndexSet 3 r, ∀ i : Fin 3,
      Integrable (coordPartial i (fun w ↦ polyGrad (H₀ α.1) (w - U) i * f w)))
    (hlin_int : ∀ α : multiIndexSet 3 r,
      Integrable (fun v ↦ ⟪v - U, polyGrad (H₀ α.1) (v - U)⟫ * f v))
    (hR_int : ∀ α : multiIndexSet 3 r, ∀ β : augmentedIndex r, Integrable (fun v ↦
      ⟪polyGrad (H₀ α.1) (v - U), polyGrad (augmentedBasis r k H₀ β) (v - U)⟫ * f v))
    (hstab_int : ∀ α : multiIndexSet 3 r, Integrable (fun v ↦
      ⟪polyGrad (radialEvenPoly (k + 1)) (v - U), polyGrad (H₀ α.1) (v - U)⟫ * f v)) :
    let H := augmentedBasis r k H₀
    let c := reconstructCoeffs (Sum.inr ()) c' cHat
    IsWeaklyConsistent (multiIndexSet 3 r) H₀ (fefpDrift τ U H c cd k) (fun _ ↦ θ / τ) f
        sBoltz ∧
      fpEntropyProduction (fefpDrift τ U H c cd k) (θ / τ) f =
        -(θ / τ) * fisherInfoRel f (maxwellBoltzmann3D ρ U θ) := by
  intro H c
  obtain ⟨hmom, hent⟩ := reconstructCoeffs_solves_constraints hdet hcHat hc'
  refine ⟨?_, ?_⟩
  · rw [isWeaklyConsistent_iff]
    intro α hα
    let α' : multiIndexSet 3 r := ⟨α, hα⟩
    have hfluct : ∀ v, (fluctVel (meanVel f) v : Fin 3 → ℝ) = (v - U).ofLp := fun v ↦ by
      rw [fluctVel_def, hmean]
    simp_rw [hfluct]
    have hrow := hmom ⟨Sum.inl α', Sum.inl_ne_inr⟩
    have hHα : H (Sum.inl α') = H₀ α := rfl
    rw [← hHα]
    exact (moment_equation_iff_gramMatrix τ (θ / τ) cd k U H c (Sum.inl α')
      (velPairing (fun v ↦ MvPolynomial.eval (v - U).ofLp (H (Sum.inl α'))) sBoltz)
      hf_c2 (hPFA_int α') (hdPFA_int α') (hPdf_int α') (hdPdf_int α') (hdPf_int α')
      (hddPf_int α') (hlin_int α') (hR_int α') (hstab_int α') (hQ_int (Sum.inl α'))).mpr hrow
  · refine entropy_constraint_repaired hρ hθ τ U H c cd k hf_c2 hf_pos hf_int hmean htheta
      hm2 hQ_int hm2k_int hI_int hFA_int hdFA_int hfg_int hdfg_int ?_
    have hcomm : ∑ α : augmentedIndex r, c α * laplacianVec H U f α =
        laplacianVec H U f ⬝ᵥ c := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    rw [hcomm]; exact hent

end WeakConsistency

/-! ### 2. Section 4.3 source discrepancy counterexamples (`main.tex:364, 369–370`) -/

section WeakConsistencyErrata

private lemma stdGaussian_eq_withDensity_stdGaussian3D' :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      volume.withDensity fun v ↦ ((stdGaussian3D v).toNNReal : ENNReal) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 3)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  conv_lhs =>
    rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) =
        stdGaussian3D v by simp [stdGaussian3D_def, neg_div],
      ← Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v)]
  exact ENNReal.ofReal_coe_nnreal

private lemma integrable_mvPoly_mul_stdGaussian3D' (P : MvPolynomial (Fin 3) ℝ) :
    Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval v.ofLp P * stdGaussian3D v) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using hp.fun_add hq
  | monomial s a =>
    have hprod : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, v i ^ s i)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (ProbabilityTheory.IsGaussian.integrable_prod_clm
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
        (Finset.univ : Finset (Σ i : Fin 3, Fin (s i)))
        (fun p ↦ EuclideanSpace.proj p.1) (fun _ ↦ 0)).congr
        (Filter.Eventually.of_forall fun v ↦ by simp [Fintype.prod_sigma])
    have hmon : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval v.ofLp (MvPolynomial.monomial s a))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (hprod.const_mul a).congr (Filter.Eventually.of_forall fun v ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)])
    rw [stdGaussian_eq_withDensity_stdGaussian3D', integrable_withDensity_iff_integrable_coe_smul
      isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal] at hmon
    refine hmon.congr (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
    rw [Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]

private lemma coordPartial_stdGaussian3D' (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i stdGaussian3D v = -(v i) * stdGaussian3D v := by
  have heq : stdGaussian3D = fun w ↦
      (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2) :=
    funext fun w ↦ by rw [stdGaussian3D_def]; ring_nf
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2))
      (Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) • (-(1 / 2 : ℝ) • (2 • innerSL ℝ v))) v :=
    ((hasFDerivAt_id v).norm_sq.const_mul (-(1 / 2 : ℝ))).exp
  rw [heq, coordPartial_const_mul, coordPartial_apply, hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring_nf

private lemma integrable_both_eval_stdGaussian3D' (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp P * stdGaussian3D w) ∧
      Integrable (coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp P * stdGaussian3D w)) := by
  have hcp : ∀ v, coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp P * stdGaussian3D w) v =
      MvPolynomial.eval v.ofLp (MvPolynomial.pderiv i P - MvPolynomial.X i * P) *
        stdGaussian3D v := fun v ↦ by
    have hQ := (contDiff_mvPoly_eval' P (m := 1)).differentiable one_ne_zero v
    have hg := ((show stdGaussian3D = maxwellBoltzmann3D 1 0 1 from funext fun w ↦ by
      rw [stdGaussian3D_eq_globalMaxwellian, maxwellBoltzmann3D_def]).symm ▸
      (contDiff_maxwellBoltzmann3D 1 0 one_pos (m := 1)).differentiable one_ne_zero v)
    rw [coordPartial_mul i hQ hg, ← polyGrad_apply_eq_coordPartial, polyGrad_apply,
      coordPartial_stdGaussian3D']; simp only [map_sub, map_mul, MvPolynomial.eval_X]; ring
  exact ⟨integrable_mvPoly_mul_stdGaussian3D' P, (integrable_mvPoly_mul_stdGaussian3D'
    (MvPolynomial.pderiv i P - MvPolynomial.X i * P)).congr
    (Filter.Eventually.of_forall fun v ↦ (hcp v).symm)⟩

private lemma integral_mul_mul_mul_stdGaussian3D' (i j k l : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hint_eq : ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [stdGaussian_eq_withDensity_stdGaussian3D',
      integral_withDensity_eq_integral_smul
        isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal]
    congr 1; funext v; rw [NNReal.smul_def,
      Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]
  have hmean : ∫ x : EuclideanSpace ℝ (Fin 3),
      x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext m
    change (EuclideanSpace.proj (𝕜 := ℝ) m) (∫ x : EuclideanSpace ℝ (Fin 3),
      id x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm
      ProbabilityTheory.IsGaussian.integrable_id]
    exact ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj m)
  have hcov : ∀ a b : Fin 3, ProbabilityTheory.covarianceBilinDual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.proj a) (EuclideanSpace.proj b) = if a = b then 1 else 0 := fun a b ↦ by
    have hproj : ∀ m : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) =
        fun v ↦ ⟪EuclideanSpace.single m (1 : ℝ), v⟫ := fun m ↦
      funext fun v ↦ by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [ProbabilityTheory.covarianceBilinDual_eq_covariance
      ProbabilityTheory.IsGaussian.memLp_two_id, EuclideanSpace.coe_proj, EuclideanSpace.coe_proj,
      hproj a, hproj b, ← ProbabilityTheory.covarianceBilin_apply_eq_cov
        ProbabilityTheory.IsGaussian.memLp_two_id, ProbabilityTheory.covarianceBilin_stdGaussian,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
      eq_comm]
  have h4 := ProbabilityTheory.IsGaussian.integral_mul_mul_mul_sub_dual
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace.proj i) (EuclideanSpace.proj j)
    (EuclideanSpace.proj k) (EuclideanSpace.proj l)
  simp only [id_eq, hmean, sub_zero, EuclideanSpace.coe_proj, hcov] at h4
  rw [hint_eq, h4]

private lemma integral_inner_polyGrad_radial2_X0sq_stdGaussian3D :
    ∫ v : EuclideanSpace ℝ (Fin 3),
      ⟪polyGrad (radialEvenPoly 2) v, polyGrad (MvPolynomial.X 0 ^ 2) v⟫ *
        stdGaussian3D v = 40 := by
  have hX0 : ∀ v : EuclideanSpace ℝ (Fin 3),
      polyGrad (MvPolynomial.X 0 ^ 2) v = (2 * v 0) • EuclideanSpace.single 0 1 := fun v ↦ by
    ext j; rw [polyGrad_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    by_cases hj : j = 0 <;> [ (subst hj; simp); simp [hj] ]
  have hr2 : ∀ v : EuclideanSpace ℝ (Fin 3),
      polyGrad (radialEvenPoly 2) v = (4 * ‖v‖ ^ 2) • v := fun v ↦ by
    ext j; rw [radialEvenPoly_def, polyGrad_apply, MvPolynomial.pderiv_pow, map_sum]
    simp_rw [show ∀ m : Fin 3, MvPolynomial.pderiv j (MvPolynomial.X m ^ 2) =
        if m = j then (2 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X j else 0 from fun m ↦ by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
        by_cases hm : m = j <;> [ (subst hm; simp); simp [hm] ]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul, map_natCast, map_ofNat,
      map_sum, map_pow, MvPolynomial.eval_X, PiLp.smul_apply, smul_eq_mul]
    rw [← EuclideanSpace.real_norm_sq_eq]; ring
  have h4 : ∫ v : EuclideanSpace ℝ (Fin 3), v 0 ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v = 5 := by
    have hexp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v) =
        fun v ↦ ∑ j : Fin 3, v 0 * v 0 * v j * v j * stdGaussian3D v := by
      funext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ (fun j _ ↦
      (integrable_mvPoly_mul_stdGaussian3D' (MvPolynomial.X 0 ^ 2 * MvPolynomial.X j ^ 2)).congr
        (Filter.Eventually.of_forall fun v ↦ by
          simp only [map_mul, map_pow, MvPolynomial.eval_X]; ring))]
    simp_rw [integral_mul_mul_mul_stdGaussian3D']
    simp [Fin.sum_univ_three]; norm_num
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ⟪polyGrad (radialEvenPoly 2) v, polyGrad (MvPolynomial.X 0 ^ 2) v⟫ * stdGaussian3D v) =
      fun v ↦ 8 * (v 0 ^ 2 * ‖v‖ ^ 2 * stdGaussian3D v) := funext fun v ↦ by
    rw [hr2, hX0, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [conj_trivial]; ring
  rw [hpt, integral_const_mul, h4]; norm_num

/-- **Erratum counterexample (stabilization sign in weak-consistency RHS)**:
on `stdGaussian3D` (`U = 0`), `P = X₀²`, `k = 1` (`d = 4`), `cd > 0`, the stabilization inner
product equals `40 > 0`, so the literal RHS with `-cd` differs from the repaired
`weakConsistencyRhs` (with `+cd`) by `80 * cd ≠ 0`. -/
theorem source_weakConsistencyRhs_sign_counterexample (τ D : ℝ) {cd : ℝ} (hcd : 0 < cd) :
    let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2
    let litRhs : ℝ :=
      (1 / τ) * (∫ v, ⟪v - 0, polyGrad P (v - 0)⟫ * stdGaussian3D v) -
        D * (∫ v, MvPolynomial.eval (v - 0).ofLp (polyLap P) * stdGaussian3D v) -
        cd * (∫ v, ⟪polyGrad (radialEvenPoly 2) (v - 0), polyGrad P (v - 0)⟫ * stdGaussian3D v)
    (∫ v, ⟪polyGrad (radialEvenPoly 2) v, polyGrad P v⟫ * stdGaussian3D v = 40) ∧
      weakConsistencyRhs τ D cd 1 0 P stdGaussian3D - litRhs = 80 * cd ∧
      litRhs ≠ weakConsistencyRhs τ D cd 1 0 P stdGaussian3D := by
  intro P litRhs
  have h40 : ∫ v, ⟪polyGrad (radialEvenPoly 2) v, polyGrad P v⟫ * stdGaussian3D v = 40 :=
    integral_inner_polyGrad_radial2_X0sq_stdGaussian3D
  have hdiff : weakConsistencyRhs τ D cd 1 0 P stdGaussian3D - litRhs = 80 * cd := by
    simp only [weakConsistencyRhs_apply, litRhs, sub_zero, h40]; ring
  exact ⟨h40, hdiff, fun h ↦ by linarith⟩

/-- **Erratum counterexample (index set omitting `φ` in moment equation)**:
on `stdGaussian3D` (`U = 0`) with `H = ![X₀², ‖v‖⁴]` (`α = 0` in `I_r^3` and `φ = 1` the
augmented `‖v‖^{2k}` basis element) and any `c : Fin 2 → ℝ` with `c 1 ≠ 0`, the cross-Gram
entry `R_{0,1}` equals `40 ≠ 0`, so summing only over `I_r^3` (omitting `φ`) disagrees with
both `(gramMatrix H 0 stdGaussian3D *ᵥ c) 0` and the true FE-FP pairing
`velPairing (fun v ↦ v 0 ^ 2) (fpOperator (fefpDrift τ 0 H c cd 1) (fun _ ↦ D) stdGaussian3D)`
by `40 * c 1 ≠ 0`. -/
theorem source_moment_eq_index_set_omits_phi (τ D cd : ℝ) (c : Fin 2 → ℝ) (hc1 : c 1 ≠ 0) :
    let H : Fin 2 → MvPolynomial (Fin 3) ℝ := ![MvPolynomial.X 0 ^ 2, radialEvenPoly 2]
    let R := gramMatrix H 0 stdGaussian3D
    R 0 1 = 40 ∧
      (R *ᵥ c) 0 - R 0 0 * c 0 = 40 * c 1 ∧
      (R *ᵥ c) 0 ≠ R 0 0 * c 0 ∧
      velPairing (fun v ↦ MvPolynomial.eval (v - 0).ofLp (H 0))
          (fpOperator (fefpDrift τ 0 H c cd 1) (fun _ ↦ D) stdGaussian3D) -
        (R 0 0 * c 0 - weakConsistencyRhs τ D cd 1 0 (H 0) stdGaussian3D) = 40 * c 1 := by
  intro H R
  have hR01 : R 0 1 = 40 := by
    simp only [R, gramMatrix_apply, sub_zero, H, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by rw [real_inner_comm])]
    exact integral_inner_polyGrad_radial2_X0sq_stdGaussian3D
  have hmv : (R *ᵥ c) 0 - R 0 0 * c 0 = 40 * c 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hR01]; ring
  have hmb : stdGaussian3D = maxwellBoltzmann3D 1 0 1 := funext fun w ↦ by
    rw [stdGaussian3D_eq_globalMaxwellian, maxwellBoltzmann3D_def]
  have hf_c2 : ContDiff ℝ 2 stdGaussian3D := hmb ▸ contDiff_maxwellBoltzmann3D 1 0 one_pos
  have hdrift_poly : ∀ i : Fin 3, ∃ Q : MvPolynomial (Fin 3) ℝ,
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ fefpDrift τ 0 H c cd 1 w i) =
        fun w ↦ MvPolynomial.eval w.ofLp Q := fun i ↦ by
    refine ⟨-(τ⁻¹) • MvPolynomial.X i +
        (∑ β : Fin 2, c β • MvPolynomial.pderiv i (H β)) -
        cd • MvPolynomial.pderiv i (radialEvenPoly 2), funext fun w ↦ ?_⟩
    simp [fefpDrift_apply, linearFpDrift_apply, fefpGradPotential_apply, polyGrad_apply,
      MvPolynomial.smul_eq_C_mul]
  have hPFA_both : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - 0).ofLp (H 0) * stdGaussian3D w *
        fefpDrift τ 0 H c cd 1 w i) ∧
      Integrable (coordPartial i (fun w ↦ MvPolynomial.eval (w - 0).ofLp (H 0) * stdGaussian3D w *
        fefpDrift τ 0 H c cd 1 w i)) := fun i ↦ by
    obtain ⟨Q, hQ⟩ := hdrift_poly i
    have heq : (fun w ↦ MvPolynomial.eval (w - 0).ofLp (H 0) * stdGaussian3D w *
          fefpDrift τ 0 H c cd 1 w i) =
        fun w ↦ MvPolynomial.eval w.ofLp (H 0 * Q) * stdGaussian3D w := funext fun w ↦ by
      rw [sub_zero, congrFun hQ w, map_mul]; ring
    simpa only [heq] using integrable_both_eval_stdGaussian3D' (H 0 * Q) i
  have hPdf_both : ∀ i : Fin 3,
      Integrable (fun w ↦ MvPolynomial.eval (w - 0).ofLp (H 0) * coordPartial i stdGaussian3D w) ∧
      Integrable (coordPartial i (fun w ↦
        MvPolynomial.eval (w - 0).ofLp (H 0) * coordPartial i stdGaussian3D w)) := fun i ↦ by
    have heq : (fun w ↦ MvPolynomial.eval (w - 0).ofLp (H 0) * coordPartial i stdGaussian3D w) =
        fun w ↦ MvPolynomial.eval w.ofLp (-(H 0 * MvPolynomial.X i)) * stdGaussian3D w :=
      funext fun w ↦ by rw [sub_zero, coordPartial_stdGaussian3D']; simp; ring
    simpa only [heq] using integrable_both_eval_stdGaussian3D' (-(H 0 * MvPolynomial.X i)) i
  have hdPf_both : ∀ i : Fin 3,
      Integrable (fun w ↦ polyGrad (H 0) (w - 0) i * stdGaussian3D w) ∧
      Integrable (coordPartial i (fun w ↦ polyGrad (H 0) (w - 0) i * stdGaussian3D w)) := fun i ↦ by
    have heq : (fun w ↦ polyGrad (H 0) (w - 0) i * stdGaussian3D w) =
        fun w ↦ MvPolynomial.eval w.ofLp (MvPolynomial.pderiv i (H 0)) * stdGaussian3D w :=
      funext fun w ↦ by simp [polyGrad_apply]
    simpa only [heq] using integrable_both_eval_stdGaussian3D' (MvPolynomial.pderiv i (H 0)) i
  have hlin_int : Integrable (fun v ↦ ⟪v - 0, polyGrad (H 0) (v - 0)⟫ * stdGaussian3D v) := by
    refine (integrable_mvPoly_mul_stdGaussian3D'
      (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (H 0))).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply,
      map_sum, map_mul, MvPolynomial.eval_X, mul_comm]
  have hR_int : ∀ β : Fin 2, Integrable
      (fun v ↦ ⟪polyGrad (H 0) (v - 0), polyGrad (H β) (v - 0)⟫ * stdGaussian3D v) := fun β ↦ by
    refine (integrable_mvPoly_mul_stdGaussian3D'
      (∑ i : Fin 3, MvPolynomial.pderiv i (H 0) * MvPolynomial.pderiv i (H β))).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply,
      map_sum, map_mul, mul_comm]
  have hstab_int : Integrable (fun v ↦
      ⟪polyGrad (radialEvenPoly 2) (v - 0), polyGrad (H 0) (v - 0)⟫ * stdGaussian3D v) := by
    refine (integrable_mvPoly_mul_stdGaussian3D'
      (∑ i : Fin 3, MvPolynomial.pderiv i (radialEvenPoly 2) * MvPolynomial.pderiv i (H 0))).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply,
      map_sum, map_mul, mul_comm]
  have hlap_int : Integrable
      (fun v ↦ MvPolynomial.eval (v - 0).ofLp (polyLap (H 0)) * stdGaussian3D v) := by
    simpa only [sub_zero] using integrable_mvPoly_mul_stdGaussian3D' (polyLap (H 0))
  have hpair := velPairing_fpOperator_fefpDrift τ D cd 1 0 H c 0 hf_c2
    (fun i ↦ (hPFA_both i).1) (fun i ↦ (hPFA_both i).2)
    (fun i ↦ (hPdf_both i).1) (fun i ↦ (hPdf_both i).2)
    (fun i ↦ (hdPf_both i).1) (fun i ↦ (hdPf_both i).2)
    hlin_int hR_int hstab_int hlap_int
  refine ⟨hR01, hmv, fun heq ↦ hc1 (by linarith), ?_⟩
  rw [hpair]; linarith

end WeakConsistencyErrata

/-! ### 3. Section 4.5: Elliptic Gaussian and time scale derivation (Eqs. (26)–(32)) -/

section TimeScaleDerivation

/-- 3D diagonal elliptic (anisotropic) Gaussian density `f_G(v)`:
`f_G(v) = (2π)^{-3/2} (∏_i λ_i)^{-1/2} exp(-½ ∑_i v_i² / λ_i)`. -/
noncomputable def ellipticGaussian3D (lam : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (∏ i : Fin 3, lam i) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 3, v i ^ 2 / lam i)

theorem ellipticGaussian3D_def (lam : Fin 3 → ℝ) :
    ellipticGaussian3D lam = fun v ↦
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (∏ i : Fin 3, lam i) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 3, v i ^ 2 / lam i) := by rfl

@[simp, grind =] theorem ellipticGaussian3D_apply (lam : Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ellipticGaussian3D lam v =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (∏ i : Fin 3, lam i) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 3, v i ^ 2 / lam i) := by rfl

/-- Pointwise positivity of `ellipticGaussian3D lam` when `∀ i, 0 < lam i`. -/
theorem ellipticGaussian3D_pos {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < ellipticGaussian3D lam v := by
  rw [ellipticGaussian3D_apply]
  have hprod : 0 < ∏ i : Fin 3, lam i := Finset.prod_pos fun i _ ↦ hlam i
  positivity

/-- Factorization of `ellipticGaussian3D lam` into a product of three 1D Gaussian densities. -/
theorem ellipticGaussian3D_eq_prod {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ellipticGaussian3D lam v =
      ∏ i : Fin 3, (2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(v i ^ 2) / (2 * lam i)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ellipticGaussian3D_apply]
  have hexp : (∑ i : Fin 3, -(v i ^ 2) / (2 * lam i)) =
      -(1 / 2 : ℝ) * ∑ i : Fin 3, v i ^ 2 / lam i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfac : (∏ i : Fin 3, (2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2)) =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (∏ i : Fin 3, lam i) ^ (-(1 : ℝ) / 2) := by
    have h1 : ∀ i : Fin 3, (2 * Real.pi * lam i) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (lam i) ^ (-(1 : ℝ) / 2) := fun i ↦
      Real.mul_rpow hpi.le (hlam i).le
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]; norm_num
    · rw [Fin.prod_univ_three, Fin.prod_univ_three]
      rw [Real.mul_rpow (mul_nonneg (hlam 0).le (hlam 1).le) (hlam 2).le,
        Real.mul_rpow (hlam 0).le (hlam 1).le]
  rw [hexp, hfac]

/-- At `lam = 1`, `ellipticGaussian3D` coincides with `stdGaussian3D`. -/
theorem ellipticGaussian3D_one_eq_stdGaussian3D (v : EuclideanSpace ℝ (Fin 3)) :
    ellipticGaussian3D (fun _ ↦ 1) v = stdGaussian3D v := by
  rw [ellipticGaussian3D_apply, stdGaussian3D_def, Finset.prod_const_one, Real.one_rpow, mul_one]
  congr 1
  · norm_num [neg_div]
  · congr 1; simp only [div_one, ← EuclideanSpace.real_norm_sq_eq]; ring

private noncomputable def gauss1D (a x : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / (2 * a))

private lemma gauss1D_eq_exp (a x : ℝ) :
    gauss1D a x = (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (-((2 * a)⁻¹) * x ^ 2) := by
  simp only [gauss1D]; congr 2; ring

private lemma integrable_gauss1D {a : ℝ} (ha : 0 < a) : Integrable (gauss1D a) := by
  have heq : gauss1D a = fun x ↦ (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
      Real.exp (-((2 * a)⁻¹) * x ^ 2) := funext (gauss1D_eq_exp a)
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < (2 * a)⁻¹)).const_mul _

private lemma integral_gauss1D {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, gauss1D a x = 1 := by
  have hpi : 0 < 2 * Real.pi * a := by positivity
  simp_rw [gauss1D_eq_exp, integral_const_mul, integral_gaussian (2 * a)⁻¹]
  rw [show Real.pi / (2 * a)⁻¹ = 2 * Real.pi * a by field_simp [ha.ne'],
    Real.sqrt_eq_rpow, ← Real.rpow_add hpi]; norm_num

private lemma integrable_sq_mul_gauss1D {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * gauss1D a x) := by
  set b : ℝ := (2 * a)⁻¹
  have hb : 0 < b := by positivity
  have hbase : Integrable (fun x : ℝ ↦ ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * (2 / b)) *
      Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul _
  refine hbase.mono' ((continuous_pow 2).mul (continuous_const.mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * a))))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by rw [gauss1D_eq_exp]; positivity), gauss1D_eq_exp]
  have hexp : b / 2 * x ^ 2 ≤ Real.exp (b / 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (b / 2 * x ^ 2)]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-b * x ^ 2)).le
  rw [← Real.exp_add, show b / 2 * x ^ 2 + -b * x ^ 2 = -(b / 2) * x ^ 2 by ring] at hmul
  have hle : x ^ 2 * Real.exp (-b * x ^ 2) ≤ (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / b)
    have h2 : (2 / b) * (b / 2 * x ^ 2 * Real.exp (-b * x ^ 2)) =
        x ^ 2 * Real.exp (-b * x ^ 2) := by field_simp [hb.ne']
    linarith
  have hc : 0 ≤ (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) := by positivity
  calc x ^ 2 * ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (-b * x ^ 2))
      = (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by ring
    _ ≤ (2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * ((2 / b) * Real.exp (-(b / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hc
    _ = ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * (2 / b)) * Real.exp (-(b / 2) * x ^ 2) := by ring

private lemma integrable_id_mul_gauss1D {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x * gauss1D a x) := by
  refine ((integrable_gauss1D ha).add (integrable_sq_mul_gauss1D ha)).mono'
    (continuous_id.mul (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * a))))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hg : 0 ≤ gauss1D a x := by rw [gauss1D_eq_exp]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg, Pi.add_apply]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma integral_id_mul_gauss1D (a : ℝ) : ∫ x : ℝ, x * gauss1D a x = 0 := by
  have hneg : ∫ x : ℝ, x * gauss1D a x = -(∫ x : ℝ, x * gauss1D a x) := by
    conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ ↦ x * gauss1D a x)]
    rw [← integral_neg]; congr 1; funext x; simp [gauss1D]
  linarith

private lemma integral_sq_mul_gauss1D {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * gauss1D a x = a := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ t * gauss1D a t)
      (gauss1D a x - a⁻¹ * (x ^ 2 * gauss1D a x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((2 * a)⁻¹) * t ^ 2)))
        (1 * ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) * Real.exp (-((2 * a)⁻¹) * x ^ 2)) +
          x * ((2 * Real.pi * a) ^ (-(1 : ℝ) / 2) *
            (Real.exp (-((2 * a)⁻¹) * x ^ 2) * (-((2 * a)⁻¹) * (2 * x ^ (2 - 1)))))) x :=
      (hasDerivAt_id x).mul ((((hasDerivAt_pow 2 x).const_mul (-((2 * a)⁻¹))).exp).const_mul _)
    convert h1 using 1
    · funext t; rw [gauss1D_eq_exp]
    · rw [gauss1D_eq_exp]; field_simp [ha.ne']; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((integrable_gauss1D ha).sub ((integrable_sq_mul_gauss1D ha).const_mul a⁻¹))
    (integrable_id_mul_gauss1D ha)
  rw [integral_sub (integrable_gauss1D ha) ((integrable_sq_mul_gauss1D ha).const_mul a⁻¹),
    integral_const_mul, integral_gauss1D ha] at h0
  have hinv : a⁻¹ * ∫ x : ℝ, x ^ 2 * gauss1D a x = 1 := by linarith
  calc ∫ x : ℝ, x ^ 2 * gauss1D a x = a * (a⁻¹ * ∫ x : ℝ, x ^ 2 * gauss1D a x) := by
        field_simp [ha.ne']
    _ = a := by rw [hinv, mul_one]

/-- `ellipticGaussian3D lam` is a velocity probability density whenever `∀ i, 0 < lam i`. -/
theorem isVelocityProbDensity_ellipticGaussian3D {lam : Fin 3 → ℝ}
    (hlam : ∀ i : Fin 3, 0 < lam i) : IsVelocityProbDensity (ellipticGaussian3D lam) := by
  rw [isVelocityProbDensity_iff]
  refine ⟨Continuous.measurable (by rw [ellipticGaussian3D_def]; fun_prop),
    fun v ↦ (ellipticGaussian3D_pos hlam v).le, ?_⟩
  have hvol := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (ellipticGaussian3D lam)
  rw [← hvol]
  change ∫ x : Fin 3 → ℝ, ellipticGaussian3D lam (WithLp.toLp 2 x) = 1
  simp_rw [ellipticGaussian3D_eq_prod hlam]
  change ∫ x : Fin 3 → ℝ, ∏ i : Fin 3, gauss1D (lam i) (x i) = 1
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_gauss1D (hlam _)]
  simp

/-- Gas density of `ellipticGaussian3D lam` is `1`. -/
theorem gasDensity_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i) :
    gasDensity (ellipticGaussian3D lam) = 1 := by
  rw [gasDensity_def]; exact (isVelocityProbDensity_ellipticGaussian3D hlam).integral_eq_one

/-- Mean velocity of `ellipticGaussian3D lam` is `0`. -/
theorem meanVel_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i) :
    meanVel (ellipticGaussian3D lam) = 0 := by
  rw [meanVel_def, gasDensity_ellipticGaussian3D hlam, inv_one, one_smul]
  let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hneg : ∫ v, ellipticGaussian3D lam v • v = -(∫ v, ellipticGaussian3D lam v • v) := calc
    ∫ v, ellipticGaussian3D lam v • v
        = ∫ v, ellipticGaussian3D lam (e v) • e v :=
          (e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv)
            (fun v ↦ ellipticGaussian3D lam v • v)).symm
    _ = ∫ v, -(ellipticGaussian3D lam v • v) := integral_congr_ae (Filter.Eventually.of_forall
          fun v ↦ by simp [e, ellipticGaussian3D_apply])
    _ = -(∫ v, ellipticGaussian3D lam v • v) := integral_neg _
  have h2 : (2 : ℝ) • ∫ v, ellipticGaussian3D lam v • v = 0 := by
    rw [two_smul]
    calc (∫ v, ellipticGaussian3D lam v • v) + (∫ v, ellipticGaussian3D lam v • v)
        = (∫ v, ellipticGaussian3D lam v • v) + -(∫ v, ellipticGaussian3D lam v • v) := by
          conv_lhs => rhs; rw [hneg]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma prod_gauss1D_sq_eq (lam x : Fin 3 → ℝ) (i : Fin 3) :
    x i ^ 2 * ∏ k : Fin 3, gauss1D (lam k) (x k) =
      ∏ k : Fin 3, (if k = i then x k ^ 2 * gauss1D (lam k) (x k) else gauss1D (lam k) (x k)) := by
  conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ gauss1D (lam k) (x k))
    (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ if k = i then x k ^ 2 * gauss1D (lam k) (x k) else gauss1D (lam k) (x k))
    (Finset.mem_univ i)]
  simp only [↓reduceIte, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]

private lemma integrable_coord_sq_mul_ellipticGaussian3D {lam : Fin 3 → ℝ}
    (hlam : ∀ i : Fin 3, 0 < lam i) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i ^ 2 * ellipticGaussian3D lam v) := by
  have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  rw [← he.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  let g : Fin 3 → ℝ → ℝ := fun k t ↦
    if k = i then t ^ 2 * gauss1D (lam k) t else gauss1D (lam k) t
  have heq : ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v i ^ 2 * ellipticGaussian3D lam v) ∘
        MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) =
      fun x : Fin 3 → ℝ ↦ ∏ k : Fin 3, g k (x k) := by
    funext x; simp only [Function.comp_apply, MeasurableEquiv.toLp_apply,
      ellipticGaussian3D_eq_prod hlam]
    exact prod_gauss1D_sq_eq lam x i
  rw [heq, MeasureTheory.volume_pi]
  refine Integrable.fintype_prod (f := g) (μ := fun _ ↦ volume) fun k ↦ ?_
  dsimp only [g]
  split_ifs
  · exact integrable_sq_mul_gauss1D (hlam k)
  · exact integrable_gauss1D (hlam k)

/-- Pressure tensor of `ellipticGaussian3D lam` is diagonal: `Π_{ij} = λ_i δ_{ij}`. -/
theorem pressureTensor_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (i j : Fin 3) : pressureTensor (ellipticGaussian3D lam) i j = if i = j then lam i else 0 := by
  rw [pressureTensor_def, meanVel_ellipticGaussian3D hlam]; simp only [sub_zero]
  have hvol := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
    (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * v j * ellipticGaussian3D lam v)
  rw [← hvol]
  change ∫ x : Fin 3 → ℝ, x i * x j * ellipticGaussian3D lam (WithLp.toLp 2 x) = _
  simp_rw [ellipticGaussian3D_eq_prod hlam]
  change ∫ x : Fin 3 → ℝ, x i * x j * ∏ k : Fin 3, gauss1D (lam k) (x k) = _
  by_cases hij : i = j
  · subst hij
    let g : Fin 3 → ℝ → ℝ := fun k t ↦
      if k = i then t ^ 2 * gauss1D (lam k) t else gauss1D (lam k) t
    have hrew : (fun x : Fin 3 → ℝ ↦ x i * x i * ∏ k : Fin 3, gauss1D (lam k) (x k)) =
        fun x : Fin 3 → ℝ ↦ ∏ k : Fin 3, g k (x k) := funext fun x ↦ by
      rw [← sq]; exact prod_gauss1D_sq_eq lam x i
    rw [hrew, integral_fintype_prod_volume_eq_prod (f := g),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Finset.prod_eq_single i]
    · simp [g, integral_sq_mul_gauss1D (hlam i)]
    · intro k _ hki; simp [g, hki, integral_gauss1D (hlam k)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · let g : Fin 3 → ℝ → ℝ := fun k t ↦
      if k = i then t * gauss1D (lam k) t
      else if k = j then t * gauss1D (lam k) t
      else gauss1D (lam k) t
    have hrew : (fun x : Fin 3 → ℝ ↦ x i * x j * ∏ k : Fin 3, gauss1D (lam k) (x k)) =
        fun x : Fin 3 → ℝ ↦ ∏ k : Fin 3, g k (x k) := funext fun x ↦ by
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      conv_lhs =>
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ gauss1D (lam k) (x k))
          (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ gauss1D (lam k) (x k)) hj_mem]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (x k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ g k (x k)) hj_mem]
      have hgi : g i (x i) = x i * gauss1D (lam i) (x i) := by simp [g]
      have hgj : g j (x j) = x j * gauss1D (lam j) (x j) := by simp [g, Ne.symm hij]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, g k (x k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j, gauss1D (lam k) (x k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [g, hki, hkj]
      rw [hgi, hgj, hrest]; ring
    rw [hrew, integral_fintype_prod_volume_eq_prod (f := g),
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, integral_id_mul_gauss1D])

/-- Under `∑ i, lam i = 3`, scalar pressure of `ellipticGaussian3D lam` equals `1`. -/
theorem scalarPressure_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (hsum : ∑ i : Fin 3, lam i = 3) : scalarPressure (ellipticGaussian3D lam) = 1 := by
  have hint : ∀ i : Fin 3, Integrable (fun v ↦
      (v - meanVel (ellipticGaussian3D lam)) i * (v - meanVel (ellipticGaussian3D lam)) i *
        ellipticGaussian3D lam v) := fun i ↦ by
    rw [meanVel_ellipticGaussian3D hlam]; simp only [sub_zero, ← sq]
    exact integrable_coord_sq_mul_ellipticGaussian3D hlam i
  have htr := trace_pressureTensor_eq_three_mul_scalarPressure hint
  simp only [pressureTensor_ellipticGaussian3D hlam, ↓reduceIte, hsum] at htr; linarith

/-- Under `∑ i, lam i = 3`, temperature parameter `θ` of `ellipticGaussian3D lam` equals `1`. -/
theorem thetaParam_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (hsum : ∑ i : Fin 3, lam i = 3) : thetaParam (ellipticGaussian3D lam) = 1 := by
  have h := scalarPressure_eq_gasDensity_mul_thetaParam
    (by rw [gasDensity_ellipticGaussian3D hlam]; exact one_ne_zero)
  rw [scalarPressure_ellipticGaussian3D hlam hsum, gasDensity_ellipticGaussian3D hlam, one_mul] at h
  exact h.symm

/-- Under `∑ i, lam i = 3`, stress tensor of `ellipticGaussian3D lam` is diagonal with
`σ_{ii} = λ_i - 1`. -/
theorem stressTensor_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (hsum : ∑ i : Fin 3, lam i = 3) (i j : Fin 3) :
    stressTensor (ellipticGaussian3D lam) i j = if i = j then lam i - 1 else 0 := by
  rw [stressTensor_def, pressureTensor_ellipticGaussian3D hlam,
    scalarPressure_ellipticGaussian3D hlam hsum]
  split_ifs <;> ring

/-- **Exact Boltzmann entropy of `ellipticGaussian3D lam`**:
`H[f_G] = -(3/2) log(2π) - 3/2 - (1/2) ∑_i log(λ_i)`. -/
theorem entropyFunctional_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i) :
    entropyFunctional (ellipticGaussian3D lam) =
      -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - 3 / 2 -
        (1 / 2 : ℝ) * ∑ i : Fin 3, Real.log (lam i) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hprod : 0 < ∏ i : Fin 3, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hlog : ∀ v : EuclideanSpace ℝ (Fin 3),
      Real.log (ellipticGaussian3D lam v) =
        (-(3 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * ∑ i : Fin 3, Real.log (lam i)) -
          (1 / 2 : ℝ) * ∑ i : Fin 3, (lam i)⁻¹ * v i ^ 2 := fun v ↦ by
    rw [ellipticGaussian3D_apply, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_rpow hpi, Real.log_rpow hprod,
      Real.log_prod fun i _ ↦ (hlam i).ne']
    simp_rw [div_eq_inv_mul]; ring
  set C : ℝ := -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * ∑ i : Fin 3, Real.log (lam i)
  have hpt : (fun v ↦ ellipticGaussian3D lam v * Real.log (ellipticGaussian3D lam v)) =
      fun v ↦ C * ellipticGaussian3D lam v -
        (1 / 2 : ℝ) * ∑ i : Fin 3, (lam i)⁻¹ * (v i ^ 2 * ellipticGaussian3D lam v) :=
    funext fun v ↦ by
      rw [hlog v, mul_sub, mul_comm (ellipticGaussian3D lam v) C]
      congr 1; rw [← mul_assoc, mul_comm (ellipticGaussian3D lam v) (1 / 2 : ℝ), mul_assoc,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hf_int : Integrable (ellipticGaussian3D lam) :=
    (isVelocityProbDensity_ellipticGaussian3D hlam).integrable
  have hsum_int : Integrable (fun v ↦
      ∑ i : Fin 3, (lam i)⁻¹ * (v i ^ 2 * ellipticGaussian3D lam v)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_mul_ellipticGaussian3D hlam i).const_mul (lam i)⁻¹
  have hsq : ∀ i : Fin 3, ∫ v, v i ^ 2 * ellipticGaussian3D lam v = lam i := fun i ↦ by
    have hpt' := pressureTensor_ellipticGaussian3D hlam i i
    rw [pressureTensor_def, meanVel_ellipticGaussian3D hlam] at hpt'
    simpa only [sub_zero, ← sq, ↓reduceIte] using hpt'
  rw [entropyFunctional_apply, hpt, integral_sub (hf_int.const_mul C) (hsum_int.const_mul _),
    integral_const_mul, integral_const_mul,
    (isVelocityProbDensity_ellipticGaussian3D hlam).integral_eq_one, mul_one,
    integral_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_mul_ellipticGaussian3D hlam i).const_mul (lam i)⁻¹]
  simp_rw [integral_const_mul, hsq, inv_mul_cancel₀ (hlam _).ne']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat, C]
  ring

/-- **Boltzmann entropy decay rate for `ellipticGaussian3D`**: under the Maxwell-molecule
relaxation ODE `dλ_i/dt = -(p/μ)(λ_i - 1)`,
`d/dt H[f_G(t)] = -(p / (2μ)) * ∑_i (1/λ_i - 1)`. -/
theorem hasDerivAt_entropyFunctional_ellipticGaussian3D (lam : ℝ → Fin 3 → ℝ) (t₀ p μ : ℝ)
    (hpos : ∀ i : Fin 3, 0 < lam t₀ i)
    (hderiv : ∀ i : Fin 3, HasDerivAt (fun t ↦ lam t i) (-(p / μ) * (lam t₀ i - 1)) t₀) :
    HasDerivAt (fun t ↦ entropyFunctional (ellipticGaussian3D (lam t)))
      (-(p / (2 * μ)) * ∑ i : Fin 3, (1 / lam t₀ i - 1)) t₀ := by
  have hev_pos : ∀ᶠ t in nhds t₀, ∀ i : Fin 3, 0 < lam t i := by
    rw [Filter.eventually_all]
    exact fun i ↦ ((hderiv i).continuousAt.eventually (lt_mem_nhds (hpos i)))
  have hev_eq : (fun t ↦ entropyFunctional (ellipticGaussian3D (lam t))) =ᶠ[nhds t₀]
      fun t ↦ -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - 3 / 2 -
        (1 / 2 : ℝ) * ∑ i : Fin 3, Real.log (lam t i) :=
    hev_pos.mono fun t ht ↦ entropyFunctional_ellipticGaussian3D ht
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i : Fin 3, Real.log (lam t i))
      (∑ i : Fin 3, (-(p / μ) * (lam t₀ i - 1)) / lam t₀ i) t₀ := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun t ↦ Real.log (lam t i))
          ((-(p / μ) * (lam t₀ i - 1)) / lam t₀ i) t₀ := fun i _ ↦
      (hderiv i).log (hpos i).ne'
    simpa only using HasDerivAt.fun_sum hterm
  have hfull : HasDerivAt
      (fun t ↦ -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - 3 / 2 -
        (1 / 2 : ℝ) * ∑ i : Fin 3, Real.log (lam t i))
      (0 - (1 / 2 : ℝ) * ∑ i : Fin 3, (-(p / μ) * (lam t₀ i - 1)) / lam t₀ i) t₀ :=
    (hasDerivAt_const t₀ _).sub (hsum_deriv.const_mul (1 / 2 : ℝ))
  have hval : 0 - (1 / 2 : ℝ) * ∑ i : Fin 3, (-(p / μ) * (lam t₀ i - 1)) / lam t₀ i =
      -(p / (2 * μ)) * ∑ i : Fin 3, (1 / lam t₀ i - 1) := by
    rw [zero_sub, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : lam t₀ i ≠ 0 := (hpos i).ne'
    by_cases hμ : μ = 0
    · subst hμ; simp
    · field_simp [hi, hμ]; ring
  exact (hval ▸ hfull).congr_of_eventuallyEq hev_eq

/-- Companion formulation of `hasDerivAt_entropyFunctional_ellipticGaussian3D` directly using
the Maxwell-molecule stress relaxation ODE `dλ_i/dt = -(p/μ) σ_{ii}` (`∑_i λ_i = 3`). -/
theorem hasDerivAt_entropyFunctional_ellipticGaussian3D_of_stressRelaxation (lam : ℝ → Fin 3 → ℝ)
    (t₀ p μ : ℝ) (hpos : ∀ i : Fin 3, 0 < lam t₀ i) (hsum : ∑ i : Fin 3, lam t₀ i = 3)
    (hderiv : ∀ i : Fin 3, HasDerivAt (fun t ↦ lam t i)
      (-(p / μ) * stressTensor (ellipticGaussian3D (lam t₀)) i i) t₀) :
    HasDerivAt (fun t ↦ entropyFunctional (ellipticGaussian3D (lam t)))
      (-(p / (2 * μ)) * ∑ i : Fin 3, (1 / lam t₀ i - 1)) t₀ := by
  refine hasDerivAt_entropyFunctional_ellipticGaussian3D lam t₀ p μ hpos fun i ↦ ?_
  simpa only [stressTensor_ellipticGaussian3D hpos hsum, ↓reduceIte] using hderiv i

/-- **Relative Fisher information of `ellipticGaussian3D lam` relative to `stdGaussian3D`**:
`I(f_G | f_0) = ∑_i (1/λ_i - 1)² λ_i`. -/
theorem fisherInfoRel_ellipticGaussian3D {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i) :
    fisherInfoRel (ellipticGaussian3D lam) stdGaussian3D =
      ∑ i : Fin 3, (1 / lam i - 1) ^ 2 * lam i := by
  have hprod : 0 < ∏ i : Fin 3, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hlog_ratio : (fun w : EuclideanSpace ℝ (Fin 3) ↦
        Real.log (ellipticGaussian3D lam w / stdGaussian3D w)) =
      fun w ↦ Real.log ((∏ j : Fin 3, lam j) ^ (-(1 : ℝ) / 2)) +
        ∑ j : Fin 3, ((1 - 1 / lam j) / 2) * w j ^ 2 := funext fun w ↦ by
    have hstd_pos : 0 < stdGaussian3D w := by rw [stdGaussian3D_def]; positivity
    rw [Real.log_div (ellipticGaussian3D_pos hlam w).ne' hstd_pos.ne',
      ellipticGaussian3D_apply, stdGaussian3D_def,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp,
      show (2 * Real.pi) ^ (-(3 : ℝ) / 2) = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) by norm_num [neg_div],
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hdiv2 : (-(∑ i : Fin 3, w i ^ 2)) / 2 = -(∑ j : Fin 3, w j ^ 2 / 2) := by
      rw [neg_div, Finset.sum_div]
    have hsum : (∑ j : Fin 3, ((1 - 1 / lam j) / 2) * w j ^ 2) =
        (∑ j : Fin 3, -(1 / 2 : ℝ) * (w j ^ 2 / lam j)) + ∑ j : Fin 3, w j ^ 2 / 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiv2, hsum]; ring
  have hcp : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      coordPartial i (fun w ↦ Real.log (ellipticGaussian3D lam w / stdGaussian3D w)) v =
        (1 - 1 / lam i) * v i := fun i v ↦ by
    rw [hlog_ratio]
    have hterm_diff : ∀ j : Fin 3, DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((1 - 1 / lam j) / 2) * w j ^ 2) v := fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.pow 2).const_mul _
    rw [coordPartial_add i (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j),
      coordPartial_const, zero_add, coordPartial_apply,
      fderiv_fun_sum fun j _ ↦ hterm_diff j, sum_apply]
    have hsingle : ∀ j : Fin 3,
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((1 - 1 / lam j) / 2) * w j ^ 2) v
          (EuclideanSpace.single i 1) = if j = i then (1 - 1 / lam j) * v j else 0 := fun j ↦ by
      have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((1 - 1 / lam j) / 2) * w j ^ 2)
          (((1 - 1 / lam j) / 2) • ((2 * v j) •
            (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) v := by
        simpa [pow_one] using ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.pow 2).const_mul _
      rw [hf.fderiv]
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.single_apply]
      split_ifs <;> ring
    simp_rw [hsingle]; simp
  have hsq : ∀ i : Fin 3, ∫ v, v i ^ 2 * ellipticGaussian3D lam v = lam i := fun i ↦ by
    have hpt := pressureTensor_ellipticGaussian3D hlam i i
    rw [pressureTensor_def, meanVel_ellipticGaussian3D hlam] at hpt
    simpa only [sub_zero, ← sq, ↓reduceIte] using hpt
  rw [fisherInfoRel_apply]
  have hpt : (fun v ↦ (∑ i : Fin 3,
        coordPartial i (fun w ↦ Real.log (ellipticGaussian3D lam w / stdGaussian3D w)) v ^ 2) *
        ellipticGaussian3D lam v) =
      fun v ↦ ∑ i : Fin 3, (1 / lam i - 1) ^ 2 * (v i ^ 2 * ellipticGaussian3D lam v) :=
    funext fun v ↦ by
      simp_rw [hcp, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_sq_mul_ellipticGaussian3D hlam i).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hsq i]

/-- **FE-FP entropy decay rate for `ellipticGaussian3D lam`**:
`-τ⁻¹ I(f_G | f_0) = -τ⁻¹ ∑_i (1/λ_i - 1)² λ_i`. -/
theorem fefp_entropyDecayRate_ellipticGaussian3D (τ : ℝ) {lam : Fin 3 → ℝ}
    (hlam : ∀ i : Fin 3, 0 < lam i) :
    -τ⁻¹ * fisherInfoRel (ellipticGaussian3D lam) stdGaussian3D =
      -τ⁻¹ * ∑ i : Fin 3, (1 / lam i - 1) ^ 2 * lam i := by
  rw [fisherInfoRel_ellipticGaussian3D hlam]

/-- **Algebraic cancellation identity**: when `∀ i, 0 < lam i` and
`∑_i λ_i = 3`, `∑_i (1/λ_i - 1)² λ_i = ∑_i (1/λ_i - 1)`. -/
theorem sum_fisher_eq_sum_boltz {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (hsum : ∑ i : Fin 3, lam i = 3) :
    ∑ i : Fin 3, (1 / lam i - 1) ^ 2 * lam i = ∑ i : Fin 3, (1 / lam i - 1) := by
  have hterm : ∀ i : Fin 3, (1 / lam i - 1) ^ 2 * lam i = (1 / lam i - 1) + (lam i - 1) :=
    fun i ↦ by field_simp [(hlam i).ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  ring

/-- **Strict positivity for anisotropic elliptic Gaussians**: if `∀ i, 0 < lam i`,
`∑_i λ_i = 3`, and `∃ i, lam i ≠ 1`, then `0 < ∑_i (1/λ_i - 1)`. -/
theorem sum_boltz_pos_of_anisotropic {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i)
    (hsum : ∑ i : Fin 3, lam i = 3) (haniso : ∃ i : Fin 3, lam i ≠ 1) :
    0 < ∑ i : Fin 3, (1 / lam i - 1) := by
  rw [← sum_fisher_eq_sum_boltz hlam hsum]
  obtain ⟨i₀, hi₀⟩ := haniso
  have hne : 1 / lam i₀ - 1 ≠ 0 := fun h0 ↦ hi₀ <| by
    have h1 : 1 / lam i₀ = 1 := sub_eq_zero.mp h0
    rw [div_eq_iff (hlam i₀).ne'] at h1; linarith
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hne) (hlam i₀))
    (Finset.single_le_sum (f := fun i : Fin 3 ↦ (1 / lam i - 1) ^ 2 * lam i)
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (hlam i).le) (Finset.mem_univ i₀))

/-- **Time scale characterization (repaired)**:
for any anisotropic diagonal elliptic Gaussian (`∀ i, 0 < lam i`, `∑_i λ_i = 3`, `∃ i, λ_i ≠ 1`)
and positive `p, μ, τ`, equating the Boltzmann and FE-FP entropy decay rates uniquely fixes
`τ = 2μ / p`. -/
theorem timeScale_eq_two_mul_div_iff {p μ τ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hτ : 0 < τ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i : Fin 3, 0 < lam i) (hsum : ∑ i : Fin 3, lam i = 3)
    (haniso : ∃ i : Fin 3, lam i ≠ 1) :
    -(p / (2 * μ)) * ∑ i : Fin 3, (1 / lam i - 1) =
        -τ⁻¹ * fisherInfoRel (ellipticGaussian3D lam) stdGaussian3D ↔
      τ = 2 * μ / p := by
  rw [fisherInfoRel_ellipticGaussian3D hlam, sum_fisher_eq_sum_boltz hlam hsum]
  have hS : (∑ i : Fin 3, (1 / lam i - 1)) ≠ 0 :=
    (sum_boltz_pos_of_anisotropic hlam hsum haniso).ne'
  constructor
  · intro heq
    have h1 : p / (2 * μ) = τ⁻¹ := by
      have h2 := mul_right_cancel₀ hS heq
      linarith
    have h3 : τ * (p / (2 * μ)) = 1 := by rw [h1, mul_inv_cancel₀ hτ.ne']
    rw [eq_div_iff hp.ne']; field_simp [hμ.ne'] at h3; linarith
  · intro hτeq; subst hτeq
    congr 1; field_simp [hp.ne', hμ.ne']

/-- **Erratum counterexample (termwise sum in time scale derivation)**:
for `lam = ![1/2, 1/2, 2]` (which satisfies `∀ i, 0 < lam i`, `∀ i, lam i ≠ 1`, `∑_i λ_i = 3`)
and any `p > 0, μ > 0`, the literal termwise sum equals `0`, strictly disagreeing with
`2μ / p`. -/
theorem source_timescale_termwise_sum_counterexample {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) :
    let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 2]
    (∀ i : Fin 3, 0 < lam i ∧ lam i ≠ 1) ∧
      (∑ i : Fin 3, lam i = 3) ∧
      (2 * μ / p) * ∑ i : Fin 3, ((1 / lam i - 1) ^ 2 * lam i) / (1 / lam i - 1) = 0 ∧
      (2 * μ / p) * ∑ i : Fin 3, ((1 / lam i - 1) ^ 2 * lam i) / (1 / lam i - 1) ≠ 2 * μ / p := by
  intro lam
  have hdom : ∀ i : Fin 3, 0 < lam i ∧ lam i ≠ 1 := fun i ↦ by fin_cases i <;> simp [lam]
  have hsum : ∑ i : Fin 3, lam i = 3 := by simp [Fin.sum_univ_three, lam]; norm_num
  have hzero : ∑ i : Fin 3, ((1 / lam i - 1) ^ 2 * lam i) / (1 / lam i - 1) = 0 := by
    simp [Fin.sum_univ_three, lam]; norm_num
  have hpos : 0 < 2 * μ / p := by positivity
  refine ⟨hdom, hsum, by rw [hzero, mul_zero], ?_⟩
  rw [hzero, mul_zero]; exact hpos.ne

end TimeScaleDerivation

end Papers.arxiv_2509_06610
