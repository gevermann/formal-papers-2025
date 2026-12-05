module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2512_21443.GalerkinDiscretization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Damped Newton-Raphson Linearization, Tangent Stiffness, and $hp$-Adaptivity Indicators

Formalization of Sections 4.2 and 4.3 (`hp_DDM_draft.tex`, lines 439-537, Eqs. (25)-(32),
Algorithm 1) and the global Kelly error aggregate (`hp_DDM_draft.tex`, line 624) of
Mallikarjunaiah (`arXiv:2512.21443v1`):
- Exact directional (Gâteaux) derivative of the nonlinear Cauchy stress tensor
  (`exactTangentStress`, `hasDerivAt_constitutiveStress_entry`,
  `hasDerivAt_frobeniusInner_constitutiveStress`), repairing the linearization typo in
  Eqs. (27)-(28).
- Exact symmetric, coercive, bounded tangent Jacobian bilinear form (`exactTangentBilin`) on
  `MixedDirichletH1Vec hd hΩ ΓD` and assembled discrete tangent stiffness matrix
  (`tangentStiffnessMatrix`, Eq. (29)), proving symmetry, symmetric positive definiteness,
  nonsingularity (`IsUnit`), and a concrete 2D unit-disk stiffness witness
  (`planarDiskTangentStiffness_witness`).
- Algorithm 1 damped Newton-Raphson solver with Armijo backtracking line search
  (`ArmijoLineSearchParams`, `defaultArmijoParams`, `satisfiesArmijoCondition`,
  `newtonBacktrackingStep`, `newtonConverged`), finite line-search termination
  (`exists_armijo_step`), multi-step geometric residual contraction
  (`newton_residual_geometric_decay`), and finite iteration convergence
  (`exists_newton_converged_iterate`).
- Section 4.3 Kelly a posteriori flux-jump error indicator (`kellyErrorIndicator`, Eq. (32)),
  global error aggregate (`globalKellyError`), Legendre modal expansion coefficients
  (`legendreCoeff`) via `Polynomial.legendre`, normalized highest-mode smoothness ratio
  (`legendreSmoothnessRatio`), mutually exclusive $p$-enrichment / $h$-refinement marking, and
  asymptotic exponential-vs.-algebraic modal decay theorems.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Tangent constitutive operator and Jacobian bilinear form:
  `exactTangentStress`, `frobeniusInner_exactTangentStress_symm`,
  `hasDerivAt_constitutiveStress_entry`, `hasDerivAt_frobeniusInner_constitutiveStress`,
  `exactTangentBilin`, `exactTangentBilin_symm`, `exactTangentBilin_coercive`,
  `abs_exactTangentBilin_le`.
- Discrete tangent stiffness matrix and 2D unit-disk witness:
  `tangentStiffnessMatrix`, `tangentStiffnessMatrix_isSymm`, `tangentStiffnessMatrix_posDef`,
  `tangentStiffnessMatrix_isUnit`, `planarDiskTangentStiffness_witness`.
- Damped Newton-Raphson solver with Armijo backtracking (Algorithm 1):
  `ArmijoLineSearchParams`, `defaultArmijoParams`, `satisfiesArmijoCondition`,
  `newtonBacktrackingStep`, `newtonConverged`, `exists_armijo_step`,
  `newton_residual_geometric_decay`, `exists_newton_converged_iterate`.
- Kelly error indicator and Legendre spectral smoothness indicator:
  `kellyErrorIndicator`, `globalKellyError`, `globalKellyError_lt_iff`, `legendreCoeff`,
  `legendreCoeff_const_zero`, `legendreSmoothnessRatio`, `IsPEnrichmentMarked`,
  `IsHRefinementMarked`, `eventually_isPEnrichmentMarked_of_exp_decay`,
  `eventually_not_exp_decay_of_algebraic_decay`, `isHRefinementMarked_algebraic_low_mode`.

## Source correspondence
- Linearization, Newton-Raphson Jacobian, tangent stiffness matrix, and Algorithm 1 Armijo
  backtracking line search: Section 4.2 (`hp_DDM_draft.tex`, lines 439-499, Eqs. (25)-(31)).
- Kelly inter-element flux-jump indicator and Legendre polynomial modal decay smoothness
  estimation: Section 4.3 (`hp_DDM_draft.tex`, lines 501-537, Eq. (32)).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

section LpAndDivHelpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma integrable_mul_of_ae_bound {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, |g x| ≤ M) (f₁ f₂ : Lp ℝ 2 μ) :
    Integrable (fun x ↦ g x * f₁ x * f₂ x) μ := by
  have hint1 : Integrable (fun x ↦ ‖f₁ x‖ ^ 2) μ := (Lp.memLp f₁).norm.integrable_sq
  have hint2 : Integrable (fun x ↦ ‖f₂ x‖ ^ 2) μ := (Lp.memLp f₂).norm.integrable_sq
  have hdom : Integrable (fun x ↦ (|M| / 2) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)) μ :=
    (hint1.add hint2).const_mul (|M| / 2)
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * f₁ x * f₂ x) μ :=
    (hg.mul (Lp.aestronglyMeasurable f₁)).mul (Lp.aestronglyMeasurable f₂)
  refine hdom.mono' hmeas ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hgx : |g x| ≤ |M| := hx.trans (le_abs_self M)
  have hsq1 : ‖f₁ x‖ ^ 2 = |f₁ x| ^ 2 := by rw [Real.norm_eq_abs]
  have hsq2 : ‖f₂ x‖ ^ 2 = |f₂ x| ^ 2 := by rw [Real.norm_eq_abs]
  have h12 : |f₁ x| * |f₂ x| ≤ (1 / 2 : ℝ) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) := by
    rw [hsq1, hsq2]; nlinarith [sq_nonneg (|f₁ x| - |f₂ x|)]
  calc |g x| * |f₁ x| * |f₂ x| = |g x| * (|f₁ x| * |f₂ x|) := by ring
    _ ≤ |M| * ((1 / 2 : ℝ) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)) :=
        mul_le_mul hgx h12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg M)
    _ = (|M| / 2) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) := by ring

private lemma abs_integral_weighted_lp_mul_le {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂μ, |g x| ≤ M) (f₁ f₂ : Lp ℝ 2 μ) :
    |∫ x, g x * f₁ x * f₂ x ∂μ| ≤ M * ‖f₁‖ * ‖f₂‖ := by
  have hint : Integrable (fun x ↦ g x * f₁ x * f₂ x) μ :=
    integrable_mul_of_ae_bound hg hM f₁ f₂
  have hint_dom : Integrable (fun x ↦ M * (|f₁ x| * |f₂ x|)) μ :=
    (((Lp.memLp f₁).norm.integrable_mul (Lp.memLp f₂).norm).const_mul M).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have h1 : |∫ x, g x * f₁ x * f₂ x ∂μ| ≤ ∫ x, ‖g x * f₁ x * f₂ x‖ ∂μ :=
    abs_integral_le_integral_abs
  have h2 : (∫ x, ‖g x * f₁ x * f₂ x‖ ∂μ) ≤ M * ∫ x, |f₁ x| * |f₂ x| ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint.norm hint_dom ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs : ∫ x, |f₁ x| * |f₂ x| ∂μ ≤ ‖f₁‖ * ‖f₂‖ := by
    let A : Lp ℝ 2 μ := (Lp.memLp f₁).norm.toLp _
    let B : Lp ℝ 2 μ := (Lp.memLp f₂).norm.toLp _
    have hAn : ‖A‖ = ‖f₁‖ := by
      rw [Lp.norm_toLp _ (Lp.memLp f₁).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable f₁),
        ← Lp.norm_def]
    have hBn : ‖B‖ = ‖f₂‖ := by
      rw [Lp.norm_toLp _ (Lp.memLp f₂).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable f₂),
        ← Lp.norm_def]
    have hinner : ∫ x, |f₁ x| * |f₂ x| ∂μ = ⟪A, B⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f₁).norm.coeFn_toLp, (Lp.memLp f₂).norm.coeFn_toLp] with x hA hB
      rw [hA, hB, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner, ← hAn, ← hBn]
    exact real_inner_le_norm A B
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hcs hM0).trans_eq (by ring)))

private lemma real_inner_lp_self_eq_integral' (f : Lp ℝ 2 μ) :
    ⟪f, f⟫_ℝ = ∫ x, (f x) ^ 2 ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

private lemma integrable_const_mul_lp_sq' (c : ℝ) (f : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c * (f x) ^ 2) μ := by
  simpa [Real.norm_eq_abs] using ((Lp.memLp f).norm.integrable_sq).const_mul c

private lemma const_mul_lp_norm_sq_le_integral_weighted {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) {M c_vol : ℝ}
    (hMb : ∀ᵐ x ∂μ, |g x| ≤ M) (hc_lo : ∀ᵐ x ∂μ, c_vol ≤ g x) (f : Lp ℝ 2 μ) :
    c_vol * ‖f‖ ^ 2 ≤ ∫ x, g x * f x * f x ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, real_inner_lp_self_eq_integral',
    ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae (integrable_const_mul_lp_sq' c_vol f)
    (integrable_mul_of_ae_bound hg hMb f f) ?_
  filter_upwards [hc_lo] with x hx
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (f x))]

private lemma integral_weighted_lp_add {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {M : ℝ} (hMb : ∀ᵐ x ∂μ, |g x| ≤ M) {f₁₂ f₁ f₂ : Lp ℝ 2 μ} (hf : f₁₂ = f₁ + f₂)
    (h : Lp ℝ 2 μ) :
    (∫ x, g x * f₁₂ x * h x ∂μ) =
      (∫ x, g x * f₁ x * h x ∂μ) + ∫ x, g x * f₂ x * h x ∂μ := by
  subst hf
  have hae : (fun x ↦ g x * ((f₁ + f₂ : Lp ℝ 2 μ) x) * h x) =ᵐ[μ]
      fun x ↦ g x * f₁ x * h x + g x * f₂ x * h x := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
    rw [hx, Pi.add_apply]; ring
  exact (integral_congr_ae hae).trans
    (integral_add (integrable_mul_of_ae_bound hg hMb f₁ h)
      (integrable_mul_of_ae_bound hg hMb f₂ h))

private lemma sobolevDivL_smul_ae' {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (c • v) x = c * sobolevDivL v x := by
  have hpt : ∀ x, sobolevDivL (c • v) x = (c • sobolevDivL v) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_smul sobolevDivL c v)
  filter_upwards [Lp.coeFn_smul c (sobolevDivL v)] with x hx
  rw [hpt, hx, Pi.smul_apply, smul_eq_mul]

end LpAndDivHelpers

section PureRealTangentHelpers

private lemma min_modulus_strain_div_le' {e d cv ns nd : ℝ}
    (hns : 0 ≤ ns) (hnd : 0 ≤ nd) (hnd_le : nd ≤ d * ns) :
    min e (e + d * cv) * ns ≤ e * ns + cv * nd := by
  rcases le_or_gt 0 cv with hcv | hcv
  · nlinarith [mul_nonneg hcv hnd, min_le_left e (e + d * cv)]
  · nlinarith [mul_le_mul_of_nonpos_left hnd_le hcv.le, min_le_right e (e + d * cv)]

private lemma sqrt_dim_weighted_pair_le {d M n₁ n₂ m₁ m₂ i : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hm₁ : 0 ≤ m₁) (hn₂ : 0 ≤ n₂)
    (hi : i ≤ M * n₁ * n₂)
    (h₁ : n₁ ≤ Real.sqrt d * m₁) (h₂ : n₂ ≤ Real.sqrt d * m₂) :
    i ≤ d * M * m₁ * m₂ := by
  have hpair : n₁ * n₂ ≤ d * (m₁ * m₂) := by
    calc n₁ * n₂ ≤ (Real.sqrt d * m₁) * (Real.sqrt d * m₂) :=
          mul_le_mul h₁ h₂ hn₂ (mul_nonneg (Real.sqrt_nonneg d) hm₁)
      _ = (Real.sqrt d * Real.sqrt d) * (m₁ * m₂) := by ring
      _ = d * (m₁ * m₂) := by rw [Real.mul_self_sqrt hd]
  calc i ≤ M * (n₁ * n₂) := by linarith
    _ ≤ M * (d * (m₁ * m₂)) := mul_le_mul_of_nonneg_left hpair hM
    _ = d * M * m₁ * m₂ := by ring

private lemma sqrt_sq_le_iff_le {d n m : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hsq : n ^ 2 ≤ d * m ^ 2) : n ≤ Real.sqrt d * m := by
  rw [← Real.sq_sqrt hd, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg d) hm)

private lemma measurable_scalarVolumetricStressDeriv (E₁ E₂ dim β : ℝ) :
    Measurable (fun ξ : ℝ ↦ scalarVolumetricStressDeriv E₁ E₂ dim β ξ) := by
  have heq : (fun ξ : ℝ ↦ scalarVolumetricStressDeriv E₁ E₂ dim β ξ) =
      fun ξ : ℝ ↦ -E₂ * ((E₁ * (1 + (2 * β) * ξ) + dim * E₂ * (1 + β * ξ) ^ 2) /
        (E₁ + dim * E₂ * (1 + β * ξ)) ^ 2) := by
    ext ξ; rw [scalarVolumetricStressDeriv_def, constitutiveDenom_def, mul_assoc 2 β ξ]
  rw [heq]
  have hlin1 : Measurable (fun ξ : ℝ ↦ 1 + (2 * β) * ξ) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hlin2 : Measurable (fun ξ : ℝ ↦ 1 + β * ξ) :=
    measurable_const.add (measurable_const.mul measurable_id)
  exact (((hlin1.const_mul E₁).add ((hlin2.pow_const 2).const_mul (dim * E₂))).div
    ((measurable_const.add (hlin2.const_mul (dim * E₂))).pow_const 2)).const_mul (-E₂)

end PureRealTangentHelpers

section ExactTangentAndNewton

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Exact directional (Gâteaux) derivative `∂T(ε)/∂ε : δε` of the reduced Cauchy stress tensor,
repairing the typo in Eq. (27):
`(∂T/∂ε)(ε)[δε] = (1 / E₁) δε + h'(tr ε) (tr δε) I`. -/
def exactTangentStress (E₁ E₂ β : ℝ)
    (eps deltaEps : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / E₁) • deltaEps +
    (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (Matrix.trace eps) *
      Matrix.trace deltaEps) • 1

theorem exactTangentStress_def (E₁ E₂ β : ℝ)
    (eps deltaEps : Matrix (Fin d) (Fin d) ℝ) :
    exactTangentStress E₁ E₂ β eps deltaEps =
      (1 / E₁) • deltaEps +
        (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (Matrix.trace eps) *
          Matrix.trace deltaEps) • 1 := by
  unfold exactTangentStress; rfl

@[simp]
theorem exactTangentStress_zero_right (E₁ E₂ β : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ) :
    exactTangentStress E₁ E₂ β eps 0 = 0 := by
  simp [exactTangentStress]

theorem exactTangentStress_add_right (E₁ E₂ β : ℝ)
    (eps deltaEps₁ deltaEps₂ : Matrix (Fin d) (Fin d) ℝ) :
    exactTangentStress E₁ E₂ β eps (deltaEps₁ + deltaEps₂) =
      exactTangentStress E₁ E₂ β eps deltaEps₁ + exactTangentStress E₁ E₂ β eps deltaEps₂ := by
  simp only [exactTangentStress, Matrix.trace_add, smul_add, mul_add, add_smul]; abel

theorem exactTangentStress_smul_right (E₁ E₂ β c : ℝ)
    (eps deltaEps : Matrix (Fin d) (Fin d) ℝ) :
    exactTangentStress E₁ E₂ β eps (c • deltaEps) =
      c • exactTangentStress E₁ E₂ β eps deltaEps := by
  simp only [exactTangentStress, Matrix.trace_smul, smul_add, smul_smul, smul_eq_mul]; ring_nf

theorem exactTangentStress_isSymm (E₁ E₂ β : ℝ) (eps : Matrix (Fin d) (Fin d) ℝ)
    {deltaEps : Matrix (Fin d) (Fin d) ℝ} (hSymm : deltaEps.IsSymm) :
    (exactTangentStress E₁ E₂ β eps deltaEps).IsSymm := by
  rw [exactTangentStress_def]
  exact (hSymm.smul _).add (Matrix.isSymm_one.smul _)

/-- Major symmetry `⟨(∂T/∂ε)(ε)[δε₁], δε₂⟩_F = ⟨(∂T/∂ε)(ε)[δε₂], δε₁⟩_F` of the exact tangent
constitutive operator. -/
theorem frobeniusInner_exactTangentStress_symm (E₁ E₂ β : ℝ)
    (eps deltaEps₁ deltaEps₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (exactTangentStress E₁ E₂ β eps deltaEps₁) deltaEps₂ =
      frobeniusInner (exactTangentStress E₁ E₂ β eps deltaEps₂) deltaEps₁ := by
  simp only [exactTangentStress, frobeniusInner_add_left, frobeniusInner_smul_left,
    frobeniusInner_one_left, frobeniusInner_symm deltaEps₁ deltaEps₂]
  ring

/-- **Entrywise directional (Gâteaux) derivative of `constitutiveStress`**: along any ray
`t ↦ ε + t • δε`, the `(i, j)`-entry of `T(ε + t • δε)` has derivative
`exactTangentStress E₁ E₂ β eps deltaEps i j` at `t = 0`. -/
theorem hasDerivAt_constitutiveStress_entry {E₁ E₂ β : ℝ}
    {eps deltaEps : Matrix (Fin d) (Fin d) ℝ}
    (hD : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace eps) ≠ 0) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ constitutiveStress E₁ E₂ β (eps + t • deltaEps) i j)
      (exactTangentStress E₁ E₂ β eps deltaEps i j) 0 := by
  have htr : HasDerivAt (fun t : ℝ ↦ Matrix.trace (eps + t • deltaEps))
      (Matrix.trace deltaEps) 0 := by
    have htr_eq : (fun t : ℝ ↦ Matrix.trace (eps + t • deltaEps)) =
        fun t : ℝ ↦ Matrix.trace eps + Matrix.trace deltaEps * t := by
      ext t; simp [Matrix.trace_add, Matrix.trace_smul, mul_comm]
    rw [htr_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace deltaEps)).const_add
      (Matrix.trace eps)
  have hD0 :
      constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace (eps + (0 : ℝ) • deltaEps)) ≠ 0 := by
    simpa using hD
  have hvol_scalar : HasDerivAt
      (fun t : ℝ ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace (eps + t • deltaEps)))
      (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (Matrix.trace eps) *
        Matrix.trace deltaEps) 0 := by
    simpa [Function.comp_def] using
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_scalarVolumetricStress hD0) htr
  have hentry : (fun t : ℝ ↦ constitutiveStress E₁ E₂ β (eps + t • deltaEps) i j) =
      fun t : ℝ ↦ (1 / E₁) * (eps i j + deltaEps i j * t) +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace (eps + t • deltaEps)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    ext t
    rw [constitutiveStress_eq_add_scalarVolumetricStress]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hentry]
  have hlin_ij : HasDerivAt (fun t : ℝ ↦ (1 / E₁) * (eps i j + deltaEps i j * t))
      ((1 / E₁) * deltaEps i j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ eps i j + deltaEps i j * t) (deltaEps i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (deltaEps i j)).const_add (eps i j)
    exact h1.const_mul (1 / E₁)
  have hvol_ij : HasDerivAt
      (fun t : ℝ ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace (eps + t • deltaEps)) *
        (1 : Matrix (Fin d) (Fin d) ℝ) i j)
      ((scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (Matrix.trace eps) * Matrix.trace deltaEps) *
        (1 : Matrix (Fin d) (Fin d) ℝ) i j) 0 :=
    hvol_scalar.mul_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  convert hlin_ij.add hvol_ij using 1
  unfold exactTangentStress
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Directional derivative of the Frobenius stress-strain pairing**: along `t ↦ ε + t • δε`,
`⟨T(ε + t • δε), η⟩_F` has derivative `⟨exactTangentStress E₁ E₂ β eps deltaEps, η⟩_F` at
`t = 0`. -/
theorem hasDerivAt_frobeniusInner_constitutiveStress {E₁ E₂ β : ℝ}
    {eps deltaEps : Matrix (Fin d) (Fin d) ℝ} (eta : Matrix (Fin d) (Fin d) ℝ)
    (hD : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace eps) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ frobeniusInner (constitutiveStress E₁ E₂ β (eps + t • deltaEps)) eta)
      (frobeniusInner (exactTangentStress E₁ E₂ β eps deltaEps) eta) 0 := by
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦
    HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
      (hasDerivAt_constitutiveStress_entry (deltaEps := deltaEps) hD i j).mul_const (eta i j)
  convert hsum using 1
  · ext t; simp [frobeniusInner_eq_sum]
  · rw [frobeniusInner_eq_sum]

private def exactTangentForm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω) (δu v : MixedDirichletH1Vec hd hΩ ΓD) : ℝ :=
  (1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
      sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ +
    ∫ x, scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
        sobolevDivL (δu : SobolevH1Vec Ω) x *
        sobolevDivL (v : SobolevH1Vec Ω) x
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

private lemma aestronglyMeasurable_scalarVolumetricStressDeriv_div
    (E₁ E₂ β : ℝ) (u : SobolevH1Vec Ω) :
    AEStronglyMeasurable
      (fun x ↦ scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Measurable.comp_aemeasurable
    (measurable_scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β)
    (Lp.aestronglyMeasurable (sobolevDivL u)).aemeasurable).aestronglyMeasurable

private lemma exactTangentForm_add_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (δu₁ δu₂ v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentForm hd hΩ ΓD E₁ E₂ β u (δu₁ + δu₂) v =
      exactTangentForm hd hΩ ΓD E₁ E₂ β u δu₁ v +
        exactTangentForm hd hΩ ΓD E₁ E₂ β u δu₂ v := by
  obtain ⟨M, hMb⟩ := hM
  have hg := aestronglyMeasurable_scalarVolumetricStressDeriv_div E₁ E₂ β u
  have hf : sobolevDivL ((δu₁ + δu₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) =
      sobolevDivL (δu₁ : SobolevH1Vec Ω) + sobolevDivL (δu₂ : SobolevH1Vec Ω) :=
    (congrArg sobolevDivL (Submodule.coe_add δu₁ δu₂)).trans
      (map_add sobolevDivL (δu₁ : SobolevH1Vec Ω) (δu₂ : SobolevH1Vec Ω))
  have hvol := integral_weighted_lp_add hg hMb hf (sobolevDivL (v : SobolevH1Vec Ω))
  have hlin : ⟪sobolevSymmStrainL (((δu₁ + δu₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)),
      sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ =
      ⟪sobolevSymmStrainL (δu₁ : SobolevH1Vec Ω), sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ +
        ⟪sobolevSymmStrainL (δu₂ : SobolevH1Vec Ω), sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ :=
    (congrArg (fun z ↦ ⟪sobolevSymmStrainL z, sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ)
      (Submodule.coe_add δu₁ δu₂)).trans
      ((congrArg (⟪·, sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ)
        (map_add sobolevSymmStrainL (δu₁ : SobolevH1Vec Ω) (δu₂ : SobolevH1Vec Ω))).trans
        (inner_add_left _ _ _))
  have hdev : (1 / E₁) *
      ⟪sobolevSymmStrainL (((δu₁ + δu₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ =
      (1 / E₁) * ⟪sobolevSymmStrainL (δu₁ : SobolevH1Vec Ω),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ +
      (1 / E₁) * ⟪sobolevSymmStrainL (δu₂ : SobolevH1Vec Ω),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ :=
    (congrArg ((1 / E₁) * ·) hlin).trans (mul_add _ _ _)
  exact (congrArg₂ HAdd.hAdd hdev hvol).trans (add_add_add_comm _ _ _ _)

private lemma exactTangentForm_smul_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β c : ℝ) (u : SobolevH1Vec Ω)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentForm hd hΩ ΓD E₁ E₂ β u (c • δu) v =
      c * exactTangentForm hd hΩ ΓD E₁ E₂ β u δu v := by
  have hae : (fun x ↦ scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
      sobolevDivL ((c • δu : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) x *
      sobolevDivL (v : SobolevH1Vec Ω) x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ c * (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
        sobolevDivL (δu : SobolevH1Vec Ω) x * sobolevDivL (v : SobolevH1Vec Ω) x) := by
    have hpt : ∀ x,
        sobolevDivL ((c • δu : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) x =
          sobolevDivL (c • (δu : SobolevH1Vec Ω)) x :=
      fun x ↦ congrArg (fun f ↦ sobolevDivL f x) (Submodule.coe_smul c δu)
    filter_upwards [sobolevDivL_smul_ae' c (δu : SobolevH1Vec Ω)] with x hx
    rw [hpt x, hx]; ring
  have hlin : ⟪sobolevSymmStrainL (((c • δu : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)),
      sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ =
      c * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ :=
    (congrArg (fun z ↦ ⟪sobolevSymmStrainL z, sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ)
      (Submodule.coe_smul c δu)).trans
      ((congrArg (⟪·, sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ)
        (map_smul sobolevSymmStrainL c (δu : SobolevH1Vec Ω))).trans
        (real_inner_smul_left _ _ _))
  have hdev : (1 / E₁) *
      ⟪sobolevSymmStrainL (((c • δu : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ =
      c * ((1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
        sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ) :=
    (congrArg ((1 / E₁) * ·) hlin).trans (mul_left_comm _ _ _)
  have hvol := (integral_congr_ae hae).trans (MeasureTheory.integral_const_mul c _)
  exact (congrArg₂ HAdd.hAdd hdev hvol).trans (mul_add c _ _).symm

private lemma exactTangentForm_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u : SobolevH1Vec Ω)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentForm hd hΩ ΓD E₁ E₂ β u δu v = exactTangentForm hd hΩ ΓD E₁ E₂ β u v δu := by
  unfold exactTangentForm
  rw [real_inner_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Exact tangent bilinear form (Jacobian) `J(u; δu, v)` on `MixedDirichletH1Vec hd hΩ ΓD`,
repairing the typo in Eq. (28):
`J(u; δu, v) = (1 / E₁) ⟪ε(δu), ε(v)⟫_{L²} + ∫_Ω h'(div u) (div δu) (div v) dx`. -/
def exactTangentBilin (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M) :
    MixedDirichletH1Vec hd hΩ ΓD →ₗ[ℝ] MixedDirichletH1Vec hd hΩ ΓD →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (exactTangentForm hd hΩ ΓD E₁ E₂ β u)
    (exactTangentForm_add_left hd hΩ ΓD E₁ E₂ β u hM)
    (fun c δu v ↦ exactTangentForm_smul_left hd hΩ ΓD E₁ E₂ β c u δu v)
    (fun δu v₁ v₂ ↦
      (exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u δu (v₁ + v₂)).trans
        ((exactTangentForm_add_left hd hΩ ΓD E₁ E₂ β u hM v₁ v₂ δu).trans
          (congrArg₂ HAdd.hAdd
            (exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u v₁ δu)
            (exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u v₂ δu))))
    (fun c δu v ↦
      (exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u δu (c • v)).trans
        ((exactTangentForm_smul_left hd hΩ ΓD E₁ E₂ β c u v δu).trans
          (congrArg (c * ·) (exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u v δu))))

theorem exactTangentBilin_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM δu v =
      (1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
          sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ +
        ∫ x, scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
            sobolevDivL (δu : SobolevH1Vec Ω) x *
            sobolevDivL (v : SobolevH1Vec Ω) x
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  unfold exactTangentBilin exactTangentForm; rfl

@[simp]
theorem exactTangentBilin_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM δu v =
      (1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
          sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ +
        ∫ x, scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
            sobolevDivL (δu : SobolevH1Vec Ω) x *
            sobolevDivL (v : SobolevH1Vec Ω) x
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  exactTangentBilin_def hd hΩ ΓD E₁ E₂ β u hM δu v

/-- Symmetry `J(u; δu, v) = J(u; v, δu)` of the exact tangent bilinear form. -/
theorem exactTangentBilin_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM δu v =
      exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM v δu :=
  exactTangentForm_symm hd hΩ ΓD E₁ E₂ β u δu v

/-- Boundedness `|J(u; δu, v)| ≤ (|1 / E₁| + d * M) ‖δu‖ ‖v‖` of `exactTangentBilin`. -/
theorem abs_exactTangentBilin_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (δu v : MixedDirichletH1Vec hd hΩ ΓD) :
    |exactTangentBilin hd hΩ ΓD E₁ E₂ β u ⟨M, hMb⟩ δu v| ≤
      (|1 / E₁| + (d : ℝ) * M) * ‖δu‖ * ‖v‖ := by
  have hg := aestronglyMeasurable_scalarVolumetricStressDeriv_div E₁ E₂ β u
  have hdev : |(1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
      sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ| ≤ |1 / E₁| * ‖δu‖ * ‖v‖ := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    exact mul_le_mul
      ((norm_sobolevSymmStrainL_le_h1 _).trans_eq (Submodule.norm_coe δu))
      ((norm_sobolevSymmStrainL_le_h1 _).trans_eq (Submodule.norm_coe v))
      (norm_nonneg _) (norm_nonneg δu)
  have hdiv_norm (z : MixedDirichletH1Vec hd hΩ ΓD) :
      ‖sobolevDivL (z : SobolevH1Vec Ω)‖ ≤ Real.sqrt (d : ℝ) * ‖z‖ :=
    sqrt_sq_le_iff_le (Nat.cast_nonneg d) (norm_nonneg z)
      ((norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq (z : SobolevH1Vec Ω)).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sobolevSymmStrainL_le_h1 _).trans_eq (Submodule.norm_coe z)) 2)
          (Nat.cast_nonneg d)))
  have hvol : |∫ x, scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
      sobolevDivL (δu : SobolevH1Vec Ω) x * sobolevDivL (v : SobolevH1Vec Ω) x
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))| ≤
      (d : ℝ) * M * ‖δu‖ * ‖v‖ :=
    sqrt_dim_weighted_pair_le (Nat.cast_nonneg d) hM0 (norm_nonneg δu) (norm_nonneg _)
      (abs_integral_weighted_lp_mul_le hg hM0 hMb
        (sobolevDivL (δu : SobolevH1Vec Ω)) (sobolevDivL (v : SobolevH1Vec Ω)))
      (hdiv_norm δu) (hdiv_norm v)
  have htri := abs_add_le
    ((1 / E₁) * ⟪sobolevSymmStrainL (δu : SobolevH1Vec Ω),
      sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ)
    (∫ x, scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
      sobolevDivL (δu : SobolevH1Vec Ω) x * sobolevDivL (v : SobolevH1Vec Ω) x
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  have hsum_re : |1 / E₁| * ‖δu‖ * ‖v‖ + (d : ℝ) * M * ‖δu‖ * ‖v‖ =
      (|1 / E₁| + (d : ℝ) * M) * ‖δu‖ * ‖v‖ := by
    rw [add_mul, add_mul]
  exact (congrArg abs (exactTangentBilin_def hd hΩ ΓD E₁ E₂ β u ⟨M, hMb⟩ δu v)).trans_le
    (htri.trans ((add_le_add hdev hvol).trans_eq hsum_re))

/-- Coercivity of `exactTangentBilin` on `MixedDirichletH1Vec hd hΩ ΓD` via
`TauCeti.PDE.korn_first_clamped_inequality`. -/
theorem exactTangentBilin_coercive (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β c_vol : ℝ} (hE₁ : 0 < E₁)
    (hc_ell : 0 < min (1 / E₁) (1 / E₁ + (d : ℝ) * c_vol))
    {u : SobolevH1Vec Ω}
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (hc_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      c_vol ≤ scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ w : MixedDirichletH1Vec hd hΩ ΓD,
        α * ‖w‖ ^ 2 ≤ exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM w w := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  let c_el := min (1 / E₁) (1 / E₁ + (d : ℝ) * c_vol)
  refine ⟨c_el * C_K, mul_pos hc_ell hCK, fun w ↦ ?_⟩
  obtain ⟨M, hMb⟩ := hM
  have hg := aestronglyMeasurable_scalarVolumetricStressDeriv_div E₁ E₂ β u
  have hvol_lo := const_mul_lp_norm_sq_le_integral_weighted hg hMb hc_lo
    (sobolevDivL (w : SobolevH1Vec Ω))
  have hstrain_lo : c_el * ‖sobolevSymmStrainL (w : SobolevH1Vec Ω)‖ ^ 2 ≤
      (1 / E₁) * ‖sobolevSymmStrainL (w : SobolevH1Vec Ω)‖ ^ 2 +
        c_vol * ‖sobolevDivL (w : SobolevH1Vec Ω)‖ ^ 2 :=
    min_modulus_strain_div_le' (sq_nonneg _) (sq_nonneg _)
      (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq (w : SobolevH1Vec Ω))
  have h1 : c_el * C_K * ‖w‖ ^ 2 ≤ c_el * ‖sobolevSymmStrainL (w : SobolevH1Vec Ω)‖ ^ 2 :=
    (mul_assoc c_el C_K _).trans_le (mul_le_mul_of_nonneg_left (hKorn w) hc_ell.le)
  have _ := hE₁
  exact (h1.trans (hstrain_lo.trans (add_le_add le_rfl hvol_lo))).trans_eq
    ((congrArg (· + _)
      (congrArg ((1 / E₁) * ·)
        (real_inner_self_eq_norm_sq (sobolevSymmStrainL (w : SobolevH1Vec Ω))).symm)).trans
      (exactTangentBilin_def hd hΩ ΓD E₁ E₂ β u ⟨M, hMb⟩ w w).symm)

/-- Discrete tangent stiffness matrix `K_{ij} = J(u; φ_j, φ_i)` (Eq. (29)) assembled via
`Matrix.galerkinStiffness` for an indexed finite element basis `Φ : Fin N → V_h`. -/
def tangentStiffnessMatrix (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} (Φ : Fin N → V_h) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness (exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM)
    (fun i : Fin N ↦ (Φ i : MixedDirichletH1Vec hd hΩ ΓD))

theorem tangentStiffnessMatrix_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} (Φ : Fin N → V_h) :
    tangentStiffnessMatrix hd hΩ ΓD E₁ E₂ β u hM Φ =
      Matrix.galerkinStiffness (exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM)
        (fun i : Fin N ↦ (Φ i : MixedDirichletH1Vec hd hΩ ΓD)) := by
  unfold tangentStiffnessMatrix; rfl

@[simp]
theorem tangentStiffnessMatrix_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} (Φ : Fin N → V_h)
    (i j : Fin N) :
    tangentStiffnessMatrix hd hΩ ΓD E₁ E₂ β u hM Φ i j =
      exactTangentBilin hd hΩ ΓD E₁ E₂ β u hM
        (Φ j : MixedDirichletH1Vec hd hΩ ΓD) (Φ i : MixedDirichletH1Vec hd hΩ ΓD) := by
  unfold tangentStiffnessMatrix; rfl

/-- Symmetry of the assembled discrete tangent stiffness matrix. -/
theorem tangentStiffnessMatrix_isSymm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (u : SobolevH1Vec Ω)
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} (Φ : Fin N → V_h) :
    (tangentStiffnessMatrix hd hΩ ΓD E₁ E₂ β u hM Φ).IsSymm :=
  Matrix.isSymm_galerkinStiffness _ (exactTangentBilin_symm hd hΩ ΓD E₁ E₂ β u hM)

/-- Symmetric positive definiteness of the discrete tangent stiffness matrix via
`Matrix.posDef_galerkinStiffness`. -/
theorem tangentStiffnessMatrix_posDef (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β c_vol : ℝ} (hE₁ : 0 < E₁)
    (hc_ell : 0 < min (1 / E₁) (1 / E₁ + (d : ℝ) * c_vol))
    {u : SobolevH1Vec Ω}
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (hc_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      c_vol ≤ scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x))
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} {Φ : Fin N → V_h}
    (hli : LinearIndependent ℝ Φ) :
    (tangentStiffnessMatrix hd hΩ ΓD E₁ E₂ β u hM Φ).PosDef := by
  obtain ⟨α, hα, hcoer⟩ := exactTangentBilin_coercive hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    hE₁ hc_ell hM hc_lo
  have hli_amb : LinearIndependent ℝ (fun i : Fin N ↦ (Φ i : MixedDirichletH1Vec hd hΩ ΓD)) :=
    hli.map' V_h.subtype (Submodule.ker_subtype V_h)
  exact Matrix.posDef_galerkinStiffness hli_amb
    (fun u₁ _ u₂ _ ↦ exactTangentBilin_symm hd hΩ ΓD E₁ E₂ β u hM u₁ u₂)
    hα (fun w _ ↦ hcoer w)

/-- Nonsingularity (`IsUnit`) of the discrete tangent stiffness matrix via
`Matrix.isUnit_galerkinStiffness` (guaranteeing unique solvability of Eq. (30)). -/
theorem tangentStiffnessMatrix_isUnit (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β c_vol : ℝ} (hE₁ : 0 < E₁)
    (hc_ell : 0 < min (1 / E₁) (1 / E₁ + (d : ℝ) * c_vol))
    {u : SobolevH1Vec Ω}
    (hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M)
    (hc_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      c_vol ≤ scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β (sobolevDivL u x))
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {N : ℕ} {Φ : Fin N → V_h}
    (hli : LinearIndependent ℝ Φ) :
    IsUnit (tangentStiffnessMatrix hd hΩ ΓD E₁ E₂ β u hM Φ) := by
  obtain ⟨α, hα, hcoer⟩ := exactTangentBilin_coercive hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    hE₁ hc_ell hM hc_lo
  have hli_amb : LinearIndependent ℝ (fun i : Fin N ↦ (Φ i : MixedDirichletH1Vec hd hΩ ΓD)) :=
    hli.map' V_h.subtype (Submodule.ker_subtype V_h)
  exact Matrix.isUnit_galerkinStiffness hli_amb hα (fun w _ ↦ hcoer w)

/-- Single-element basis `![unitDiskBubbleField]` of `planarUnitBubbleSpace`. -/
def planarUnitBubbleBasis : Fin 1 → planarUnitBubbleSpace :=
  ![⟨unitDiskBubbleField, unitDiskBubbleField_mem_planarUnitBubbleSpace⟩]

theorem linearIndependent_planarUnitBubbleBasis :
    LinearIndependent ℝ planarUnitBubbleBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  have hc0 : c 0 • planarUnitBubbleBasis 0 = 0 :=
    (Fin.sum_univ_one fun i ↦ c i • planarUnitBubbleBasis i).symm.trans hc
  have hval : c 0 • unitDiskBubbleField = 0 :=
    (Submodule.coe_smul (c 0) (planarUnitBubbleBasis 0)).symm.trans (congrArg Subtype.val hc0)
  exact (smul_eq_zero.mp hval).resolve_right unitDiskBubbleField_ne_zero

private lemma planarUnitDisk_zero_deriv_bounds :
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      |scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1)
        (sobolevDivL (0 : SobolevH1Vec planarUnitDisk) x)| ≤ M) ∧
    (∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      (1 / 3 : ℝ) ≤ scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1)
        (sobolevDivL (0 : SobolevH1Vec planarUnitDisk) x)) := by
  have h0_ae : ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      sobolevDivL (0 : SobolevH1Vec planarUnitDisk) x = 0 := by
    have hpt : ∀ x, sobolevDivL (0 : SobolevH1Vec planarUnitDisk) x =
        (0 : Lp ℝ 2 (volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))) x :=
      fun x ↦ congrArg (fun g ↦ g x) (map_zero (sobolevDivL (Ω := planarUnitDisk)))
    filter_upwards [
      Lp.coeFn_zero ℝ 2 (volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
    ] with x hx
    rw [hpt x, hx, Pi.zero_apply]
  have hderiv0 : scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1) 0 = 1 / 3 := by
    rw [scalarVolumetricStressDeriv_zero]; norm_num
  refine ⟨⟨1 / 3, ?_⟩, ?_⟩
  · filter_upwards [h0_ae] with x hx; rw [hx, hderiv0]; norm_num
  · filter_upwards [h0_ae] with x hx; rw [hx, hderiv0]

/-- **Concrete 2D unit-disk tangent stiffness non-vacuity witness**: on `B(0, 1) ⊆ ℝ²` with
`E₁ = 5/4, E₂ = -1/4, β = -1` at `u = 0` and basis `planarUnitBubbleBasis`, the assembled
tangent stiffness matrix is symmetric positive definite and invertible (`IsUnit`). -/
theorem planarDiskTangentStiffness_witness :
    ∃ hM : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        |scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1)
          (sobolevDivL (0 : SobolevH1Vec planarUnitDisk) x)| ≤ M,
      (tangentStiffnessMatrix Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 hM planarUnitBubbleBasis).PosDef ∧
      IsUnit (tangentStiffnessMatrix Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 hM planarUnitBubbleBasis) := by
  have hM := planarUnitDisk_zero_deriv_bounds.1
  have hc_lo := planarUnitDisk_zero_deriv_bounds.2
  have hconn : IsConnected (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  have hΓD_pos : 0 <
      euclideanSurfaceMeasure (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) planarUnitCircle :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      planarUnitDisk_isBoundedLipschitzDomain ⟨0, mem_ball_self zero_lt_one⟩
  have hc_ell : 0 < min (1 / (5 / 4 : ℝ)) (1 / (5 / 4 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 3)) := by
    norm_num
  exact ⟨hM,
    tangentStiffnessMatrix_posDef (d := 2) (Ω := planarUnitDisk)
      Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain hconn
      isClosed_frontier.measurableSet Subset.rfl hΓD_pos (by norm_num) hc_ell hM hc_lo
      linearIndependent_planarUnitBubbleBasis,
    tangentStiffnessMatrix_isUnit (d := 2) (Ω := planarUnitDisk)
      Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain hconn
      isClosed_frontier.measurableSet Subset.rfl hΓD_pos (by norm_num) hc_ell hM hc_lo
      linearIndependent_planarUnitBubbleBasis⟩

/-- Parameters `(γ, ρ)` for the Armijo backtracking line search in Algorithm 1. -/
structure ArmijoLineSearchParams where
  /-- Sufficient decrease parameter `γ ∈ (0, 1)` (default `10⁻⁴`). -/
  gamma : ℝ
  /-- Step-length reduction factor `ρ ∈ (0, 1)` (default `0.5`). -/
  rho : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  rho_pos : 0 < rho
  rho_lt_one : rho < 1

/-- Standard Armijo parameter choice `γ = 10⁻⁴`, `ρ = 0.5` cited in Algorithm 1. -/
def defaultArmijoParams : ArmijoLineSearchParams where
  gamma := 1 / 10000
  rho := 1 / 2
  gamma_pos := by norm_num
  gamma_lt_one := by norm_num
  rho_pos := by norm_num
  rho_lt_one := by norm_num

/-- Armijo sufficient decrease condition `‖R(u + α • δu)‖ ≤ (1 - γ α) ‖R(u)‖` (Eq. (31)). -/
def satisfiesArmijoCondition {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (R : E → E) (u δu : E) (gamma α : ℝ) : Prop :=
  ‖R (u + α • δu)‖ ≤ (1 - gamma * α) * ‖R u‖

theorem satisfiesArmijoCondition_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (R : E → E) (u δu : E) (gamma α : ℝ) :
    satisfiesArmijoCondition R u δu gamma α ↔ ‖R (u + α • δu)‖ ≤ (1 - gamma * α) * ‖R u‖ := by
  unfold satisfiesArmijoCondition; exact Iff.rfl

/-- Backtracking Newton iterate `u + ρ^k • δu` after `k` backtracking reductions (Algorithm 1,
Steps 3-4). -/
def newtonBacktrackingStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u δu : E) (params : ArmijoLineSearchParams) (k : ℕ) : E :=
  u + (params.rho ^ k) • δu

theorem newtonBacktrackingStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u δu : E) (params : ArmijoLineSearchParams) (k : ℕ) :
    newtonBacktrackingStep u δu params k = u + (params.rho ^ k) • δu := by
  unfold newtonBacktrackingStep; rfl

theorem newtonBacktrackingStep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u δu : E) (params : ArmijoLineSearchParams) :
    newtonBacktrackingStep u δu params 0 = u + δu := by
  simp [newtonBacktrackingStep]

@[simp]
theorem newtonBacktrackingStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u δu : E) (params : ArmijoLineSearchParams) (k : ℕ) :
    newtonBacktrackingStep u δu params k = u + (params.rho ^ k) • δu := by
  unfold newtonBacktrackingStep; rfl

/-- Relative residual stopping criterion `‖R^{k+1}‖ < ε_tol ‖R^0‖` (Algorithm 1, Step 5). -/
def newtonConverged {E : Type*} [NormedAddCommGroup E] (R0 Rk : E) (tol : ℝ) : Prop :=
  ‖Rk‖ < tol * ‖R0‖

theorem newtonConverged_iff {E : Type*} [NormedAddCommGroup E] (R0 Rk : E) (tol : ℝ) :
    newtonConverged R0 Rk tol ↔ ‖Rk‖ < tol * ‖R0‖ := by
  unfold newtonConverged; exact Iff.rfl

/-- **Finite termination of Algorithm 1 Armijo backtracking line search**: for any
Fréchet-differentiable residual `R : E → E` with `R u ≠ 0` and exact Newton direction
`D R(u)[δu] = -R u`, there exists `k : ℕ` such that `α = ρ ^ k` satisfies `0 < α ≤ 1`,
`1 - γ α < 1`, and `‖R (u + α • δu)‖ ≤ (1 - γ * α) * ‖R u‖`. -/
theorem exists_armijo_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E} {u δu : E} (params : ArmijoLineSearchParams)
    (hdiff : DifferentiableAt ℝ R u) (hRu : R u ≠ 0)
    (hnewton : fderiv ℝ R u δu = -R u) :
    ∃ k : ℕ,
      let α : ℝ := params.rho ^ k
      0 < α ∧ α ≤ 1 ∧ 1 - params.gamma * α < 1 ∧
        satisfiesArmijoCondition R u δu params.gamma α := by
  have hRu_pos : 0 < ‖R u‖ := norm_pos_iff.mpr hRu
  have hδu_ne : δu ≠ 0 := by
    intro h0; rw [h0, map_zero] at hnewton; exact hRu (neg_eq_zero.mp hnewton.symm)
  have hδu_pos : 0 < ‖δu‖ := norm_pos_iff.mpr hδu_ne
  let eps : ℝ := ((1 - params.gamma) * ‖R u‖) / (2 * ‖δu‖)
  have heps : 0 < eps :=
    div_pos (mul_pos (sub_pos.mpr params.gamma_lt_one) hRu_pos) (by positivity)
  have hlim : Tendsto (fun t : ℝ ↦ u + t • δu) (𝓝 (0 : ℝ)) (𝓝 u) := by
    have hcont : Continuous (fun t : ℝ ↦ u + t • δu) :=
      (continuous_const : Continuous (fun _ : ℝ ↦ u)).add
        ((continuous_id (X := ℝ)).smul continuous_const)
    simpa using hcont.tendsto (0 : ℝ)
  have ho : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ‖R (u + t • δu) - R u - fderiv ℝ R u ((u + t • δu) - u)‖ ≤
        eps * ‖(u + t • δu) - u‖ :=
    hlim.eventually (hdiff.hasFDerivAt.isLittleO.bound heps)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp ho
  have htend : Tendsto (fun k : ℕ ↦ params.rho ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one params.rho_pos.le params.rho_lt_one
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp htend) δ₀ hδ₀).exists
  let α : ℝ := params.rho ^ k
  have hα_pos : 0 < α := pow_pos params.rho_pos k
  have hα_le_one : α ≤ 1 := pow_le_one₀ params.rho_pos.le params.rho_lt_one.le
  have hrem := hball hk
  have hsub : (u + α • δu) - u = α • δu := add_sub_cancel_left u (α • δu)
  rw [hsub, map_smul, hnewton] at hrem
  have hrem' : ‖R (u + α • δu) - (1 - α) • R u‖ ≤ ((1 - params.gamma) / 2) * α * ‖R u‖ := by
    have h1 : R (u + α • δu) - R u - α • -R u = R (u + α • δu) - (1 - α) • R u := by
      rw [sub_smul, one_smul, smul_neg]; abel
    rw [h1] at hrem
    have h2 : eps * ‖α • δu‖ = ((1 - params.gamma) / 2) * α * ‖R u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      dsimp only [eps]; field_simp [hδu_pos.ne']
    rwa [h2] at hrem
  have htri : ‖R (u + α • δu)‖ ≤ (1 - params.gamma * α) * ‖R u‖ := by
    have hdecomp : R (u + α • δu) = (1 - α) • R u + (R (u + α • δu) - (1 - α) • R u) := by abel
    have hbase : ‖(1 - α) • R u‖ = (1 - α) * ‖R u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_le_one)]
    have h1 := norm_add_le ((1 - α) • R u) (R (u + α • δu) - (1 - α) • R u)
    rw [← hdecomp, hbase] at h1
    have hstep1 : ‖R (u + α • δu)‖ ≤
        (1 - α) * ‖R u‖ + ((1 - params.gamma) / 2) * α * ‖R u‖ :=
      h1.trans (add_le_add_right hrem' _)
    have hcoeff : (1 - α) + ((1 - params.gamma) / 2) * α ≤ 1 - params.gamma * α := by
      nlinarith [params.gamma_lt_one]
    have hstep2 : (1 - α) * ‖R u‖ + ((1 - params.gamma) / 2) * α * ‖R u‖ ≤
        (1 - params.gamma * α) * ‖R u‖ := by
      have hfactor : (1 - α) * ‖R u‖ + ((1 - params.gamma) / 2) * α * ‖R u‖ =
          ((1 - α) + ((1 - params.gamma) / 2) * α) * ‖R u‖ := by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right hcoeff hRu_pos.le
    exact hstep1.trans hstep2
  exact ⟨k, hα_pos, hα_le_one, sub_lt_self 1 (mul_pos params.gamma_pos hα_pos), htri⟩

/-- **Multi-step geometric residual decay under Armijo backtracking (Algorithm 1)**: if a damped
Newton sequence `u_{n+1} = newtonBacktrackingStep u_n δu_n params (k_n)` satisfies Eq. (31) with
uniformly bounded backtracking depth `k_n ≤ K_max`, then for every `m : ℕ`,
`‖R(u_m)‖ ≤ (1 - γ ρ^{K_max})^m ‖R(u_0)‖`. -/
theorem newton_residual_geometric_decay {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {R : E → E} {u δu : ℕ → E} {k : ℕ → ℕ} {K_max : ℕ}
    (params : ArmijoLineSearchParams)
    (hstep : ∀ n : ℕ, u (n + 1) = newtonBacktrackingStep (u n) (δu n) params (k n))
    (hcap : ∀ n : ℕ, k n ≤ K_max)
    (harmijo : ∀ n : ℕ,
      satisfiesArmijoCondition R (u n) (δu n) params.gamma (params.rho ^ k n))
    (m : ℕ) :
    ‖R (u m)‖ ≤ (1 - params.gamma * params.rho ^ K_max) ^ m * ‖R (u 0)‖ := by
  have hrho_min_le_one : params.rho ^ K_max ≤ 1 :=
    pow_le_one₀ params.rho_pos.le params.rho_lt_one.le
  have hq_nonneg : 0 ≤ 1 - params.gamma * params.rho ^ K_max := by
    nlinarith [params.gamma_pos, params.gamma_lt_one, pow_pos params.rho_pos K_max]
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_ge : params.rho ^ K_max ≤ params.rho ^ k m :=
      pow_le_pow_of_le_one params.rho_pos.le params.rho_lt_one.le (hcap m)
    have hfactor_le : 1 - params.gamma * params.rho ^ k m ≤
        1 - params.gamma * params.rho ^ K_max := by
      linarith [mul_le_mul_of_nonneg_left hpow_ge params.gamma_pos.le]
    have hone_step : ‖R (u (m + 1))‖ ≤
        (1 - params.gamma * params.rho ^ K_max) * ‖R (u m)‖ := by
      rw [hstep m, newtonBacktrackingStep_def]
      exact (harmijo m).trans (mul_le_mul_of_nonneg_right hfactor_le (norm_nonneg _))
    calc ‖R (u (m + 1))‖
        ≤ (1 - params.gamma * params.rho ^ K_max) * ‖R (u m)‖ := hone_step
      _ ≤ (1 - params.gamma * params.rho ^ K_max) *
            ((1 - params.gamma * params.rho ^ K_max) ^ m * ‖R (u 0)‖) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (1 - params.gamma * params.rho ^ K_max) ^ (m + 1) * ‖R (u 0)‖ := by
          rw [pow_succ', mul_assoc]

/-- **Finite termination of Algorithm 1 to any relative residual tolerance `tol > 0`**: under a
uniformly bounded Armijo backtracking depth `k_n ≤ K_max` with `R(u_0) ≠ 0`, there exists an
iteration index `m : ℕ` satisfying `newtonConverged (R (u 0)) (R (u m)) tol`. -/
theorem exists_newton_converged_iterate {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {R : E → E} {u δu : ℕ → E} {k : ℕ → ℕ} {K_max : ℕ} {tol : ℝ}
    (params : ArmijoLineSearchParams) (htol : 0 < tol) (hR0 : R (u 0) ≠ 0)
    (hstep : ∀ n : ℕ, u (n + 1) = newtonBacktrackingStep (u n) (δu n) params (k n))
    (hcap : ∀ n : ℕ, k n ≤ K_max)
    (harmijo : ∀ n : ℕ,
      satisfiesArmijoCondition R (u n) (δu n) params.gamma (params.rho ^ k n)) :
    ∃ m : ℕ, newtonConverged (R (u 0)) (R (u m)) tol := by
  let q : ℝ := 1 - params.gamma * params.rho ^ K_max
  have hrho_le_one : params.rho ^ K_max ≤ 1 :=
    pow_le_one₀ params.rho_pos.le params.rho_lt_one.le
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]; nlinarith [params.gamma_pos, params.gamma_lt_one, pow_pos params.rho_pos K_max]
  have hq_lt_one : q < 1 :=
    sub_lt_self 1 (mul_pos params.gamma_pos (pow_pos params.rho_pos K_max))
  have htend : Tendsto (fun m : ℕ ↦ q ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds htol)).exists
  refine ⟨m, ?_⟩
  rw [newtonConverged_iff]
  have hdecay := newton_residual_geometric_decay params hstep hcap harmijo m
  exact lt_of_le_of_lt hdecay (mul_lt_mul_of_pos_right hm (norm_pos_iff.mpr hR0))

end ExactTangentAndNewton

section KellyAndLegendreAdaptivity

/-- Element-wise Kelly a posteriori error indicator
`η_K = ((h_K / 24) ∫_{∂K} ⟦∇u_h · n⟧² ds)^{1/2}` (Eq. (32)). -/
def kellyErrorIndicator (hK jumpIntegralSq : ℝ) : ℝ :=
  Real.sqrt ((hK / 24) * jumpIntegralSq)

theorem kellyErrorIndicator_def (hK jumpIntegralSq : ℝ) :
    kellyErrorIndicator hK jumpIntegralSq = Real.sqrt ((hK / 24) * jumpIntegralSq) := by
  unfold kellyErrorIndicator; rfl

/-- Nonnegativity of the Kelly error indicator `η_K ≥ 0`. -/
theorem kellyErrorIndicator_nonneg (hK jumpIntegralSq : ℝ) :
    0 ≤ kellyErrorIndicator hK jumpIntegralSq :=
  Real.sqrt_nonneg _

@[simp]
theorem kellyErrorIndicator_zero_jump (hK : ℝ) :
    kellyErrorIndicator hK 0 = 0 := by
  simp [kellyErrorIndicator]

@[simp]
theorem kellyErrorIndicator_zero_diam (jumpIntegralSq : ℝ) :
    kellyErrorIndicator 0 jumpIntegralSq = 0 := by
  simp [kellyErrorIndicator]

/-- Squared Kelly error indicator `η_K² = (h_K / 24) * jumpIntegralSq` for `h_K ≥ 0` and
`jumpIntegralSq ≥ 0`. -/
theorem kellyErrorIndicator_sq {hK jumpIntegralSq : ℝ}
    (hh : 0 ≤ hK) (hj : 0 ≤ jumpIntegralSq) :
    (kellyErrorIndicator hK jumpIntegralSq) ^ 2 = (hK / 24) * jumpIntegralSq :=
  Real.sq_sqrt (mul_nonneg (div_nonneg hh (by norm_num)) hj)

/-- Scaling of the Kelly error indicator under cell-diameter rescaling `h_K ↦ c * h_K` (`c ≥ 0`). -/
theorem kellyErrorIndicator_scale_diam {c hK jumpIntegralSq : ℝ} (hc : 0 ≤ c) :
    kellyErrorIndicator (c * hK) jumpIntegralSq =
      Real.sqrt c * kellyErrorIndicator hK jumpIntegralSq := by
  rw [kellyErrorIndicator_def, kellyErrorIndicator_def, ← Real.sqrt_mul hc]
  congr 1; ring

/-- Monotonicity of the Kelly error indicator with respect to cell diameter `h_K`. -/
theorem kellyErrorIndicator_mono_diam {h₁ h₂ jumpIntegralSq : ℝ}
    (hle : h₁ ≤ h₂) (hj : 0 ≤ jumpIntegralSq) :
    kellyErrorIndicator h₁ jumpIntegralSq ≤ kellyErrorIndicator h₂ jumpIntegralSq := by
  rw [kellyErrorIndicator_def, kellyErrorIndicator_def]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by norm_num)) hj)

/-- Global a posteriori error estimate `E_global = (∑_K η_K²)^{1/2}` (Algorithm 2, line 624). -/
def globalKellyError {M : ℕ} (η : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ K : Fin M, (η K) ^ 2)

theorem globalKellyError_def {M : ℕ} (η : Fin M → ℝ) :
    globalKellyError η = Real.sqrt (∑ K : Fin M, (η K) ^ 2) := by
  unfold globalKellyError; rfl

theorem globalKellyError_nonneg {M : ℕ} (η : Fin M → ℝ) :
    0 ≤ globalKellyError η :=
  Real.sqrt_nonneg _

@[simp]
theorem globalKellyError_sq {M : ℕ} (η : Fin M → ℝ) :
    (globalKellyError η) ^ 2 = ∑ K : Fin M, (η K) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem globalKellyError_eq_zero_iff {M : ℕ} (η : Fin M → ℝ) :
    globalKellyError η = 0 ↔ ∀ K : Fin M, η K = 0 := by
  rw [globalKellyError_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

theorem globalKellyError_lt_iff {M : ℕ} (η : Fin M → ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    globalKellyError η < tol ↔ ∑ K : Fin M, (η K) ^ 2 < tol ^ 2 := by
  have hsum : 0 ≤ ∑ K : Fin M, (η K) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [globalKellyError_def]
  nth_rw 1 [← Real.sqrt_sq htol]
  exact Real.sqrt_lt_sqrt_iff hsum

/-- Each individual cell indicator is bounded by the global error estimate: `|η_K| ≤ E_global`. -/
theorem kellyErrorIndicator_le_globalKellyError {M : ℕ} (η : Fin M → ℝ) (K : Fin M) :
    |η K| ≤ globalKellyError η := by
  have hsq : |η K| ^ 2 ≤ (globalKellyError η) ^ 2 := by
    rw [sq_abs, globalKellyError_sq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ K)
  nlinarith [abs_nonneg (η K), globalKellyError_nonneg η]

/-- Orthogonal Legendre expansion coefficient
`c_n = ((2 n + 1) / 2) ∫_{-1}^1 u(t) P_n(t) dt` using `Polynomial.legendre` from
`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`. -/
def legendreCoeff (u : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) / 2) * ∫ t in (-1 : ℝ)..(1 : ℝ), u t * (Polynomial.legendre n).eval t

theorem legendreCoeff_def (u : ℝ → ℝ) (n : ℕ) :
    legendreCoeff u n =
      ((2 * (n : ℝ) + 1) / 2) *
        ∫ t in (-1 : ℝ)..(1 : ℝ), u t * (Polynomial.legendre n).eval t := by
  unfold legendreCoeff; rfl

@[simp]
theorem legendreCoeff_zero_fn (n : ℕ) :
    legendreCoeff (fun _ ↦ 0) n = 0 := by
  simp [legendreCoeff]

/-- Exact lowest-mode recovery `legendreCoeff (fun _ ↦ c) 0 = c` for any constant profile `c`. -/
@[simp]
theorem legendreCoeff_const_zero (c : ℝ) :
    legendreCoeff (fun _ ↦ c) 0 = c := by
  rw [legendreCoeff_def, Polynomial.legendre_zero]
  simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.eval_one, mul_one,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Normalized highest-mode Legendre energy ratio `c_n² / (∑_{k=0}^n c_k²) ∈ [0, 1]` used to
distinguish smooth exponential modal decay (`p`-enrichment) from slow algebraic decay
(`h`-refinement). -/
def legendreSmoothnessRatio (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (c n) ^ 2 / ∑ k ∈ Finset.range (n + 1), (c k) ^ 2

theorem legendreSmoothnessRatio_def (c : ℕ → ℝ) (n : ℕ) :
    legendreSmoothnessRatio c n =
      (c n) ^ 2 / ∑ k ∈ Finset.range (n + 1), (c k) ^ 2 := by
  unfold legendreSmoothnessRatio; rfl

theorem legendreSmoothnessRatio_nonneg (c : ℕ → ℝ) (n : ℕ) :
    0 ≤ legendreSmoothnessRatio c n :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem legendreSmoothnessRatio_le_one (c : ℕ → ℝ) (n : ℕ) :
    legendreSmoothnessRatio c n ≤ 1 := by
  have hle : (c n) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), (c k) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (c k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · simp [legendreSmoothnessRatio, ← h0]
  · exact (div_le_one hpos).mpr hle

/-- Criterion for marking a cell for spectral `p`-enrichment
(`legendreSmoothnessRatio c n < tol`). -/
def IsPEnrichmentMarked (c : ℕ → ℝ) (n : ℕ) (tol : ℝ) : Prop :=
  legendreSmoothnessRatio c n < tol

theorem isPEnrichmentMarked_iff (c : ℕ → ℝ) (n : ℕ) (tol : ℝ) :
    IsPEnrichmentMarked c n tol ↔ legendreSmoothnessRatio c n < tol := by
  unfold IsPEnrichmentMarked; exact Iff.rfl

/-- Criterion for flagging a cell for spatial `h`-refinement
(`tol ≤ legendreSmoothnessRatio c n`). -/
def IsHRefinementMarked (c : ℕ → ℝ) (n : ℕ) (tol : ℝ) : Prop :=
  tol ≤ legendreSmoothnessRatio c n

theorem isHRefinementMarked_iff (c : ℕ → ℝ) (n : ℕ) (tol : ℝ) :
    IsHRefinementMarked c n tol ↔ tol ≤ legendreSmoothnessRatio c n := by
  unfold IsHRefinementMarked; exact Iff.rfl

/-- Exact dichotomy (`M_h ∩ M_p = ∅` and exhaustiveness on marked elements, Algorithm 2 line 628):
every marked element is assigned exclusively to either `p`-enrichment or `h`-refinement. -/
theorem isPEnrichmentMarked_iff_not_isHRefinementMarked (c : ℕ → ℝ) (n : ℕ) (tol : ℝ) :
    IsPEnrichmentMarked c n tol ↔ ¬ IsHRefinementMarked c n tol := by
  rw [isPEnrichmentMarked_iff, isHRefinementMarked_iff, not_le]

/-- **Smoothness indicator under exponential modal decay (`p`-enrichment regime)**: if the
Legendre coefficients satisfy `|c_n| ≤ C * r^n` with `0 ≤ r < 1` and `c_0 ≠ 0`, then for every
threshold `tol > 0`, `IsPEnrichmentMarked c n tol` holds for all sufficiently large `n`. -/
theorem eventually_isPEnrichmentMarked_of_exp_decay {c : ℕ → ℝ} {C r tol : ℝ}
    (hc0 : c 0 ≠ 0) (hr0 : 0 ≤ r) (hr1 : r < 1) (htol : 0 < tol)
    (hdecay : ∀ n : ℕ, |c n| ≤ C * r ^ n) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsPEnrichmentMarked c n tol := by
  have hc0_sq : 0 < (c 0) ^ 2 := sq_pos_of_ne_zero hc0
  have hr2_lt_one : r ^ 2 < 1 := by nlinarith
  have htend : Tendsto (fun n : ℕ ↦ (C ^ 2 / (c 0) ^ 2) * (r ^ 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt_one).const_mul
      (C ^ 2 / (c 0) ^ 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds htol))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [isPEnrichmentMarked_iff, legendreSmoothnessRatio_def]
  have hsum_ge : (c 0) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), (c k) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hcn_sq : (c n) ^ 2 ≤ C ^ 2 * (r ^ 2) ^ n := by
    have h1 : (c n) ^ 2 = |c n| ^ 2 := (sq_abs (c n)).symm
    have h2 : |c n| ^ 2 ≤ (C * r ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hdecay n) 2
    have h3 : (C * r ^ n) ^ 2 = C ^ 2 * (r ^ 2) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    linarith
  have hdiv1 : (c n) ^ 2 / ∑ k ∈ Finset.range (n + 1), (c k) ^ 2 ≤ (c n) ^ 2 / (c 0) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hc0_sq hsum_ge
  have hdiv2 : (c n) ^ 2 / (c 0) ^ 2 ≤ (C ^ 2 / (c 0) ^ 2) * (r ^ 2) ^ n := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcn_sq hc0_sq.le
  exact lt_of_le_of_lt (hdiv1.trans hdiv2) (hN₀ n hn)

/-- **Violation of exponential decay under algebraic modal decay (`h`-refinement regime)**: for
algebraic decay `c_n = C / (n + 1)^s` (`C > 0`), no exponential envelope `M * r^n`
(`M > 0, 0 ≤ r < 1`) can bound `|c_n|` beyond a finite threshold `N₀`. -/
theorem eventually_not_exp_decay_of_algebraic_decay {C s M r : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      M * r ^ n < |C / ((n : ℝ) + 1) ^ s| := by
  let c : ℕ → ℝ := fun n ↦ C / ((n : ℝ) + 1) ^ s
  have hc_pos (n : ℕ) : 0 < c n := div_pos hC (Real.rpow_pos_of_pos (by positivity) s)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨1, fun n hn ↦ ?_⟩
    rw [abs_of_pos (hc_pos n), zero_pow (by omega), mul_zero]; exact hc_pos n
  · let a : ℝ := r⁻¹
    have ha : 1 < a := (one_lt_inv₀ hr_pos).mpr hr1
    let k : ℕ := Nat.ceil s
    have htend0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ k) / (a ^ m)) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k ha
    have htend1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ k) / (a ^ (n + 1))) atTop (𝓝 0) :=
      htend0.comp (tendsto_add_atTop_nat 1)
    have htend2 : Tendsto (fun n : ℕ ↦ a * ((((n + 1 : ℕ) : ℝ) ^ k) / (a ^ (n + 1))))
        atTop (𝓝 0) := by
      simpa using htend1.const_mul a
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (htend2.eventually (gt_mem_nhds (div_pos hC hM)))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [abs_of_pos (hc_pos n)]
    have hbase1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow_le : ((n : ℝ) + 1) ^ s ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) k, Nat.cast_add, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hbase1 (Nat.le_ceil s)
    have ha_pow_ne : a ^ n ≠ 0 := pow_ne_zero n (by positivity)
    have hquot_eq : a * ((((n + 1 : ℕ) : ℝ) ^ k) / (a ^ (n + 1))) =
        (((n + 1 : ℕ) : ℝ) ^ k) * (r ^ n) := by
      rw [pow_succ' a n]
      have h1 : a * ((((n + 1 : ℕ) : ℝ) ^ k) / (a * a ^ n)) =
          (((n + 1 : ℕ) : ℝ) ^ k) / (a ^ n) := by field_simp [ha_pow_ne, (by positivity : a ≠ 0)]
      rw [h1, div_eq_mul_inv, ← inv_pow a n]; simp [a]
    have hlt := hN₀ n hn
    rw [hquot_eq, lt_div_iff₀ hM] at hlt
    have hmul_le : ((n : ℝ) + 1) ^ s * (M * r ^ n) ≤ (((n + 1 : ℕ) : ℝ) ^ k * r ^ n) * M := by
      have : ((n : ℝ) + 1) ^ s * (M * r ^ n) = (((n : ℝ) + 1) ^ s * r ^ n) * M := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hrpow_le (pow_nonneg hr0 n)) hM.le
    rw [lt_div_iff₀' (Real.rpow_pos_of_pos (by positivity) s)]
    linarith

/-- Finite-threshold `h`-refinement marking witness for algebraically decaying modes
`c_n = C / (n + 1)^s` (`C > 0`): at polynomial degree `n = 1`, any tolerance
`tol ≤ 1 / (1 + 4^s)` flags the cell for `h`-refinement. -/
theorem isHRefinementMarked_algebraic_low_mode {C s tol : ℝ}
    (hC : 0 < C) (htol : tol ≤ 1 / (1 + (4 : ℝ) ^ s)) :
    IsHRefinementMarked (fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ s) 1 tol := by
  rw [isHRefinementMarked_iff, legendreSmoothnessRatio_def, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one, Nat.cast_one]
  norm_num
  have h4s : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ s) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      mul_comm s 2, Real.rpow_mul (by norm_num)]
    norm_num
  have hrat : (C / (2 : ℝ) ^ s) ^ 2 / (C ^ 2 + (C / (2 : ℝ) ^ s) ^ 2) =
      1 / (1 + (4 : ℝ) ^ s) := by
    rw [div_pow, h4s]
    have h4pos : 0 < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    field_simp [hC.ne', h4pos.ne']; ring
  rw [hrat]; exact htol

end KellyAndLegendreAdaptivity

end Papers.arxiv_2512_21443
