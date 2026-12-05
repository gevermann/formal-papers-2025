module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.Scatter
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Bayes Hilbert Spaces, Centred Log-Ratio Isometry, and Bayes Covariance

Formalizes the Bayes Hilbert space `B^2(\lambda)` and its centred log-ratio (`clr`) Hilbert space
structure (`arXiv:2505.19403v1`, Appendix "Reminder on Bayes spaces", `index.tex:1874-1942`):

1. **Square-log-integrable functions and `clr` transform**: `HasSquareLogIntegrable`,
   `IsBayesDensity`, `bayesClrFun`, `bayesClr`, `bayesClrInvFun`, inversion on normalized
   exponentiable `zeroMeanL2` elements (`isBayesDensity_bayesClrInvFun`, `bayesClr_bayesClrInvFun`),
   and equivalence modulo positive scalars (`bayesClr_eq_iff`).
2. **Quotient carrier `BayesSpace` and Hilbert structure**: `BayesPre`, `bayesSetoid`,
   `BayesSpace`, perturbation (`+`, `-`, `0`), powering (`•`), linear equivalence `bayesClrEquiv`,
   `InnerProductSpace.Core` inducing `NormedAddCommGroup`, `InnerProductSpace ℝ`,
   `CompleteSpace`, `MeasurableSpace`, `BorelSpace`, and `SecondCountableTopology`, the linear
   isometry `bayesClrIsometry : BayesSpace μ ≃ₗᵢ[ℝ] zeroMeanL2 μ`, the double-integral inner
   product formula, and specialization to `(a, b)` with Lebesgue measure
   (`lebesgueIoo`).
3. **Expectation and centered covariance operator**: `bayesExpectation`,
   `bayesExpectation_eq_integral`, `bayesCovOp`, `bayesCovOp_eq_covOp_clr`, and the centered
   Bochner-integral covariance identities on `BayesSpace μ` and `zeroMeanL2 μ`.

## Main declarations

- `Papers.arxiv_2505_19403.HasSquareLogIntegrable`
- `Papers.arxiv_2505_19403.IsBayesDensity`
- `Papers.arxiv_2505_19403.bayesClrFun`
- `Papers.arxiv_2505_19403.bayesClr`
- `Papers.arxiv_2505_19403.bayesClrInvFun`
- `Papers.arxiv_2505_19403.isBayesDensity_bayesClrInvFun`
- `Papers.arxiv_2505_19403.bayesClr_bayesClrInvFun`
- `Papers.arxiv_2505_19403.bayesClr_eq_iff`
- `Papers.arxiv_2505_19403.BayesSpace`
- `Papers.arxiv_2505_19403.BayesSpace.mk`
- `Papers.arxiv_2505_19403.BayesSpace.eq_of_isBayesDensity`
- `Papers.arxiv_2505_19403.bayesClrEquiv`
- `Papers.arxiv_2505_19403.bayesClrIsometry`
- `Papers.arxiv_2505_19403.bayesInner_eq_double_integral`
- `Papers.arxiv_2505_19403.lebesgueIoo`
- `Papers.arxiv_2505_19403.bayesExpectation`
- `Papers.arxiv_2505_19403.bayesExpectation_eq_integral`
- `Papers.arxiv_2505_19403.bayesCovOp`
- `Papers.arxiv_2505_19403.bayesCovOp_eq_covOp_clr`
- `Papers.arxiv_2505_19403.covOp_bayesSpace_apply`
- `Papers.arxiv_2505_19403.bayesClr_covOp_apply`

## Source correspondence

- Square-log-integrable densities, `clr`, and `clr⁻¹` (`index.tex:1882-1906`):
  `HasSquareLogIntegrable`, `IsBayesDensity`, `bayesClrFun`, `memLp_bayesClrFun`,
  `integral_bayesClrFun`, `bayesClr`, `bayesClrInvFun`, `isBayesDensity_bayesClrInvFun`,
  `bayesClr_bayesClrInvFun`, `bayesClr_eq_iff`.
- Bayes Hilbert space `B^2(a, b)` with perturbation and powering (`index.tex:1907-1913`):
  `BayesPre`, `bayesSetoid`, `BayesSpace`, `BayesSpace.mk`, `BayesSpace.eq_of_isBayesDensity`,
  `bayesClrEquiv`, `bayesClrIsometry`.
- Inner product normalization (`\label{eq-inner}`, `index.tex:1914-1927`):
  `inner_bayesClr_eq_double_integral`, `bayesInner_eq_double_integral`, `lebesgueIoo`,
  `bayesInner_lebesgueIoo_eq_double_integral`.
- Expectation and centered covariance (`\label{eq-covw2}`, `index.tex:1932-1941`, lines (1)-(2)):
  `bayesExpectation`, `bayesExpectation_eq_integral`, `bayesCovOp`, `bayesCovOp_eq_covOp_clr`,
  `covOp_bayesSpace_apply`, `bayesClr_covOp_apply`, `bayesCovOp_apply_eq_bayesExpectation`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2505_19403

/-! ### 1. Square-Log-Integrable Densities and the `clr` Transform -/

section SquareLogIntegrable

variable {α : Type*} [MeasurableSpace α]

/-- A function `f : α → ℝ` is **square-log integrable** with respect to `μ` if `0 < f t` holds
`μ`-a.e. and `fun t ↦ Real.log (f t)` belongs to `L^2(μ)`. -/
def HasSquareLogIntegrable (μ : Measure α) (f : α → ℝ) : Prop :=
  (∀ᵐ t ∂μ, 0 < f t) ∧ MemLp (fun t ↦ Real.log (f t)) 2 μ

theorem hasSquareLogIntegrable_def (μ : Measure α) (f : α → ℝ) :
    HasSquareLogIntegrable μ f =
      ((∀ᵐ t ∂μ, 0 < f t) ∧ MemLp (fun t ↦ Real.log (f t)) 2 μ) := (rfl)

@[simp, grind =]
theorem hasSquareLogIntegrable_iff (μ : Measure α) (f : α → ℝ) :
    HasSquareLogIntegrable μ f ↔
      (∀ᵐ t ∂μ, 0 < f t) ∧ MemLp (fun t ↦ Real.log (f t)) 2 μ := Iff.rfl

theorem HasSquareLogIntegrable.pos_ae {μ : Measure α} {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) : ∀ᵐ t ∂μ, 0 < f t := hf.1

theorem HasSquareLogIntegrable.memLp_log {μ : Measure α} {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) : MemLp (fun t ↦ Real.log (f t)) 2 μ := hf.2

/-- Congruence of `HasSquareLogIntegrable` under `μ`-a.e. equality. -/
theorem HasSquareLogIntegrable.congr_ae {μ : Measure α} {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (h : f =ᵐ[μ] g) : HasSquareLogIntegrable μ g := by
  refine ⟨?_, hf.2.ae_eq ?_⟩
  · filter_upwards [hf.1, h] with t ht hfg; rwa [← hfg]
  · filter_upwards [h] with t hfg; rw [hfg]

/-- Any square-log-integrable function is `μ`-a.e. strongly measurable. -/
theorem HasSquareLogIntegrable.aestronglyMeasurable {μ : Measure α} {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) : AEStronglyMeasurable f μ := by
  have hexp : AEStronglyMeasurable (fun t ↦ Real.exp (Real.log (f t))) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hf.2.aestronglyMeasurable
  exact hexp.congr (by filter_upwards [hf.1] with t ht; exact Real.exp_log ht)

/-- Under a finite measure `μ`, the logarithm of a square-log-integrable function is
`μ`-integrable. -/
theorem HasSquareLogIntegrable.integrable_log {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) :
    Integrable (fun t ↦ Real.log (f t)) μ :=
  hf.2.integrable one_le_two

/-- The constant function `1` is square-log integrable with respect to any measure `μ`. -/
theorem hasSquareLogIntegrable_one (μ : Measure α) :
    HasSquareLogIntegrable μ (fun _ ↦ 1) := by
  refine ⟨Filter.Eventually.of_forall fun _ ↦ one_pos, ?_⟩
  rw [show (fun _ : α ↦ Real.log 1) = 0 from by ext; simp]
  exact MemLp.zero

/-- Positive scalar multiplication preserves `HasSquareLogIntegrable` for a finite measure `μ`. -/
theorem HasSquareLogIntegrable.const_mul {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) {c : ℝ} (hc : 0 < c) :
    HasSquareLogIntegrable μ (fun t ↦ c * f t) := by
  refine ⟨?_, ((memLp_const (Real.log c)).add hf.2).ae_eq ?_⟩
  · filter_upwards [hf.1] with t ht; exact mul_pos hc ht
  · filter_upwards [hf.1] with t ht; exact (Real.log_mul hc.ne' ht.ne').symm

/-- Pointwise multiplication preserves `HasSquareLogIntegrable`. -/
theorem HasSquareLogIntegrable.mul {μ : Measure α} {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    HasSquareLogIntegrable μ (fun t ↦ f t * g t) := by
  refine ⟨?_, (hf.2.add hg.2).ae_eq ?_⟩
  · filter_upwards [hf.1, hg.1] with t hft hgt; exact mul_pos hft hgt
  · filter_upwards [hf.1, hg.1] with t hft hgt; exact (Real.log_mul hft.ne' hgt.ne').symm

/-- Pointwise reciprocal preserves `HasSquareLogIntegrable`. -/
theorem HasSquareLogIntegrable.inv {μ : Measure α} {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) :
    HasSquareLogIntegrable μ (fun t ↦ (f t)⁻¹) := by
  refine ⟨?_, hf.2.neg.ae_eq ?_⟩
  · filter_upwards [hf.1] with t ht; exact inv_pos.mpr ht
  · filter_upwards [hf.1] with t _; exact (Real.log_inv (f t)).symm

/-- Real powering `t ↦ (f t) ^ r` preserves `HasSquareLogIntegrable`. -/
theorem HasSquareLogIntegrable.rpow {μ : Measure α} {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (r : ℝ) :
    HasSquareLogIntegrable μ (fun t ↦ f t ^ r) := by
  refine ⟨?_, (hf.2.const_smul r).ae_eq ?_⟩
  · filter_upwards [hf.1] with t ht; exact Real.rpow_pos_of_pos ht r
  · filter_upwards [hf.1] with t ht; exact (Real.log_rpow ht r).symm

/-- For any `u ∈ L^2(μ)`, `fun t ↦ Real.exp (u t)` is square-log integrable. -/
theorem hasSquareLogIntegrable_exp {μ : Measure α} {u : α → ℝ} (hu : MemLp u 2 μ) :
    HasSquareLogIntegrable μ (fun t ↦ Real.exp (u t)) :=
  ⟨Filter.Eventually.of_forall fun t ↦ Real.exp_pos (u t),
    by simpa only [Real.log_exp] using hu⟩

/-- A function `f : α → ℝ` is a **Bayes density** with respect to `μ` if it is square-log
integrable and integrates to `1` under `μ`. -/
def IsBayesDensity (μ : Measure α) (f : α → ℝ) : Prop :=
  HasSquareLogIntegrable μ f ∧ ∫ t, f t ∂μ = 1

theorem isBayesDensity_def (μ : Measure α) (f : α → ℝ) :
    IsBayesDensity μ f = (HasSquareLogIntegrable μ f ∧ ∫ t, f t ∂μ = 1) := (rfl)

@[simp, grind =]
theorem isBayesDensity_iff (μ : Measure α) (f : α → ℝ) :
    IsBayesDensity μ f ↔ HasSquareLogIntegrable μ f ∧ ∫ t, f t ∂μ = 1 := Iff.rfl

theorem IsBayesDensity.hasSquareLogIntegrable {μ : Measure α} {f : α → ℝ}
    (hf : IsBayesDensity μ f) : HasSquareLogIntegrable μ f := hf.1

theorem IsBayesDensity.integral_eq_one {μ : Measure α} {f : α → ℝ}
    (hf : IsBayesDensity μ f) : ∫ t, f t ∂μ = 1 := hf.2

/-- Every Bayes density is `μ`-integrable (since `∫ f dμ = 1 ≠ 0`). -/
theorem IsBayesDensity.integrable {μ : Measure α} {f : α → ℝ} (hf : IsBayesDensity μ f) :
    Integrable f μ := by
  by_contra hnot
  have h0 : ∫ t, f t ∂μ = 0 := integral_undef hnot
  linarith [hf.2]

end SquareLogIntegrable

section BayesClr

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise centred log-ratio (`clr`) expression for `f : α → ℝ` with respect to `μ`:
`\log f(t) - \mu(\Omega)^{-1} \int \log f\, \mathrm{d}\mu`. -/
noncomputable def bayesClrFun (μ : Measure α) (f : α → ℝ) (t : α) : ℝ :=
  Real.log (f t) - (μ.real Set.univ)⁻¹ * ∫ s, Real.log (f s) ∂μ

theorem bayesClrFun_def (μ : Measure α) (f : α → ℝ) :
    bayesClrFun μ f =
      fun t ↦ Real.log (f t) - (μ.real Set.univ)⁻¹ * ∫ s, Real.log (f s) ∂μ := (rfl)

@[simp, grind =]
theorem bayesClrFun_apply (μ : Measure α) (f : α → ℝ) (t : α) :
    bayesClrFun μ f t =
      Real.log (f t) - (μ.real Set.univ)⁻¹ * ∫ s, Real.log (f s) ∂μ := (rfl)

/-- If `f` is square-log integrable with respect to a finite measure `μ`, then `bayesClrFun μ f`
lies in `L^2(μ)`. -/
theorem memLp_bayesClrFun (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) : MemLp (bayesClrFun μ f) 2 μ := by
  simp_rw [bayesClrFun_def]
  exact hf.2.sub (memLp_const _)

/-- Under a finite measure `μ`, `bayesClrFun μ f` has zero integral for every square-log
integrable `f`. -/
theorem integral_bayesClrFun (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) : ∫ t, bayesClrFun μ f t ∂μ = 0 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · have hpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0))
        (measure_ne_top μ Set.univ)
    simp_rw [bayesClrFun_apply]
    rw [integral_sub hf.integrable_log (integrable_const _), integral_const, smul_eq_mul,
      mul_inv_cancel_left₀ hpos.ne', sub_self]

/-- The **centred log-ratio (`clr`) map** sending a square-log-integrable function `f` to its
class in `zeroMeanL2 μ` (and defaulting to `0` otherwise). -/
noncomputable def bayesClr (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) : zeroMeanL2 μ :=
  let _ := Classical.propDecidable
  if hf : HasSquareLogIntegrable μ f then
    ⟨(memLp_bayesClrFun μ hf).toLp (bayesClrFun μ f), by
      rw [mem_zeroMeanL2_iff, integral_congr_ae (MemLp.coeFn_toLp (memLp_bayesClrFun μ hf))]
      exact integral_bayesClrFun μ hf⟩
  else 0

/-- Evaluation of `bayesClr μ f` in `Lp ℝ 2 μ` when `f` is square-log integrable. -/
theorem bayesClr_of_hasSquareLogIntegrable (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) :
    ((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) =
      (memLp_bayesClrFun μ hf).toLp (bayesClrFun μ f) := by
  classical
  change ((@dite _ (HasSquareLogIntegrable μ f) (Classical.propDecidable _)
    (fun h ↦ ⟨(memLp_bayesClrFun μ h).toLp (bayesClrFun μ f), _⟩) (fun _ ↦ 0) :
      zeroMeanL2 μ) : Lp ℝ 2 μ) = _
  split_ifs
  rfl

/-- `bayesClr μ f` defaults to `0` when `f` is not square-log integrable. -/
theorem bayesClr_of_not_hasSquareLogIntegrable (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : ¬ HasSquareLogIntegrable μ f) :
    bayesClr μ f = 0 := by
  classical
  change @dite _ (HasSquareLogIntegrable μ f) (Classical.propDecidable _) _ _ = 0
  split_ifs
  rfl

/-- `μ`-a.e. pointwise agreement of `bayesClr μ f` with `bayesClrFun μ f`. -/
theorem bayesClr_apply_ae (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) :
    ∀ᵐ t ∂μ, ((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) t = bayesClrFun μ f t := by
  rw [bayesClr_of_hasSquareLogIntegrable μ hf]
  exact MemLp.coeFn_toLp (memLp_bayesClrFun μ hf)

/-- Pointwise normalized inverse `clr` map `u ↦ exp(u) / ∫ exp(u) dμ`. -/
noncomputable def bayesClrInvFun (μ : Measure α) (u : α → ℝ) (t : α) : ℝ :=
  Real.exp (u t) / ∫ s, Real.exp (u s) ∂μ

theorem bayesClrInvFun_def (μ : Measure α) (u : α → ℝ) :
    bayesClrInvFun μ u = fun t ↦ Real.exp (u t) / ∫ s, Real.exp (u s) ∂μ := (rfl)

@[simp, grind =]
theorem bayesClrInvFun_apply (μ : Measure α) (u : α → ℝ) (t : α) :
    bayesClrInvFun μ u t = Real.exp (u t) / ∫ s, Real.exp (u s) ∂μ := (rfl)

private lemma integral_exp_pos (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (u : zeroMeanL2 μ) (hu : Integrable (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t)) μ) :
    0 < ∫ s, Real.exp ((u : Lp ℝ 2 μ) s) ∂μ := by
  have hsupp : Function.support (fun s ↦ Real.exp ((u : Lp ℝ 2 μ) s)) = Set.univ := by
    ext s; simp
  rw [integral_pos_iff_support_of_nonneg (fun s ↦ (Real.exp_pos _).le) hu, hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

/-- If `u ∈ zeroMeanL2 μ` has integrable exponential `exp ∘ u`, then `bayesClrInvFun μ u` is a
Bayes probability density with respect to `μ`. -/
theorem isBayesDensity_bayesClrInvFun (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (u : zeroMeanL2 μ) (hu : Integrable (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t)) μ) :
    IsBayesDensity μ (bayesClrInvFun μ (u : Lp ℝ 2 μ)) := by
  set c := ∫ s, Real.exp ((u : Lp ℝ 2 μ) s) ∂μ
  have hc : 0 < c := integral_exp_pos μ u hu
  refine ⟨⟨Filter.Eventually.of_forall fun t ↦ div_pos (Real.exp_pos _) hc, ?_⟩, ?_⟩
  · have hlog : (fun t ↦ Real.log (bayesClrInvFun μ (u : Lp ℝ 2 μ) t)) =
        fun t ↦ (u : Lp ℝ 2 μ) t - Real.log c := by
      ext t; rw [bayesClrInvFun_apply, Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
    rw [hlog]
    exact (Lp.memLp (u : Lp ℝ 2 μ)).sub (memLp_const _)
  · simp_rw [bayesClrInvFun_apply]
    rw [integral_div, div_self hc.ne']

/-- Right inversion of `bayesClr` by `bayesClrInvFun` whenever `exp ∘ u` is integrable. -/
theorem bayesClr_bayesClrInvFun (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (u : zeroMeanL2 μ) (hu : Integrable (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t)) μ) :
    bayesClr μ (bayesClrInvFun μ (u : Lp ℝ 2 μ)) = u := by
  set c := ∫ s, Real.exp ((u : Lp ℝ 2 μ) s) ∂μ
  have hc : 0 < c := integral_exp_pos μ u hu
  have hbd := isBayesDensity_bayesClrInvFun μ u hu
  have hpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (fun h0 ↦ NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0))
      (measure_ne_top μ Set.univ)
  have hu0 : ∫ s, (u : Lp ℝ 2 μ) s ∂μ = 0 := (mem_zeroMeanL2_iff).mp u.2
  have hlog : ∀ t, Real.log (bayesClrInvFun μ (u : Lp ℝ 2 μ) t) =
      (u : Lp ℝ 2 μ) t - Real.log c := fun t ↦ by
    rw [bayesClrInvFun_apply, Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  have hint_log : ∫ s, Real.log (bayesClrInvFun μ (u : Lp ℝ 2 μ) s) ∂μ =
      -(μ.real Set.univ * Real.log c) := by
    simp_rw [hlog]
    rw [integral_sub ((Lp.memLp (u : Lp ℝ 2 μ)).integrable one_le_two) (integrable_const _),
      hu0, integral_const, smul_eq_mul, zero_sub]
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [bayesClr_apply_ae μ hbd.1] with t ht
  rw [ht, bayesClrFun_apply, hlog t, hint_log]
  field_simp [hpos.ne']
  ring

/-- Two square-log-integrable functions have the same `clr` transform if and only if they are
equal `μ`-a.e. up to a positive constant factor. -/
theorem bayesClr_eq_iff (μ : Measure α) [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    bayesClr μ f = bayesClr μ g ↔ ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun t ↦ c * g t := by
  constructor
  · intro h
    have hae : ((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) =ᵐ[μ]
        ((bayesClr μ g : zeroMeanL2 μ) : Lp ℝ 2 μ) := by rw [h]
    set mf := (μ.real Set.univ)⁻¹ * ∫ s, Real.log (f s) ∂μ
    set mg := (μ.real Set.univ)⁻¹ * ∫ s, Real.log (g s) ∂μ
    refine ⟨Real.exp (mf - mg), Real.exp_pos _, ?_⟩
    filter_upwards [hae, bayesClr_apply_ae μ hf, bayesClr_apply_ae μ hg, hf.1, hg.1] with
      t ht hft hgt hfpos hgpos
    rw [hft, hgt, bayesClrFun_apply, bayesClrFun_apply] at ht
    have hlog : Real.log (f t) = Real.log (Real.exp (mf - mg) * g t) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hgpos.ne', Real.log_exp]; linarith
    exact Real.log_injOn_pos hfpos (mul_pos (Real.exp_pos _) hgpos) hlog
  · rintro ⟨c, hc, hfg⟩
    by_cases hμ : μ = 0
    · refine Subtype.ext (Lp.ext ?_); simp [hμ, Filter.EventuallyEq]
    · have hpos : 0 < μ.real Set.univ :=
        ENNReal.toReal_pos (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0))
          (measure_ne_top μ Set.univ)
      have hlog_ae : (fun t ↦ Real.log (f t)) =ᵐ[μ] fun t ↦ Real.log c + Real.log (g t) := by
        filter_upwards [hfg, hg.1] with t ht hgt; rw [ht, Real.log_mul hc.ne' hgt.ne']
      have hint : ∫ s, Real.log (f s) ∂μ =
          μ.real Set.univ * Real.log c + ∫ s, Real.log (g s) ∂μ := by
        rw [integral_congr_ae hlog_ae, integral_add (integrable_const _) hg.integrable_log,
          integral_const, smul_eq_mul]
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [bayesClr_apply_ae μ hf, bayesClr_apply_ae μ hg, hlog_ae] with
        t hft hgt hlogt
      rw [hft, hgt, bayesClrFun_apply, bayesClrFun_apply, hlogt, hint]
      field_simp [hpos.ne']
      ring

/-- The `clr` transform sends the constant density `1` to `0 ∈ zeroMeanL2 μ`. -/
theorem bayesClr_one (μ : Measure α) [IsFiniteMeasure μ] :
    bayesClr μ (fun _ ↦ 1) = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [bayesClr_apply_ae μ (hasSquareLogIntegrable_one μ),
    Lp.coeFn_zero ℝ 2 μ] with t ht h0
  rw [ht, Submodule.coe_zero, h0, Pi.zero_apply, bayesClrFun_apply]; simp

/-- The `clr` transform maps pointwise product (perturbation) to addition in `zeroMeanL2 μ`. -/
theorem bayesClr_mul (μ : Measure α) [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    bayesClr μ (fun t ↦ f t * g t) = bayesClr μ f + bayesClr μ g := by
  refine Subtype.ext (Lp.ext ?_)
  have hadd : ((bayesClr μ f + bayesClr μ g : zeroMeanL2 μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun t ↦ ((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) t +
        ((bayesClr μ g : zeroMeanL2 μ) : Lp ℝ 2 μ) t :=
    Lp.coeFn_add (bayesClr μ f : Lp ℝ 2 μ) (bayesClr μ g : Lp ℝ 2 μ)
  have hlog : (fun t ↦ Real.log (f t * g t)) =ᵐ[μ] fun t ↦ Real.log (f t) + Real.log (g t) := by
    filter_upwards [hf.1, hg.1] with t hft hgt; exact Real.log_mul hft.ne' hgt.ne'
  have hint : ∫ s, Real.log (f s * g s) ∂μ =
      ∫ s, Real.log (f s) ∂μ + ∫ s, Real.log (g s) ∂μ := by
    rw [integral_congr_ae hlog, integral_add hf.integrable_log hg.integrable_log]
  filter_upwards [bayesClr_apply_ae μ (hf.mul hg), bayesClr_apply_ae μ hf,
    bayesClr_apply_ae μ hg, hadd, hlog] with t hfg hf' hg' haddt hlogt
  rw [hfg, haddt, hf', hg', bayesClrFun_apply, bayesClrFun_apply, bayesClrFun_apply, hlogt, hint]
  ring

/-- The `clr` transform maps pointwise reciprocal to negation in `zeroMeanL2 μ`. -/
theorem bayesClr_inv (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) :
    bayesClr μ (fun t ↦ (f t)⁻¹) = -bayesClr μ f := by
  refine Subtype.ext (Lp.ext ?_)
  have hneg : ((-bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun t ↦ -((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) t :=
    Lp.coeFn_neg (bayesClr μ f : Lp ℝ 2 μ)
  have hint : ∫ s, Real.log (f s)⁻¹ ∂μ = -∫ s, Real.log (f s) ∂μ := by
    simp_rw [Real.log_inv]; exact integral_neg _
  filter_upwards [bayesClr_apply_ae μ hf.inv, bayesClr_apply_ae μ hf, hneg] with t hfi hf' hnegt
  rw [hfi, hnegt, hf', bayesClrFun_apply, bayesClrFun_apply, Real.log_inv, hint]
  ring

/-- The `clr` transform maps powering `f ^ r` to scalar multiplication `r • clr f`. -/
theorem bayesClr_rpow (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (r : ℝ) :
    bayesClr μ (fun t ↦ f t ^ r) = r • bayesClr μ f := by
  refine Subtype.ext (Lp.ext ?_)
  have hsmul : ((r • bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun t ↦ r * ((bayesClr μ f : zeroMeanL2 μ) : Lp ℝ 2 μ) t :=
    Lp.coeFn_smul r (bayesClr μ f : Lp ℝ 2 μ)
  have hlog : (fun t ↦ Real.log (f t ^ r)) =ᵐ[μ] fun t ↦ r * Real.log (f t) := by
    filter_upwards [hf.1] with t ht; exact Real.log_rpow ht r
  have hint : ∫ s, Real.log (f s ^ r) ∂μ = r * ∫ s, Real.log (f s) ∂μ := by
    rw [integral_congr_ae hlog, integral_const_mul]
  filter_upwards [bayesClr_apply_ae μ (hf.rpow r), bayesClr_apply_ae μ hf, hsmul, hlog] with
    t hfr hf' hsmult hlogt
  rw [hfr, hsmult, hf', bayesClrFun_apply, bayesClrFun_apply, hlogt, hint]
  ring

/-- Unnormalized exponential `u ↦ exp(u)` is a constructive right inverse to `bayesClr` on all
of `zeroMeanL2 μ` without requiring integrability of `exp ∘ u`. -/
theorem bayesClr_exp (μ : Measure α) [IsFiniteMeasure μ] (u : zeroMeanL2 μ) :
    bayesClr μ (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t)) = u := by
  have hmem := hasSquareLogIntegrable_exp (Lp.memLp (u : Lp ℝ 2 μ))
  have hu0 : ∫ s, (u : Lp ℝ 2 μ) s ∂μ = 0 := (mem_zeroMeanL2_iff).mp u.2
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [bayesClr_apply_ae μ hmem] with t ht
  rw [ht, bayesClrFun_apply]
  simp only [Real.log_exp, hu0, mul_zero, sub_zero]

end BayesClr

/-! ### 2. Quotient Carrier `BayesSpace` and Hilbert Space Structure -/

section BayesSpaceCarrier

variable {α : Type*} [MeasurableSpace α]

/-- Subtype of square-log-integrable functions `f : α → ℝ` with respect to `μ`. -/
abbrev BayesPre (μ : Measure α) : Type _ :=
  {f : α → ℝ // HasSquareLogIntegrable μ f}

/-- Equivalence relation on `BayesPre μ` identifying functions equal `μ`-a.e. up to a positive
scalar multiple. -/
@[expose] def bayesSetoid (μ : Measure α) : Setoid (BayesPre μ) where
  r f g := ∃ c : ℝ, 0 < c ∧ f.1 =ᵐ[μ] fun t ↦ c * g.1 t
  iseqv :=
    { refl := fun f ↦ ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by ring⟩
      symm := by
        rintro f g ⟨c, hc, h⟩
        refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
        filter_upwards [h] with t ht; rw [ht, inv_mul_cancel_left₀ hc.ne']
      trans := by
        rintro f g h ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
        refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
        filter_upwards [h₁, h₂] with t ht₁ ht₂; rw [ht₁, ht₂, mul_assoc] }

theorem bayesSetoid_iff (μ : Measure α) (f g : BayesPre μ) :
    (bayesSetoid μ).r f g ↔ ∃ c : ℝ, 0 < c ∧ f.1 =ᵐ[μ] fun t ↦ c * g.1 t := Iff.rfl

/-- The **Bayes Hilbert space** `B^2(μ)` of square-log-integrable `μ`-a.e. positive functions
modulo positive scalar multiples (`index.tex:1884-1913`). -/
@[expose] def BayesSpace (μ : Measure α) : Type _ :=
  Quotient (bayesSetoid μ)

namespace BayesSpace

/-- Canonical projection of a square-log-integrable function `f` into `BayesSpace μ`. -/
noncomputable def mk {μ : Measure α} (f : α → ℝ) (hf : HasSquareLogIntegrable μ f) :
    BayesSpace μ :=
  Quotient.mk (bayesSetoid μ) ⟨f, hf⟩

/-- Induction principle for `BayesSpace μ` via representative functions `f` with
`HasSquareLogIntegrable μ f`. -/
theorem ind {μ : Measure α} {motive : BayesSpace μ → Prop}
    (mk : ∀ (f : α → ℝ) (hf : HasSquareLogIntegrable μ f), motive (BayesSpace.mk f hf))
    (x : BayesSpace μ) : motive x :=
  Quotient.ind (fun ⟨f, hf⟩ ↦ mk f hf) x

theorem mk_eq_mk_iff {μ : Measure α} {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    BayesSpace.mk f hf = BayesSpace.mk g hg ↔ ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun t ↦ c * g t :=
  Quotient.eq

/-- Two normalized Bayes densities represent the same element of `BayesSpace μ` if and only if
they agree `μ`-a.e. -/
theorem eq_of_isBayesDensity {μ : Measure α} {f g : α → ℝ}
    (hf : IsBayesDensity μ f) (hg : IsBayesDensity μ g) :
    BayesSpace.mk f hf.hasSquareLogIntegrable = BayesSpace.mk g hg.hasSquareLogIntegrable ↔
      f =ᵐ[μ] g := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨c, _, h⟩
    have hc1 : c = 1 := by
      have hint : ∫ t, f t ∂μ = c * ∫ t, g t ∂μ := by rw [integral_congr_ae h, integral_const_mul]
      rw [hf.integral_eq_one, hg.integral_eq_one, mul_one] at hint
      exact hint.symm
    filter_upwards [h] with t ht; rw [ht, hc1, one_mul]
  · intro h
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [h] with t ht; rw [ht, one_mul]

/-- Zero element `[1]` (constant density equivalence class) of `BayesSpace μ`. -/
noncomputable instance instZero (μ : Measure α) : Zero (BayesSpace μ) where
  zero := BayesSpace.mk (fun _ ↦ 1) (hasSquareLogIntegrable_one μ)

/-- Perturbation addition `f ⊕ g` on `BayesSpace μ` given by pointwise multiplication. -/
noncomputable instance instAdd (μ : Measure α) : Add (BayesSpace μ) where
  add := Quotient.lift₂ (fun f g ↦ BayesSpace.mk (fun t ↦ f.1 t * g.1 t) (f.2.mul g.2))
    (fun f₁ g₁ f₂ g₂ hf hg ↦ by
      rcases (bayesSetoid_iff μ f₁ f₂).mp hf with ⟨c₁, hc₁, h₁⟩
      rcases (bayesSetoid_iff μ g₁ g₂).mp hg with ⟨c₂, hc₂, h₂⟩
      rw [mk_eq_mk_iff]
      refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
      filter_upwards [h₁, h₂] with t ht₁ ht₂; rw [ht₁, ht₂]; ring)

/-- Perturbation negation `⊖ f` on `BayesSpace μ` given by pointwise reciprocal. -/
noncomputable instance instNeg (μ : Measure α) : Neg (BayesSpace μ) where
  neg := Quotient.lift (fun f ↦ BayesSpace.mk (fun t ↦ (f.1 t)⁻¹) f.2.inv)
    (fun f₁ f₂ hf ↦ by
      rcases (bayesSetoid_iff μ f₁ f₂).mp hf with ⟨c, hc, h⟩
      rw [mk_eq_mk_iff]
      refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
      filter_upwards [h] with t ht; rw [ht, mul_inv])

/-- Perturbation subtraction `f ⊖ g` on `BayesSpace μ` given by `t ↦ f t * (g t)⁻¹`. -/
noncomputable instance instSub (μ : Measure α) : Sub (BayesSpace μ) where
  sub := Quotient.lift₂ (fun f g ↦ BayesSpace.mk (fun t ↦ f.1 t * (g.1 t)⁻¹) (f.2.mul g.2.inv))
    (fun f₁ g₁ f₂ g₂ hf hg ↦ by
      rcases (bayesSetoid_iff μ f₁ f₂).mp hf with ⟨c₁, hc₁, h₁⟩
      rcases (bayesSetoid_iff μ g₁ g₂).mp hg with ⟨c₂, hc₂, h₂⟩
      rw [mk_eq_mk_iff]
      refine ⟨c₁ * c₂⁻¹, mul_pos hc₁ (inv_pos.mpr hc₂), ?_⟩
      filter_upwards [h₁, h₂] with t ht₁ ht₂; rw [ht₁, ht₂, mul_inv]; ring)

/-- Powering scalar multiplication `r ⊙ f` on `BayesSpace μ` given by `t ↦ f t ^ r`. -/
noncomputable instance instSMulReal (μ : Measure α) : SMul ℝ (BayesSpace μ) where
  smul r := Quotient.lift (fun f ↦ BayesSpace.mk (fun t ↦ f.1 t ^ r) (f.2.rpow r))
    (fun f₁ f₂ hf ↦ by
      rcases (bayesSetoid_iff μ f₁ f₂).mp hf with ⟨c, hc, h⟩
      rw [mk_eq_mk_iff]
      refine ⟨c ^ r, Real.rpow_pos_of_pos hc r, ?_⟩
      filter_upwards [h, f₂.2.1] with t ht hf₂pos; rw [ht, Real.mul_rpow hc.le hf₂pos.le])

@[simp, grind =]
theorem mk_one (μ : Measure α) :
    BayesSpace.mk (fun _ ↦ 1) (hasSquareLogIntegrable_one μ) = 0 := by rfl

@[simp, grind =]
theorem mk_add_mk {μ : Measure α} {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    BayesSpace.mk f hf + BayesSpace.mk g hg =
      BayesSpace.mk (fun t ↦ f t * g t) (hf.mul hg) := by rfl

@[simp, grind =]
theorem neg_mk {μ : Measure α} {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) :
    -BayesSpace.mk f hf = BayesSpace.mk (fun t ↦ (f t)⁻¹) hf.inv := by rfl

@[simp, grind =]
theorem mk_sub_mk {μ : Measure α} {f g : α → ℝ}
    (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    BayesSpace.mk f hf - BayesSpace.mk g hg =
      BayesSpace.mk (fun t ↦ f t * (g t)⁻¹) (hf.mul hg.inv) := by rfl

@[simp, grind =]
theorem smul_mk {μ : Measure α} (r : ℝ) {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) :
    r • BayesSpace.mk f hf = BayesSpace.mk (fun t ↦ f t ^ r) (hf.rpow r) := by rfl

/-- Additive commutative group structure on `BayesSpace μ` under perturbation. -/
noncomputable instance instAddCommGroup (μ : Measure α) : AddCommGroup (BayesSpace μ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    induction a using BayesSpace.ind with | mk f hf =>
    induction b using BayesSpace.ind with | mk g hg =>
    induction c using BayesSpace.ind with | mk h hh =>
    rw [mk_add_mk, mk_add_mk, mk_add_mk, mk_add_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by ring⟩
  zero_add a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [← mk_one, mk_add_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by ring⟩
  add_zero a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [← mk_one, mk_add_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by ring⟩
  neg_add_cancel a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [neg_mk, mk_add_mk, ← mk_one, mk_eq_mk_iff]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hf.1] with t ht; rw [one_mul, inv_mul_cancel₀ ht.ne']
  add_comm a b := by
    induction a using BayesSpace.ind with | mk f hf =>
    induction b using BayesSpace.ind with | mk g hg =>
    rw [mk_add_mk, mk_add_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by ring⟩
  sub_eq_add_neg a b := by
    induction a using BayesSpace.ind with | mk f hf =>
    induction b using BayesSpace.ind with | mk g hg =>
    rw [mk_sub_mk, neg_mk, mk_add_mk]

/-- Real vector space structure on `BayesSpace μ` under perturbation and powering. -/
noncomputable instance instModuleReal (μ : Measure α) : Module ℝ (BayesSpace μ) where
  one_smul a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [smul_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by simp⟩
  mul_smul r s a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [smul_mk, smul_mk, smul_mk, mk_eq_mk_iff]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hf.1] with t ht; rw [one_mul, mul_comm, Real.rpow_mul ht.le]
  smul_zero r := by
    rw [← mk_one, smul_mk, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by simp⟩
  smul_add r a b := by
    induction a using BayesSpace.ind with | mk f hf =>
    induction b using BayesSpace.ind with | mk g hg =>
    rw [mk_add_mk, smul_mk, smul_mk, smul_mk, mk_add_mk, mk_eq_mk_iff]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hf.1, hg.1] with t hft hgt; rw [one_mul, Real.mul_rpow hft.le hgt.le]
  add_smul r s a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [smul_mk, smul_mk, smul_mk, mk_add_mk, mk_eq_mk_iff]
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hf.1] with t ht; rw [one_mul, Real.rpow_add ht]
  zero_smul a := by
    induction a using BayesSpace.ind with | mk f hf =>
    rw [smul_mk, ← mk_one, mk_eq_mk_iff]
    exact ⟨1, one_pos, Filter.Eventually.of_forall fun t ↦ by simp⟩

end BayesSpace

/-- The **centred log-ratio linear equivalence** `bayesClrEquiv μ : BayesSpace μ ≃ₗ[ℝ] zeroMeanL2 μ`
between the Bayes space and the zero-mean subspace `L^2_0(μ)` (`index.tex:1897-1913`). -/
noncomputable def bayesClrEquiv (μ : Measure α) [IsFiniteMeasure μ] :
    BayesSpace μ ≃ₗ[ℝ] zeroMeanL2 μ where
  toFun := Quotient.lift (fun f : BayesPre μ ↦ bayesClr μ f.1) fun f g h ↦
    (bayesClr_eq_iff μ f.2 g.2).mpr ((bayesSetoid_iff μ f g).mp h)
  map_add' a b := by
    induction a using BayesSpace.ind with | mk f hf =>
    induction b using BayesSpace.ind with | mk g hg =>
    change bayesClr μ (fun t ↦ f t * g t) = bayesClr μ f + bayesClr μ g
    exact bayesClr_mul μ hf hg
  map_smul' r a := by
    induction a using BayesSpace.ind with | mk f hf =>
    change bayesClr μ (fun t ↦ f t ^ r) = r • bayesClr μ f
    exact bayesClr_rpow μ hf r
  invFun u :=
    BayesSpace.mk (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t))
      (hasSquareLogIntegrable_exp (Lp.memLp (u : Lp ℝ 2 μ)))
  left_inv a := by
    induction a using BayesSpace.ind with | mk f hf =>
    have hclr : bayesClr μ (fun t ↦ Real.exp ((bayesClr μ f : Lp ℝ 2 μ) t)) = bayesClr μ f :=
      bayesClr_exp μ (bayesClr μ f)
    exact (BayesSpace.mk_eq_mk_iff
      (hasSquareLogIntegrable_exp (Lp.memLp (bayesClr μ f : Lp ℝ 2 μ))) hf).mpr
      ((bayesClr_eq_iff μ
        (hasSquareLogIntegrable_exp (Lp.memLp (bayesClr μ f : Lp ℝ 2 μ))) hf).mp hclr)
  right_inv u := bayesClr_exp μ u

@[simp, grind =]
theorem bayesClrEquiv_mk (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : HasSquareLogIntegrable μ f) :
    bayesClrEquiv μ (BayesSpace.mk f hf) = bayesClr μ f := by rfl

@[simp, grind =]
theorem bayesClrEquiv_symm_apply (μ : Measure α) [IsFiniteMeasure μ] (u : zeroMeanL2 μ) :
    (bayesClrEquiv μ).symm u =
      BayesSpace.mk (fun t ↦ Real.exp ((u : Lp ℝ 2 μ) t))
        (hasSquareLogIntegrable_exp (Lp.memLp (u : Lp ℝ 2 μ))) := by rfl

/-- Real inner-product core on `BayesSpace μ` transported along `bayesClrEquiv μ`. -/
@[instance_reducible]
noncomputable def bayesSpaceCore (μ : Measure α) [IsFiniteMeasure μ] :
    InnerProductSpace.Core ℝ (BayesSpace μ) where
  inner x y := ⟪bayesClrEquiv μ x, bayesClrEquiv μ y⟫_ℝ
  conj_inner_symm x y := by simp only [conj_trivial]; exact real_inner_comm _ _
  re_inner_nonneg x := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite x hx := (bayesClrEquiv μ).map_eq_zero_iff.mp (inner_self_eq_zero.mp hx)
  add_left x y z := by simp only [map_add, inner_add_left]
  smul_left x y r := by
    rw [map_smul, starRingEnd_apply, star_trivial, Submodule.coe_inner, Submodule.coe_smul,
      real_inner_smul_left, Submodule.coe_inner]

/-- Normed additive commutative group structure on `BayesSpace μ` from `bayesSpaceCore μ`. -/
noncomputable instance instNormedAddCommGroupBayesSpace (μ : Measure α) [IsFiniteMeasure μ] :
    NormedAddCommGroup (BayesSpace μ) :=
  (bayesSpaceCore μ).toNormedAddCommGroup

/-- Real inner product space structure on `BayesSpace μ` making `bayesClrEquiv μ` isometric. -/
noncomputable instance instInnerProductSpaceBayesSpace (μ : Measure α) [IsFiniteMeasure μ] :
    InnerProductSpace ℝ (BayesSpace μ) where
  inner x y := ⟪bayesClrEquiv μ x, bayesClrEquiv μ y⟫_ℝ
  norm_smul_le r x := by
    change √⟪bayesClrEquiv μ (r • x), bayesClrEquiv μ (r • x)⟫_ℝ ≤
      ‖r‖ * √⟪bayesClrEquiv μ x, bayesClrEquiv μ x⟫_ℝ
    rw [map_smul, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Submodule.coe_inner]
  norm_sq_eq_re_inner x := by
    change (√⟪bayesClrEquiv μ x, bayesClrEquiv μ x⟫_ℝ) ^ 2 =
      RCLike.re ⟪bayesClrEquiv μ x, bayesClrEquiv μ x⟫_ℝ
    rw [RCLike.re_to_real, Real.sq_sqrt real_inner_self_nonneg]
  conj_inner_symm x y := by simp only [conj_trivial]; exact real_inner_comm _ _
  add_left x y z := by simp only [map_add, inner_add_left]
  smul_left x y r := by
    rw [map_smul, starRingEnd_apply, star_trivial, Submodule.coe_inner, Submodule.coe_smul,
      real_inner_smul_left, Submodule.coe_inner]

/-- The **centred log-ratio linear isometric equivalence**
`bayesClrIsometry μ : BayesSpace μ ≃ₗᵢ[ℝ] zeroMeanL2 μ`. -/
noncomputable def bayesClrIsometry (μ : Measure α) [IsFiniteMeasure μ] :
    BayesSpace μ ≃ₗᵢ[ℝ] zeroMeanL2 μ where
  toLinearEquiv := bayesClrEquiv μ
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    rfl

@[simp, grind =]
theorem bayesClrIsometry_apply (μ : Measure α) [IsFiniteMeasure μ] (x : BayesSpace μ) :
    bayesClrIsometry μ x = bayesClrEquiv μ x := by rfl

@[simp, grind =]
theorem bayesClrIsometry_symm_apply (μ : Measure α) [IsFiniteMeasure μ] (u : zeroMeanL2 μ) :
    (bayesClrIsometry μ).symm u = (bayesClrEquiv μ).symm u := by rfl

/-- The inner product on `BayesSpace μ` agrees with the `zeroMeanL2 μ` inner product under
`bayesClrIsometry μ`. -/
theorem bayesSpace_inner_eq (μ : Measure α) [IsFiniteMeasure μ] (x y : BayesSpace μ) :
    ⟪x, y⟫_ℝ = ⟪bayesClrIsometry μ x, bayesClrIsometry μ y⟫_ℝ := by rfl

/-- Completeness of `BayesSpace μ` transported from `zeroMeanL2 μ` along `bayesClrIsometry μ`. -/
noncomputable instance instCompleteSpaceBayesSpace (μ : Measure α) [IsFiniteMeasure μ] :
    CompleteSpace (BayesSpace μ) :=
  (bayesClrIsometry μ).toIsometryEquiv.completeSpace

/-- Borel measurable space structure on `BayesSpace μ`. -/
noncomputable instance instMeasurableSpaceBayesSpace (μ : Measure α) [IsFiniteMeasure μ] :
    MeasurableSpace (BayesSpace μ) :=
  borel (BayesSpace μ)

/-- `BayesSpace μ` is a Borel space for its Hilbert norm topology. -/
instance instBorelSpaceBayesSpace (μ : Measure α) [IsFiniteMeasure μ] :
    BorelSpace (BayesSpace μ) :=
  ⟨rfl⟩

/-- Second-countability of `BayesSpace μ` whenever `μ` is separable. -/
instance instSecondCountableTopologyBayesSpace (μ : Measure α) [IsFiniteMeasure μ]
    [MeasureTheory.IsSeparable μ] : SecondCountableTopology (BayesSpace μ) := by
  let _ : Fact (1 ≤ (2 : ENNReal)) := ⟨one_le_two⟩
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact (bayesClrIsometry μ).toHomeomorph.isEmbedding.secondCountableTopology

end BayesSpaceCarrier

/-! ### 3. Double-Integral Inner Product and Interval Specialization -/

section InnerProductFormula

variable {α : Type*} [MeasurableSpace α]

/-- Double-integral characterization of the `L^2_0(μ)` inner product of two `clr` transforms. -/
theorem inner_bayesClr_eq_double_integral (μ : Measure α) [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    ⟪bayesClr μ f, bayesClr μ g⟫_ℝ =
      (2 * μ.real Set.univ)⁻¹ *
        ∫ t, ∫ s, (Real.log (f t) - Real.log (f s)) * (Real.log (g t) - Real.log (g s)) ∂μ ∂μ := by
  by_cases hμ : μ = 0
  · have hz : bayesClr μ f = 0 := Subtype.ext (Lp.ext (by simp [hμ, Filter.EventuallyEq]))
    rw [hz, inner_zero_left]
    simp [hμ]
  · have hpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0))
        (measure_ne_top μ Set.univ)
    set L := μ.real Set.univ
    set u : α → ℝ := fun t ↦ Real.log (f t)
    set v : α → ℝ := fun t ↦ Real.log (g t)
    have hu1 : Integrable u μ := hf.integrable_log
    have hv1 : Integrable v μ := hg.integrable_log
    have huv : Integrable (fun t ↦ u t * v t) μ := hf.2.integrable_mul hg.2
    set Iu := ∫ t, u t ∂μ
    set Iv := ∫ t, v t ∂μ
    set Iuv := ∫ t, u t * v t ∂μ
    have hinner_l2 : ⟪bayesClr μ f, bayesClr μ g⟫_ℝ =
        ∫ t, (u t - L⁻¹ * Iu) * (v t - L⁻¹ * Iv) ∂μ := by
      change ⟪(bayesClr μ f : Lp ℝ 2 μ), (bayesClr μ g : Lp ℝ 2 μ)⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [bayesClr_apply_ae μ hf, bayesClr_apply_ae μ hg] with t hft hgt
      rw [hft, hgt, bayesClrFun_apply, bayesClrFun_apply, RCLike.inner_apply, conj_trivial]
      ring
    have hlhs : ⟪bayesClr μ f, bayesClr μ g⟫_ℝ = Iuv - L⁻¹ * Iu * Iv := by
      rw [hinner_l2]
      have h1 : Integrable (fun t ↦ u t * v t - (L⁻¹ * Iv) * u t) μ :=
        huv.sub (hu1.const_mul _)
      have h2 : Integrable (fun t ↦ (L⁻¹ * Iu) * v t - (L⁻¹ * Iu) * (L⁻¹ * Iv)) μ :=
        (hv1.const_mul _).sub (integrable_const _)
      have hsplit : (fun t ↦ (u t - L⁻¹ * Iu) * (v t - L⁻¹ * Iv)) =
          fun t ↦ (u t * v t - (L⁻¹ * Iv) * u t) -
            ((L⁻¹ * Iu) * v t - (L⁻¹ * Iu) * (L⁻¹ * Iv)) := by ext t; ring
      rw [hsplit, integral_sub h1 h2, integral_sub huv (hu1.const_mul _),
        integral_sub (hv1.const_mul _) (integrable_const _), integral_const_mul,
        integral_const_mul, integral_const, smul_eq_mul]
      change Iuv - L⁻¹ * Iv * Iu - (L⁻¹ * Iu * Iv - L * (L⁻¹ * Iu * (L⁻¹ * Iv))) =
        Iuv - L⁻¹ * Iu * Iv
      field_simp [hpos.ne']
      ring
    have hinner_s : ∀ t : α,
        ∫ s, (u t - u s) * (v t - v s) ∂μ =
          L * (u t * v t) - Iv * u t - Iu * v t + Iuv := fun t ↦ by
      have hs1 : Integrable (fun s ↦ u t * v t - u t * v s) μ :=
        (integrable_const _).sub (hv1.const_mul _)
      have hs2 : Integrable (fun s ↦ v t * u s - u s * v s) μ :=
        (hu1.const_mul _).sub huv
      have hsplit : (fun s ↦ (u t - u s) * (v t - v s)) =
          fun s ↦ (u t * v t - u t * v s) - (v t * u s - u s * v s) := by ext s; ring
      rw [hsplit, integral_sub hs1 hs2, integral_sub (integrable_const _) (hv1.const_mul _),
        integral_sub (hu1.const_mul _) huv, integral_const, smul_eq_mul, integral_const_mul,
        integral_const_mul]
      change L * (u t * v t) - u t * Iv - (v t * Iu - Iuv) =
        L * (u t * v t) - Iv * u t - Iu * v t + Iuv
      ring
    have hdouble :
        ∫ t, ∫ s, (u t - u s) * (v t - v s) ∂μ ∂μ = 2 * (L * Iuv - Iu * Iv) := by
      simp_rw [hinner_s]
      have ht1 : Integrable (fun t ↦ L * (u t * v t) - Iv * u t) μ :=
        (huv.const_mul _).sub (hu1.const_mul _)
      have ht2 : Integrable (fun t ↦ Iu * v t - Iuv) μ :=
        (hv1.const_mul _).sub (integrable_const _)
      have hsplit : (fun t ↦ L * (u t * v t) - Iv * u t - Iu * v t + Iuv) =
          fun t ↦ (L * (u t * v t) - Iv * u t) - (Iu * v t - Iuv) := by ext t; ring
      rw [hsplit, integral_sub ht1 ht2, integral_sub (huv.const_mul _) (hu1.const_mul _),
        integral_sub (hv1.const_mul _) (integrable_const _), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      change L * Iuv - Iv * Iu - (Iu * Iv - L * Iuv) = 2 * (L * Iuv - Iu * Iv)
      ring
    rw [hlhs, hdouble]
    field_simp [hpos.ne']

/-- **Bayes inner product formula** (`\label{eq-innerpdt}`, `index.tex:1922-1925`):
`\langle f, g \rangle_{B^2} = (2 \mu(\Omega))^{-1} \iint (\log f(t) - \log f(s))`
`(\log g(t) - \log g(s))\, d\mu(t)\, d\mu(s)`. -/
theorem bayesInner_eq_double_integral (μ : Measure α) [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : HasSquareLogIntegrable μ f) (hg : HasSquareLogIntegrable μ g) :
    ⟪BayesSpace.mk f hf, BayesSpace.mk g hg⟫_ℝ =
      (2 * μ.real Set.univ)⁻¹ *
        ∫ t, ∫ s, (Real.log (f t) - Real.log (f s)) * (Real.log (g t) - Real.log (g s)) ∂μ ∂μ := by
  rw [bayesSpace_inner_eq, bayesClrIsometry_apply, bayesClrEquiv_mk,
    bayesClrIsometry_apply, bayesClrEquiv_mk]
  exact inner_bayesClr_eq_double_integral μ hf hg

end InnerProductFormula

section LebesgueInterval

/-- Lebesgue measure restricted to the open interval `(a, b) ⊆ ℝ`. -/
noncomputable def lebesgueIoo (a b : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo a b)

theorem lebesgueIoo_def (a b : ℝ) :
    lebesgueIoo a b = volume.restrict (Set.Ioo a b) := (rfl)

/-- Lebesgue measure restricted to `(a, b)` is finite for all `a b : ℝ`. -/
instance instIsFiniteMeasureLebesgueIoo (a b : ℝ) : IsFiniteMeasure (lebesgueIoo a b) :=
  ⟨by simp [lebesgueIoo_def, Real.volume_Ioo]⟩

/-- Lebesgue measure restricted to `(a, b)` is nonzero whenever `a < b`. -/
theorem neZero_lebesgueIoo {a b : ℝ} (hab : a < b) : NeZero (lebesgueIoo a b) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 := congrArg (fun m : Measure ℝ ↦ m Set.univ) h
  simp only [lebesgueIoo_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- Total mass of `lebesgueIoo a b` equals `b - a` when `a ≤ b`. -/
theorem lebesgueIoo_real_univ {a b : ℝ} (hab : a ≤ b) :
    (lebesgueIoo a b).real Set.univ = b - a := by
  rw [lebesgueIoo_def, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Specialization of `bayesClrFun` to `(a, b)` with Lebesgue measure. -/
theorem bayesClrFun_lebesgueIoo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (t : ℝ) :
    bayesClrFun (lebesgueIoo a b) f t =
      Real.log (f t) - (b - a)⁻¹ * ∫ s in Set.Ioo a b, Real.log (f s) := by
  rw [bayesClrFun_apply, lebesgueIoo_real_univ hab, lebesgueIoo_def]

/-- Specialization of `\label{eq-innerpdt}` to `(a, b)` with Lebesgue measure. -/
theorem bayesInner_lebesgueIoo_eq_double_integral {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : HasSquareLogIntegrable (lebesgueIoo a b) f)
    (hg : HasSquareLogIntegrable (lebesgueIoo a b) g) :
    ⟪BayesSpace.mk f hf, BayesSpace.mk g hg⟫_ℝ =
      (2 * (b - a))⁻¹ *
        ∫ t in Set.Ioo a b, ∫ s in Set.Ioo a b,
          (Real.log (f t) - Real.log (f s)) * (Real.log (g t) - Real.log (g s)) := by
  rw [bayesInner_eq_double_integral (lebesgueIoo a b) hf hg, lebesgueIoo_real_univ hab,
    lebesgueIoo_def]

/-- The uniform density `(b - a)⁻¹` on `(a, b)` is a Bayes density for `lebesgueIoo a b` when
`a < b`. -/
theorem isBayesDensity_uniform_lebesgueIoo {a b : ℝ} (hab : a < b) :
    IsBayesDensity (lebesgueIoo a b) (fun _ ↦ (b - a)⁻¹) := by
  refine ⟨⟨Filter.Eventually.of_forall fun _ ↦ inv_pos.mpr (sub_pos.mpr hab), memLp_const _⟩, ?_⟩
  rw [integral_const, smul_eq_mul, lebesgueIoo_real_univ hab.le,
    mul_inv_cancel₀ (sub_pos.mpr hab).ne']

end LebesgueInterval

/-! ### 4. Expectation and Centered Covariance in `BayesSpace` -/

section ExpectationAndCovariance

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- **Bayes expectation** `\mathbb{E}^{B^2}[F] = \mathrm{clr}^{-1}(\mathbb{E}[\mathrm{clr}\, F])`
for a random element `F : Ω → BayesSpace μ` (`\label{eq-covw2}`, line (1)). -/
noncomputable def bayesExpectation {μ : Measure α} [IsFiniteMeasure μ]
    (P : Measure Ω) (F : Ω → BayesSpace μ) : BayesSpace μ :=
  (bayesClrEquiv μ).symm (∫ ω, bayesClrEquiv μ (F ω) ∂P)

theorem bayesExpectation_def {μ : Measure α} [IsFiniteMeasure μ]
    (P : Measure Ω) (F : Ω → BayesSpace μ) :
    bayesExpectation P F = (bayesClrEquiv μ).symm (∫ ω, bayesClrEquiv μ (F ω) ∂P) := (rfl)

@[simp, grind =]
theorem bayesClrEquiv_bayesExpectation {μ : Measure α} [IsFiniteMeasure μ]
    (P : Measure Ω) (F : Ω → BayesSpace μ) :
    bayesClrEquiv μ (bayesExpectation P F) = ∫ ω, bayesClrEquiv μ (F ω) ∂P :=
  (bayesClrEquiv μ).apply_symm_apply _

/-- Integrability of `bayesClrIsometry μ ∘ F` is equivalent to integrability of `F`. -/
theorem integrable_bayesClr_iff {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} {F : Ω → BayesSpace μ} :
    Integrable (fun ω ↦ bayesClrIsometry μ (F ω)) P ↔ Integrable F P := by
  let L : BayesSpace μ →L[ℝ] zeroMeanL2 μ :=
    (bayesClrIsometry μ).toLinearIsometry.toContinuousLinearMap
  let R : zeroMeanL2 μ →L[ℝ] BayesSpace μ :=
    (bayesClrIsometry μ).symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨fun h ↦ ?_, fun h ↦ L.integrable_comp h⟩
  exact (R.integrable_comp h).congr (Filter.Eventually.of_forall fun ω ↦
    (bayesClrIsometry μ).symm_apply_apply (F ω))

/-- `MemLp` of `bayesClrIsometry μ ∘ F` is equivalent to `MemLp` of `F`. -/
theorem memLp_bayesClr_iff {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} {q : ENNReal} {F : Ω → BayesSpace μ} :
    MemLp (fun ω ↦ bayesClrIsometry μ (F ω)) q P ↔ MemLp F q P := by
  let L : BayesSpace μ →L[ℝ] zeroMeanL2 μ :=
    (bayesClrIsometry μ).toLinearIsometry.toContinuousLinearMap
  let R : zeroMeanL2 μ →L[ℝ] BayesSpace μ :=
    (bayesClrIsometry μ).symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨fun h ↦ ?_, fun h ↦ L.comp_memLp' h⟩
  exact (R.comp_memLp' h).ae_eq (Filter.Eventually.of_forall fun ω ↦
    (bayesClrIsometry μ).symm_apply_apply (F ω))

/-- For any `P`-integrable `F : Ω → BayesSpace μ`, `bayesExpectation P F` coincides with the
Bochner integral `∫ ω, F ω ∂P`. -/
theorem bayesExpectation_eq_integral {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} {F : Ω → BayesSpace μ} (hF : Integrable F P) :
    bayesExpectation P F = ∫ ω, F ω ∂P := by
  let L : BayesSpace μ →L[ℝ] zeroMeanL2 μ :=
    (bayesClrIsometry μ).toLinearIsometry.toContinuousLinearMap
  have hcomm : ∫ ω, L (F ω) ∂P = L (∫ ω, F ω ∂P) := L.integral_comp_comm hF
  rw [bayesExpectation_def]
  change (bayesClrEquiv μ).symm (∫ ω, L (F ω) ∂P) = ∫ ω, F ω ∂P
  rw [hcomm]
  exact (bayesClrEquiv μ).symm_apply_apply _

/-- The **Bayes covariance operator** `\mathrm{Cov}^{B^2}[F]` on `BayesSpace μ`. -/
noncomputable def bayesCovOp {μ : Measure α} [IsFiniteMeasure μ]
    (P : Measure Ω) (F : Ω → BayesSpace μ) : BayesSpace μ →L[ℝ] BayesSpace μ :=
  covOp P F

theorem bayesCovOp_def {μ : Measure α} [IsFiniteMeasure μ]
    (P : Measure Ω) (F : Ω → BayesSpace μ) :
    bayesCovOp P F = covOp P F := (rfl)

/-- Centered Bochner-integral identity for the covariance operator in `BayesSpace μ`
(`\label{eq-covw2}`, line (2)). -/
theorem covOp_bayesSpace_apply {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → BayesSpace μ}
    (hF : MemLp F 2 P) (g : BayesSpace μ) :
    covOp P F g = ∫ ω, ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ • (F ω - ∫ t, F t ∂P) ∂P := by
  have hm : AEMeasurable F P := hF.aestronglyMeasurable.aemeasurable
  have hid_aesm : AEStronglyMeasurable (id : BayesSpace μ → BayesSpace μ) (P.map F) :=
    hF.aestronglyMeasurable.aestronglyMeasurable_id_map
  have hmap_lp : MemLp id 2 (P.map F) := (memLp_map_measure_iff hid_aesm hm).2 hF
  have hmean : (P.map F)[id] = ∫ t, F t ∂P := integral_map hm hid_aesm
  rw [covOp_def, centeredCovarianceOperator_apply hmap_lp g, hmean]
  have hcont : Continuous (fun z : BayesSpace μ ↦ ⟪z - ∫ t, F t ∂P, g⟫_ℝ • (z - ∫ t, F t ∂P)) :=
    by fun_prop
  exact integral_map hm (hcont.comp_aestronglyMeasurable hid_aesm)

/-- Centered Bochner-integral identity in `zeroMeanL2 μ` for `bayesClrIsometry μ (covOp P F g)`. -/
theorem bayesClr_covOp_apply {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → BayesSpace μ}
    (hF : MemLp F 2 P) (g : BayesSpace μ) :
    bayesClrIsometry μ (covOp P F g) =
      ∫ ω, ⟪bayesClrIsometry μ (F ω) - ∫ t, bayesClrIsometry μ (F t) ∂P,
        bayesClrIsometry μ g⟫_ℝ •
        (bayesClrIsometry μ (F ω) - ∫ t, bayesClrIsometry μ (F t) ∂P) ∂P := by
  let L : BayesSpace μ →L[ℝ] zeroMeanL2 μ :=
    (bayesClrIsometry μ).toLinearIsometry.toContinuousLinearMap
  have hsub : MemLp (fun ω ↦ F ω - ∫ t, F t ∂P) 2 P := hF.sub (memLp_const _)
  have hint : Integrable (fun ω ↦ ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ • (F ω - ∫ t, F t ∂P)) P := by
    change Integrable ((fun ω ↦ ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ) • (fun ω ↦ F ω - ∫ t, F t ∂P)) P
    exact memLp_one_iff_integrable.1
      ((hsub.inner_const (𝕜 := ℝ) g).smul (r := (1 : ENNReal)) hsub)
  have hcomm_mean : bayesClrEquiv μ (∫ t, F t ∂P) = ∫ t, bayesClrEquiv μ (F t) ∂P :=
    (L.integral_comp_comm (hF.integrable one_le_two)).symm
  rw [covOp_bayesSpace_apply hF g]
  change L (∫ ω, ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ • (F ω - ∫ t, F t ∂P) ∂P) = _
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change L (⟪F ω - ∫ t, F t ∂P, g⟫_ℝ • (F ω - ∫ t, F t ∂P)) = _
  rw [map_smul, map_sub, ← (bayesClrIsometry μ).inner_map_map (F ω - ∫ t, F t ∂P) g]
  simp only [bayesClrIsometry_apply, L, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [map_sub, hcomm_mean]

/-- Commutation of the centered covariance operator with the `clr` isometry:
`\mathrm{clr}(\mathrm{Cov}^{B^2}[F] g) = \mathrm{Cov}[\mathrm{clr}\, F](\mathrm{clr}\, g)`. -/
theorem bayesCovOp_eq_covOp_clr (μ : Measure α) [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → BayesSpace μ}
    (hF : MemLp F 2 P) (g : BayesSpace μ) :
    let _ : MeasurableSpace (zeroMeanL2 μ) := borel (zeroMeanL2 μ)
    let _ : BorelSpace (zeroMeanL2 μ) := ⟨rfl⟩
    bayesClrIsometry μ (covOp P F g) =
      covOp P (fun ω ↦ bayesClrIsometry μ (F ω)) (bayesClrIsometry μ g) := by
  intro _ _
  have hLF : MemLp (fun ω ↦ bayesClrIsometry μ (F ω)) 2 P :=
    (memLp_bayesClr_iff).mpr hF
  have hm : AEMeasurable (fun ω ↦ bayesClrIsometry μ (F ω)) P :=
    hLF.aestronglyMeasurable.aemeasurable
  have hid_aesm : AEStronglyMeasurable (id : zeroMeanL2 μ → zeroMeanL2 μ)
      (P.map (fun ω ↦ bayesClrIsometry μ (F ω))) :=
    hLF.aestronglyMeasurable.aestronglyMeasurable_id_map
  have hmap_lp : MemLp id 2 (P.map (fun ω ↦ bayesClrIsometry μ (F ω))) :=
    (memLp_map_measure_iff hid_aesm hm).2 hLF
  have hmean : (P.map (fun ω ↦ bayesClrIsometry μ (F ω)))[id] =
      ∫ t, bayesClrIsometry μ (F t) ∂P :=
    integral_map hm hid_aesm
  have hcont : Continuous (fun z : zeroMeanL2 μ ↦
      ⟪z - ∫ t, bayesClrIsometry μ (F t) ∂P, bayesClrIsometry μ g⟫_ℝ •
        (z - ∫ t, bayesClrIsometry μ (F t) ∂P)) := by fun_prop
  rw [bayesClr_covOp_apply hF g, covOp_def,
    centeredCovarianceOperator_apply hmap_lp (bayesClrIsometry μ g), hmean]
  exact (integral_map hm (hcont.comp_aestronglyMeasurable hid_aesm)).symm

/-- `bayesCovOp` expressed in terms of `bayesExpectation` (`\label{eq-covw2}`, lines (1)-(2)):
`\mathrm{Cov}^{B^2}[F] g = \mathbb{E}^{B^2}[\langle F \ominus \mathbb{E}^{B^2}[F], g`
`\rangle_{B^2} \odot (F \ominus \mathbb{E}^{B^2}[F])]`. -/
theorem bayesCovOp_apply_eq_bayesExpectation {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → BayesSpace μ}
    (hF : MemLp F 2 P) (g : BayesSpace μ) :
    bayesCovOp P F g =
      bayesExpectation P (fun ω ↦
        ⟪F ω - bayesExpectation P F, g⟫_ℝ • (F ω - bayesExpectation P F)) := by
  have hintF : Integrable F P := hF.integrable one_le_two
  have hsub : MemLp (fun ω ↦ F ω - ∫ t, F t ∂P) 2 P := hF.sub (memLp_const _)
  have hint : Integrable (fun ω ↦ ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ • (F ω - ∫ t, F t ∂P)) P := by
    change Integrable ((fun ω ↦ ⟪F ω - ∫ t, F t ∂P, g⟫_ℝ) • (fun ω ↦ F ω - ∫ t, F t ∂P)) P
    exact memLp_one_iff_integrable.1
      ((hsub.inner_const (𝕜 := ℝ) g).smul (r := (1 : ENNReal)) hsub)
  rw [bayesExpectation_eq_integral hintF, bayesExpectation_eq_integral hint,
    bayesCovOp_def, covOp_bayesSpace_apply hF g]

/-- For any separable finite measure `μ` (in particular `lebesgueIoo a b`), `bayesCovOp P` is an
affine equivariant scatter operator on any subset of `L^2(P, BayesSpace μ)`. -/
theorem bayesCovOp_isScatterOperator {μ : Measure α} [IsFiniteMeasure μ]
    [MeasureTheory.IsSeparable μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Eset : Set (Ω → BayesSpace μ)} (hSub : ∀ F ∈ Eset, MemLp F 2 P) :
    IsScatterOperator P Eset (bayesCovOp P) :=
  covOp_isScatterOperator hSub

end ExpectationAndCovariance

end Papers.arxiv_2505_19403
