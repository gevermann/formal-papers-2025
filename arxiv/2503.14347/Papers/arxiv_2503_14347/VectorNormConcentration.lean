module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Sam Power, Yongxin Chen, "A New
   Proof of Sub-Gaussian Norm Concentration Inequality", arXiv:2503.14347,
   https://arxiv.org/abs/2503.14347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2503_14347.SphericalLowerBound

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sub-Gaussian Vector Norm Concentration via Averaged Moment Generating Function

This module formalizes the Averaged Moment Generating Function (AMGF)
$\Phi_X(\lambda) = \mathbb{E}_X[\Phi_n(\lambda X)]$ of a sub-Gaussian random vector
$X \in \mathbb{R}^n$, proves the Fubini upper bound $\Phi_X(\lambda) \le e^{\lambda^2\sigma^2/2}$,
combines it with Lemma 2.1 to bound $\mathbb{E}_X[e^{t\|X\|}]$, and proves Theorems 1, 2, and 3
of `arXiv:2503.14347` together with the constant comparison against $\varepsilon$-net bounds.

## Main declarations

- `Papers.arxiv_2503_14347.IsSphereSubgaussianVec`: sub-Gaussian random vector on
  $\mathbb{R}^n$ with variance proxy $\sigma^2 > 0$.
- `Papers.arxiv_2503_14347.isSphereSubgaussianVec_iff_isSubgaussianVec`: equivalence with
  `ProbabilityTheory.IsSubgaussianVec` for $n \ge 1$.
- `Papers.arxiv_2503_14347.vectorAMGF`: the vector AMGF $\Phi_X(\lambda)$.
- `Papers.arxiv_2503_14347.vectorAMGF_le`: Fubini MGF upper bound
  $\Phi_X(\lambda) \le \exp(\lambda^2 \sigma^2 / 2)$.
- `Papers.arxiv_2503_14347.amgf_vector_norm_concentration`: Theorem 2, parameterized AMGF
  norm concentration inequality.
- `Papers.arxiv_2503_14347.vector_norm_concentration_exists_const`: Theorem 1, existence of
  dimension-free constants $C_1, C_2$.
- `Papers.arxiv_2503_14347.amgf_const_lt_eps_net_const`: strict improvement of the AMGF
  dimension constant $C_1$ over the $\varepsilon$-net constant.
- `Papers.arxiv_2503_14347.variational_vector_norm_concentration`: Theorem 3,
  $\mathbb{P}(\|X\| \le \sigma(\sqrt{n} + \sqrt{2\log(1/\delta)})) \ge 1 - \delta$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14347`, Sections 1–2):
- Definition 1 (`main.tex:21-31`): `IsSphereSubgaussianVec`,
  `isSphereSubgaussianVec_iff_isSubgaussianVec`.
- `\label{thm: original norm concen}`: `vector_norm_concentration_exists_const`,
  `vector_norm_concentration_dim_one`.
- `\label{def: amgf}`: `vectorAMGF`.
- `\label{eq:AMGFbound}`: `vectorAMGF_le`.
- `\label{thm: norm concentration}`: `amgf_vector_norm_concentration`.
- Constant comparison (`main.tex:178-183`): `amgf_const_lt_eps_net_const`.
- `\label{thm3}`: `variational_vector_norm_concentration`.

## Formalization Notes

None.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2503_14347

public section

/-! ### 1. Sub-Gaussian Random Vectors and Averaged Moment Generating Function -/

section VectorAMGF

/-- **Definition 1 (`main.tex:26-30`)**: A random vector $X \in \mathbb{R}^n$ is sub-Gaussian with
variance proxy $\sigma^2 > 0$ if $\sigma > 0$ and $\langle \ell, X \rangle$ has sub-Gaussian MGF
with parameter $\sigma^2$ for every unit vector $\ell \in \mathcal{S}^{n-1}$. -/
def IsSphereSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 < σ ∧ ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    HasSubgaussianMGF (fun ω ↦ inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))
      (Real.toNNReal (σ ^ 2)) P

/-- Definitional unfolding for `IsSphereSubgaussianVec`. -/
lemma isSphereSubgaussianVec_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (P : Measure Ω) :
    IsSphereSubgaussianVec X σ P =
      (0 < σ ∧ ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        HasSubgaussianMGF (fun ω ↦ inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))
          (Real.toNNReal (σ ^ 2)) P) := by rfl

/-- For every $n \in \mathbb{N}$ on a probability space, the sphere-projection definition
`IsSphereSubgaussianVec` is equivalent to `ProbabilityTheory.IsSubgaussianVec`. -/
theorem isSphereSubgaussianVec_iff_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsSphereSubgaussianVec X σ P ↔
      0 < σ ∧ IsSubgaussianVec X (Real.toNNReal (σ ^ 2)) P := by
  rw [isSphereSubgaussianVec_def, isSubgaussianVec_iff_forall_norm_le_one]
  refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ ?_, fun h ℓ ↦ h ℓ.1 (by simp)⟩
  by_cases hu0 : u = 0
  · subst hu0
    simp only [inner_zero_left]
    exact (HasSubgaussianMGF.zero (μ := P)).mono zero_le
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
          Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']⟩
    have hℓ := h ℓ
    have hu_eq : (fun ω ↦ inner ℝ u (X ω)) =
        fun ω ↦ ‖u‖ * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω) := by
      ext ω
      simp only [ℓ, real_inner_smul_left]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hu_eq]
    have h1 : ‖u‖ ≤ 1 := by simpa using hu
    have h2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hint := hℓ.integrable_exp_mul (t * ‖u‖)
      simpa only [mul_assoc] using hint
    · have hmgf := hℓ.mgf_le (t * ‖u‖)
      have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 :=
        Real.coe_toNNReal _ (sq_nonneg σ)
      rw [mgf, hc] at hmgf
      rw [mgf, hc]
      calc ∫ ω, Real.exp (t * (‖u‖ * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))) ∂P
        _ = ∫ ω, Real.exp (t * ‖u‖ * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω)) ∂P := by
            simp only [mul_assoc]
        _ ≤ Real.exp (σ ^ 2 * (t * ‖u‖) ^ 2 / 2) := hmgf
        _ ≤ Real.exp (σ ^ 2 * t ^ 2 / 2) := by
            apply Real.exp_le_exp.mpr
            have hsq : (t * ‖u‖) ^ 2 ≤ t ^ 2 := by
              calc (t * ‖u‖) ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by ring
                _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
                _ = t ^ 2 := mul_one _
            have hmul : σ ^ 2 * (t * ‖u‖) ^ 2 ≤ σ ^ 2 * t ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (sq_nonneg σ)
            linarith

/-- **Definition 2**: The Averaged Moment Generating Function
$\Phi_X(\lambda) = \mathbb{E}_X[\Phi_n(\lambda X)]$ of a random vector $X \in \mathbb{R}^n$. -/
noncomputable def vectorAMGF {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) (lam : ℝ) : ℝ :=
  ∫ ω, sphericalEnergy n (lam • X ω) ∂P

/-- Definitional unfolding for `vectorAMGF`. -/
lemma vectorAMGF_def {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) (lam : ℝ) :
    vectorAMGF n X P lam = ∫ ω, sphericalEnergy n (lam • X ω) ∂P := by rfl

private lemma integrable_exp_lam_inner_prod {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X) (lam : ℝ) :
    Integrable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (lam * inner ℝ (p.2 : EuclideanSpace ℝ (Fin n)) (X p.1)))
      (P.prod (sphereUniformMeasure n)) := by
  have hcont : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      EuclideanSpace ℝ (Fin n) ↦ Real.exp (lam * inner ℝ (p.1 : EuclideanSpace ℝ (Fin n)) p.2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)))
  have hmeas : Measurable (fun p : Ω × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (lam * inner ℝ (p.2 : EuclideanSpace ℝ (Fin n)) (X p.1))) :=
    hcont.measurable.comp (measurable_snd.prodMk (hXm.comp measurable_fst))
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun ℓ ↦ (hX.2 ℓ).integrable_exp_mul lam, ?_⟩
  have hbound : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖∫ ω, ‖Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))‖ ∂P‖ ≤
        Real.exp (lam ^ 2 * σ ^ 2 / 2) := fun ℓ ↦ by
    have hnonneg : 0 ≤ ∫ ω, ‖Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmgf := (hX.2 ℓ).mgf_le lam
    have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    rw [mgf, hc] at hmgf
    convert hmgf using 2
    ring
  have hint_const : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (lam ^ 2 * σ ^ 2 / 2)) (sphereUniformMeasure n) := integrable_const _
  refine hint_const.mono' ?_ (Filter.Eventually.of_forall hbound)
  exact (hmeas.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable

/-- **Fubini AMGF upper bound (`\eqref{eq:AMGFbound}`)**: For a sub-Gaussian random vector
$X \in \mathbb{R}^n$ ($n \ge 1$) with variance proxy $\sigma^2 > 0$,
$\Phi_X(\lambda) \le \exp(\lambda^2 \sigma^2 / 2)$ for all $\lambda \in \mathbb{R}$. -/
theorem vectorAMGF_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X) (lam : ℝ) :
    vectorAMGF n X P lam ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
  have hint := integrable_exp_lam_inner_prod hX hXm lam
  have hswap : vectorAMGF n X P lam =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ ω, Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω)) ∂P)
          ∂sphereUniformMeasure n := by
    rw [vectorAMGF_def]
    have hrewrite : (fun ω ↦ sphericalEnergy n (lam • X ω)) =
        fun ω ↦ ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω))
            ∂sphereUniformMeasure n := by
      ext ω
      rw [sphericalEnergy_def]
      congr 1 with ℓ
      rw [real_inner_smul_right]
    rw [hrewrite, integral_integral_swap hint]
  rw [hswap]
  have hpt : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ ω, Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω)) ∂P) ≤
        Real.exp (lam ^ 2 * σ ^ 2 / 2) := fun ℓ ↦ by
    have hmgf := (hX.2 ℓ).mgf_le lam
    have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    rw [mgf, hc] at hmgf
    convert hmgf using 2
    ring
  have hint_outer : Integrable
      (fun ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫ ω, Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω)) ∂P)
      (sphereUniformMeasure n) := hint.integral_prod_right
  calc ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ ω, Real.exp (lam * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (X ω)) ∂P)
          ∂sphereUniformMeasure n
    _ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (lam ^ 2 * σ ^ 2 / 2) ∂sphereUniformMeasure n :=
        integral_mono hint_outer (integrable_const _) hpt
    _ = Real.exp (lam ^ 2 * σ ^ 2 / 2) := by simp

/-- Integrability of $\Phi_n(\lambda X)$ under $P$. -/
theorem integrable_sphericalEnergy_comp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X) (lam : ℝ) :
    Integrable (fun ω ↦ sphericalEnergy n (lam • X ω)) P :=
  (integrable_exp_lam_inner_prod hX hXm lam).integral_prod_left.congr
    (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [sphericalEnergy_def]
      congr 1 with ℓ
      rw [real_inner_smul_right])

/-- Exponential norm MGF bound (`\eqref{eq: bound E(exp|X|)}`): for $t \ge 0$ and
$\varepsilon \in (0, 1)$,
$\mathbb{E}_X[e^{t \|X\|}] \le (1 - \varepsilon^2)^{-n/2}
\exp\left(\frac{\sigma^2 t^2}{2\varepsilon^2}\right)$. -/
theorem mgf_norm_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {t ε : ℝ} (ht : 0 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) P ∧
      ∫ ω, Real.exp (t * ‖X ω‖) ∂P ≤
        (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) * Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hc_pos : 0 < (1 - ε ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos h1m2 _
  let lam : ℝ := t / ε
  have hlam_nonneg : 0 ≤ lam := div_nonneg ht hε0.le
  have h_eq_fn : (fun ω ↦ Real.exp (t * ‖X ω‖)) =
      fun ω ↦ Real.exp (ε * ‖lam • X ω‖) := by
    ext ω
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hlam_nonneg]
    dsimp [lam]
    field_simp [hε0.ne']
  have hdom : ∀ ω : Ω,
      ‖Real.exp (t * ‖X ω‖)‖ ≤
        ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ * sphericalEnergy n (lam • X ω) := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, congrFun h_eq_fn ω]
    have hlb := sphericalEnergy_ge n (X ω) lam hε0 hε1
    calc Real.exp (ε * ‖lam • X ω‖)
      _ = ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ *
            ((1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε * ‖lam • X ω‖)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ * sphericalEnergy n (lam • X ω) :=
          mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hc_pos.le)
  have hmeas : Measurable (fun ω ↦ Real.exp (t * ‖X ω‖)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).measurable.comp hXm
  have hint : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) P :=
    ((integrable_sphericalEnergy_comp hX hXm lam).const_mul _).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  refine ⟨hint, ?_⟩
  have h_int_le : ∫ ω, Real.exp (t * ‖X ω‖) ∂P ≤
      ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ * vectorAMGF n X P lam := by
    rw [vectorAMGF_def, ← integral_const_mul]
    refine integral_mono hint ((integrable_sphericalEnergy_comp hX hXm lam).const_mul _) fun ω ↦ ?_
    have := hdom ω
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have hamgf_ub := vectorAMGF_le hX hXm lam
  have hinv_rpow : ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ = (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) :=
    (Real.rpow_neg h1m2.le ((n : ℝ) / 2)).symm
  have hexp_eq : Real.exp (lam ^ 2 * σ ^ 2 / 2) = Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := by
    congr 1
    dsimp [lam]
    field_simp [hε0.ne']
  calc ∫ ω, Real.exp (t * ‖X ω‖) ∂P
    _ ≤ ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ * vectorAMGF n X P lam := h_int_le
    _ ≤ ((1 - ε ^ 2) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (lam ^ 2 * σ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hamgf_ub (inv_nonneg.mpr hc_pos.le)
    _ = (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) * Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := by
        rw [hinv_rpow, hexp_eq]

end VectorAMGF

/-! ### 2. Theorems 1, 2, and 3: Sub-Gaussian Vector Norm Concentration -/

section VectorConcentration

/-- Tail probability helper via Markov's inequality on $\exp(t \|X\|)$. -/
theorem probReal_norm_gt_le_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    {t r B : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖)) P)
    (hmgf : ∫ ω, Real.exp (t * ‖X ω‖) ∂P ≤ B) :
    P.real {ω | r < ‖X ω‖} ≤ B * Real.exp (-t * r) := by
  have hsub : {ω | r < ‖X ω‖} ⊆ {ω | Real.exp (t * r) ≤ Real.exp (t * ‖X ω‖)} := by
    intro ω (hω : r < ‖X ω‖)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (t * r))
  have hmeas_le : P.real {ω | r < ‖X ω‖} ≤ P.real {ω | Real.exp (t * r) ≤ Real.exp (t * ‖X ω‖)} :=
    measureReal_mono hsub
  have hexp_pos : 0 < Real.exp (t * r) := Real.exp_pos _
  calc P.real {ω | r < ‖X ω‖}
    _ ≤ P.real {ω | Real.exp (t * r) ≤ Real.exp (t * ‖X ω‖)} := hmeas_le
    _ = (Real.exp (t * r))⁻¹ * (Real.exp (t * r) *
          P.real {ω | Real.exp (t * r) ≤ Real.exp (t * ‖X ω‖)}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
    _ ≤ (Real.exp (t * r))⁻¹ * ∫ ω, Real.exp (t * ‖X ω‖) ∂P :=
        mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hexp_pos.le)
    _ ≤ (Real.exp (t * r))⁻¹ * B :=
        mul_le_mul_of_nonneg_left hmgf (inv_nonneg.mpr hexp_pos.le)
    _ = B * Real.exp (-t * r) := by
        rw [← Real.exp_neg, mul_comm, show -(t * r) = -t * r by ring]

private theorem amgf_vector_norm_concentration_pos {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) [NeZero n]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt
      (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ))} := by
  have hσ : 0 < σ := hX.1
  let r : ℝ := σ * Real.sqrt
    (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ))
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog1 : 0 < Real.log (1 / (1 - ε ^ 2)) :=
    Real.log_pos ((one_lt_div h1m2).mpr (by nlinarith))
  have hlogδ : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hrad_pos : 0 < Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ) := by
    have h1 : 0 ≤ Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n := by positivity
    have h2 : 0 < 2 / ε ^ 2 * Real.log (1 / δ) := by positivity
    linarith
  have hr_pos : 0 < r := mul_pos hσ (Real.sqrt_pos.mpr hrad_pos)
  let t : ℝ := ε ^ 2 * r / σ ^ 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  obtain ⟨hint, hmgf⟩ := mgf_norm_le hX hXm ht_pos.le hε0 hε1
  have htail := probReal_norm_gt_le_of_mgf_bound (r := r) ht_pos hint hmgf
  have hexp_opt : σ ^ 2 * t ^ 2 / (2 * ε ^ 2) + -t * r = -(ε ^ 2 * r ^ 2 / (2 * σ ^ 2)) := by
    dsimp [t]
    field_simp [hσ.ne', hε0.ne']
    ring
  have hr_sq : r ^ 2 = σ ^ 2 *
      (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ)) := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  have hbound_δ : (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) *
      Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) * Real.exp (-t * r) = δ := by
    rw [mul_assoc, ← Real.exp_add, hexp_opt, hr_sq]
    have harg : -(ε ^ 2 * (σ ^ 2 * (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n +
        2 / ε ^ 2 * Real.log (1 / δ))) / (2 * σ ^ 2)) =
        ((n : ℝ) / 2) * Real.log (1 - ε ^ 2) + Real.log δ := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      field_simp [hσ.ne', hε0.ne']
      ring
    have hrpow2 : Real.exp (((n : ℝ) / 2) * Real.log (1 - ε ^ 2)) =
        (1 - ε ^ 2) ^ ((n : ℝ) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos h1m2]
    rw [harg, Real.exp_add, Real.exp_log hδ0, hrpow2, ← mul_assoc, ← Real.rpow_add h1m2]
    norm_num
  have hcompl : 1 - P.real {ω | ‖X ω‖ ≤ r} = P.real {ω | r < ‖X ω‖} := by
    have hset : {ω | r < ‖X ω‖} = {ω | ‖X ω‖ ≤ r}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl (s := {ω | ‖X ω‖ ≤ r})
      (measurableSet_le (continuous_norm.measurable.comp hXm) measurable_const) (μ := P)
    rw [probReal_univ] at hsum
    rw [hset]
    linarith
  linarith

/-- **Theorem 2**: Let $X \in \mathbb{R}^n$ be a sub-Gaussian
random vector with variance proxy $\sigma^2 > 0$. Then for any $\delta \in (0, 1)$ and
$\varepsilon \in (0, 1)$,
$$\mathbb{P}\left(\|X\| \le \sigma \sqrt{\frac{\log\frac{1}{1-\varepsilon^2}}{\varepsilon^2} n +
\frac{2}{\varepsilon^2}\log\frac{1}{\delta}}\right) \ge 1 - \delta.$$ -/
theorem amgf_vector_norm_concentration {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt
      (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ))} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {ω | ‖X ω‖ ≤ σ * Real.sqrt
        (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * (0 : ℕ) + 2 / ε ^ 2 * Real.log (1 / δ))} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Subsingleton.elim (X ω) 0, norm_zero]
      exact mul_nonneg hX.1.le (Real.sqrt_nonneg _)
    rw [huniv, probReal_univ]
    linarith
  · exact @amgf_vector_norm_concentration_pos Ω _ n ⟨hn_pos.ne'⟩ X σ P _ hX hXm δ ε
      hδ0 hδ1 hε0 hε1

/-- Theorem 2 stated directly on the canonical `ProbabilityTheory.IsSubgaussianVec` carrier. -/
theorem amgf_vector_norm_concentration_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : 0 < σ) (hX : IsSubgaussianVec X (Real.toNNReal (σ ^ 2)) P) (hXm : Measurable X)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt
      (Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 * n + 2 / ε ^ 2 * Real.log (1 / δ))} :=
  amgf_vector_norm_concentration n
    (isSphereSubgaussianVec_iff_isSubgaussianVec.mpr ⟨hσ, hX⟩) hXm hδ0 hδ1 hε0 hε1

/-- **Theorem 1**: For any sub-Gaussian vector
$X \in \mathbb{R}^n$ with variance proxy $\sigma^2 > 0$, there exist universal positive constants
$C_1, C_2 > 0$ such that for every $\delta \in (0, 1)$,
$\mathbb{P}\left(\|X\| \le \sigma \sqrt{C_1 n + C_2 \log \frac{1}{\delta}}\right)
\ge 1 - \delta$. -/
theorem vector_norm_concentration_exists_const {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt (C₁ * n + C₂ * Real.log (1 / δ))} := by
  refine ⟨Real.log (1 / (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ) ^ 2, 2 / (1 / 2 : ℝ) ^ 2,
    ?_, by norm_num, fun δ hδ ↦
      amgf_vector_norm_concentration n hX hXm hδ.1 hδ.2 (by norm_num) (by norm_num)⟩
  have hlog : 0 < Real.log (1 / (1 - (1 / 2 : ℝ) ^ 2)) := Real.log_pos (by norm_num)
  positivity

/-- One-dimensional sub-Gaussian norm bound (`main.tex:44-48`): for $n = 1$ and $\delta \in (0, 1)$,
$\mathbb{P}(\|X\| \le \sigma \sqrt{2 \log 2 + 2 \log(1/\delta)}) \ge 1 - \delta$. -/
theorem vector_norm_concentration_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → EuclideanSpace ℝ (Fin 1)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * Real.sqrt
      (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))} := by
  have hσ : 0 < σ := hX.1
  let r : ℝ := σ * Real.sqrt (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrad_pos : 0 < 2 * Real.log 2 * 1 + 2 * Real.log (1 / δ) := by positivity
  have hr_pos : 0 < r := mul_pos hσ (Real.sqrt_pos.mpr hrad_pos)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e₀, by simp [e₀]⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨-e₀, by simp [e₀]⟩
  have hp_sg := hX.2 p
  have hq_sg := hX.2 q
  have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have htail_p : P.real {ω | r < X ω 0} ≤ Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
    have h := hp_sg.measure_ge_le hr_pos.le
    rw [hc] at h
    have heq_set : {ω | r ≤ inner ℝ (p : EuclideanSpace ℝ (Fin 1)) (X ω)} = {ω | r ≤ X ω 0} := by
      ext ω
      simp [p, e₀, EuclideanSpace.inner_single_left]
    rw [heq_set] at h
    have hmono : P.real {ω | r < X ω 0} ≤ P.real {ω | r ≤ X ω 0} :=
      measureReal_mono fun _ (hlt : _ < _) ↦ le_of_lt hlt
    exact hmono.trans h
  have htail_q : P.real {ω | r < -X ω 0} ≤ Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
    have h := hq_sg.measure_ge_le hr_pos.le
    rw [hc] at h
    have heq_set : {ω | r ≤ inner ℝ (q : EuclideanSpace ℝ (Fin 1)) (X ω)} =
        {ω | r ≤ -X ω 0} := by
      ext ω
      simp [q, e₀, inner_neg_left, EuclideanSpace.inner_single_left]
    rw [heq_set] at h
    have hmono : P.real {ω | r < -X ω 0} ≤ P.real {ω | r ≤ -X ω 0} :=
      measureReal_mono fun _ (hlt : _ < _) ↦ le_of_lt hlt
    exact hmono.trans h
  have hunion : {ω | r < ‖X ω‖} ⊆ {ω | r < X ω 0} ∪ {ω | r < -X ω 0} := by
    intro ω (hω : r < ‖X ω‖)
    have hnorm1 : ‖X ω‖ = |X ω 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm1, lt_abs] at hω
    exact hω
  have hsubadd : P.real {ω | r < ‖X ω‖} ≤
      P.real {ω | r < X ω 0} + P.real {ω | r < -X ω 0} :=
    (measureReal_mono hunion).trans (measureReal_union_le _ _)
  have h2exp : 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) = δ := by
    have hr_sq : r ^ 2 = σ ^ 2 * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ)) := by
      dsimp [r]
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    rw [hr_sq]
    have harg : -(σ ^ 2 * (2 * Real.log 2 * 1 + 2 * Real.log (1 / δ))) / (2 * σ ^ 2) =
        -Real.log 2 + Real.log δ := by
      rw [one_div, Real.log_inv]
      field_simp [hσ.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, Real.exp_log hδ0]
    ring
  have hcompl : 1 - P.real {ω | ‖X ω‖ ≤ r} = P.real {ω | r < ‖X ω‖} := by
    have hset : {ω | r < ‖X ω‖} = {ω | ‖X ω‖ ≤ r}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl (s := {ω | ‖X ω‖ ≤ r})
      (measurableSet_le (continuous_norm.measurable.comp hXm) measurable_const) (μ := P)
    rw [probReal_univ] at hsum
    rw [hset]
    linarith
  linarith

/-- **Constant comparison (`main.tex:178-183`)**: For every $\varepsilon \in (0, 1)$, the AMGF
dimension constant $C_1 = \frac{\log(1/(1-\varepsilon^2))}{\varepsilon^2}$ is strictly smaller
than the $\varepsilon$-net constant
$C_1^{\varepsilon\text{-net}} = \frac{2\log(1 + 2/(1-\varepsilon))}{\varepsilon^2}$. -/
theorem amgf_const_lt_eps_net_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 < 2 * Real.log (1 + 2 / (1 - ε)) / ε ^ 2 := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  refine div_lt_div_of_pos_right ?_ hε2
  have htwo : 2 * Real.log (1 + 2 / (1 - ε)) = Real.log ((1 + 2 / (1 - ε)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [htwo]
  refine Real.log_lt_log (one_div_pos.mpr h1m2) ?_
  have hdiff : (1 + 2 / (1 - ε)) ^ 2 - 1 / (1 - ε ^ 2) =
      (8 + 4 * ε - 5 * ε ^ 2 + ε ^ 3) / ((1 - ε) * (1 - ε ^ 2)) := by
    have h1 : 1 + 2 / (1 - ε) = (3 - ε) / (1 - ε) := by
      field_simp [h1m.ne']; ring
    have h2 : 1 - ε ^ 2 = (1 + ε) * (1 - ε) := by ring
    rw [h1, h2]
    field_simp [h1p.ne', h1m.ne']
    ring
  have hnum_pos : 0 < 8 + 4 * ε - 5 * ε ^ 2 + ε ^ 3 := by nlinarith
  have hden_pos : 0 < (1 - ε) * (1 - ε ^ 2) := mul_pos h1m h1m2
  have hquot_pos : 0 < (8 + 4 * ε - 5 * ε ^ 2 + ε ^ 3) / ((1 - ε) * (1 - ε ^ 2)) :=
    div_pos hnum_pos hden_pos
  linarith

/-- Variational Cauchy–Schwarz bound (`\eqref{eq: MGF_t upper}`, `main.tex:201-206`): for all
$n \ge 0$, $\sigma > 0$, $t > 0$, and $\varepsilon \in (0, 1)$,
$$\frac{1}{2}(\sqrt{n} + \sigma t)^2 - \frac{n}{2} \le
\frac{n \varepsilon^2}{2(1 - \varepsilon^2)} + \frac{\sigma^2 t^2}{2 \varepsilon^2}.$$ -/
theorem amgf_exponent_cauchy_schwarz {n : ℕ} {σ t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2 ≤
      (n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2) := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hsq_nonneg : 0 ≤ (Real.sqrt n * ε ^ 2 - σ * t * (1 - ε ^ 2)) ^ 2 := sq_nonneg _
  have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hid : (n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2) -
      ((Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2) =
      (Real.sqrt n * ε ^ 2 - σ * t * (1 - ε ^ 2)) ^ 2 / (2 * ε ^ 2 * (1 - ε ^ 2)) := by
    field_simp [hε2.ne', h1m2.ne']
    nlinarith [hsn]
  have hden_pos : 0 < 2 * ε ^ 2 * (1 - ε ^ 2) := by positivity
  have hquot_nonneg : 0 ≤
      (Real.sqrt n * ε ^ 2 - σ * t * (1 - ε ^ 2)) ^ 2 / (2 * ε ^ 2 * (1 - ε ^ 2)) :=
    div_nonneg hsq_nonneg hden_pos.le
  linarith

private theorem variational_vector_norm_concentration_pos {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) [NeZero n]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + Real.sqrt (2 * Real.log (1 / δ)))} := by
  have hσ : 0 < σ := hX.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let r : ℝ := Real.sqrt (2 * Real.log (1 / δ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let t : ℝ := r / σ
  have ht_pos : 0 < t := div_pos hr_pos hσ
  have hst : σ * t = r := mul_div_cancel₀ r hσ.ne'
  let ε : ℝ := Real.sqrt (σ * t / (σ * t + Real.sqrt n))
  have hden_pos : 0 < σ * t + Real.sqrt n := by positivity
  have hε_sq : ε ^ 2 = σ * t / (σ * t + Real.sqrt n) :=
    Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le)
  have hε0 : 0 < ε := Real.sqrt_pos.mpr (div_pos (by positivity) hden_pos)
  have hε1 : ε < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden_pos]
    linarith
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  obtain ⟨hint, hmgf⟩ := mgf_norm_le hX hXm ht_pos.le hε0 hε1
  have hlog_bound : -((n : ℝ) / 2) * Real.log (1 - ε ^ 2) ≤
      (n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) := by
    have hinv_pos : 0 < (1 - ε ^ 2)⁻¹ := inv_pos.mpr h1m2
    have hlog_inv : Real.log ((1 - ε ^ 2)⁻¹) ≤ (1 - ε ^ 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hlog_ge : -(ε ^ 2 / (1 - ε ^ 2)) ≤ Real.log (1 - ε ^ 2) := by
      have heq : (1 - ε ^ 2)⁻¹ - 1 = ε ^ 2 / (1 - ε ^ 2) := by
        field_simp [h1m2.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonpos_left hlog_ge
      (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ) / 2))
    convert hmul using 1
    field_simp [h1m2.ne']
  have hmgf_var : ∫ ω, Real.exp (t * ‖X ω‖) ∂P ≤
      Real.exp ((Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2) := by
    have h1 : (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) * Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) =
        Real.exp (-((n : ℝ) / 2) * Real.log (1 - ε ^ 2) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := by
      rw [Real.rpow_def_of_pos h1m2, mul_comm (Real.log _), ← Real.exp_add]
    have h2 : -((n : ℝ) / 2) * Real.log (1 - ε ^ 2) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2) ≤
        (n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2) := by
      linarith
    have hopt_eq : (n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) + σ ^ 2 * t ^ 2 / (2 * ε ^ 2) =
        (Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2 := by
      have h1m2_eq : 1 - ε ^ 2 = Real.sqrt n / (σ * t + Real.sqrt n) := by
        rw [hε_sq]
        field_simp [hden_pos.ne']
        ring
      rw [h1m2_eq, hε_sq]
      have hsn_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      field_simp [hden_pos.ne', hsn_pos.ne', hσ.ne', ht_pos.ne']
      nlinarith [hsn_sq]
    calc ∫ ω, Real.exp (t * ‖X ω‖) ∂P
      _ ≤ (1 - ε ^ 2) ^ (-((n : ℝ) / 2)) * Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := hmgf
      _ = Real.exp (-((n : ℝ) / 2) * Real.log (1 - ε ^ 2) +
            σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := h1
      _ ≤ Real.exp ((n : ℝ) * ε ^ 2 / (2 * (1 - ε ^ 2)) +
            σ ^ 2 * t ^ 2 / (2 * ε ^ 2)) := Real.exp_le_exp.mpr h2
      _ = Real.exp ((Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2) := by rw [hopt_eq]
  have htail := probReal_norm_gt_le_of_mgf_bound (r := σ * (Real.sqrt n + r)) ht_pos hint hmgf_var
  have htail_δ : Real.exp ((Real.sqrt n + σ * t) ^ 2 / 2 - (n : ℝ) / 2) *
      Real.exp (-t * (σ * (Real.sqrt n + r))) = δ := by
    rw [← Real.exp_add, hst]
    have harg : (Real.sqrt n + r) ^ 2 / 2 - (n : ℝ) / 2 + -t * (σ * (Real.sqrt n + r)) =
        Real.log δ := by
      have hsn_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      have hr_sq : r ^ 2 = 2 * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
      have htr : t * (σ * (Real.sqrt n + r)) = r * (Real.sqrt n + r) := by
        calc t * (σ * (Real.sqrt n + r))
          _ = (σ * t) * (Real.sqrt n + r) := by ring
          _ = r * (Real.sqrt n + r) := by rw [hst]
      rw [one_div, Real.log_inv] at hr_sq
      nlinarith [hsn_sq, hr_sq, htr]
    rw [harg, Real.exp_log hδ0]
  have hcompl : 1 - P.real {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + r)} =
      P.real {ω | σ * (Real.sqrt n + r) < ‖X ω‖} := by
    have hset : {ω | σ * (Real.sqrt n + r) < ‖X ω‖} =
        {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + r)}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl
      (s := {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + r)})
      (measurableSet_le (continuous_norm.measurable.comp hXm) measurable_const) (μ := P)
    rw [probReal_univ] at hsum
    rw [hset]
    linarith
  dsimp only [r] at hcompl htail_δ
  linarith

/-- **Theorem 3**: Let $X \in \mathbb{R}^n$ be a sub-Gaussian random vector with
variance proxy $\sigma^2 > 0$. Then for any $\delta \in (0, 1)$,
$\mathbb{P}\left(\|X\| \le \sigma\left(\sqrt{n} + \sqrt{2\log(1/\delta)}\right)\right)
\ge 1 - \delta$. -/
theorem variational_vector_norm_concentration {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSphereSubgaussianVec X σ P) (hXm : Measurable X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + Real.sqrt (2 * Real.log (1 / δ)))} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {ω | ‖X ω‖ ≤ σ * (Real.sqrt (0 : ℕ) + Real.sqrt (2 * Real.log (1 / δ)))} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Subsingleton.elim (X ω) 0, norm_zero]
      exact mul_nonneg hX.1.le (by positivity)
    rw [huniv, probReal_univ]
    linarith
  · exact @variational_vector_norm_concentration_pos Ω _ n ⟨hn_pos.ne'⟩ X σ P _ hX hXm δ hδ0 hδ1

/-- Theorem 3 stated directly on the canonical `ProbabilityTheory.IsSubgaussianVec` carrier. -/
theorem variational_vector_norm_concentration_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : 0 < σ) (hX : IsSubgaussianVec X (Real.toNNReal (σ ^ 2)) P) (hXm : Measurable X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ‖X ω‖ ≤ σ * (Real.sqrt n + Real.sqrt (2 * Real.log (1 / δ)))} :=
  variational_vector_norm_concentration n
    (isSphereSubgaussianVec_iff_isSubgaussianVec.mpr ⟨hσ, hX⟩) hXm hδ0 hδ1

end VectorConcentration

/-! ### 3. Non-Vacuity Witness on Rademacher Random Vectors -/

section NonVacuity

/-- Concrete non-vacuity check: the 2-dimensional Rademacher vector
`ProbabilityTheory.rademacherEuclideanVec (Fin 2)` satisfies `IsSphereSubgaussianVec` with
variance proxy $\sigma^2 = 1$ and achieves nontrivial high-probability concentration under
Theorem 3. -/
theorem rademacher_fin_two_concentration_witness :
    IsSphereSubgaussianVec (rademacherEuclideanVec (Fin 2)) 1 (rademacherProductMeasure (Fin 2)) ∧
      (3 / 4 : ℝ) ≤ (rademacherProductMeasure (Fin 2)).real
        {ω | ‖rademacherEuclideanVec (Fin 2) ω‖ ≤
          1 * (Real.sqrt (2 : ℕ) + Real.sqrt (2 * Real.log (1 / (1 / 4 : ℝ))))} := by
  have hsubg : IsSphereSubgaussianVec (rademacherEuclideanVec (Fin 2)) 1
      (rademacherProductMeasure (Fin 2)) := by
    rw [isSphereSubgaussianVec_iff_isSubgaussianVec]
    refine ⟨zero_lt_one, ?_⟩
    simpa using isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hmeas : Measurable (rademacherEuclideanVec (Fin 2)) :=
    Measurable.of_discrete
  have hconc := variational_vector_norm_concentration 2 hsubg hmeas
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  exact ⟨hsubg, by linarith⟩

end NonVacuity

end

end Papers.arxiv_2503_14347
