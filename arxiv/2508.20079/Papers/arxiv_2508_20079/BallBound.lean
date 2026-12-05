module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20079.ConvexInfluence

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.MinkowskiContent
import TauCeti.Analysis.BoundedVariation.ReducedBoundary
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Ball's Upper Bound on Maximal Convex Gaussian Surface Area

This module formalizes Keith Ball's theorem (`thm:ball` of Nadimpalli and Pascale,
*On the Maximal Gaussian Perimeter of Convex Sets, Revisited*, `arXiv:2508.20079`): for every
dimension `n : ℕ` and every convex set $K \subseteq \mathbb{R}^n$,
$\mathrm{GSA}(K) \le 4 n^{1/4}$, and hence $\Gamma(n) \le 4 n^{1/4}$.

Following Ball's mollified-distance and divergence-theorem argument, we prove the sharper
dimension bound $\mathrm{GSA}(K) \le 2^{5/4} n^{1/4}$ for $n \ge 1$ and deduce $\Gamma(n) \le 4
n^{1/4}$ for all $n \in \mathbb{N}$ under standard Lean axioms.
-/

public section

noncomputable section

open ContinuousLinearMap (lsmul lsmul_apply)
open Filter MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient NNReal Pointwise RealInnerProductSpace
  Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Second Moment of `n - ‖x‖^2` under the Standard Gaussian -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp)) (integrable_sum_finset s fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (by simp [hi])]

private lemma sub_norm_sq_eq_sum_hermite (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) - ‖x‖ ^ 2 =
      -Real.sqrt 2 * ∑ i : Fin n, hermitePoly n (Pi.single i 2) x := by
  simp only [hermitePoly_single, hermitePoly1D_two]
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp [hsq2]; ring

private lemma memLp_sub_norm_sq (n : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) - ‖x‖ ^ 2) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  have hsum : ∀ s : Finset (Fin n),
      MemLp (fun x ↦ ∑ i ∈ s, hermitePoly n (Pi.single i 2) x) 2 γ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (memLp_hermitePoly n (Pi.single a 2)).add ih
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) - ‖x‖ ^ 2) =
      fun x ↦ -Real.sqrt 2 * ∑ i : Fin n, hermitePoly n (Pi.single i 2) x from
    funext (sub_norm_sq_eq_sum_hermite n)]
  exact (hsum Finset.univ).const_mul (-Real.sqrt 2)

private lemma integral_sub_norm_sq_sq (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), ((n : ℝ) - ‖x‖ ^ 2) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 * (n : ℝ) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ hermitePoly n (Pi.single i 2) x
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ((n : ℝ) - ‖x‖ ^ 2) ^ 2 = 2 * ∑ i : Fin n, ∑ j : Fin n, h i x * h j x := by
    rw [sub_norm_sq_eq_sum_hermite, mul_pow, neg_sq, Real.sq_sqrt two_pos.le, sq,
      Finset.sum_mul_sum]
  have hint (i j : Fin n) : Integrable (fun x ↦ h i x * h j x) γ :=
    (memLp_hermitePoly n (Pi.single i 2)).integrable_mul (memLp_hermitePoly n (Pi.single j 2))
  have hint_sum (i : Fin n) : Integrable (fun x ↦ ∑ j : Fin n, h i x * h j x) γ :=
    integrable_sum_finset _ fun j _ ↦ hint i j
  simp_rw [hpt]
  rw [integral_const_mul, integral_sum_finset _ fun i _ ↦ hint_sum i]
  have hval (i : Fin n) : ∫ x, ∑ j : Fin n, h i x * h j x ∂γ = 1 := by
    rw [integral_sum_finset _ fun j _ ↦ hint i j]
    have hterm (j : Fin n) : ∫ x, h i x * h j x ∂γ = if i = j then 1 else 0 := by
      dsimp [h, γ]; rw [orthonormal_hermitePoly]
      by_cases hij : i = j
      · simp [hij]
      · have hne : (Pi.single i 2 : Fin n → ℕ) ≠ Pi.single j 2 := fun heq ↦ by
          have hc := congr_fun heq i; simp [Pi.single_eq_of_ne hij] at hc
        simp [hij, hne]
    simp_rw [hterm]; simp
  simp [hval]

private lemma integral_abs_sub_norm_sq_le (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), |(n : ℝ) - ‖x‖ ^ 2|
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ Real.sqrt (2 * (n : ℝ)) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |(n : ℝ) - ‖x‖ ^ 2|
  have hg_mem : MemLp g 2 γ := (memLp_sub_norm_sq n).abs
  have hvar := ProbabilityTheory.variance_nonneg g γ
  rw [ProbabilityTheory.variance_eq_sub hg_mem] at hvar
  have hsq : γ[g ^ 2] = 2 * (n : ℝ) := by
    change ∫ x, g x ^ 2 ∂γ = 2 * (n : ℝ); simp_rw [g, sq_abs]; exact integral_sub_norm_sq_sq n
  rw [hsq] at hvar; exact Real.le_sqrt_of_sq_le (by linarith)

/-! ### 2. Gaussian Integrability, Derivatives, and Divergence Vanishing -/

private lemma integrable_one_add_norm_sq_mul_stdGaussianDensity (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖ ^ 2) * stdGaussianDensity n x) volume := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
  refine (((integrable_stdGaussianDensity n).comp_smul hc).const_mul 5).mono'
    ((continuous_const.add (continuous_norm.pow 2)).mul
      (by rw [stdGaussianDensity_def]; fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (stdGaussianDensity_nonneg n x)),
    stdGaussianDensity_apply, stdGaussianDensity_apply, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hsq : -((c * ‖x‖) ^ 2) / 2 = -(‖x‖ ^ 2 / 4) := by
    dsimp [c]; rw [mul_pow, inv_pow, Real.sq_sqrt two_pos.le]; ring
  have hexp1 : Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-(‖x‖ ^ 2 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
  have hexp2 : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / 2) ≤ 4 * Real.exp (-(‖x‖ ^ 2 / 4)) := by
    have hsplit : Real.exp (-‖x‖ ^ 2 / 2) =
        Real.exp (-(‖x‖ ^ 2 / 4)) * Real.exp (-(‖x‖ ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : (‖x‖ ^ 2 / 4) * Real.exp (-(‖x‖ ^ 2 / 4)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (‖x‖ ^ 2 / 4)]
    calc ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / 2)
        = 4 * ((‖x‖ ^ 2 / 4) * Real.exp (-(‖x‖ ^ 2 / 4))) * Real.exp (-(‖x‖ ^ 2 / 4)) := by
          rw [hsplit]; ring
      _ ≤ 4 * 1 * Real.exp (-(‖x‖ ^ 2 / 4)) := by gcongr
      _ = 4 * Real.exp (-(‖x‖ ^ 2 / 4)) := by ring
  have hC : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
  rw [hsq]
  calc (1 + ‖x‖ ^ 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / 2) + ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (5 * Real.exp (-(‖x‖ ^ 2 / 4))) := by
        gcongr; linarith
    _ = 5 * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 4))) := by ring

private lemma stdGaussianDensity_contDiff (n : ℕ) : ContDiff ℝ 1 (stdGaussianDensity n) := by
  rw [show stdGaussianDensity n = fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-inner ℝ x x / 2) from funext fun x ↦ by
    rw [stdGaussianDensity_apply, real_inner_self_eq_norm_sq]]
  exact contDiff_const.mul ((ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id).neg.div_const 2).exp

private lemma stdGaussianDensity_hasFDerivAt (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stdGaussianDensity n) (-stdGaussianDensity n x • innerSL ℝ x) x := by
  have hnorm2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ inner ℝ u u)
      (innerSL ℝ x + innerSL ℝ x) x :=
    (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
      (by ext v; simp [real_inner_comm])
  have hhalf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ -‖u‖ ^ 2 / 2) (-innerSL ℝ x) x := by
    convert (hnorm2.neg.const_mul (2 : ℝ)⁻¹) using 1
    · ext u; dsimp; rw [real_inner_self_eq_norm_sq]; ring
    · ext v; simp [smul_add]; ring
  rw [show stdGaussianDensity n = fun u : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) from
    funext fun u ↦ stdGaussianDensity_apply n u]
  convert (hhalf.exp.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2))) using 1
  ext v; simp [smul_eq_mul]; ring

private lemma trace_fderiv_stdGaussianDensity_smul_id (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ stdGaussianDensity n y • y) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ((n : ℝ) - ‖x‖ ^ 2) * stdGaussianDensity n x := by
  have htr := TauCeti.trace_fderiv_smul (stdGaussianDensity_hasFDerivAt n x).differentiableAt
    (differentiableAt_id : DifferentiableAt ℝ id x)
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ stdGaussianDensity n y • y) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = _ at htr
  rw [htr, fderiv_id, (stdGaussianDensity_hasFDerivAt n x).fderiv,
    show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (n : ℝ) from by simp]
  simp only [smul_apply, innerSL_apply_apply, id_eq, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

private lemma integral_trace_fderiv_eq_zero {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContDiff ℝ 1 W) (hW_int : Integrable W volume)
    (hdiv_int : Integrable (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) volume) :
    ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∂volume = 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  have hb_cont : ContDiff ℝ 1 b := b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (hb_cont.continuous_fderiv (by simp)).norm.bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  let M₀ : ℝ := max M 0
  have hM₀ (z : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ b z‖ ≤ M₀ :=
    (by simpa using hM z : ‖fderiv ℝ b z‖ ≤ M).trans (le_max_left M 0)
  let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦ b (((m + 1 : ℝ)⁻¹) • x)
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun m x ↦ χ m x • W x
  have hχ_cont (m : ℕ) : ContDiff ℝ 1 (χ m) := hb_cont.comp (contDiff_id.const_smul _)
  have hχ_supp (m : ℕ) : HasCompactSupport (χ m) :=
    b.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.smulOfNeZero (m + 1 : ℝ)⁻¹ (inv_ne_zero (by positivity))).isClosedEmbedding
  have hχ_one {m : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (m + 1 : ℝ)) : χ m x = 1 := by
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_le_iff₀ (by positivity)]
    simpa [b, mul_comm] using hx
  have hfderiv_χ_norm (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (χ m) x‖ ≤ M₀ := by
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have h2 : HasFDerivAt (χ m) ((fderiv ℝ b (((m + 1 : ℝ)⁻¹) • x)).comp
        (((m + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ _)) x :=
      (hb_cont.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((m + 1 : ℝ)⁻¹))
    rw [h2.fderiv]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hM₀ _) ?_ (norm_nonneg _) (le_max_right M 0)).trans_eq (mul_one _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm1.le)]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have htr_φ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        χ m x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
          (fderiv ℝ (χ m) x) (W x) :=
    TauCeti.trace_fderiv_smul ((hχ_cont m).differentiable (by simp) x)
      (hW.differentiable (by simp) x)
  have hloc : LocallyIntegrableOn ((univ : Set (EuclideanSpace ℝ (Fin n))).indicator 1)
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
    ((locallyIntegrable_const (μ := volume) (1 : ℝ)).indicator MeasurableSet.univ)
      |>.locallyIntegrableOn _
  have hind : (univ : Set (EuclideanSpace ℝ (Fin n))).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ 1 := by ext; simp
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin n)), K ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume U
          ((univ : Set (EuclideanSpace ℝ (Fin n))).indicator 1) ≠ ⊤ := by
    intro K _ _; refine ⟨⊤, Set.subset_univ _, ?_⟩
    rw [hind, TauCeti.totalVariationOn_const]; exact ENNReal.zero_ne_top
  have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      ((univ : Set (EuclideanSpace ℝ (Fin n))).indicator 1) = 0 :=
    Measure.measure_univ_eq_zero.mp <| by
      rw [TauCeti.variationMeasure_univ hloc hfin, hind, TauCeti.totalVariationOn_const]
  have hint_m (m : ℕ) : ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∂volume = 0 := by
    have hmul1 : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
        fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
          (univ : Set (EuclideanSpace ℝ (Fin n))).indicator 1 x := by ext x; simp
    have hφ_eq : φ m = χ m • W := rfl
    rw [hmul1, hφ_eq, TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
      hloc hfin ((hχ_cont m).smul hW) (hχ_supp m).smul_right (Set.subset_univ _),
      hvar0, integral_zero_measure]
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))‖ + M₀ * ‖W x‖
  have htend :
      Tendsto (fun m : ℕ ↦ ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∂volume)
        atTop (𝓝 (∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_
      (hdiv_int.norm.add (hW_int.norm.const_mul M₀)) ?_ ?_
    · intro m
      have hφ_eq : φ m = χ m • W := rfl
      have hc : Continuous (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ (φ m) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
        rw [hφ_eq]
        simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
          (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
            (((hχ_cont m).smul hW).continuous_fderiv (by simp))
      exact hc.aestronglyMeasurable
    · intro m; refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, htr_φ]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (b.nonneg : 0 ≤ χ m x)]
      have h1 : χ m x * |LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
          1 * ‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul b.le_one (by rw [Real.norm_eq_abs]) (abs_nonneg _) zero_le_one
      have h2 : |(fderiv ℝ (χ m) x) (W x)| ≤ M₀ * ‖W x‖ :=
        ((fderiv ℝ (χ m) x).le_opNorm (W x)).trans
          (mul_le_mul_of_nonneg_right (hfderiv_χ_norm m x) (norm_nonneg _))
      dsimp only [bound] at *; linarith
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ + 1)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      have hχ_eq : χ m =ᶠ[𝓝 x] 1 := by
        refine Filter.eventually_of_mem
          (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz ↦ ?_
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have := norm_add_le (z - x) x; simp only [sub_add_cancel] at this
        exact hχ_one (by linarith)
      rw [htr_φ, hχ_one (by linarith), hχ_eq.fderiv_eq]; simp
  simp_rw [hint_m] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### 3. Smooth Convex Mollification of `Metric.infDist · K` -/

private lemma convexOn_infDist {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : Convex ℝ K) (hK : IsCompact K) (hKne : K.Nonempty) :
    ConvexOn ℝ univ (fun x ↦ Metric.infDist x K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨k₁, hk₁, hdx⟩ := hK.exists_infDist_eq_dist hKne x
  obtain ⟨k₂, hk₂, hdy⟩ := hK.exists_infDist_eq_dist hKne y
  have hle : Metric.infDist (a • x + b • y) K ≤ dist (a • x + b • y) (a • k₁ + b • k₂) :=
    Metric.infDist_le_dist_of_mem (hKc hk₁ hk₂ ha hb hab)
  rw [dist_eq_norm] at hle hdx hdy
  have hdiff : (a • x + b • y) - (a • k₁ + b • k₂) = a • (x - k₁) + b • (y - k₂) := by module
  refine hle.trans ?_; rw [hdiff]
  calc ‖a • (x - k₁) + b • (y - k₂)‖
      ≤ ‖a • (x - k₁)‖ + ‖b • (y - k₂)‖ := norm_add_le _ _
    _ = a * ‖x - k₁‖ + b * ‖y - k₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * Metric.infDist x K + b * Metric.infDist y K := by rw [← hdx, ← hdy]

private lemma convexOn_normed_convolution {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ConvexOn ℝ univ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hex : ConvolutionExists (ρ.normed volume) f (lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) ρ.continuous_normed
      hfc.locallyIntegrable
  have hx := (hex x).integrable; have hy := (hex y).integrable
  have hxy := (hex (a • x + b • y)).integrable
  simp only [convolution_def, lsmul_apply, smul_eq_mul] at hx hy hxy ⊢
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add (hx.const_mul a) (hy.const_mul b)]
  refine integral_mono hxy ((hx.const_mul a).add (hy.const_mul b)) fun t ↦ ?_
  have hpt : (a • x + b • y) - t = a • (x - t) + b • (y - t) := by
    calc (a • x + b • y) - t = (a • x + b • y) - (a + b) • t := by rw [hab, one_smul]
      _ = a • (x - t) + b • (y - t) := by module
  have hconv : f ((a • x + b • y) - t) ≤ a * f (x - t) + b * f (y - t) := by
    rw [hpt]; simpa [smul_eq_mul] using hf.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
  calc ρ.normed volume t * f ((a • x + b • y) - t)
      ≤ ρ.normed volume t * (a * f (x - t) + b * f (y - t)) :=
        mul_le_mul_of_nonneg_left hconv (ρ.nonneg_normed t)
    _ = a * (ρ.normed volume t * f (x - t)) + b * (ρ.normed volume t * f (y - t)) := by ring

private lemma norm_fderiv_gradient_normed_convolution_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith 1 f)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (∇ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f)) x‖ ≤ C := by
  let u := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦
    ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y ↦ lineDeriv ℝ f y (e i))
  have hρc : HasCompactSupport (ρ.normed volume) := ρ.hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ 1 (ρ.normed volume) := ρ.contDiff_normed (n := 1)
  let B : ℝ := 1 * ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (ρ.normed volume) y‖ ∂volume
  have hg_bound (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (g i) x‖ ≤ B :=
    hρc.norm_fderiv_convolution_left_le hρ_cd ((hf.memLp_lineDeriv (e i)).locallyIntegrable le_top)
      (fun y ↦ by simpa [e, PiLp.norm_single] using
        norm_lineDeriv_le_of_lipschitz ℝ hf (x₀ := y) (v := e i)) x
  have hgrad_eq : ∇ u = fun x ↦ ∑ i : Fin n, g i x • e i := by
    funext x; refine PiLp.ext fun j ↦ ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin n, g i x * (e i).ofLp j = g j x := by
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij; simp [e, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    calc (∇ u x).ofLp j = ⟪e j, ∇ u x⟫ := by
          simpa [e] using (EuclideanSpace.inner_single_left j (1 : ℝ) (∇ u x)).symm
      _ = ⟪∇ u x, e j⟫ := real_inner_comm _ _
      _ = fderiv ℝ u x (e j) := by rw [inner_gradient_left]
      _ = g j x := hf.fderiv_normed_convolution_apply ρ x (e j)
  have hg_cd (i : Fin n) : ContDiff ℝ 1 (g i) :=
    hρc.contDiff_convolution_left (lsmul ℝ ℝ) hρ_cd
      ((hf.memLp_lineDeriv (e i)).locallyIntegrable le_top)
  refine ⟨(n : ℝ) * B, fun x ↦ ?_⟩; rw [hgrad_eq]
  have hfderiv_sum : fderiv ℝ (fun y ↦ ∑ i : Fin n, g i y • e i) x =
      ∑ i : Fin n, (fderiv ℝ (g i) x).smulRight (e i) :=
    (HasFDerivAt.fun_sum fun i _ ↦
      ((hg_cd i).differentiable (by simp) x).hasFDerivAt.smul_const (e i)).fderiv
  rw [hfderiv_sum]
  calc ‖∑ i : Fin n, (fderiv ℝ (g i) x).smulRight (e i)‖
      ≤ ∑ i : Fin n, ‖(fderiv ℝ (g i) x).smulRight (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        have hei : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
        rw [hei, mul_one]; exact hg_bound i x
    _ = (n : ℝ) * B := by simp

private lemma trace_fderiv_gradient_nonneg_of_convex {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (huc : ConvexOn ℝ univ u)
    (hu : ContDiff ℝ (∞ : ℕ∞ω) u) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (∇ u) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n); let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let e : E := b i; let g : ℝ → ℝ := fun t ↦ u (x + t • e)
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : x + (a * t₁ + b * t₂) • e = a • (x + t₁ • e) + b • (x + t₂ • e) := by
      calc x + (a * t₁ + b * t₂) • e
          = (a + b) • x + (a * t₁ + b * t₂) • e := by rw [hab, one_smul]
        _ = a • (x + t₁ • e) + b • (x + t₂ • e) := by module
    dsimp [g]; rw [hlin]
    simpa [smul_eq_mul] using huc.2 (mem_univ (x + t₁ • e)) (mem_univ (x + t₂ • e)) ha hb hab
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hg_deriv (t : ℝ) : HasDerivAt g (inner ℝ e (∇ u (x + t • e))) t := by
    have hc := (hu_diff (x + t • e)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const e).const_add x :
        HasDerivAt (fun s : ℝ ↦ x + s • e) e t)
    rw [← inner_gradient_left, real_inner_comm] at hc; exact hc
  have hg_deriv_eq : deriv g = fun t : ℝ ↦ inner ℝ e (∇ u (x + t • e)) :=
    funext fun t ↦ (hg_deriv t).deriv
  have hg_mono : Monotone (deriv g) :=
    monotoneOn_univ.mp (hg_conv.monotoneOn_deriv fun t _ ↦ (hg_deriv t).differentiableAt)
  have hgrad_cd : ContDiff ℝ 1 (∇ u) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).contDiff.comp
      (hu.fderiv_right (m := 1) (by simp))
  have hderiv_g_hd : HasDerivAt (deriv g) (inner ℝ e (fderiv ℝ (∇ u) x e)) 0 := by
    rw [hg_deriv_eq]
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hgrad0 : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) (x + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact (hgrad_cd.differentiable (by simp) x).hasFDerivAt
    simpa [Function.comp_def] using
      (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 (hgrad0.comp_hasDerivAt 0 hline)
  change 0 ≤ inner ℝ e (fderiv ℝ (∇ u) x e)
  refine ge_of_tendsto hderiv_g_hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add]
  exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hg_mono ht.le))

private lemma norm_gradient_sq_eq_sum_fderiv {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ v x‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (∇ v x).ofLp i = fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) := by
    calc (∇ v x).ofLp i = ⟪EuclideanSpace.single i (1 : ℝ), ∇ v x⟫ := by
          simpa using (EuclideanSpace.inner_single_left i (1 : ℝ) (∇ v x)).symm
      _ = ⟪∇ v x, EuclideanSpace.single i (1 : ℝ)⟫ := real_inner_comm _ _
      _ = fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) := by rw [inner_gradient_left]
  rw [hcoord]

private lemma norm_fderiv_sq_eq_sum_lineDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ^ 2 =
      ∑ i : Fin n, (lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ f x),
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)).ofLp i =
      lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
    calc ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)).ofLp i
        = ⟪EuclideanSpace.single i (1 : ℝ),
            (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)⟫ := by
          simpa using (EuclideanSpace.inner_single_left i (1 : ℝ)
            ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x))).symm
      _ = ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x),
            EuclideanSpace.single i (1 : ℝ)⟫ := real_inner_comm _ _
      _ = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by simp
      _ = lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := hf.lineDeriv_eq_fderiv.symm
  rw [hcoord]

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} {M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    {a : ι → M} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (by simp [hj]))

private lemma norm_gradient_sq_normed_convolution_ae_tendsto {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty) :
    let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin n))) zero_lt_one
    let f := fun x : EuclideanSpace ℝ (Fin n) ↦ Metric.infDist x K
    ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ ‖∇ ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2)
        atTop (𝓝 (((closure K)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let f : E → ℝ := fun x ↦ Metric.infDist x K
  have hf : LipschitzWith 1 f := Metric.lipschitz_infDist_pt K
  have hae_coord : ∀ i : Fin n, ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ fderiv ℝ ((ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x
        (EuclideanSpace.single i (1 : ℝ))) atTop
        (𝓝 (lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ)))) :=
    fun i ↦ hf.ae_tendsto_fderiv_normed_convolution_apply
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (Filter.Eventually.of_forall fun k ↦
        (ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one k).le)
      (EuclideanSpace.single i (1 : ℝ))
  filter_upwards [ae_all_iff.mpr hae_coord, hf.ae_differentiableAt (μ := volume),
    TauCeti.norm_fderiv_infDist_ae_eq_indicator (μ := volume) hKne] with x hx hdiff hnorm
  simp_rw [norm_gradient_sq_eq_sum_fderiv]
  have htend_sum := tendsto_sum_finset Finset.univ fun i _ ↦ (hx i).pow 2
  rwa [← norm_fderiv_sq_eq_sum_lineDeriv hdiff, hnorm] at htend_sum

/-! ### 4. Divergence Inequality on Smooth Test Functions `η` -/

private lemma integral_mul_stdGaussianDensity_eq_stdGaussian {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, q x * stdGaussianDensity n x ∂volume =
      ∫ x, q x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [stdGaussian_eq_withDensity]
  let d : EuclideanSpace ℝ (Fin n) → ℝ≥0 := fun x ↦ (stdGaussianDensity n x).toNNReal
  have hnn : (fun x ↦ ENNReal.ofReal (stdGaussianDensity n x)) = fun x ↦ (d x : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (stdGaussianDensity_nonneg n x)]
    dsimp [d]; rw [Real.toNNReal_of_nonneg (stdGaussianDensity_nonneg n x)]
  rw [hnn, integral_withDensity_eq_integral_smul (measurable_stdGaussianDensity n).real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (stdGaussianDensity_nonneg n x), smul_eq_mul, mul_comm]

private lemma intervalIntegral_eq_zero_of_eqOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, f s = 0) : ∫ s in a..b, f s = 0 :=
  (intervalIntegral.integral_congr fun s hs ↦
    hf s (by rwa [Set.uIcc_of_le hab] at hs)).trans intervalIntegral.integral_zero

private lemma norm_gradient_normed_convolution_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith 1 f)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using hf.norm_fderiv_normed_convolution_apply_le ρ x v

private lemma integral_deriv_mul_mollified_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hKne : K.Nonempty) {η : ℝ → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hη_nonneg : ∀ t, 0 ≤ η t) {a : ℝ} (ha : 0 < a) (hη_zero : ∀ t ≤ a, η t = 0)
    (Cη Cη' CΦ : ℝ) (hCη : ∀ t, |η t| ≤ Cη) (hCη' : ∀ t, |deriv η t| ≤ Cη')
    (hΦ_le : ∀ t, (∫ s in (0 : ℝ)..t, η s) ≤ CΦ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    let u := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x ↦ Metric.infDist x K)
    ∫ x, deriv η (u x) * ‖∇ u x‖ ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      CΦ * Real.sqrt (2 * (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n); let γ := ProbabilityTheory.stdGaussian E
  let f : E → ℝ := fun x ↦ Metric.infDist x K
  have hf_lip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt K
  let u : E → ℝ := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, η s
  have hΦ_nonneg (t : ℝ) : 0 ≤ Φ t := by
    by_cases ht : 0 ≤ t
    · exact intervalIntegral.integral_nonneg ht fun s _ ↦ hη_nonneg s
    · dsimp [Φ]; rw [intervalIntegral.integral_symm,
        intervalIntegral_eq_zero_of_eqOn (le_of_not_ge ht)
          fun s hs ↦ hη_zero s (hs.2.trans ha.le), neg_zero]
  have hΦ_deriv (t : ℝ) : HasDerivAt Φ (η t) t :=
    intervalIntegral.integral_hasDerivAt_right (hη.continuous.intervalIntegrable 0 t)
      (hη.continuous.stronglyMeasurableAtFilter _ _) hη.continuous.continuousAt
  have hΦ_cd1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hΦ_deriv t).differentiableAt,
      by rw [show deriv Φ = η from funext fun t ↦ (hΦ_deriv t).deriv]; exact hη.continuous⟩
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hη'_cont : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hCΦ0 : 0 ≤ CΦ := (hΦ_nonneg 0).trans (hΦ_le 0)
  have hCη0 : 0 ≤ Cη := (abs_nonneg _).trans (hCη 0)
  have hCη'0 : 0 ≤ Cη' := (abs_nonneg _).trans (hCη' 0)
  have hu_cd : ContDiff ℝ (∞ : ℕ∞ω) u := ρ.hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) ρ.contDiff_normed hf_lip.continuous.locallyIntegrable
  have hgrad_cd : ContDiff ℝ 1 (∇ u) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).contDiff.comp
      (hu_cd.fderiv_right (m := 1) (by simp))
  have hgrad_norm (x : E) : ‖∇ u x‖ ≤ 1 := norm_gradient_normed_convolution_le hf_lip ρ x
  have hgn2 (x : E) : ‖∇ u x‖ ^ 2 ≤ 1 := by have := hgrad_norm x; nlinarith [norm_nonneg (∇ u x)]
  obtain ⟨Ck, hCk⟩ := norm_fderiv_gradient_normed_convolution_le hf_lip ρ
  have hlap_bound (x : E) :
      |LinearMap.trace ℝ E (fderiv ℝ (∇ u) x : E →ₗ[ℝ] E)| ≤ (n : ℝ) * Ck := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ; rw [LinearMap.trace_eq_sum_inner _ b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |inner ℝ (b i) (fderiv ℝ (∇ u) x (b i))|
        ≤ ∑ i : Fin n, ‖b i‖ * ‖fderiv ℝ (∇ u) x (b i)‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
      _ ≤ ∑ _i : Fin n, Ck := Finset.sum_le_sum fun i _ ↦ by
          have hbi : ‖b i‖ = 1 := b.norm_eq_one i; rw [hbi, one_mul]
          exact ((fderiv ℝ (∇ u) x).le_opNorm (b i)).trans (by rw [hbi, mul_one]; exact hCk x)
      _ = (n : ℝ) * Ck := by simp
  have hV_cd : ContDiff ℝ 1 (fun x : E ↦ stdGaussianDensity n x • x) :=
    (stdGaussianDensity_contDiff n).smul contDiff_id
  let W1 : E → E := fun x ↦ (η (u x) * stdGaussianDensity n x) • ∇ u x
  let W2 : E → E := fun x ↦ Φ (u x) • (stdGaussianDensity n x • x)
  have hW1_cd : ContDiff ℝ 1 W1 :=
    ((hη1.comp (hu_cd.of_le (by simp))).mul (stdGaussianDensity_contDiff n)).smul hgrad_cd
  have hW2_cd : ContDiff ℝ 1 W2 := (hΦ_cd1.comp (hu_cd.of_le (by simp))).smul hV_cd
  have hW1_int : Integrable W1 volume := by
    refine ((integrable_stdGaussianDensity n).const_mul Cη).mono'
      hW1_cd.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [W1]; rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (stdGaussianDensity_nonneg n x)]
    calc |η (u x)| * stdGaussianDensity n x * ‖∇ u x‖
        ≤ Cη * stdGaussianDensity n x * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hCη _) (stdGaussianDensity_nonneg n x))
            (hgrad_norm x) (norm_nonneg _) (mul_nonneg hCη0 (stdGaussianDensity_nonneg n x))
      _ = Cη * stdGaussianDensity n x := mul_one _
  have hW2_int : Integrable W2 volume := by
    refine ((integrable_one_add_norm_sq_mul_stdGaussianDensity n).const_mul CΦ).mono'
      hW2_cd.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [W2]; rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg _),
      Real.norm_of_nonneg (stdGaussianDensity_nonneg n x)]
    have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    calc Φ (u x) * (stdGaussianDensity n x * ‖x‖)
        ≤ CΦ * (stdGaussianDensity n x * (1 + ‖x‖ ^ 2)) :=
          mul_le_mul (hΦ_le _) (mul_le_mul_of_nonneg_left hx1 (stdGaussianDensity_nonneg n x))
            (mul_nonneg (stdGaussianDensity_nonneg n x) (norm_nonneg _)) hCΦ0
      _ = CΦ * ((1 + ‖x‖ ^ 2) * stdGaussianDensity n x) := by ring
  have htr_W1 (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ W1 x : E →ₗ[ℝ] E) =
        (η (u x) * LinearMap.trace ℝ E (fderiv ℝ (∇ u) x : E →ₗ[ℝ] E) +
          deriv η (u x) * ‖∇ u x‖ ^ 2 - η (u x) * inner ℝ x (∇ u x)) * stdGaussianDensity n x := by
    have hηu := ((hη1.differentiable (by simp) (u x)).hasDerivAt).comp_hasFDerivAt x
      ((hu_cd.differentiable (by simp) x).hasFDerivAt)
    have hψ := hηu.mul (stdGaussianDensity_hasFDerivAt n x)
    have htr := TauCeti.trace_fderiv_smul hψ.differentiableAt (hgrad_cd.differentiable (by simp) x)
    change LinearMap.trace ℝ E (fderiv ℝ W1 x : E →ₗ[ℝ] E) = _ at htr
    rw [htr, hψ.fderiv]; simp only [add_apply, smul_apply, Pi.mul_apply, innerSL_apply_apply,
      smul_eq_mul, Function.comp_apply]
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq]; ring
  have htr_W2 (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ W2 x : E →ₗ[ℝ] E) =
        (Φ (u x) * ((n : ℝ) - ‖x‖ ^ 2) +
          η (u x) * inner ℝ x (∇ u x)) * stdGaussianDensity n x := by
    have hΦu := (hΦ_deriv (u x)).comp_hasFDerivAt x ((hu_cd.differentiable (by simp) x).hasFDerivAt)
    have htr := TauCeti.trace_fderiv_smul hΦu.differentiableAt (hV_cd.differentiable (by simp) x)
    change LinearMap.trace ℝ E (fderiv ℝ W2 x : E →ₗ[ℝ] E) = _ at htr
    rw [htr, hΦu.fderiv, trace_fderiv_stdGaussianDensity_smul_id]
    simp only [smul_apply, smul_eq_mul, Function.comp_apply, map_smul]
    rw [← inner_gradient_left, real_inner_comm (∇ u x) x]; ring
  have hx1_inner (x : E) : |inner ℝ x (∇ u x)| ≤ 1 + ‖x‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hgrad_norm x)).trans (by nlinarith [sq_nonneg (‖x‖ - 1)]))
  have hnsub_le (x : E) : |(n : ℝ) - ‖x‖ ^ 2| ≤ ((n : ℝ) + 1) * (1 + ‖x‖ ^ 2) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (sq_nonneg ‖x‖)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg ‖x‖])
  let fA : E → ℝ := fun x ↦ η (u x) * LinearMap.trace ℝ E (fderiv ℝ (∇ u) x : E →ₗ[ℝ] E) *
    stdGaussianDensity n x
  let fB : E → ℝ := fun x ↦ deriv η (u x) * ‖∇ u x‖ ^ 2 * stdGaussianDensity n x
  let fC : E → ℝ := fun x ↦ Φ (u x) * (‖x‖ ^ 2 - (n : ℝ)) * stdGaussianDensity n x
  let fD : E → ℝ := fun x ↦ η (u x) * inner ℝ x (∇ u x) * stdGaussianDensity n x
  have hdensc : Continuous (stdGaussianDensity n) := by rw [stdGaussianDensity_def]; fun_prop
  have hA_int : Integrable fA volume := by
    have hcont : Continuous fA := ((hη.continuous.comp hu_cd.continuous).mul
      (by simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
        (TauCeti.traceCLM ℝ E).continuous.comp (hgrad_cd.continuous_fderiv (by simp)))).mul hdensc
    refine ((integrable_stdGaussianDensity n).const_mul (Cη * ((n : ℝ) * Ck))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [fA]; rw [abs_mul, abs_mul,
      abs_of_nonneg (stdGaussianDensity_nonneg n x)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hCη _) (hlap_bound x) (abs_nonneg _) hCη0) (stdGaussianDensity_nonneg n x)
  have hB_int : Integrable fB volume := by
    have hcont : Continuous fB :=
      ((hη'_cont.comp hu_cd.continuous).mul (hgrad_cd.continuous.norm.pow 2)).mul hdensc
    refine ((integrable_stdGaussianDensity n).const_mul Cη').mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [fB]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ u x‖),
      abs_of_nonneg (stdGaussianDensity_nonneg n x)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hCη' _) (hgn2 x) (sq_nonneg _) hCη'0)
      (stdGaussianDensity_nonneg n x)).trans_eq (by ring)
  have hC_int : Integrable fC volume := by
    have hcont : Continuous fC := ((hΦ_cd1.continuous.comp hu_cd.continuous).mul
      ((continuous_norm.pow 2).sub continuous_const)).mul hdensc
    refine ((integrable_one_add_norm_sq_mul_stdGaussianDensity n).const_mul (CΦ * ((n : ℝ) + 1)))
      |>.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [fC]; rw [abs_mul, abs_mul, abs_of_nonneg (hΦ_nonneg _),
      abs_of_nonneg (stdGaussianDensity_nonneg n x)]
    have hnsub' : |‖x‖ ^ 2 - (n : ℝ)| ≤ ((n : ℝ) + 1) * (1 + ‖x‖ ^ 2) := by
      rw [abs_sub_comm]; exact hnsub_le x
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hΦ_le _) hnsub' (abs_nonneg _) hCΦ0)
      (stdGaussianDensity_nonneg n x)).trans_eq (by ring)
  have hD_int : Integrable fD volume := by
    have hcont : Continuous fD := ((hη.continuous.comp hu_cd.continuous).mul
      (continuous_id.inner hgrad_cd.continuous)).mul hdensc
    refine ((integrable_one_add_norm_sq_mul_stdGaussianDensity n).const_mul Cη).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [fD]; rw [abs_mul, abs_mul,
      abs_of_nonneg (stdGaussianDensity_nonneg n x)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hCη _) (hx1_inner x) (abs_nonneg _) hCη0)
      (stdGaussianDensity_nonneg n x)).trans_eq (by ring)
  have hdiv1_int : Integrable (fun x : E ↦
      LinearMap.trace ℝ E (fderiv ℝ W1 x : E →ₗ[ℝ] E)) volume :=
    ((hA_int.add hB_int).sub hD_int).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp [fA, fB, fD]; rw [htr_W1]; ring)
  have hdiv2_int : Integrable (fun x : E ↦
      LinearMap.trace ℝ E (fderiv ℝ W2 x : E →ₗ[ℝ] E)) volume :=
    (hD_int.sub hC_int).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp [fC, fD]; rw [htr_W2]; ring)
  have hsum_zero : ∫ x, (LinearMap.trace ℝ E (fderiv ℝ W1 x : E →ₗ[ℝ] E) +
      LinearMap.trace ℝ E (fderiv ℝ W2 x : E →ₗ[ℝ] E)) ∂volume = 0 := by
    rw [integral_add hdiv1_int hdiv2_int, integral_trace_fderiv_eq_zero hW1_cd hW1_int hdiv1_int,
      integral_trace_fderiv_eq_zero hW2_cd hW2_int hdiv2_int, add_zero]
  have hAB_int : Integrable (fun x ↦ fA x + fB x) volume := hA_int.add hB_int
  have hsum_pt : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W1 x : E →ₗ[ℝ] E) +
      LinearMap.trace ℝ E (fderiv ℝ W2 x : E →ₗ[ℝ] E)) = fun x ↦ (fA x + fB x) - fC x :=
    funext fun x ↦ by dsimp [fA, fB, fC]; rw [htr_W1, htr_W2]; ring
  rw [hsum_pt, integral_sub hAB_int hC_int, integral_add hA_int hB_int, sub_eq_zero] at hsum_zero
  have hA_nonneg : 0 ≤ ∫ x, fA x ∂volume := integral_nonneg fun x ↦ mul_nonneg (mul_nonneg
    (hη_nonneg _) (trace_fderiv_gradient_nonneg_of_convex
      (convexOn_normed_convolution (convexOn_infDist hKc hK hKne) hf_lip.continuous ρ)
      hu_cd x)) (stdGaussianDensity_nonneg n x)
  have hB_le_C : ∫ x : E, deriv η (u x) * ‖∇ u x‖ ^ 2 ∂γ ≤
      ∫ x : E, Φ (u x) * (‖x‖ ^ 2 - (n : ℝ)) ∂γ := by
    rw [← integral_mul_stdGaussianDensity_eq_stdGaussian,
      ← integral_mul_stdGaussianDensity_eq_stdGaussian]
    change ∫ x, fB x ∂volume ≤ ∫ x, fC x ∂volume; linarith
  have hsub_int := (memLp_sub_norm_sq n).abs.integrable one_le_two
  have hC_γ : Integrable (fun x : E ↦ Φ (u x) * (‖x‖ ^ 2 - (n : ℝ))) γ := by
    have hcont : Continuous fun x : E ↦ Φ (u x) * (‖x‖ ^ 2 - (n : ℝ)) :=
      (hΦ_cd1.continuous.comp hu_cd.continuous).mul ((continuous_norm.pow 2).sub continuous_const)
    refine (hsub_int.const_mul CΦ).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hΦ_le _) (abs_nonneg _)
  have hC_le : ∫ x : E, Φ (u x) * (‖x‖ ^ 2 - (n : ℝ)) ∂γ ≤
      CΦ * ∫ x : E, |(n : ℝ) - ‖x‖ ^ 2| ∂γ := by
    rw [← integral_const_mul]; refine integral_mono hC_γ (hsub_int.const_mul CΦ) fun x ↦ ?_
    calc Φ (u x) * (‖x‖ ^ 2 - (n : ℝ))
        ≤ Φ (u x) * |(n : ℝ) - ‖x‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (hΦ_nonneg _)
      _ ≤ CΦ * |(n : ℝ) - ‖x‖ ^ 2| := mul_le_mul_of_nonneg_right (hΦ_le _) (abs_nonneg _)
  exact hB_le_C.trans (hC_le.trans (mul_le_mul_of_nonneg_left (integral_abs_sub_norm_sq_le n) hCΦ0))

private lemma integral_deriv_mul_infDist_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hKne : K.Nonempty) {η : ℝ → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hη_nonneg : ∀ t, 0 ≤ η t) {a : ℝ} (ha : 0 < a) (hη_zero : ∀ t ≤ a, η t = 0)
    (hη_supp : HasCompactSupport η) {CΦ : ℝ} (hΦ_le : ∀ t, (∫ s in (0 : ℝ)..t, η s) ≤ CΦ) :
    ∫ x, deriv η (Metric.infDist x K)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      CΦ * Real.sqrt (2 * (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n); let γ := ProbabilityTheory.stdGaussian E
  let f : E → ℝ := fun x ↦ Metric.infDist x K
  have hf_lip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt K
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let u : ℕ → E → ℝ := fun k ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hη'_cont : Continuous (deriv η) := hη.continuous_deriv (by simp)
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bounded_above_of_compact_support hη_supp.norm
  let Cη : ℝ := max Mη 0
  have hCη (t : ℝ) : |η t| ≤ Cη := (by simpa using hMη t : |η t| ≤ Mη).trans (le_max_left Mη 0)
  obtain ⟨Mη', hMη'⟩ := hη'_cont.norm.bounded_above_of_compact_support hη_supp.deriv.norm
  let Cη' : ℝ := max Mη' 0
  have hCη' (t : ℝ) : |deriv η t| ≤ Cη' :=
    (by simpa using hMη' t : |deriv η t| ≤ Mη').trans (le_max_left Mη' 0)
  have hu_bound (k : ℕ) :
      ∫ x, deriv η (u k x) * ‖∇ (u k) x‖ ^ 2 ∂γ ≤ CΦ * Real.sqrt (2 * (n : ℝ)) :=
    integral_deriv_mul_mollified_le hKc hK hKne hη hη_nonneg ha hη_zero Cη Cη' CΦ hCη hCη'
      hΦ_le (ρ k)
  have hae_grad : ∀ᵐ x ∂γ, Tendsto (fun k : ℕ ↦ ‖∇ (u k) x‖ ^ 2) atTop
      (𝓝 (((closure K)ᶜ.indicator (1 : E → ℝ) x) ^ 2)) := by
    dsimp [γ]; rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (norm_gradient_sq_normed_convolution_ae_tendsto hKne)
  have hae_u (x : E) : Tendsto (fun k : ℕ ↦ u k x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hf_lip.continuous x
  have hη'_zero : deriv η 0 = 0 := by
    have hev : η =ᶠ[𝓝 (0 : ℝ)] 0 := Filter.eventually_of_mem (Iio_mem_nhds ha) fun t ht ↦
      hη_zero t (le_of_lt ht)
    rw [hev.deriv_eq]; simp
  have htend_lhs : Tendsto (fun k : ℕ ↦ ∫ x, deriv η (u k x) * ‖∇ (u k) x‖ ^ 2 ∂γ) atTop
      (𝓝 (∫ x, deriv η (f x) ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : E ↦ Cη') ?_ (integrable_const Cη')
      ?_ ?_
    · intro k
      have huk_cd : ContDiff ℝ (∞ : ℕ∞ω) (u k) := (ρ k).hasCompactSupport_normed
        |>.contDiff_convolution_left (lsmul ℝ ℝ) (ρ k).contDiff_normed
          hf_lip.continuous.locallyIntegrable
      have hgrad_cd : ContDiff ℝ 1 (∇ (u k)) :=
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).contDiff.comp
          (huk_cd.fderiv_right (m := 1) (by simp))
      exact ((hη'_cont.comp huk_cd.continuous).mul
        (hgrad_cd.continuous.norm.pow 2)).aestronglyMeasurable
    · intro k; refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ (u k) x‖)]
      have hgn : ‖∇ (u k) x‖ ≤ 1 := norm_gradient_normed_convolution_le hf_lip (ρ k) x
      have hgn2 : ‖∇ (u k) x‖ ^ 2 ≤ 1 := by have := hgn; nlinarith [norm_nonneg (∇ (u k) x)]
      exact (mul_le_mul (hCη' _) hgn2 (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
    · filter_upwards [hae_grad] with x hx
      have h1 : Tendsto (fun k : ℕ ↦ deriv η (u k x)) atTop (𝓝 (deriv η (f x))) :=
        (hη'_cont.tendsto (f x)).comp (hae_u x)
      have hlim : deriv η (f x) * ((closure K)ᶜ.indicator (1 : E → ℝ) x) ^ 2 = deriv η (f x) := by
        by_cases hcl : x ∈ closure K
        · dsimp [f]; rw [(Metric.mem_closure_iff_infDist_zero hKne).mp hcl, hη'_zero, zero_mul]
        · simp [hcl]
      rw [← hlim]; exact h1.mul hx
  exact le_of_tendsto htend_lhs (Filter.Eventually.of_forall hu_bound)

/-! ### 5. Step/Hat Test Function `η`, Thickening Bound, and Compact Ball Theorem -/

private lemma exists_hat_eta {δ' ε : ℝ} (hε : 0 < ε) (hε3 : 3 * ε < δ')
    {K_N : ℕ} (hKN : 1 ≤ K_N) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (∞ : ℕ∞ω) η ∧ (∀ t, 0 ≤ η t) ∧ (∀ t ≤ ε, η t = 0) ∧
      HasCompactSupport η ∧ (∀ t, (∫ s in (0 : ℝ)..t, η s) ≤ ((K_N : ℝ) + 1) * δ') ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ (∞ : ℕ∞ω) g ∧ (∀ s, 0 ≤ g s) ∧
        (∀ s, g s ≤ 1 / (δ' - 2 * ε)) ∧ (∀ s, ε ≤ s → s ≤ δ' - ε → 1 / δ' ≤ g s) ∧
        (∀ t, g (t - ε) ≤ deriv η t + 1 / ((K_N : ℝ) * (δ' - 2 * ε))) := by
  have hδ' : 0 < δ' := by linarith
  let h : ℝ → ℝ := fun s ↦
    Real.smoothTransition (s / ε) * (1 - Real.smoothTransition ((s - (δ' - ε)) / ε))
  have hh_cd : ContDiff ℝ (∞ : ℕ∞ω) h :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const ε)))
  have hh_nn (s : ℝ) : 0 ≤ h s :=
    mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have hh_le1 (s : ℝ) : h s ≤ 1 :=
    (mul_le_mul (Real.smoothTransition.le_one _) (sub_le_self _ (Real.smoothTransition.nonneg _))
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) zero_le_one).trans_eq (one_mul 1)
  have hh_zL {s : ℝ} (hs : s ≤ 0) : h s = 0 := by
    dsimp [h]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le),
      zero_mul]
  have hh_zR {s : ℝ} (hs : δ' ≤ s) : h s = 0 := by
    have hsε : 1 ≤ (s - (δ' - ε)) / ε := (one_le_div hε).mpr (by linarith)
    dsimp [h]; rw [Real.smoothTransition.one_of_one_le hsε, sub_self, mul_zero]
  have hh_one {s : ℝ} (hs1 : ε ≤ s) (hs2 : s ≤ δ' - ε) : h s = 1 := by
    dsimp [h]; rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hs1),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      sub_zero, mul_one]
  let I : ℝ := ∫ s in (0 : ℝ)..δ', h s
  have hI_ge : δ' - 2 * ε ≤ I := by
    have hi1 := hh_cd.continuous.intervalIntegrable (μ := volume) 0 ε
    have hi2 := hh_cd.continuous.intervalIntegrable (μ := volume) ε (δ' - ε)
    have hi3 := hh_cd.continuous.intervalIntegrable (μ := volume) (δ' - ε) δ'
    have hsplit : I = (∫ s in (0 : ℝ)..ε, h s) + (∫ s in ε..(δ' - ε), h s) +
        (∫ s in (δ' - ε)..δ', h s) := by
      dsimp [I]; rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hmid : ∫ s in ε..(δ' - ε), h s = δ' - 2 * ε := by
      rw [intervalIntegral.integral_congr fun s hs ↦
        hh_one (by rw [Set.uIcc_of_le (by linarith)] at hs; exact hs.1)
          (by rw [Set.uIcc_of_le (by linarith)] at hs; exact hs.2),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith [intervalIntegral.integral_nonneg (μ := volume) hε.le fun s _ ↦ hh_nn s,
      intervalIntegral.integral_nonneg (μ := volume) (by linarith : δ' - ε ≤ δ') fun s _ ↦ hh_nn s]
  have hI_pos : 0 < I := by linarith
  have hI_le : I ≤ δ' :=
    (intervalIntegral.integral_mono_on hδ'.le (hh_cd.continuous.intervalIntegrable 0 δ')
      intervalIntegrable_const fun s _ ↦ hh_le1 s).trans_eq (by simp)
  let g : ℝ → ℝ := fun s ↦ h s / I
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := hh_cd.div_const I
  have hg_nn (s : ℝ) : 0 ≤ g s := div_nonneg (hh_nn s) hI_pos.le
  have hg_le (s : ℝ) : g s ≤ 1 / (δ' - 2 * ε) :=
    (div_le_div_of_nonneg_right (hh_le1 s) hI_pos.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by linarith) hI_ge)
  have hg_zL {s : ℝ} (hs : s ≤ 0) : g s = 0 := by simp [g, hh_zL hs]
  have hg_zR {s : ℝ} (hs : δ' ≤ s) : g s = 0 := by simp [g, hh_zR hs]
  have hg_ge {s : ℝ} (hs1 : ε ≤ s) (hs2 : s ≤ δ' - ε) : 1 / δ' ≤ g s := by
    dsimp [g]; rw [hh_one hs1 hs2]; exact div_le_div_of_nonneg_left zero_le_one hI_pos hI_le
  have hg_int1 : ∫ s in (0 : ℝ)..δ', g s = 1 := by
    dsimp [g]; rw [intervalIntegral.integral_div]; exact div_self hI_pos.ne'
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_deriv (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
  have hG_cd : ContDiff ℝ (∞ : ℕ∞ω) G := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hG_deriv t).differentiableAt,
      by have : deriv G = g := funext fun t ↦ (hG_deriv t).deriv; rw [this]; exact hg_cd⟩
  have hG_zero {t : ℝ} (ht : t ≤ 0) : G t = 0 := by
    dsimp [G]; rw [intervalIntegral.integral_symm,
      intervalIntegral_eq_zero_of_eqOn ht fun s hs ↦ hg_zL hs.2, neg_zero]
  have hG_one {t : ℝ} (ht : δ' ≤ t) : G t = 1 := by
    dsimp [G]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cd.continuous.intervalIntegrable 0 δ') (hg_cd.continuous.intervalIntegrable δ' t),
      hg_int1, intervalIntegral_eq_zero_of_eqOn ht fun s hs ↦ hg_zR hs.1, add_zero]
  have hG_mono : Monotone G := fun x y hxy ↦ by
    dsimp [G]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cd.continuous.intervalIntegrable (μ := volume) 0 x)
      (hg_cd.continuous.intervalIntegrable (μ := volume) x y)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun s _ ↦ hg_nn s)
  have hG_nn (t : ℝ) : 0 ≤ G t :=
    if ht : 0 ≤ t then (hG_zero le_rfl).symm.trans_le (hG_mono ht)
    else (hG_zero (le_of_not_ge ht)).ge
  have hG_le1 (t : ℝ) : G t ≤ 1 :=
    if ht : t ≤ δ' then (hG_mono ht).trans_eq (hG_one le_rfl)
    else (hG_one (le_of_not_ge ht)).le
  let tj : ℕ → ℝ := fun j ↦ ε + (j : ℝ) * δ'
  let η : ℝ → ℝ := fun t ↦ G (t - ε) - (1 / (K_N : ℝ)) * ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j)
  have hKN_pos : (0 : ℝ) < K_N := by positivity
  have hcard : (Finset.Icc 1 K_N).card = K_N := by simp
  have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η :=
    (hG_cd.comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_const.mul (ContDiff.sum fun j _ ↦ hG_cd.comp (contDiff_id.sub contDiff_const)))
  have hη_deriv (t : ℝ) :
      deriv η t = g (t - ε) - (1 / (K_N : ℝ)) * ∑ j ∈ Finset.Icc 1 K_N, g (t - tj j) := by
    have h1 := (hG_deriv (t - ε)).comp t ((hasDerivAt_id t).sub_const ε)
    have h2 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.Icc 1 K_N) ↦
      (hG_deriv (t - tj j)).comp t ((hasDerivAt_id t).sub_const (tj j))
    have h3 := (h1.sub (h2.const_mul (1 / (K_N : ℝ)))).deriv
    simp only [Function.comp_def, mul_one] at h3; exact h3
  have hη_nn (t : ℝ) : 0 ≤ η t := by
    have hsum : ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j) ≤ ∑ _j ∈ Finset.Icc 1 K_N, G (t - ε) :=
      Finset.sum_le_sum fun j _ ↦ hG_mono (sub_le_sub_left
        (by dsimp [tj]; linarith [mul_nonneg (Nat.cast_nonneg j) hδ'.le]) t)
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    have hdiv : (1 / (K_N : ℝ)) * ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j) ≤ G (t - ε) :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hKN_pos.ne'])
    dsimp [η]; linarith
  have hη_le1 (t : ℝ) : η t ≤ 1 := by
    have hmul : 0 ≤ (1 / (K_N : ℝ)) * ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hG_nn _)
    dsimp [η]; linarith [hG_le1 (t - ε)]
  have hη_zL {t : ℝ} (ht : t ≤ ε) : η t = 0 := by
    have h1 : G (t - ε) = 0 := hG_zero (by linarith)
    have h2 : ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j) = 0 := Finset.sum_eq_zero fun j _ ↦ hG_zero
      (by have : 0 ≤ (j : ℝ) * δ' := mul_nonneg (Nat.cast_nonneg j) hδ'.le; dsimp [tj]; linarith)
    dsimp [η]; rw [h1, h2]; ring
  have hη_zR {t : ℝ} (ht : ε + ((K_N : ℝ) + 1) * δ' ≤ t) : η t = 0 := by
    have h1 : G (t - ε) = 1 := hG_one (by
      nlinarith [Nat.cast_nonneg (α := ℝ) K_N])
    have h2 : ∑ j ∈ Finset.Icc 1 K_N, G (t - tj j) = (K_N : ℝ) :=
      (Finset.sum_congr rfl fun j hj ↦ hG_one (by
        have hjle : (j : ℝ) ≤ K_N := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
        have : ((j : ℝ) + 1) * δ' ≤ ((K_N : ℝ) + 1) * δ' :=
          mul_le_mul_of_nonneg_right (by linarith) hδ'.le
        dsimp [tj]; linarith)).trans (by simp [hcard])
    dsimp [η]; rw [h1, h2]; field_simp [hKN_pos.ne']; ring
  have hη_supp : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := ε) (b := ε + ((K_N : ℝ) + 1) * δ')) fun t ht ↦
    ⟨by by_contra hlt; exact ht (hη_zL (le_of_not_ge hlt)),
      by by_contra hgt; exact ht (hη_zR (le_of_not_ge hgt))⟩
  have hΦ_le (t : ℝ) : (∫ s in (0 : ℝ)..t, η s) ≤ ((K_N : ℝ) + 1) * δ' := by
    let B := ε + ((K_N : ℝ) + 1) * δ'
    have hεB : ε ≤ B := by dsimp [B]; nlinarith [Nat.cast_nonneg (α := ℝ) K_N]
    have hIB : ∫ s in (0 : ℝ)..B, η s ≤ ((K_N : ℝ) + 1) * δ' := by
      have hi2 := hη_cd.continuous.intervalIntegrable (μ := volume) ε B
      have hle := intervalIntegral.integral_mono_on hεB hi2 intervalIntegrable_const
        fun s _ ↦ hη_le1 s
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hη_cd.continuous.intervalIntegrable (μ := volume) 0 ε) hi2,
        intervalIntegral_eq_zero_of_eqOn hε.le fun s hs ↦ hη_zL hs.2, zero_add]
      exact hle.trans_eq (by simp [B])
    by_cases htB : t ≤ B
    · have hsub := intervalIntegral.integral_interval_sub_left
        (hη_cd.continuous.intervalIntegrable (μ := volume) 0 B)
        (hη_cd.continuous.intervalIntegrable (μ := volume) 0 t)
      linarith [intervalIntegral.integral_nonneg (μ := volume) htB fun s _ ↦ hη_nn s]
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hη_cd.continuous.intervalIntegrable 0 B) (hη_cd.continuous.intervalIntegrable B t),
        intervalIntegral_eq_zero_of_eqOn (le_of_not_ge htB) fun s hs ↦ hη_zR hs.1, add_zero]
      exact hIB
  have hsum_disj (t : ℝ) : ∑ j ∈ Finset.Icc 1 K_N, g (t - tj j) ≤ 1 / (δ' - 2 * ε) := by
    by_cases hex : ∃ j ∈ Finset.Icc 1 K_N, g (t - tj j) ≠ 0
    · obtain ⟨j₀, hj₀, hne₀⟩ := hex
      rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by
        by_contra hne
        have hmem (k : ℕ) (hk : g (t - tj k) ≠ 0) : tj k < t ∧ t < tj k + δ' :=
          ⟨by by_contra hle; exact hk (hg_zL (by linarith)),
            by by_contra hle; exact hk (hg_zR (by linarith))⟩
        have h1 := hmem j₀ hne₀; have h2 := hmem j hne
        rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
        · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
          have : tj j + δ' ≤ tj j₀ := by dsimp [tj]; nlinarith
          linarith [h1.1, h2.2]
        · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
          have : tj j₀ + δ' ≤ tj j := by dsimp [tj]; nlinarith
          linarith [h1.2, h2.1]) (fun abs ↦ absurd hj₀ abs)]
      exact hg_le (t - tj j₀)
    · push Not at hex; rw [Finset.sum_eq_zero hex]; exact div_nonneg zero_le_one (by linarith)
  have hpt_g (t : ℝ) : g (t - ε) ≤ deriv η t + 1 / ((K_N : ℝ) * (δ' - 2 * ε)) := by
    rw [hη_deriv]
    have hδ'ε : (K_N : ℝ) * (δ' - 2 * ε) ≠ 0 := mul_ne_zero hKN_pos.ne' (by linarith)
    have h1 : (1 / (K_N : ℝ)) * ∑ j ∈ Finset.Icc 1 K_N, g (t - tj j) ≤
        1 / ((K_N : ℝ) * (δ' - 2 * ε)) :=
      (mul_le_mul_of_nonneg_left (hsum_disj t) (by positivity)).trans_eq (by field_simp [hδ'ε])
    linarith
  exact ⟨η, hη_cd, hη_nn, fun _ ht ↦ hη_zL ht, hη_supp, hΦ_le,
    g, hg_cd, hg_nn, hg_le, fun _ h1 h2 ↦ hg_ge h1 h2, hpt_g⟩

private lemma gaussianVol_thickening_sdiff_div_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hKne : K.Nonempty) {δ' : ℝ} (hδ' : 0 < δ') {K_N : ℕ} (hKN : 1 ≤ K_N) :
    gaussianVol n (Metric.thickening δ' K \ K) / δ' ≤
      1 / ((K_N : ℝ) * δ') + ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n); let γ := ProbabilityTheory.stdGaussian E
  let f : E → ℝ := fun x ↦ Metric.infDist x K
  have hf_cont : Continuous f := Metric.continuous_infDist_pt K
  have hstep (ε : ℝ) (hε : 0 < ε) (hε3 : 3 * ε < δ') :
      (1 / δ') * gaussianVol n {x : E | 2 * ε ≤ f x ∧ f x ≤ δ' - ε} ≤
        1 / ((K_N : ℝ) * (δ' - 2 * ε)) + ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ)) := by
    obtain ⟨η, hη_cd, hη_nn, hη_zero, hη_supp, hΦ_le,
      g, hg_cd, hg_nn, hg_le, hg_ge, hpt_g⟩ := exists_hat_eta hε hε3 hKN
    have hdiv_ineq := integral_deriv_mul_infDist_le hKc hK hKne hη_cd hη_nn hε
      hη_zero hη_supp hΦ_le
    let S : Set E := {x : E | 2 * ε ≤ f x ∧ f x ≤ δ' - ε}
    have hS_meas : MeasurableSet S := ((isClosed_le continuous_const hf_cont).inter
      (isClosed_le hf_cont continuous_const)).measurableSet
    have hS_lower (x : E) : S.indicator (fun _ ↦ 1 / δ') x ≤ g (f x - ε) := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact hg_ge _ (by linarith [hx.1]) (by linarith [hx.2])
      · rw [indicator_of_notMem hx]; exact hg_nn _
    have hg_int : Integrable (fun x : E ↦ g (f x - ε)) γ :=
      Integrable.of_bound
        (hg_cd.continuous.comp (hf_cont.sub continuous_const)).aestronglyMeasurable
        (1 / (δ' - 2 * ε)) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le _)
    have hη'_int : Integrable (fun x : E ↦ deriv η (f x)) γ := by
      obtain ⟨M', hM'⟩ := (hη_cd.continuous_deriv (by simp)).norm.bounded_above_of_compact_support
        hη_supp.deriv.norm
      exact Integrable.of_bound
        ((hη_cd.continuous_deriv (by simp)).comp hf_cont).aestronglyMeasurable
        M' (Filter.Eventually.of_forall fun x ↦ by simpa using hM' (f x))
    have h1 : (1 / δ') * gaussianVol n S ≤ ∫ x : E, g (f x - ε) ∂γ := by
      rw [show (1 / δ') * gaussianVol n S = ∫ x : E, S.indicator (fun _ ↦ 1 / δ') x ∂γ by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm,
          gaussianVol_apply, measureReal_def]]
      exact integral_mono ((integrable_const (1 / δ')).indicator hS_meas) hg_int hS_lower
    have h2 : ∫ x : E, g (f x - ε) ∂γ ≤
        ∫ x : E, deriv η (f x) ∂γ + 1 / ((K_N : ℝ) * (δ' - 2 * ε)) := by
      rw [show (1 / ((K_N : ℝ) * (δ' - 2 * ε))) = ∫ _ : E, (1 / ((K_N : ℝ) * (δ' - 2 * ε))) ∂γ
        by simp, ← integral_add hη'_int (integrable_const _)]
      exact integral_mono hg_int (hη'_int.add (integrable_const _)) fun x ↦ hpt_g (f x)
    linarith
  let eps : ℕ → ℝ := fun m ↦ δ' / (4 * ((m : ℝ) + 1))
  let S : ℕ → Set E := fun m ↦ {x : E | 2 * eps m ≤ f x ∧ f x ≤ δ' - eps m}
  have heps_pos (m : ℕ) : 0 < eps m := by dsimp [eps]; positivity
  have heps3 (m : ℕ) : 3 * eps m < δ' := by
    dsimp [eps]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hS_mono : Monotone S := fun i j hij x hx ↦ by
    have hle : eps j ≤ eps i := div_le_div_of_nonneg_left hδ'.le (by positivity) (by gcongr)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hS_union : (⋃ m : ℕ, S m) = Metric.thickening δ' K \ K := by
    ext x; simp only [mem_iUnion, Set.mem_sdiff, S, mem_ofPred_eq]; constructor
    · rintro ⟨m, hm1, hm2⟩
      refine ⟨(Metric.mem_thickening_iff_infDist_lt hKne).mpr (by linarith [heps_pos m]),
        fun hxK ↦ by have := Metric.infDist_zero_of_mem hxK; linarith [heps_pos m]⟩
    · rintro ⟨hxth, hxK⟩
      have hlt : f x < δ' := (Metric.mem_thickening_iff_infDist_lt hKne).mp hxth
      have hpos : 0 < f x := lt_of_le_of_ne Metric.infDist_nonneg fun heq ↦ by
        have hcl := (Metric.mem_closure_iff_infDist_zero hKne).mpr heq.symm
        rw [hK.isClosed.closure_eq] at hcl; exact hxK hcl
      obtain ⟨m, hm⟩ := exists_nat_gt (δ' / (2 * min (f x) (δ' - f x)))
      have hmin : 0 < min (f x) (δ' - f x) := lt_min hpos (sub_pos.mpr hlt)
      have h2 : δ' < (m : ℝ) * (2 * min (f x) (δ' - f x)) := (div_lt_iff₀ (by positivity)).mp hm
      refine ⟨m, ?_, ?_⟩
      · have hmin1 : min (f x) (δ' - f x) ≤ f x := min_le_left _ _
        have h4 : 2 * eps m = δ' / (2 * ((m : ℝ) + 1)) := by dsimp [eps]; field_simp; ring
        rw [h4, div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      · have hmin2 : min (f x) (δ' - f x) ≤ δ' - f x := min_le_right _ _
        have : eps m ≤ δ' - f x := by
          dsimp [eps]; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlhs_lim : Tendsto (fun m : ℕ ↦ (1 / δ') * gaussianVol n (S m)) atTop
      (𝓝 ((1 / δ') * gaussianVol n (Metric.thickening δ' K \ K))) := by
    have hmeas_lim : Tendsto (fun m : ℕ ↦ γ (S m)) atTop (𝓝 (γ (Metric.thickening δ' K \ K))) := by
      rw [← hS_union]; exact tendsto_measure_iUnion_atTop hS_mono
    simp only [gaussianVol_apply, measureReal_def]
    exact tendsto_const_nhds.mul ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      hmeas_lim)
  have hrhs_lim : Tendsto (fun m : ℕ ↦
        1 / ((K_N : ℝ) * (δ' - 2 * eps m)) + ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ)))
      atTop (𝓝 (1 / ((K_N : ℝ) * δ') + ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ)))) := by
    have hdenom : Tendsto (fun m : ℕ ↦ (K_N : ℝ) * (δ' - 2 * eps m)) atTop
        (𝓝 ((K_N : ℝ) * δ')) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul heps_lim))
    exact (tendsto_const_nhds.div hdenom (by positivity)).add tendsto_const_nhds
  simpa [div_eq_inv_mul] using le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.Eventually.of_forall fun m ↦ hstep (eps m) (heps_pos m) (heps3 m))

private lemma convex_ae_eq_closure_volume {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) : K =ᵐ[volume] closure K :=
  ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 subset_closure, measure_empty],
    measure_mono_null (t := frontier K)
      (fun x (hx : x ∈ closure K \ K) ↦ ⟨hx.1, fun hxi ↦ hx.2 (interior_subset hxi)⟩)
      (hK.addHaar_frontier volume)⟩

private lemma locallyIntegrableOn_indicator_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    LocallyIntegrableOn (K.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume := by
  intro x hx
  obtain ⟨s, hs, hInt⟩ := ((locallyIntegrable_const (μ := volume) (1 : ℝ)).indicator
    (isClosed_closure (s := K)).measurableSet).locallyIntegrableOn _ x hx
  exact ⟨s, hs, hInt.congr_fun_ae (ae_restrict_of_ae
    ((convex_ae_eq_closure_volume hK).mono fun x hx ↦ by
      by_cases h : x ∈ K
      · simp [h, hx.mp h]
      · simp [h, show x ∉ closure K from fun hc ↦ h (hx.mpr hc)]))⟩

private lemma exists_totalVariationOn_ne_top_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsCompact C)
    (_ : C ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
      C ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume U (K.indicator 1) ≠ ⊤ := by
  obtain ⟨r, _, hCr⟩ := hC.isBounded.subset_ball_lt 0 0
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  refine ⟨U, hCr, ?_⟩; rw [← TauCeti.perimeter_def]
  have hinter : K ∩ (U : Set (EuclideanSpace ℝ (Fin n))) =
      (K ∩ Metric.ball 0 r) ∩ (U : Set (EuclideanSpace ℝ (Fin n))) := by ext x; simp [U]
  rw [TauCeti.perimeter_congr_of_inter_eq hinter]
  exact ne_of_lt ((TauCeti.perimeter_mono le_top).trans_lt
    ((hK.inter (convex_ball 0 r)).perimeter_lt_top (isBounded_ball.subset inter_subset_right)))

private lemma integrable_stdGaussianDensity_variationMeasure_of_compact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K) :
    Integrable (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦ stdGaussianDensity n y)
      (TauCeti.variationMeasure volume ⊤ (K.indicator 1)) := by
  have hσ_fin : TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (K.indicator 1) univ < ⊤ := by
    rw [TauCeti.variationMeasure_univ (locallyIntegrableOn_indicator_of_convex hKc)
      (exists_totalVariationOn_ne_top_of_convex hKc), ← TauCeti.perimeter_def]
    exact hKc.perimeter_lt_top hK.isBounded
  have : IsFiniteMeasure (TauCeti.variationMeasure volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)) := ⟨hσ_fin⟩
  refine Integrable.of_bound
    ((measurable_stdGaussianDensity n).comp continuous_subtype_val.measurable).aestronglyMeasurable
    ((2 * Real.pi) ^ (-(n : ℝ) / 2)) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (stdGaussianDensity_nonneg n y), stdGaussianDensity_apply]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num)))

private lemma ofReal_gaussianSurfaceArea_eq_lintegral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hint : Integrable (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦ stdGaussianDensity n y)
      (TauCeti.variationMeasure volume ⊤ (K.indicator 1))) :
    ENNReal.ofReal (gaussianSurfaceArea n K) =
      ∫⁻ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal (stdGaussianDensity n y)
        ∂TauCeti.variationMeasure volume ⊤ (K.indicator 1) := by
  rw [gaussianSurfaceArea_apply, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
      stdGaussianDensity_nonneg n y) hint.aestronglyMeasurable]
  refine ENNReal.ofReal_toReal ?_
  have hfi := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_def, show (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
      ‖stdGaussianDensity n y‖ₑ) = fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ↦
      ENNReal.ofReal (stdGaussianDensity n y) from
    funext fun y ↦ Real.eNorm_eq_ofReal (stdGaussianDensity_nonneg n y)] at hfi
  exact hfi.ne

private lemma gaussianSurfaceArea_le_of_eventually_thickening_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K)
    {M : ℝ} (hM : ∀ᶠ s : ℝ in 𝓝[>] 0, gaussianVol n (Metric.thickening s K \ K) / s ≤ M) :
    gaussianSurfaceArea n K ≤ M := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM
  obtain ⟨δ, hδ, hMδ⟩ := hM; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let u : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + (N : ℝ) + 1)
  have hu_pos (m : ℕ) : 0 < u m := by dsimp [u]; positivity
  have hu_lt_δ (m : ℕ) : u m < δ := by
    dsimp [u]; rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_tendsto : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall hu_pos⟩
  have hu_bound (m : ℕ) : gaussianVol n (Metric.thickening (u m) K \ K) / u m ≤ M :=
    hMδ (by rw [dist_zero_right, Real.norm_of_nonneg (hu_pos m).le]; exact hu_lt_δ m) (hu_pos m)
  have hM0 : 0 ≤ M := (div_nonneg (gaussianVol_nonneg n _) (hu_pos 0).le).trans (hu_bound 0)
  let σ := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K.indicator 1)
  have hGSA_enn := ofReal_gaussianSurfaceArea_eq_lintegral
    (integrable_stdGaussianDensity_variationMeasure_of_compact hKc hK)
  have hlevel (c : ℝ) (_ : c ∈ Ioi (0 : ℝ)) :
      σ {y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) | c < stdGaussianDensity n y} ≤
        liminf (fun m : ℕ ↦ (volume.restrict (Metric.thickening (u m) K \ K))
          {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
          ENNReal.ofReal (u m)) atTop := by
    let U : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨{x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x},
        isOpen_lt continuous_const (by rw [stdGaussianDensity_def]; fun_prop)⟩
    change σ ((↑) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin n)))) ≤ _
    rw [TauCeti.variationMeasure_preimage_coe (locallyIntegrableOn_indicator_of_convex hKc)
      (exists_totalVariationOn_ne_top_of_convex hKc) le_top, ← TauCeti.perimeter_def]
    have hper := TauCeti.perimeter_closure_le_liminf_measure_thickening_sdiff_div (μ := volume) U K
    rw [hK.isClosed.closure_eq] at hper
    have hcomp : liminf (fun ε : ℝ ↦
        volume ((Metric.thickening ε K \ K) ∩ (U : Set (EuclideanSpace ℝ (Fin n)))) /
          ENNReal.ofReal ε) (𝓝[>] 0) ≤
        liminf (fun m : ℕ ↦ volume ((Metric.thickening (u m) K \ K) ∩
          (U : Set (EuclideanSpace ℝ (Fin n)))) / ENNReal.ofReal (u m)) atTop := by
      rw [Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun _ ha ↦ hu_tendsto.eventually ha
    refine (hper.trans hcomp).trans_eq (congrArg (fun g ↦ liminf g atTop) (funext fun m ↦ ?_))
    congr 1; rw [Measure.restrict_apply (isOpen_lt continuous_const
      (by rw [stdGaussianDensity_def]; fun_prop)).measurableSet, inter_comm]; rfl
  have hcav (m : ℕ) : (∫⁻ c in Ioi (0 : ℝ),
      (volume.restrict (Metric.thickening (u m) K \ K))
        {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
        ENNReal.ofReal (u m)) ≤ ENNReal.ofReal M := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hu_pos m)).ne'),
      ← lintegral_eq_lintegral_meas_lt (volume.restrict (Metric.thickening (u m) K \ K))
        (Filter.Eventually.of_forall fun x ↦ stdGaussianDensity_nonneg n x)
        (measurable_stdGaussianDensity n).aemeasurable, ← div_eq_mul_inv]
    have hsdiff_eq :
        (∫⁻ x in Metric.thickening (u m) K \ K, ENNReal.ofReal (stdGaussianDensity n x) ∂volume) =
          ENNReal.ofReal (gaussianVol n (Metric.thickening (u m) K \ K)) := by
      rw [← MeasureTheory.withDensity_apply _
          (Metric.isOpen_thickening.measurableSet.diff hK.measurableSet),
        ← stdGaussian_eq_withDensity]
      simp only [gaussianVol_apply, measureReal_def]
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hsdiff_eq, ← ENNReal.ofReal_div_of_pos (hu_pos m)]
    exact ENNReal.ofReal_le_ofReal (hu_bound m)
  have henn : ENNReal.ofReal (gaussianSurfaceArea n K) ≤ ENNReal.ofReal M := by
    rw [hGSA_enn, lintegral_eq_lintegral_meas_lt σ
      (Filter.Eventually.of_forall fun y ↦ stdGaussianDensity_nonneg n y)
      ((measurable_stdGaussianDensity n).comp continuous_subtype_val.measurable).aemeasurable]
    calc (∫⁻ c in Ioi (0 : ℝ),
            σ {y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) | c < stdGaussianDensity n y})
        ≤ (∫⁻ c in Ioi (0 : ℝ), liminf (fun m : ℕ ↦
            (volume.restrict (Metric.thickening (u m) K \ K))
              {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
              ENNReal.ofReal (u m)) atTop) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hlevel)
      _ ≤ liminf (fun m : ℕ ↦ ∫⁻ c in Ioi (0 : ℝ),
            (volume.restrict (Metric.thickening (u m) K \ K))
              {x : EuclideanSpace ℝ (Fin n) | c < stdGaussianDensity n x} /
              ENNReal.ofReal (u m)) atTop := by
          refine lintegral_liminf_le fun m ↦ ?_; simp_rw [div_eq_mul_inv]
          exact (Antitone.measurable fun _ _ hle ↦
            measure_mono fun _ hx ↦ lt_of_le_of_lt hle hx).mul_const _
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal M) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hcav)
      _ = ENNReal.ofReal M := liminf_const _
  exact (ENNReal.ofReal_le_ofReal_iff hM0).mp henn

private lemma compact_convex_gaussianSurfaceArea_le_two_rpow {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hKne : K.Nonempty) :
    gaussianSurfaceArea n K ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  let B : ℝ := (2 : ℝ) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)
  refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
  refine gaussianSurfaceArea_le_of_eventually_thickening_le hKc hK ?_
  have hn0 : (0 : ℝ) < (2 * (n : ℝ)) := by positivity
  let T : ℝ := (2 * (n : ℝ)) ^ (-(1 : ℝ) / 4); have hT : 0 < T := Real.rpow_pos_of_pos hn0 _
  have hT_inv : 1 / T = (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    dsimp [T]; rw [one_div, ← Real.rpow_neg hn0.le]; congr 1; ring
  have hT_sqrt : T * Real.sqrt (2 * (n : ℝ)) = (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    dsimp [T]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; congr 1; ring
  have htwo_sum : (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) + (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) = B := by
    calc (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) + (2 * (n : ℝ)) ^ ((1 : ℝ) / 4)
        = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Real.rpow_one, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]; ring
      _ = B := by rw [← Real.rpow_add two_pos]; norm_num [B]
  let η0 : ℝ := M - B; have hη0 : 0 < η0 := sub_pos.mpr hM
  let δ0 : ℝ := η0 / (2 * Real.sqrt (2 * (n : ℝ)))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη0 (by positivity) : 0 < δ0)] with δ' ⟨hδ'0, hδ'lt⟩
  let K_N : ℕ := Nat.ceil (T / δ'); have hKN : 1 ≤ K_N := Nat.one_le_ceil_iff.mpr (div_pos hT hδ'0)
  have hvol := gaussianVol_thickening_sdiff_div_le hKc hK hKne hδ'0 hKN
  have hKN_ge : T ≤ (K_N : ℝ) * δ' := (div_le_iff₀ hδ'0).mp (Nat.le_ceil _)
  have hKN_lt : (K_N : ℝ) * δ' < T + δ' :=
    (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hT hδ'0).le) hδ'0).trans_eq
      (by field_simp [hδ'0.ne'])
  have hterm1 : 1 / ((K_N : ℝ) * δ') ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← hT_inv]; exact div_le_div_of_nonneg_left zero_le_one hT hKN_ge
  have hterm2 : ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ)) ≤
      (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) + η0 := by
    have h1 : ((K_N : ℝ) + 1) * δ' ≤ T + 2 * δ' := by linarith
    have h3 : δ' * (2 * Real.sqrt (2 * (n : ℝ))) < η0 :=
      (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 * (n : ℝ)))).mp hδ'lt
    calc ((K_N : ℝ) + 1) * δ' * Real.sqrt (2 * (n : ℝ))
        ≤ (T + 2 * δ') * Real.sqrt (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) + 2 * δ' * Real.sqrt (2 * (n : ℝ)) := by
          rw [add_mul, hT_sqrt]
      _ ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / 4) + η0 := by linarith
  linarith

/-! ### 6. General Convex Sets and Ball's Theorem (`thm:ball`) -/

/-- **Ball's inequality** with explicit constant $2^{5/4}$: for every $n \ge 1$ and every convex
set $K \subseteq \mathbb{R}^n$, $\mathrm{GSA}(K) \le 2^{5/4} n^{1/4}$. -/
theorem convex_gaussianSurfaceArea_le_two_rpow {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    gaussianSurfaceArea n K ≤ (2 : ℝ) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  let B : ℝ := (2 : ℝ) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hB0 : 0 ≤ B := by positivity
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [gaussianSurfaceArea_empty]; exact hB0
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.variationMeasure volume (⊤ : Opens E) (K.indicator 1)
  let R : ℕ → ℝ := fun m ↦ (Nat.ceil ‖x₀‖ : ℝ) + (m : ℝ) + 1
  have hR_mono : Monotone R := fun i j hij ↦ by dsimp [R]; gcongr
  let Km : ℕ → Set E := fun m ↦ closure K ∩ Metric.closedBall 0 (R m)
  have hKm_conv (m : ℕ) : Convex ℝ (Km m) := hK.closure.inter (convex_closedBall 0 (R m))
  have hKm_comp (m : ℕ) : IsCompact (Km m) :=
    (isCompact_closedBall 0 (R m)).inter_left isClosed_closure
  have hKm_ne (m : ℕ) : (Km m).Nonempty := ⟨x₀, subset_closure hx₀, by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith [Nat.le_ceil ‖x₀‖]⟩
  let Um : ℕ → Opens E := fun m ↦ ⟨Metric.ball 0 (R m), Metric.isOpen_ball⟩
  let Bm : ℕ → Set (⊤ : Opens E) := fun m ↦ ((↑) : (⊤ : Opens E) → E) ⁻¹' Metric.ball 0 (R m)
  have hBm_mono : Monotone Bm := fun i j hij y hy ↦ by
    simp only [Bm, mem_preimage, Metric.mem_ball, dist_zero_right] at hy ⊢
    exact hy.trans_le (hR_mono hij)
  have hBm_union : (⋃ m : ℕ, Bm m) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true, Bm, mem_preimage, Metric.mem_ball,
      dist_zero_right]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖(y : E)‖
    refine ⟨m, ?_⟩; dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ‖x₀‖)]
  have hBm_lint (m : ℕ) :
      ∫⁻ y in Bm m, ENNReal.ofReal (stdGaussianDensity n y) ∂σ ≤ ENNReal.ofReal B := by
    let σm := TauCeti.variationMeasure volume (⊤ : Opens E) ((Km m).indicator 1)
    have hcongr_ae : K.indicator (1 : E → ℝ) =ᵐ[volume.restrict (Um m)] (Km m).indicator 1 := by
      have hae1 : (K.indicator (1 : E → ℝ)) =ᵐ[volume] (closure K).indicator 1 := by
        filter_upwards [convex_ae_eq_closure_volume hK] with x hx
        by_cases hxK : x ∈ K
        · simp [hxK, hx.mp hxK]
        · simp [hxK, show x ∉ closure K from fun hc ↦ hxK (hx.mpr hc)]
      filter_upwards [ae_restrict_of_ae hae1, ae_restrict_mem (Um m).isOpen.measurableSet]
        with x hxeq hxUm
      have hx_cb : x ∈ Metric.closedBall (0 : E) (R m) := Metric.ball_subset_closedBall hxUm
      rw [hxeq]; by_cases hxcl : x ∈ closure K <;> simp [Km, hxcl, hx_cb]
    have hvar_eq := TauCeti.variationMeasure_congr_ae hcongr_ae
    have hmap1 := TauCeti.map_inclusion_variationMeasure
      (locallyIntegrableOn_indicator_of_convex hK)
      (exists_totalVariationOn_ne_top_of_convex hK) (le_top : Um m ≤ ⊤)
    have hmap2 := TauCeti.map_inclusion_variationMeasure
      (locallyIntegrableOn_indicator_of_convex (hKm_conv m))
      (exists_totalVariationOn_ne_top_of_convex (hKm_conv m)) (le_top : Um m ≤ ⊤)
    have hres_eq : σ.restrict (Bm m) = σm.restrict (Bm m) := by
      change σ.restrict ((↑) ⁻¹' ((Um m : Opens E) : Set E)) =
        σm.restrict ((↑) ⁻¹' ((Um m : Opens E) : Set E))
      rw [← hmap1, ← hmap2, hvar_eq]
    have hGSA_m := ofReal_gaussianSurfaceArea_eq_lintegral
      (integrable_stdGaussianDensity_variationMeasure_of_compact (hKm_conv m) (hKm_comp m))
    calc ∫⁻ y in Bm m, ENNReal.ofReal (stdGaussianDensity n y) ∂σ
        = ∫⁻ y, ENNReal.ofReal (stdGaussianDensity n y) ∂(σm.restrict (Bm m)) := by rw [hres_eq]
      _ ≤ ∫⁻ y, ENNReal.ofReal (stdGaussianDensity n y) ∂σm :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (gaussianSurfaceArea n (Km m)) := hGSA_m.symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal
          (compact_convex_gaussianSurfaceArea_le_two_rpow hn (hKm_conv m) (hKm_comp m) (hKm_ne m))
  let F : ℕ → (⊤ : Opens E) → ℝ≥0∞ :=
    fun m ↦ (Bm m).indicator fun y : (⊤ : Opens E) ↦ ENNReal.ofReal (stdGaussianDensity n y)
  have hF_meas (m : ℕ) : Measurable (F m) :=
    ((measurable_stdGaussianDensity n).comp continuous_subtype_val.measurable).ennreal_ofReal
      |>.indicator (Metric.isOpen_ball.preimage continuous_subtype_val).measurableSet
  have hF_mono : Monotone F := fun i j hij y ↦ by
    dsimp [F]; by_cases hy : y ∈ Bm i
    · rw [indicator_of_mem hy, indicator_of_mem (hBm_mono hij hy)]
    · rw [indicator_of_notMem hy]; exact zero_le
  have hF_sup (y : (⊤ : Opens E)) :
      (⨆ m : ℕ, F m y) = ENNReal.ofReal (stdGaussianDensity n y) := by
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (show y ∈ ⋃ m : ℕ, Bm m by rw [hBm_union]; exact mem_univ y)
    refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le m₀ ?_)
    · dsimp [F]; by_cases hm : y ∈ Bm m
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]; exact zero_le
    · dsimp [F]; rw [indicator_of_mem hm₀]
  have hlint_le :
      ∫⁻ y : (⊤ : Opens E), ENNReal.ofReal (stdGaussianDensity n y) ∂σ ≤ ENNReal.ofReal B := by
    rw [show (fun y : (⊤ : Opens E) ↦ ENNReal.ofReal (stdGaussianDensity n y)) =
        fun y : (⊤ : Opens E) ↦ ⨆ m : ℕ, F m y from funext fun y ↦ (hF_sup y).symm,
      lintegral_iSup hF_meas hF_mono]
    refine iSup_le fun m ↦ ?_; dsimp [F]
    rw [lintegral_indicator (Metric.isOpen_ball.preimage continuous_subtype_val).measurableSet]
    exact hBm_lint m
  have hint_σ : Integrable (fun y : (⊤ : Opens E) ↦ stdGaussianDensity n y) σ := by
    refine ⟨((measurable_stdGaussianDensity n).comp
        continuous_subtype_val.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, show (fun y : (⊤ : Opens E) ↦ ‖stdGaussianDensity n y‖ₑ) =
      fun y : (⊤ : Opens E) ↦ ENNReal.ofReal (stdGaussianDensity n y) from
      funext fun y ↦ Real.eNorm_eq_ofReal (stdGaussianDensity_nonneg n y)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_gaussianSurfaceArea_eq_lintegral hint_σ] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hlint_le

/-- **Ball's theorem**: for every dimension `n : ℕ` and every convex set
$K \subseteq \mathbb{R}^n$, $\mathrm{GSA}(K) \le 4 n^{1/4}$. -/
theorem convex_gaussianSurfaceArea_le_four_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) :
    gaussianSurfaceArea n K ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · rw [gaussianSurfaceArea_empty]; positivity
    · have huniv : K = univ := by
        ext x; rw [Subsingleton.elim x x₀]; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hx₀⟩
      rw [huniv, gaussianSurfaceArea_univ]; positivity
  · have h2 : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (5 : ℝ) / 4 ≤ 2)).trans_eq
        (by norm_num)
    exact (convex_gaussianSurfaceArea_le_two_rpow hn hK).trans
      (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- **Ball's theorem**: for every dimension `n : ℕ`, the maximal convex Gaussian
surface area satisfies $\Gamma(n) \le 4 n^{1/4}$. -/
theorem maxConvexGSA_le_four_mul (n : ℕ) :
    maxConvexGSA n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [maxConvexGSA_def]
  refine csSup_le (nonempty_convex_gaussianSurfaceArea n) ?_
  rintro _ ⟨K, hK, rfl⟩
  exact convex_gaussianSurfaceArea_le_four_mul hK

end Papers.arxiv_2508_20079
