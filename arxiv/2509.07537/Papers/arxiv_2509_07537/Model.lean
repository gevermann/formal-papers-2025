module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Kernels
public import Papers.arxiv_2509_07537.Parameters
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.TwoSided
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticProcess.FractionalBrownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.Modification
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Moments.Covariance

/-!
# Causal and Well-Balanced 2D Fractional Brownian Motion Models

Formalizes Cholesky-correlated driving Brownian motions (`corrBrownian`, `corrWienerL2`), causal
and well-balanced 2D fBm (`causal2DFbmL2`, `wb2DFbmL2`, `wb2DFbmLiteralL2`, `wb1DFbmL2`), their
joint Gaussianity, zero mean, `L²` covariances, continuous Kolmogorov–Chentsov modifications,
`H₁ = H₂ = 1 / 2` Brownian identification, and rotational behavior for `H₁ = H₂` vs `H₁ ≠ H₂`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

/-- Convert `H ∈ (0, 1)` into the kernel exponent bound `|H - 1 / 2| < 1 / 2`. -/
theorem abs_sub_half_lt_half {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) : |H - 1 / 2| < 1 / 2 :=
  abs_lt.mpr ⟨by linarith [hH.1], by linarith [hH.2]⟩

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma sqrt_one_sub_sq_add_sq {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring

private lemma covariance_eq_inner_of_integral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Lp ℝ 2 P}
    (hU : ∫ ω, U ω ∂P = 0) (hV : ∫ ω, V ω ∂P = 0) : cov[U, V; P] = ⟪U, V⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp U) (Lp.memLp V), hU, hV, mul_zero, sub_zero, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [RCLike.inner_apply, mul_comm])

/-! ### 1. Correlated Two-Sided Brownian Motions and Wiener Integrals -/

section CorrelatedBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Cholesky-correlated pair of two-sided Brownian motions `(W̃₁, W̃₂)` built from independent
two-sided Brownian motions `B₁, B₂` with noise correlation `ρ`. -/
noncomputable def corrBrownian (B₁ B₂ : ℝ → Ω → ℝ) (ρ : ℝ) : Fin 2 → ℝ → Ω → ℝ :=
  fun j t ω ↦ if j = 0 then B₁ t ω else ρ * B₁ t ω + Real.sqrt (1 - ρ ^ 2) * B₂ t ω

theorem corrBrownian_def (B₁ B₂ : ℝ → Ω → ℝ) (ρ : ℝ) : corrBrownian B₁ B₂ ρ =
    fun j t ω ↦ if j = 0 then B₁ t ω else ρ * B₁ t ω + Real.sqrt (1 - ρ ^ 2) * B₂ t ω := by rfl
theorem corrBrownian_apply (B₁ B₂ : ℝ → Ω → ℝ) (ρ : ℝ) (j : Fin 2) (t : ℝ) (ω : Ω) :
    corrBrownian B₁ B₂ ρ j t ω =
      if j = 0 then B₁ t ω else ρ * B₁ t ω + Real.sqrt (1 - ρ ^ 2) * B₂ t ω := by rfl
@[simp] theorem corrBrownian_zero (B₁ B₂ : ℝ → Ω → ℝ) (ρ : ℝ) :
    corrBrownian B₁ B₂ ρ 0 = B₁ := by rfl
@[simp] theorem corrBrownian_one (B₁ B₂ : ℝ → Ω → ℝ) (ρ : ℝ) :
    corrBrownian B₁ B₂ ρ 1 = fun t ω ↦ ρ * B₁ t ω + Real.sqrt (1 - ρ ^ 2) * B₂ t ω := by rfl

private theorem fPlusLp_zero_exp_eq_neg_indicator {t : ℝ} (ht : t ≤ 0) :
    fPlusLp 0 (by norm_num) t =
      indicatorConstLp 2 (s := Ioc t 0) measurableSet_Ioc measure_Ioc_lt_top.ne (-1 : ℝ) := by
  ext1
  have hnull : volume ({0, t} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
  filter_upwards [coeFn_fPlusLp (β := 0) (by norm_num) t,
    indicatorConstLp_coeFn (p := 2) (s := Ioc t 0) (c := (-1 : ℝ)),
    compl_mem_ae_iff.mpr hnull] with x hx hind hne
  have hx0 : x ≠ 0 := fun h ↦ hne (by simp [h])
  have hxt : x ≠ t := fun h ↦ hne (by simp [h])
  rw [hx, hind, fPlus_def, posPow_zero_exp, posPow_zero_exp, Set.indicator_apply]
  by_cases hmem : x ∈ Ioc t 0
  · simp [show ¬ (0 < t - x) by linarith [hmem.1], neg_pos.mpr (lt_of_le_of_ne hmem.2 hx0), hmem]
  · simp only [hmem, ↓reduceIte]
    rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
    · have hxt_le : x ≤ t := by by_contra hgt; exact hmem ⟨not_le.mp hgt, hlt0.le⟩
      simp [sub_pos.mpr (lt_of_le_of_ne hxt_le hxt), neg_pos.mpr hlt0]
    · simp [show ¬ (0 < t - x) by linarith [ht], show ¬ (0 < -x) by linarith]

/-- Integrating the causal Brownian kernel `fPlusLp 0` against `hB` recovers `hB.toL2 t`. -/
theorem twoSidedWienerL2_fPlusLp_zero_exp {B₁ : ℝ → Ω → ℝ}
    (hB : IsTwoSidedFBM (1 / 2) B₁ P) (t : ℝ) :
    hB.twoSidedWienerL2 (fPlusLp 0 (by norm_num) t) = hB.toL2 t := by
  rcases le_total 0 t with ht | ht
  · rw [fPlusLp_zero_exp_eq_indicator ht, hB.twoSidedWienerL2_indicatorConstLp_Ioc_of_le ht,
      hB.toL2_zero, sub_zero, one_smul]
  · rw [fPlusLp_zero_exp_eq_neg_indicator ht, hB.twoSidedWienerL2_indicatorConstLp_Ioc_of_le ht,
      hB.toL2_zero, zero_sub, neg_one_smul, neg_neg]

/-- Both components of `corrBrownian` have `P`-almost surely continuous sample paths on `ℝ`. -/
theorem corrBrownian_ae_continuous {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
    (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P) (ρ : ℝ) (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (corrBrownian B₁ B₂ ρ j · ω) := by
  rcases fin_two_cases j with rfl | rfl
  · exact hB₁.ae_continuous
  · filter_upwards [hB₁.ae_continuous, hB₂.ae_continuous] with ω h1 h2
    exact (continuous_const.mul h1).add (continuous_const.mul h2)

section
variable {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)

/-- Correlated two-sided deterministic Wiener integral `∫ f dW̃_j` in `L²(P)`. -/
noncomputable def corrWienerL2 (ρ : ℝ) (j : Fin 2) (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 P :=
  if j = 0 then hB₁.twoSidedWienerL2 f
  else ρ • hB₁.twoSidedWienerL2 f + Real.sqrt (1 - ρ ^ 2) • hB₂.twoSidedWienerL2 f

theorem corrWienerL2_def (ρ : ℝ) (j : Fin 2) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ j f = if j = 0 then hB₁.twoSidedWienerL2 f
      else ρ • hB₁.twoSidedWienerL2 f + Real.sqrt (1 - ρ ^ 2) • hB₂.twoSidedWienerL2 f := by rfl
@[simp] theorem corrWienerL2_zero (ρ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ 0 f = hB₁.twoSidedWienerL2 f := by rfl
@[simp] theorem corrWienerL2_one (ρ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ 1 f =
      ρ • hB₁.twoSidedWienerL2 f + Real.sqrt (1 - ρ ^ 2) • hB₂.twoSidedWienerL2 f := by rfl

theorem corrWienerL2_eq_comb (ρ : ℝ) (j : Fin 2) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ j f = hB₁.twoSidedWienerL2 ((if j = 0 then 1 else ρ) • f) +
      hB₂.twoSidedWienerL2 ((if j = 0 then 0 else Real.sqrt (1 - ρ ^ 2)) • f) := by
  rcases fin_two_cases j with rfl | rfl <;> simp [map_smul]

@[simp] theorem corrWienerL2_map_zero (ρ : ℝ) (j : Fin 2) : corrWienerL2 hB₁ hB₂ ρ j 0 = 0 := by
  rcases fin_two_cases j with rfl | rfl <;> simp

theorem corrWienerL2_smul (ρ c : ℝ) (j : Fin 2) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ j (c • f) = c • corrWienerL2 hB₁ hB₂ ρ j f := by
  rcases fin_two_cases j with rfl | rfl
  · simp [map_smul]
  · simp only [corrWienerL2_one, map_smul, smul_add, smul_smul]; congr 2 <;> ring

theorem corrWienerL2_add (ρ : ℝ) (j : Fin 2) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ j (f + g) =
      corrWienerL2 hB₁ hB₂ ρ j f + corrWienerL2 hB₁ hB₂ ρ j g := by
  rcases fin_two_cases j with rfl | rfl
  · simp [map_add]
  · simp only [corrWienerL2_one, map_add, smul_add]; abel

theorem corrWienerL2_sub (ρ : ℝ) (j : Fin 2) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    corrWienerL2 hB₁ hB₂ ρ j (f - g) =
      corrWienerL2 hB₁ hB₂ ρ j f - corrWienerL2 hB₁ hB₂ ρ j g := by
  rcases fin_two_cases j with rfl | rfl
  · simp [map_sub]
  · simp only [corrWienerL2_one, map_sub, smul_sub]; abel

private theorem isGaussianProcess_scaled_corrWienerL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P) (ρ : ℝ)
    {T : Type*} (c : T → Fin 2) (a : T → ℝ) (k : T → Lp ℝ 2 (volume : Measure ℝ)) :
    IsGaussianProcess (fun t ω ↦ (a t • corrWienerL2 hB₁ hB₂ ρ (c t) (k t)) ω) P := by
  let f₁ : T → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦ (a t * (if c t = 0 then 1 else ρ)) • k t
  let f₂ : T → Lp ℝ 2 (volume : Measure ℝ) :=
    fun t ↦ (a t * (if c t = 0 then 0 else Real.sqrt (1 - ρ ^ 2))) • k t
  have hgp := hB₁.isGaussianProcess_twoSidedWienerL2_comb hB₂ hind (1 : ℝ) (1 : ℝ) f₁ f₂
  have heq : (fun t ↦ ⇑((1 : ℝ) • hB₁.twoSidedWienerL2 (f₁ t) +
      (1 : ℝ) • hB₂.twoSidedWienerL2 (f₂ t))) =
      fun t ω ↦ (a t • corrWienerL2 hB₁ hB₂ ρ (c t) (k t)) ω := by
    ext t ω
    have hl : (1 : ℝ) • hB₁.twoSidedWienerL2 (f₁ t) + (1 : ℝ) • hB₂.twoSidedWienerL2 (f₂ t) =
        a t • corrWienerL2 hB₁ hB₂ ρ (c t) (k t) := by
      rw [one_smul, one_smul, ← corrWienerL2_smul, corrWienerL2_eq_comb]
      simp only [f₁, f₂]; congr 2 <;> simp only [smul_smul, mul_comm]
    rw [hl]
  exact heq ▸ hgp

/-- Joint Gaussianity of the correlated Wiener integral family `(j, f) ↦ corrWienerL2 ... j f`. -/
theorem isGaussianProcess_corrWienerL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P) (ρ : ℝ) :
    IsGaussianProcess (fun (p : Fin 2 × Lp ℝ 2 (volume : Measure ℝ)) ω ↦
      corrWienerL2 hB₁ hB₂ ρ p.1 p.2 ω) P := by
  simpa using isGaussianProcess_scaled_corrWienerL2 hB₁ hB₂ hind ρ Prod.fst (fun _ ↦ 1) Prod.snd

/-- Each correlated Wiener integral `corrWienerL2 hB₁ hB₂ ρ j f` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_corrWienerL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P) (ρ : ℝ) (j : Fin 2)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : HasGaussianLaw (corrWienerL2 hB₁ hB₂ ρ j f) P :=
  (isGaussianProcess_corrWienerL2 hB₁ hB₂ hind ρ).hasGaussianLaw_eval (j, f)

private theorem integral_scaled_corrWienerL2_eq_zero (ρ a : ℝ) (j : Fin 2)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : ∫ ω, (a • corrWienerL2 hB₁ hB₂ ρ j f) ω ∂P = 0 := by
  have := hB₁.isProbabilityMeasure
  rw [← corrWienerL2_smul, corrWienerL2_eq_comb]
  let U := hB₁.twoSidedWienerL2 ((if j = 0 then 1 else ρ) • (a • f))
  let V := hB₂.twoSidedWienerL2 ((if j = 0 then 0 else Real.sqrt (1 - ρ ^ 2)) • (a • f))
  rw [integral_congr_ae (Lp.coeFn_add U V)]
  change ∫ ω, (U ω + V ω) ∂P = 0
  rw [integral_add ((Lp.memLp U).integrable one_le_two) ((Lp.memLp V).integrable one_le_two),
    hB₁.integral_twoSidedWienerL2_eq_zero, hB₂.integral_twoSidedWienerL2_eq_zero, add_zero]

/-- Every correlated Wiener integral has expectation zero under `P`. -/
theorem integral_corrWienerL2_eq_zero (ρ : ℝ) (j : Fin 2) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, corrWienerL2 hB₁ hB₂ ρ j f ω ∂P = 0 := by
  simpa using integral_scaled_corrWienerL2_eq_zero hB₁ hB₂ ρ 1 j f

/-- Exact `L²(P)` inner product of two correlated Wiener integrals. -/
theorem inner_corrWienerL2 (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪corrWienerL2 hB₁ hB₂ ρ j f, corrWienerL2 hB₁ hB₂ ρ k g⟫_ℝ =
      (if j = k then 1 else ρ) * ⟪f, g⟫_ℝ := by
  have horth12 (u v : Lp ℝ 2 (volume : Measure ℝ)) :
      ⟪hB₁.twoSidedWienerL2 u, hB₂.twoSidedWienerL2 v⟫_ℝ = 0 :=
    hB₁.inner_twoSidedWienerL2_of_indepFun hB₂ hind u v
  have horth21 (u v : Lp ℝ 2 (volume : Measure ℝ)) :
      ⟪hB₂.twoSidedWienerL2 u, hB₁.twoSidedWienerL2 v⟫_ℝ = 0 := by rw [real_inner_comm, horth12]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · simp [hB₁.inner_twoSidedWienerL2]
  · simp [inner_add_right, inner_smul_right, hB₁.inner_twoSidedWienerL2, horth12]
  · simp [inner_add_left, inner_smul_left, hB₁.inner_twoSidedWienerL2, horth21]
  · simp only [corrWienerL2_one, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hB₁.inner_twoSidedWienerL2,
      hB₂.inner_twoSidedWienerL2, horth12, horth21, mul_zero, add_zero, zero_add, ↓reduceIte,
      one_mul]
    linear_combination ⟪f, g⟫_ℝ * sqrt_one_sub_sq_add_sq hρ

/-- Covariance of two correlated Wiener integrals under `P`. -/
theorem covariance_corrWienerL2 (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[corrWienerL2 hB₁ hB₂ ρ j f, corrWienerL2 hB₁ hB₂ ρ k g; P] =
      (if j = k then 1 else ρ) * ⟪f, g⟫_ℝ := by
  have := hB₁.isProbabilityMeasure
  rw [covariance_eq_inner_of_integral_eq_zero (integral_corrWienerL2_eq_zero hB₁ hB₂ ρ j f)
    (integral_corrWienerL2_eq_zero hB₁ hB₂ ρ k g), inner_corrWienerL2 hB₁ hB₂ hind hρ j k f g]

/-- `corrWienerL2 hB₁ hB₂ ρ j (fPlusLp 0 _ t)` agrees `P`-a.e. with `corrBrownian B₁ B₂ ρ j t`. -/
theorem corrWienerL2_fPlusLp_zero_exp_ae (ρ : ℝ) (j : Fin 2) (t : ℝ) :
    (corrWienerL2 hB₁ hB₂ ρ j (fPlusLp 0 (by norm_num) t) : Ω → ℝ) =ᵐ[P]
      corrBrownian B₁ B₂ ρ j t := by
  rcases fin_two_cases j with rfl | rfl
  · simpa [twoSidedWienerL2_fPlusLp_zero_exp] using hB₁.coeFn_toL2 t
  · simp only [corrWienerL2_one, twoSidedWienerL2_fPlusLp_zero_exp, corrBrownian_one]
    filter_upwards [Lp.coeFn_add (ρ • hB₁.toL2 t) (Real.sqrt (1 - ρ ^ 2) • hB₂.toL2 t),
      Lp.coeFn_smul ρ (hB₁.toL2 t), Lp.coeFn_smul (Real.sqrt (1 - ρ ^ 2)) (hB₂.toL2 t),
      hB₁.coeFn_toL2 t, hB₂.coeFn_toL2 t] with ω hadd hs1 hs2 h1 h2
    rw [hadd, Pi.add_apply, hs1, hs2]; simp [Pi.smul_apply, smul_eq_mul, h1, h2]

end

/-- Joint Gaussianity of the Cholesky-correlated Brownian motion `(j, t) ↦ corrBrownian ... j t`. -/
theorem isGaussianProcess_corrBrownian {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P) (ρ : ℝ) :
    IsGaussianProcess (Function.uncurry (corrBrownian B₁ B₂ ρ)) P :=
  ((isGaussianProcess_corrWienerL2 hB₁ hB₂ hind ρ).comp_right
    (fun p : Fin 2 × ℝ ↦ (p.1, fPlusLp 0 (by norm_num) p.2))).congr
    fun p ↦ corrWienerL2_fPlusLp_zero_exp_ae hB₁ hB₂ ρ p.1 p.2

/-- Cross-covariance of correlated Brownian motions (Eq. 5). -/
theorem covariance_corrBrownian {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P) (ρ t s : ℝ) :
    cov[corrBrownian B₁ B₂ ρ 0 t, corrBrownian B₁ B₂ ρ 1 s; P] =
      ρ * twoSidedFbmCov (1 / 2) t s := by
  have := hB₁.isProbabilityMeasure
  have h12 : cov[B₁ t, B₂ s; P] = 0 :=
    (hind.comp (measurable_pi_apply t) (measurable_pi_apply s)).covariance_eq_zero
      (hB₁.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      (hB₂.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  simp only [corrBrownian_zero, corrBrownian_one]
  change cov[B₁ t, (fun ω ↦ ρ * B₁ s ω) + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * B₂ s ω); P] = _
  rw [covariance_add_right (hB₁.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      ((hB₁.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.const_mul ρ)
      ((hB₂.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, hB₁.covariance_eval t s, h12,
    mul_zero, add_zero]

/-- Each coordinate of `corrBrownian` is a standard two-sided Brownian motion (`IsTwoSidedFBM`)
whenever `ρ ∈ [-1, 1]`. -/
theorem corrBrownian_isTwoSidedFBM {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j : Fin 2) :
    IsTwoSidedFBM (1 / 2) (corrBrownian B₁ B₂ ρ j) P := by
  have := hB₁.isProbabilityMeasure
  have h12 (u v : ℝ) : cov[B₁ u, B₂ v; P] = 0 :=
    (hind.comp (measurable_pi_apply u) (measurable_pi_apply v)).covariance_eq_zero
      (hB₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      (hB₂.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
  refine
    { isGaussianProcess := (isGaussianProcess_corrBrownian hB₁ hB₂ hind ρ).comp_right (j, ·)
      integral_eval := fun t ↦ ?_
      covariance_eval := fun s t ↦ ?_
      ae_continuous := corrBrownian_ae_continuous hB₁ hB₂ ρ j }
  · rcases fin_two_cases j with rfl | rfl
    · exact hB₁.integral_eval t
    · simp only [corrBrownian_one]
      change ∫ ω, ((fun ω ↦ ρ * B₁ t ω) ω + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * B₂ t ω) ω) ∂P = 0
      rw [integral_add ((hB₁.integrable_eval t).const_mul _) ((hB₂.integrable_eval t).const_mul _),
        integral_const_mul, integral_const_mul, hB₁.integral_eval t, hB₂.integral_eval t,
        mul_zero, mul_zero, add_zero]
  · rcases fin_two_cases j with rfl | rfl
    · exact hB₁.covariance_eval s t
    · simp only [corrBrownian_one]
      have hm₁ (r : ℝ) : MemLp (fun ω ↦ ρ * B₁ r ω) 2 P :=
        (hB₁.isGaussianProcess.hasGaussianLaw_eval r).memLp_two.const_mul ρ
      have hm₂ (r : ℝ) : MemLp (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * B₂ r ω) 2 P :=
        (hB₂.isGaussianProcess.hasGaussianLaw_eval r).memLp_two.const_mul _
      change cov[(fun ω ↦ ρ * B₁ s ω) + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * B₂ s ω),
        (fun ω ↦ ρ * B₁ t ω) + (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * B₂ t ω); P] = _
      rw [covariance_add_left (hm₁ s) (hm₂ s) ((hm₁ t).add (hm₂ t)),
        covariance_add_right (hm₁ s) (hm₁ t) (hm₂ t),
        covariance_add_right (hm₂ s) (hm₁ t) (hm₂ t),
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
        covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, covariance_comm (B₂ s) (B₁ t),
        h12, h12, hB₁.covariance_eval s t, hB₂.covariance_eval s t]
      linear_combination twoSidedFbmCov (1 / 2) s t * sqrt_one_sub_sq_add_sq hρ

end CorrelatedBrownian

/-! ### 2. Causal and Well-Balanced 2D fBm (`L²(P)` Construction, Covariance, and Modifications) -/

section ModelsAndContinuity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Well-balanced 1D fractional Brownian motion (Appendix B `def:wb-fbm1d`) in `L²(P)`. -/
noncomputable def wb1DFbmL2 {B₁ : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM (1 / 2) B₁ P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (t : ℝ) : Lp ℝ 2 P :=
  wbConst H • hB.twoSidedWienerL2 (wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) t)

theorem wb1DFbmL2_def {B₁ : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM (1 / 2) B₁ P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (t : ℝ) : wb1DFbmL2 hB hH t =
      wbConst H • hB.twoSidedWienerL2 (wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) t) := by
  rfl

section
variable {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)

private noncomputable def scaledCorr2DL2 (c₁ c₂ : ℝ)
    (k₁ k₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (ρ : ℝ) (j : Fin 2) (t : ℝ) : Lp ℝ 2 P :=
  if j = 0 then c₁ • corrWienerL2 hB₁ hB₂ ρ 0 (k₁ t) else c₂ • corrWienerL2 hB₁ hB₂ ρ 1 (k₂ t)

section
variable {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)

/-- Causal 2D fractional Brownian motion `X(t)` (Definition 1, Eq. `eq:c_fbm`) in `L²(P)`. -/
noncomputable def causal2DFbmL2 (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) : Lp ℝ 2 P :=
  if j = 0 then (σ₁ * causalConst H₁) •
    corrWienerL2 hB₁ hB₂ ρ 0 (fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
  else (σ₂ * causalConst H₂) •
    corrWienerL2 hB₁ hB₂ ρ 1 (fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t)

/-- Well-balanced 2D fractional Brownian motion `X^*(t)` using `f_+ - f_-` and `wbConst`. -/
noncomputable def wb2DFbmL2 (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) : Lp ℝ 2 P :=
  if j = 0 then (σ₁ * wbConst H₁) •
    corrWienerL2 hB₁ hB₂ ρ 0 (wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
  else (σ₂ * wbConst H₂) •
    corrWienerL2 hB₁ hB₂ ρ 1 (wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t)

/-- Literal printed well-balanced 2D fBm formula using `wbSumKernelLp` (`f_+ + f_-`). -/
noncomputable def wb2DFbmLiteralL2 (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) : Lp ℝ 2 P :=
  if j = 0 then (σ₁ * wbConst H₁) •
    corrWienerL2 hB₁ hB₂ ρ 0 (wbSumKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
  else (σ₂ * wbConst H₂) •
    corrWienerL2 hB₁ hB₂ ρ 1 (wbSumKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t)

theorem causal2DFbmL2_def (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t =
      if j = 0 then (σ₁ * causalConst H₁) •
        corrWienerL2 hB₁ hB₂ ρ 0 (fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
      else (σ₂ * causalConst H₂) •
        corrWienerL2 hB₁ hB₂ ρ 1 (fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t) := by rfl
@[simp] theorem causal2DFbmL2_zero (σ₁ σ₂ ρ t : ℝ) :
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 0 t = (σ₁ * causalConst H₁) •
      corrWienerL2 hB₁ hB₂ ρ 0 (fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t) := by rfl
@[simp] theorem causal2DFbmL2_one (σ₁ σ₂ ρ t : ℝ) :
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 1 t = (σ₂ * causalConst H₂) •
      corrWienerL2 hB₁ hB₂ ρ 1 (fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t) := by rfl

theorem wb2DFbmL2_def (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t =
      if j = 0 then (σ₁ * wbConst H₁) •
        corrWienerL2 hB₁ hB₂ ρ 0 (wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
      else (σ₂ * wbConst H₂) •
        corrWienerL2 hB₁ hB₂ ρ 1 (wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t) := by
  rfl
@[simp] theorem wb2DFbmL2_zero (σ₁ σ₂ ρ t : ℝ) :
    wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 0 t = (σ₁ * wbConst H₁) •
      corrWienerL2 hB₁ hB₂ ρ 0 (wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t) := by
  rfl
@[simp] theorem wb2DFbmL2_one (σ₁ σ₂ ρ t : ℝ) :
    wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 1 t = (σ₂ * wbConst H₂) •
      corrWienerL2 hB₁ hB₂ ρ 1 (wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t) := by
  rfl

theorem wb2DFbmLiteralL2_def (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    wb2DFbmLiteralL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t =
      if j = 0 then (σ₁ * wbConst H₁) •
        corrWienerL2 hB₁ hB₂ ρ 0 (wbSumKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t)
      else (σ₂ * wbConst H₂) •
        corrWienerL2 hB₁ hB₂ ρ 1 (wbSumKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t) := by
  rfl

/-- Matrix `M_+` form of `causal2DFbmL2` (Definition 1 `def:vfbm-causal` and Appendix A). -/
theorem causal2DFbmL2_eq_matrix (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![σ₁ * causalConst H₁, σ₂ * causalConst H₂]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![ρ, Real.sqrt (1 - ρ ^ 2)]]
    let ker : Lp ℝ 2 (volume : Measure ℝ) :=
      if j = 0 then fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t
      else fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t =
      (D * C) j 0 • hB₁.twoSidedWienerL2 ker + (D * C) j 1 • hB₂.twoSidedWienerL2 ker := by
  rcases fin_two_cases j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, smul_add, smul_smul]

end

private theorem isGaussianProcess_scaledCorr2DL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (c₁ c₂ : ℝ) (k₁ k₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (ρ : ℝ) :
    IsGaussianProcess
      (fun (p : Fin 2 × ℝ) ω ↦ scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ p.1 p.2 ω) P := by
  let a : Fin 2 × ℝ → ℝ := fun p ↦ if p.1 = 0 then c₁ else c₂
  let k : Fin 2 × ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun p ↦ if p.1 = 0 then k₁ p.2 else k₂ p.2
  have hgp := isGaussianProcess_scaled_corrWienerL2 hB₁ hB₂ hind ρ Prod.fst a k
  have heq : (fun (p : Fin 2 × ℝ) ω ↦ (a p • corrWienerL2 hB₁ hB₂ ρ p.1 (k p)) ω) =
      fun (p : Fin 2 × ℝ) ω ↦ scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ p.1 p.2 ω := by
    ext ⟨j, t⟩ ω; rcases fin_two_cases j with rfl | rfl <;> simp [a, k, scaledCorr2DL2]
  exact heq ▸ hgp

private theorem integral_scaledCorr2DL2_eq_zero (c₁ c₂ : ℝ)
    (k₁ k₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (ρ : ℝ) (j : Fin 2) (t : ℝ) :
    ∫ ω, scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t ω ∂P = 0 := by
  rcases fin_two_cases j with rfl | rfl
  · exact integral_scaled_corrWienerL2_eq_zero hB₁ hB₂ ρ c₁ 0 (k₁ t)
  · exact integral_scaled_corrWienerL2_eq_zero hB₁ hB₂ ρ c₂ 1 (k₂ t)

private theorem covariance_scaledCorr2DL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (c₁ c₂ : ℝ) (k₁ k₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (t s : ℝ) :
    cov[scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t,
        scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ k s; P] =
      (if j = 0 then c₁ else c₂) * (if k = 0 then c₁ else c₂) * (if j = k then 1 else ρ) *
        ⟪if j = 0 then k₁ t else k₂ t, if k = 0 then k₁ s else k₂ s⟫_ℝ := by
  have := hB₁.isProbabilityMeasure
  rw [covariance_eq_inner_of_integral_eq_zero
      (integral_scaledCorr2DL2_eq_zero hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t)
      (integral_scaledCorr2DL2_eq_zero hB₁ hB₂ c₁ c₂ k₁ k₂ ρ k s)]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl <;>
    simp only [scaledCorr2DL2, ↓reduceIte, Fin.reduceEq, one_ne_zero, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, inner_corrWienerL2 hB₁ hB₂ hind hρ] <;> ring

/-- Joint Gaussianity of `causal2DFbmL2` indexed by `Fin 2 × ℝ`. -/
theorem isGaussianProcess_causal2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) :
    IsGaussianProcess
      (fun (p : Fin 2 × ℝ) ω ↦ causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ p.1 p.2 ω) P :=
  isGaussianProcess_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ ρ

/-- Joint Gaussianity of `wb2DFbmL2` indexed by `Fin 2 × ℝ`. -/
theorem isGaussianProcess_wb2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) :
    IsGaussianProcess
      (fun (p : Fin 2 × ℝ) ω ↦ wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ p.1 p.2 ω) P :=
  isGaussianProcess_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ ρ

/-- Every coordinate of `causal2DFbmL2` has expectation zero under `P`. -/
theorem integral_causal2DFbmL2_eq_zero {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    ∫ ω, causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t ω ∂P = 0 :=
  integral_scaledCorr2DL2_eq_zero hB₁ hB₂ _ _ _ _ ρ j t

/-- Every coordinate of `wb2DFbmL2` has expectation zero under `P`. -/
theorem integral_wb2DFbmL2_eq_zero {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    ∫ ω, wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t ω ∂P = 0 :=
  integral_scaledCorr2DL2_eq_zero hB₁ hB₂ _ _ _ _ ρ j t

/-- Covariance of `causal2DFbmL2` expressed via the `L²(ℝ)` inner product of `fPlusLp`. -/
theorem covariance_causal2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (t s : ℝ) :
    cov[causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P] =
      (if j = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂) *
        (if k = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂) *
        (if j = k then 1 else ρ) *
        ⟪if j = 0 then fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t
          else fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t,
          if k = 0 then fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) s
          else fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) s⟫_ℝ :=
  covariance_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ hρ j k t s

/-- Covariance of `wb2DFbmL2` expressed via the `L²(ℝ)` inner product of `wbDiffKernelLp`. -/
theorem covariance_wb2DFbmL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (j k : Fin 2) (t s : ℝ) :
    cov[wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P] =
      (if j = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂) *
        (if k = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂) *
        (if j = k then 1 else ρ) *
        ⟪if j = 0 then wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t
          else wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t,
          if k = 0 then wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) s
          else wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) s⟫_ℝ :=
  covariance_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ hρ j k t s

private lemma integral_abs_rpow_gaussianReal_eq (v : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 v = stdGaussianAbsMoment p * (v : ℝ) ^ (p / 2) := by
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      NNReal.coe_zero, Real.zero_rpow (half_pos hp).ne', mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg x), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (NNReal.coe_nonneg v), show (1 / 2 : ℝ) * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

private theorem exists_continuous_modification_of_lp (X : ℝ → Lp ℝ 2 P) [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess (fun t ↦ ⇑(X t)) P) (hmean : ∀ t : ℝ, ∫ ω, X t ω ∂P = 0)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 < H)
    (hnorm : ∀ s t : ℝ, ‖X s - X t‖ ^ 2 = C * |s - t| ^ (2 * H)) :
    ∃ Y : ℝ → Ω → ℝ, IsModification P (fun t ↦ ⇑(X t)) Y ∧ (∀ ω, Continuous (Y · ω)) := by
  set p : ℝ := 2 / H; have hp : 0 < p := div_pos two_pos hH
  set M_real : ℝ := stdGaussianAbsMoment p * C ^ (p / 2)
  have hM_nonneg : 0 ≤ M_real := mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hC _)
  have hkolm : IsAEKolmogorovProcess (fun t ω ↦ X t ω) P p 2 M_real.toNNReal := by
    refine IsKolmogorovProcess.IsAEKolmogorovProcess
      (IsKolmogorovProcess.mk_of_secondCountableTopology
        (fun t ↦ (Lp.stronglyMeasurable (X t)).measurable) (fun s t ↦ ?_) hp two_pos)
    have hgauss : HasGaussianLaw (fun ω ↦ X s ω - X t ω) P := hgp.hasGaussianLaw_fun_sub
    have hmeanY : ∫ ω, (X s ω - X t ω) ∂P = 0 := by
      rw [integral_sub ((Lp.memLp (X s)).integrable one_le_two)
        ((Lp.memLp (X t)).integrable one_le_two), hmean s, hmean t, sub_zero]
    have hvarY : Var[fun ω ↦ X s ω - X t ω; P] = C * |s - t| ^ (2 * H) := by
      change Var[⇑(X s) - ⇑(X t); P] = _
      rw [variance_congr (Lp.coeFn_sub (X s) (X t)).symm]
      change Var[⇑(X s - X t); P] = _; rw [variance_eq_sub (Lp.memLp _)]
      change (∫ ω, (X s - X t : Lp ℝ 2 P) ω ^ 2 ∂P) -
          (∫ ω, (X s - X t : Lp ℝ 2 P) ω ∂P) ^ 2 = _
      have hint0 : ∫ ω, (X s - X t : Lp ℝ 2 P) ω ∂P = 0 := by
        rw [integral_congr_ae (Lp.coeFn_sub (X s) (X t))]; exact hmeanY
      have hint2 : ∫ ω, (X s - X t : Lp ℝ 2 P) ω ^ 2 ∂P = ‖X s - X t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun ω ↦ by simp [sq])
      rw [hint2, hint0]; norm_num; exact hnorm s t
    set v : ℝ≥0 := (C * |s - t| ^ (2 * H)).toNNReal
    have hv_coe : (v : ℝ) = C * |s - t| ^ (2 * H) :=
      Real.coe_toNNReal _ (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    have hlaw : HasLaw (fun ω ↦ X s ω - X t ω) (gaussianReal 0 v) P :=
      ⟨hgauss.aemeasurable, by rw [hgauss.map_eq_gaussianReal, hmeanY, hvarY]⟩
    have hint_real : ∫ ω, |X s ω - X t ω| ^ p ∂P = M_real * dist s t ^ (2 : ℝ) := by
      have hcomp : ∫ ω, |X s ω - X t ω| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 v :=
        hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
      rw [hcomp, integral_abs_rpow_gaussianReal_eq v hp, hv_coe,
        Real.mul_rpow hC (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
        Real.dist_eq, show (2 * H) * (p / 2) = 2 by simp only [p]; field_simp [hH.ne']]
      simp only [M_real]; ring
    have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal v hp.le
    have hlint := ofReal_integral_eq_lintegral_ofReal
      ((integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg)
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    calc ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (|X s ω - X t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ = ENNReal.ofReal (∫ ω, |X s ω - X t ω| ^ p ∂P) := hlint.symm
      _ ≤ (M_real.toNNReal : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
            rw [hint_real, ENNReal.ofReal_mul hM_nonneg,
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl
  obtain ⟨Y, hY_mod, hY_cont, _⟩ := hkolm.exists_continuous_modification_real one_lt_two
  exact ⟨Y, hY_mod, hY_cont⟩

private theorem exists_continuous_scaledCorr2DL2
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (c₁ c₂ : ℝ) (k₁ k₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hk₁ : ∀ s t : ℝ, ‖k₁ s - k₁ t‖ ^ 2 = |s - t| ^ (2 * H₁) * ‖k₁ 1‖ ^ 2)
    (hk₂ : ∀ s t : ℝ, ‖k₂ s - k₂ t‖ ^ 2 = |s - t| ^ (2 * H₂) * ‖k₂ 1‖ ^ 2) :
    ∃ Z : Fin 2 → ℝ → Ω → ℝ, (∀ j ω, Continuous (Z j · ω)) ∧
      (∀ j t, Z j t =ᵐ[P] scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t) ∧
      IsGaussianProcess (Function.uncurry Z) P ∧ (∀ j t, ∫ ω, Z j t ω ∂P = 0) ∧
      (∀ j k t s, cov[Z j t, Z k s; P] = cov[scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t,
        scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ k s; P]) := by
  have := hB₁.isProbabilityMeasure
  have hgp_all := isGaussianProcess_scaledCorr2DL2 hB₁ hB₂ hind c₁ c₂ k₁ k₂ ρ
  have hnorm (j : Fin 2) (s t : ℝ) :
      ‖scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j s -
          scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t‖ ^ 2 =
        (if j = 0 then c₁ ^ 2 * ‖k₁ 1‖ ^ 2 else c₂ ^ 2 * ‖k₂ 1‖ ^ 2) *
          |s - t| ^ (2 * (if j = 0 then H₁ else H₂)) := by
    rcases fin_two_cases j with rfl | rfl <;>
    · simp only [scaledCorr2DL2, ↓reduceIte, Fin.reduceEq, ← smul_sub, ← corrWienerL2_sub]
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      simp only [inner_corrWienerL2 hB₁ hB₂ hind hρ, ↓reduceIte, one_mul,
        real_inner_self_eq_norm_sq]
      first | (rw [hk₁ s t]; ring) | (rw [hk₂ s t]; ring)
  obtain ⟨Z₀, hmod₀, hcont₀⟩ := exists_continuous_modification_of_lp
    (scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ 0) (hgp_all.comp_right ((0 : Fin 2), ·))
    (integral_scaledCorr2DL2_eq_zero hB₁ hB₂ c₁ c₂ k₁ k₂ ρ 0)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hH₁ (fun s t ↦ by simpa using hnorm 0 s t)
  obtain ⟨Z₁, hmod₁, hcont₁⟩ := exists_continuous_modification_of_lp
    (scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ 1) (hgp_all.comp_right ((1 : Fin 2), ·))
    (integral_scaledCorr2DL2_eq_zero hB₁ hB₂ c₁ c₂ k₁ k₂ ρ 1)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hH₂ (fun s t ↦ by simpa using hnorm 1 s t)
  let Z : Fin 2 → ℝ → Ω → ℝ := fun j t ω ↦ if j = 0 then Z₀ t ω else Z₁ t ω
  have hmod : ∀ j t, Z j t =ᵐ[P] scaledCorr2DL2 hB₁ hB₂ c₁ c₂ k₁ k₂ ρ j t := fun j t ↦ by
    rcases fin_two_cases j with rfl | rfl
    · exact (hmod₀ t).symm
    · exact (hmod₁ t).symm
  refine ⟨Z, fun j ω ↦ ?_, hmod, hgp_all.congr fun p ↦ (hmod p.1 p.2).symm,
    fun j t ↦ ?_, fun j k t s ↦ TauCeti.covariance_congr_ae (hmod j t) (hmod k s)⟩
  · rcases fin_two_cases j with rfl | rfl <;> simp [Z, hcont₀ ω, hcont₁ ω]
  · rw [integral_congr_ae (hmod j t), integral_scaledCorr2DL2_eq_zero]

/-- **Existence of continuous causal 2D fBm**: `causal2DFbmL2` admits an everywhere-continuous
centered Gaussian modification `Z`. -/
theorem exists_continuous_causal2DFbm (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∃ Z : Fin 2 → ℝ → Ω → ℝ, (∀ j ω, Continuous (Z j · ω)) ∧
      (∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) ∧
      IsGaussianProcess (Function.uncurry Z) P ∧ (∀ j t, ∫ ω, Z j t ω ∂P = 0) ∧
      (∀ j k t s, cov[Z j t, Z k s; P] = cov[causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P]) :=
  exists_continuous_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ hρ hH₁.1 hH₂.1
    (fun s t ↦ by rw [norm_fPlusLp_sub_sq, show 2 * (H₁ - 1 / 2) + 1 = 2 * H₁ by ring])
    (fun s t ↦ by rw [norm_fPlusLp_sub_sq, show 2 * (H₂ - 1 / 2) + 1 = 2 * H₂ by ring])

/-- **Existence of continuous well-balanced 2D fBm**: `wb2DFbmL2` admits an everywhere-continuous
centered Gaussian modification `Z`. -/
theorem exists_continuous_wb2DFbm (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∃ Z : Fin 2 → ℝ → Ω → ℝ, (∀ j ω, Continuous (Z j · ω)) ∧
      (∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) ∧
      IsGaussianProcess (Function.uncurry Z) P ∧ (∀ j t, ∫ ω, Z j t ω ∂P = 0) ∧
      (∀ j k t s, cov[Z j t, Z k s; P] = cov[wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t,
        wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ k s; P]) :=
  exists_continuous_scaledCorr2DL2 hB₁ hB₂ hind _ _ _ _ hρ hH₁.1 hH₂.1
    (fun s t ↦ by rw [norm_wbDiffKernelLp_sub_sq, show 2 * (H₁ - 1 / 2) + 1 = 2 * H₁ by ring])
    (fun s t ↦ by rw [norm_wbDiffKernelLp_sub_sq, show 2 * (H₂ - 1 / 2) + 1 = 2 * H₂ by ring])

end

end ModelsAndContinuity

/-! ### 3. Boundary, Brownian (`H₁ = H₂ = 1 / 2`), and Rotation Properties -/

section RemarksAndConclusions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem wbDiffKernelLp_zero_exp_eq_two_smul_fPlusLp (t : ℝ) :
    wbDiffKernelLp 0 (by norm_num) t = (2 : ℝ) • fPlusLp 0 (by norm_num) t := by
  have hadd := wbSumKernelLp_eq_add (β := 0) (by norm_num) t
  rw [wbSumKernelLp_zero_exp_eq_zero] at hadd
  have hneg : fMinusLp 0 (by norm_num) t = -fPlusLp 0 (by norm_num) t := by
    rw [← add_eq_zero_iff_eq_neg, add_comm]; exact hadd.symm
  rw [wbDiffKernelLp_eq_sub, hneg, sub_neg_eq_add, two_smul]

section
variable {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
  {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)

@[simp] theorem causal2DFbmL2_zero_time (σ₁ σ₂ ρ : ℝ) (j : Fin 2) :
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j 0 = 0 := by
  rcases fin_two_cases j with rfl | rfl <;> simp

@[simp] theorem wb2DFbmL2_zero_time (σ₁ σ₂ ρ : ℝ) (j : Fin 2) :
    wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j 0 = 0 := by
  rcases fin_two_cases j with rfl | rfl <;> simp

theorem causal2DFbmCont_zero_ae {Z : Fin 2 → ℝ → Ω → ℝ} {σ₁ σ₂ ρ : ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j : Fin 2) :
    ∀ᵐ ω ∂P, Z j 0 ω = 0 := by
  filter_upwards [hmod j 0, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
  rw [h1, causal2DFbmL2_zero_time, h2]; rfl

theorem wb2DFbmCont_zero_ae {Z : Fin 2 → ℝ → Ω → ℝ} {σ₁ σ₂ ρ : ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j : Fin 2) :
    ∀ᵐ ω ∂P, Z j 0 ω = 0 := by
  filter_upwards [hmod j 0, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
  rw [h1, wb2DFbmL2_zero_time, h2]; rfl

/-- At `H₁ = H₂ = 1 / 2`, `wb2DFbmLiteralL2` vanishes identically in `L²(P)`. -/
theorem wb2DFbmLiteralL2_half_eq_zero (h1 : H₁ = 1 / 2) (h2 : H₂ = 1 / 2)
    (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) : wb2DFbmLiteralL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t = 0 := by
  subst h1; subst h2
  rcases fin_two_cases j with rfl | rfl <;>
    simp [wb2DFbmLiteralL2_def, wbSumKernelLp_zero_exp_eq_zero]

/-- In `L²(P)`, at `H₁ = H₂ = 1 / 2`, causal and well-balanced 2D fBm coincide. -/
theorem causal2DFbmL2_eq_wb2DFbmL2_half (h1 : H₁ = 1 / 2) (h2 : H₂ = 1 / 2)
    (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (t : ℝ) :
    causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t = wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t := by
  subst h1; subst h2
  rcases fin_two_cases j with rfl | rfl
  · simp only [causal2DFbmL2_zero, wb2DFbmL2_zero, sub_self, causalConst_half, wbConst_half,
      wbDiffKernelLp_zero_exp_eq_two_smul_fPlusLp, corrWienerL2_smul, smul_smul]
    congr 1; ring
  · simp only [causal2DFbmL2_one, wb2DFbmL2_one, sub_self, causalConst_half, wbConst_half,
      wbDiffKernelLp_zero_exp_eq_two_smul_fPlusLp, corrWienerL2_smul, smul_smul]
    congr 1; ring

/-- **Remark 3 part 2 (Pathwise Brownian identification at `H₁ = H₂ = 1 / 2`)**: continuous
modifications `Zc` of `causal2DFbmL2` and `Zwb` of `wb2DFbmL2` are pathwise `P`-indistinguishable
from each other and from `(σ₁ * W̃₁(t), σ₂ * W̃₂(t))`. -/
theorem causal2DFbmL2_eq_wb2DFbmL2_half_ae (h1 : H₁ = 1 / 2) (h2 : H₂ = 1 / 2)
    (σ₁ σ₂ ρ : ℝ) {Zc Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hc_cont : ∀ j ω, Continuous (Zc j · ω)) (hwb_cont : ∀ j ω, Continuous (Zwb j · ω))
    (hc_mod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (hwb_mod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j : Fin 2) :
    Zc j ≡ᵐ[P] (fun t ω ↦ (if j = 0 then σ₁ else σ₂) * corrBrownian B₁ B₂ ρ j t ω) ∧
      Zwb j ≡ᵐ[P] (fun t ω ↦ (if j = 0 then σ₁ else σ₂) * corrBrownian B₁ B₂ ρ j t ω) ∧
      Zc j ≡ᵐ[P] Zwb j := by
  subst h1; subst h2
  have hc_corr (t : ℝ) :
      Zc j t =ᵐ[P] fun ω ↦ (if j = 0 then σ₁ else σ₂) * corrBrownian B₁ B₂ ρ j t ω := by
    have hsm : (causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t : Ω → ℝ) =ᵐ[P]
        fun ω ↦ (if j = 0 then σ₁ else σ₂) *
          corrWienerL2 hB₁ hB₂ ρ j (fPlusLp 0 (by norm_num) t) ω := by
      rcases fin_two_cases j with rfl | rfl
      · have h0 : causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 0 t =
            σ₁ • corrWienerL2 hB₁ hB₂ ρ 0 (fPlusLp 0 (by norm_num) t) := by
          simp only [causal2DFbmL2_zero, sub_self, causalConst_half, mul_one]
        rw [h0]
        refine (Lp.coeFn_smul σ₁
          (corrWienerL2 hB₁ hB₂ ρ 0 (fPlusLp 0 (by norm_num) t))).mono fun ω hω ↦ ?_
        simpa [Pi.smul_apply, smul_eq_mul] using hω
      · have h1 : causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ 1 t =
            σ₂ • corrWienerL2 hB₁ hB₂ ρ 1 (fPlusLp 0 (by norm_num) t) := by
          simp only [causal2DFbmL2_one, sub_self, causalConst_half, mul_one]
        rw [h1]
        refine (Lp.coeFn_smul σ₂
          (corrWienerL2 hB₁ hB₂ ρ 1 (fPlusLp 0 (by norm_num) t))).mono fun ω hω ↦ ?_
        simpa [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hc_mod j t, hsm, corrWienerL2_fPlusLp_zero_exp_ae hB₁ hB₂ ρ j t] with
      ω hzc hsmω hcw; rw [hzc, hsmω, hcw]
  have hwb_corr (t : ℝ) :
      Zwb j t =ᵐ[P] fun ω ↦ (if j = 0 then σ₁ else σ₂) * corrBrownian B₁ B₂ ρ j t ω := by
    refine (hwb_mod j t).trans ?_
    rw [← causal2DFbmL2_eq_wb2DFbmL2_half hB₁ hB₂ hH₁ hH₂ rfl rfl σ₁ σ₂ ρ j t]
    exact (hc_mod j t).symm.trans (hc_corr t)
  have hcont_corr : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ (if j = 0 then σ₁ else σ₂) * corrBrownian B₁ B₂ ρ j t ω) :=
    (corrBrownian_ae_continuous hB₁ hB₂ ρ j).mono fun _ hω ↦ continuous_const.mul hω
  have hc_ind := IsModification.indistinguishable_of_continuous hc_corr
    (.of_forall (hc_cont j)) hcont_corr
  have hwb_ind := IsModification.indistinguishable_of_continuous hwb_corr
    (.of_forall (hwb_cont j)) hcont_corr
  exact ⟨hc_ind, hwb_ind, hc_ind.trans hwb_ind.symm⟩

end

private lemma inner_eq_twoSidedFbmCov_of_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℝ → E) {H : ℝ} (hk0 : k 0 = 0)
    (hk : ∀ t s : ℝ, ‖k t - k s‖ ^ 2 = |t - s| ^ (2 * H) * ‖k 1‖ ^ 2) (t s : ℝ) :
    ⟪k t, k s⟫_ℝ = ‖k 1‖ ^ 2 * twoSidedFbmCov H t s := by
  have hpol : ⟪k t, k s⟫_ℝ = (1 / 2 : ℝ) * (‖k t‖ ^ 2 + ‖k s‖ ^ 2 - ‖k t - k s‖ ^ 2) := by
    linarith [norm_sub_sq_real (k t) (k s)]
  have hnorm (r : ℝ) : ‖k r‖ ^ 2 = |r| ^ (2 * H) * ‖k 1‖ ^ 2 := by
    simpa [hk0, sub_zero] using hk r 0
  have hsub := hk t s; rw [abs_sub_comm] at hsub
  rw [hpol, hnorm t, hnorm s, hsub, twoSidedFbmCov_apply]; ring

/-- Polarization of `norm_fPlusLp_sub_sq` against `twoSidedFbmCov H t s`. -/
theorem inner_fPlusLp_eq_twoSidedFbmCov {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (t s : ℝ) :
    ⟪fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) t,
      fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) s⟫_ℝ =
      ‖fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2 * twoSidedFbmCov H t s :=
  inner_eq_twoSidedFbmCov_of_norm_sub_sq (fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH))
    (fPlusLp_zero_time _) (fun u v ↦ by
      rw [norm_fPlusLp_sub_sq, show 2 * (H - 1 / 2) + 1 = 2 * H by ring]) t s

/-- Polarization of `norm_wbDiffKernelLp_sub_sq` against `twoSidedFbmCov H t s`. -/
theorem inner_wbDiffKernelLp_eq_twoSidedFbmCov {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (t s : ℝ) :
    ⟪wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) t,
      wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) s⟫_ℝ =
      ‖wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2 * twoSidedFbmCov H t s :=
  inner_eq_twoSidedFbmCov_of_norm_sub_sq (wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH))
    (wbDiffKernelLp_zero_time _) (fun u v ↦ by
      rw [norm_wbDiffKernelLp_sub_sq, show 2 * (H - 1 / 2) + 1 = 2 * H by ring]) t s

/-- Nondegeneracy of the `L²(ℝ)` norm of `fPlusLp β hβ 1`. -/
theorem norm_fPlusLp_one_pos {β : ℝ} (hβ : |β| < 1 / 2) : 0 < ‖fPlusLp β hβ 1‖ ^ 2 := by
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
  have hae : (fun x ↦ fPlus x 1 β) =ᵐ[volume] 0 := by
    filter_upwards [coeFn_fPlusLp hβ 1, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
    rw [← hx, h0, hz]
  have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | fPlus x 1 β ≠ 0} := fun x hx ↦ by
    change fPlus x 1 β ≠ 0
    rw [fPlus_def, posPow_of_pos (sub_pos.mpr hx.2), posPow_of_nonpos (neg_nonpos.mpr hx.1.le),
      sub_zero]
    exact (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β).ne'
  have hle : volume (Ioo (0 : ℝ) 1) ≤ 0 := (ae_iff.mp hae) ▸ measure_mono hsub
  rw [Real.volume_Ioo] at hle; norm_num at hle

/-- Action of a `2 × 2` matrix `R` on a 2D stochastic process `Z : Fin 2 → ℝ → Ω → ℝ`. -/
noncomputable def rotate2D (R : Matrix (Fin 2) (Fin 2) ℝ) (Z : Fin 2 → ℝ → Ω → ℝ) :
    Fin 2 → ℝ → Ω → ℝ := fun j t ω ↦ R j 0 * Z 0 t ω + R j 1 * Z 1 t ω

/-- Standard `2 × 2` rotation matrix `[[cos θ, sin θ], [-sin θ, cos θ]]`. -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

theorem rotate2D_def (R : Matrix (Fin 2) (Fin 2) ℝ) (Z : Fin 2 → ℝ → Ω → ℝ) :
    rotate2D R Z = fun j t ω ↦ R j 0 * Z 0 t ω + R j 1 * Z 1 t ω := by rfl
@[simp] theorem rotate2D_apply (R : Matrix (Fin 2) (Fin 2) ℝ) (Z : Fin 2 → ℝ → Ω → ℝ)
    (j : Fin 2) (t : ℝ) (ω : Ω) :
    rotate2D R Z j t ω = R j 0 * Z 0 t ω + R j 1 * Z 1 t ω := by rfl
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by rfl

theorem rotMatrix_mem_orthogonalGroup (θ : ℝ) :
    rotMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private theorem isGaussianProcess_rotate2D {Z : Fin 2 → ℝ → Ω → ℝ}
    (hgp : IsGaussianProcess (Function.uncurry Z) P) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsGaussianProcess (Function.uncurry (rotate2D R Z)) P := by
  classical
  refine hgp.of_isGaussianProcess fun ⟨j, t⟩ ↦ ?_
  let I : Finset (Fin 2 × ℝ) := {(0, t), (1, t)}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    R j 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(0, t), by simp [I]⟩ +
    R j 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(1, t), by simp [I]⟩
  exact ⟨I, L, fun ω ↦ by simp [L, Finset.restrict_def, smul_eq_mul]⟩

private theorem covariance_rotate2D [IsProbabilityMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ}
    (hgp : IsGaussianProcess (Function.uncurry Z) P)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) (t s : ℝ) :
    cov[rotate2D R Z j t, rotate2D R Z k s; P] =
      R j 0 * R k 0 * cov[Z 0 t, Z 0 s; P] + R j 0 * R k 1 * cov[Z 0 t, Z 1 s; P] +
      R j 1 * R k 0 * cov[Z 1 t, Z 0 s; P] + R j 1 * R k 1 * cov[Z 1 t, Z 1 s; P] := by
  have hmem (a : Fin 2) (r : ℝ) : MemLp (Z a r) 2 P := (hgp.hasGaussianLaw_eval (a, r)).memLp_two
  simp only [rotate2D_def]
  change cov[(fun ω ↦ R j 0 * Z 0 t ω) + (fun ω ↦ R j 1 * Z 1 t ω),
    (fun ω ↦ R k 0 * Z 0 s ω) + (fun ω ↦ R k 1 * Z 1 s ω); P] = _
  rw [covariance_add_left ((hmem 0 t).const_mul _) ((hmem 1 t).const_mul _)
      (((hmem 0 s).const_mul _).add ((hmem 1 s).const_mul _)),
    covariance_add_right ((hmem 0 t).const_mul _) ((hmem 0 s).const_mul _) ((hmem 1 s).const_mul _),
    covariance_add_right ((hmem 1 t).const_mul _) ((hmem 0 s).const_mul _) ((hmem 1 s).const_mul _),
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

private lemma rotate2D_integral_eq_zero {Z : Fin 2 → ℝ → Ω → ℝ}
    (hgp : IsGaussianProcess (Function.uncurry Z) P) (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (t : ℝ) :
    ∫ ω, rotate2D R Z j t ω ∂P = 0 := by
  have hi0 : Integrable (fun ω ↦ R j 0 * Z 0 t ω) P :=
    (hgp.hasGaussianLaw_eval (0, t)).integrable.const_mul _
  have hi1 : Integrable (fun ω ↦ R j 1 * Z 1 t ω) P :=
    (hgp.hasGaussianLaw_eval (1, t)).integrable.const_mul _
  simp only [rotate2D_apply]
  change ∫ ω, ((fun ω ↦ R j 0 * Z 0 t ω) ω + (fun ω ↦ R j 1 * Z 1 t ω) ω) ∂P = 0
  rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul, hmean, hmean,
    mul_zero, mul_zero, add_zero]

private lemma causal2DFbmCont_isGaussian_and_mean {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) :
    IsGaussianProcess (Function.uncurry Z) P ∧ ∀ j t, ∫ ω, Z j t ω ∂P = 0 := by
  have := hB₁.isProbabilityMeasure
  refine ⟨(isGaussianProcess_causal2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ).congr
    fun p ↦ (hmod p.1 p.2).symm, fun j t ↦ ?_⟩
  rw [integral_congr_ae (hmod j t), integral_causal2DFbmL2_eq_zero]

private lemma covariance_causal2DFbmCont_eq_hurst {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH σ₁ σ₂ ρ j t) (a b : Fin 2) (t s : ℝ) :
    cov[Z a t, Z b s; P] =
      causalConstSq H * ‖fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2 *
        (if a = 0 then σ₁ else σ₂) * (if b = 0 then σ₁ else σ₂) *
        (if a = b then 1 else ρ) * twoSidedFbmCov H t s := by
  rw [TauCeti.covariance_congr_ae (hmod a t) (hmod b s),
    covariance_causal2DFbmL2 hB₁ hB₂ hind hH hH σ₁ σ₂ hρ a b t s]
  rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
    (simp only [↓reduceIte, Fin.reduceEq, one_ne_zero, inner_fPlusLp_eq_twoSidedFbmCov hH t s]
     ring_nf; rw [causalConst_sq hH]; ring)

/-- **Conclusions (Rotations when `H₁ = H₂ = H`)**: applying any `2 × 2` matrix `R` to a
continuous causal 2D fBm with `H₁ = H₂ = H` yields a continuous centered Gaussian process whose
marginals retain covariance `c * twoSidedFbmCov H t s`, and normalizing when `0 < c` yields a
1D `IsTwoSidedFBM H`. -/
theorem causal2DFbmCont_rotate_isGaussian_equal_cov {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {Z : Fin 2 → ℝ → Ω → ℝ} (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH σ₁ σ₂ ρ j t)
    (R : Matrix (Fin 2) (Fin 2) ℝ) :
    let Y := rotate2D R Z
    (∀ j ω, Continuous (Y j · ω)) ∧ IsGaussianProcess (Function.uncurry Y) P ∧
    (∀ j t, ∫ ω, Y j t ω ∂P = 0) ∧ (∀ j : Fin 2, ∃ c : ℝ, 0 ≤ c ∧
      (∀ t s : ℝ, cov[Y j t, Y j s; P] = c * twoSidedFbmCov H t s) ∧
      (0 < c → IsTwoSidedFBM H (fun t ω ↦ (Real.sqrt c)⁻¹ * Y j t ω) P)) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp_Z, hmean_Z⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH hH σ₁ σ₂ ρ hmod
  have hgp_Y := isGaussianProcess_rotate2D hgp_Z R
  have hmean_Y := rotate2D_integral_eq_zero hgp_Z hmean_Z R
  have hcont_Y (j : Fin 2) (ω : Ω) : Continuous (rotate2D R Z j · ω) :=
    (continuous_const.mul (hcont 0 ω)).add (continuous_const.mul (hcont 1 ω))
  refine ⟨hcont_Y, hgp_Y, hmean_Y, fun j ↦ ?_⟩
  let κ : ℝ := causalConstSq H * ‖fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2
  let c : ℝ := κ * ((R j 0 * σ₁) ^ 2 + 2 * ρ * (R j 0 * σ₁) * (R j 1 * σ₂) + (R j 1 * σ₂) ^ 2)
  have hc_nonneg : 0 ≤ c := by
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hq :
        0 ≤ (R j 0 * σ₁) ^ 2 + 2 * ρ * (R j 0 * σ₁) * (R j 1 * σ₂) + (R j 1 * σ₂) ^ 2 := by
      nlinarith [sq_nonneg (R j 0 * σ₁ + ρ * (R j 1 * σ₂)), mul_nonneg h1ρ (sq_nonneg (R j 1 * σ₂))]
    exact mul_nonneg (mul_pos (causalConstSq_pos hH) (norm_fPlusLp_one_pos _)).le hq
  have hcov_Y (t s : ℝ) :
      cov[rotate2D R Z j t, rotate2D R Z j s; P] = c * twoSidedFbmCov H t s := by
    rw [covariance_rotate2D hgp_Z R j j t s,
      covariance_causal2DFbmCont_eq_hurst hB₁ hB₂ hind hH σ₁ σ₂ hρ hmod 0 0 t s,
      covariance_causal2DFbmCont_eq_hurst hB₁ hB₂ hind hH σ₁ σ₂ hρ hmod 0 1 t s,
      covariance_causal2DFbmCont_eq_hurst hB₁ hB₂ hind hH σ₁ σ₂ hρ hmod 1 0 t s,
      covariance_causal2DFbmCont_eq_hurst hB₁ hB₂ hind hH σ₁ σ₂ hρ hmod 1 1 t s]
    simp only [↓reduceIte, Fin.reduceEq, one_ne_zero]; dsimp only [c, κ]; ring
  refine ⟨c, hc_nonneg, hcov_Y, fun hc_pos ↦
    { isGaussianProcess := (hgp_Y.comp_right (j, ·)).smul (fun _ ↦ (Real.sqrt c)⁻¹)
      integral_eval := fun t ↦ by rw [integral_const_mul, hmean_Y j t, mul_zero]
      covariance_eval := fun s t ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right, hcov_Y s t]
        have hsq : (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * c) = 1 := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
        linear_combination twoSidedFbmCov H s t * hsq
      ae_continuous := .of_forall fun ω ↦ continuous_const.mul (hcont_Y j ω) }⟩

private theorem map_restrict_eq_of_mean_cov {T : Type*} {X Y : T → Ω → ℝ}
    (hgpX : IsGaussianProcess X P) (hgpY : IsGaussianProcess Y P)
    {m : T → ℝ} {K : T → T → ℝ} (hmX : ∀ t, ∫ ω, X t ω ∂P = m t)
    (hmY : ∀ t, ∫ ω, Y t ω ∂P = m t) (hcX : ∀ s t, cov[X s, X t; P] = K s t)
    (hcY : ∀ s t, cov[Y s, Y t; P] = K s t) (I : Finset T) :
    P.map (fun ω ↦ I.restrict (X · ω)) = P.map (fun ω ↦ I.restrict (Y · ω)) := by
  have help {U : T → Ω → ℝ} (hU : IsGaussianProcess U P) (hmU : ∀ t, ∫ ω, U t ω ∂P = m t)
      (hcU : ∀ s t, cov[U s, U t; P] = K s t) :
      P.map (fun ω ↦ I.restrict (U · ω)) = gaussianProjectiveFamily m K I := by
    let U' : T → Ω → ℝ := fun t ↦ (hU.aemeasurable t).mk (U t)
    have hU'_meas : ∀ t, Measurable (U' t) := fun t ↦ (hU.aemeasurable t).measurable_mk
    have hmod : IsModification P U U' := fun t ↦ (hU.aemeasurable t).ae_eq_mk
    have hm' : ∀ t, ∫ ω, U' t ω ∂P = m t := fun t ↦ by rw [← integral_congr_ae (hmod t), hmU t]
    have hc' : ∀ s t, cov[U' s, U' t; P] = K s t :=
      fun s t ↦ by rw [← TauCeti.covariance_congr_ae (hmod s) (hmod t), hcU s t]
    obtain ⟨_, hmap⟩ :=
      map_eq_gaussianProcessLaw_of_isGaussianProcess hU'_meas (hU.congr hmod) hm' hc'
    rw [hmod.map_restrict_eq I, show (fun ω ↦ I.restrict (U' · ω)) =
        I.restrict ∘ fun ω t ↦ U' t ω from rfl,
      ← Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hU'_meas),
      hmap, map_restrict_gaussianProcessLaw]
  exact (help hgpX hmX hcX).trans (help hgpY hmY hcY).symm

/-- **Conclusions (`O(2)` law invariance when `H₁ = H₂ = H`, `σ₁ = σ₂`, `ρ = 0`)**:
any orthogonal matrix `R ∈ O(2)` preserves all finite-dimensional distributions on `Fin 2 × ℝ`
and the Borel path-space law on `C(ℝ, ℝ × ℝ)`. -/
theorem causal2DFbmCont_orth_law_invariant {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ : ℝ) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH σ σ 0 j t)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    let Y := rotate2D R Z
    have hcont_Y : ∀ j ω, Continuous (Y j · ω) := fun _ ω ↦ by
      simp only [Y, rotate2D_apply]
      exact (continuous_const.mul (hcont 0 ω)).add (continuous_const.mul (hcont 1 ω))
    (∀ I : Finset (Fin 2 × ℝ), P.map (fun ω ↦ I.restrict (fun p ↦ Y p.1 p.2 ω)) =
      P.map (fun ω ↦ I.restrict (fun p ↦ Z p.1 p.2 ω))) ∧
    P.map (fun ω ↦ (⟨fun t ↦ (Y 0 t ω, Y 1 t ω),
        (hcont_Y 0 ω).prodMk (hcont_Y 1 ω)⟩ : C(ℝ, ℝ × ℝ))) =
      P.map (fun ω ↦ (⟨fun t ↦ (Z 0 t ω, Z 1 t ω),
        (hcont 0 ω).prodMk (hcont 1 ω)⟩ : C(ℝ, ℝ × ℝ))) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp_Z, hmean_Z⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH hH σ σ 0 hmod
  have hgp_Y := isGaussianProcess_rotate2D hgp_Z R
  have hmean_Y (p : Fin 2 × ℝ) : ∫ ω, rotate2D R Z p.1 p.2 ω ∂P = 0 :=
    rotate2D_integral_eq_zero hgp_Z hmean_Z R p.1 p.2
  have hρ0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let κ : ℝ := σ ^ 2 * causalConstSq H * ‖fPlusLp (H - 1 / 2) (abs_sub_half_lt_half hH) 1‖ ^ 2
  have hcov_Z (p q : Fin 2 × ℝ) : cov[Z p.1 p.2, Z q.1 q.2; P] =
      (if p.1 = q.1 then 1 else 0) * κ * twoSidedFbmCov H p.2 q.2 := by
    rw [covariance_causal2DFbmCont_eq_hurst hB₁ hB₂ hind hH σ σ hρ0 hmod p.1 q.1 p.2 q.2]
    simp only [ite_self]; dsimp only [κ]; ring
  have hcov_Y (p q : Fin 2 × ℝ) : cov[rotate2D R Z p.1 p.2, rotate2D R Z q.1 q.2; P] =
      (if p.1 = q.1 then 1 else 0) * κ * twoSidedFbmCov H p.2 q.2 := by
    rw [covariance_rotate2D hgp_Z R p.1 q.1 p.2 q.2, hcov_Z (0, p.2) (0, q.2),
      hcov_Z (0, p.2) (1, q.2), hcov_Z (1, p.2) (0, q.2), hcov_Z (1, p.2) (1, q.2),
      Matrix.mem_orthogonalGroup_iff] at *
    have hRR := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M p.1 q.1) hR
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] at hRR
    simp only [↓reduceIte, Fin.reduceEq, one_ne_zero, zero_mul]
    linear_combination (κ * twoSidedFbmCov H p.2 q.2) * hRR
  have hfin : ∀ I : Finset (Fin 2 × ℝ),
      P.map (fun ω ↦ I.restrict (fun p ↦ rotate2D R Z p.1 p.2 ω)) =
        P.map (fun ω ↦ I.restrict (fun p ↦ Z p.1 p.2 ω)) :=
    map_restrict_eq_of_mean_cov hgp_Y hgp_Z hmean_Y (fun p ↦ hmean_Z p.1 p.2) hcov_Y hcov_Z
  refine ⟨hfin, ?_⟩
  let hcont_Y : ∀ j ω, Continuous (rotate2D R Z j · ω) := fun _ ω ↦
    (continuous_const.mul (hcont 0 ω)).add (continuous_const.mul (hcont 1 ω))
  let ΦY : Ω → C(ℝ, ℝ × ℝ) := fun ω ↦
    ⟨fun t ↦ (rotate2D R Z 0 t ω, rotate2D R Z 1 t ω), (hcont_Y 0 ω).prodMk (hcont_Y 1 ω)⟩
  let ΦZ : Ω → C(ℝ, ℝ × ℝ) := fun ω ↦
    ⟨fun t ↦ (Z 0 t ω, Z 1 t ω), (hcont 0 ω).prodMk (hcont 1 ω)⟩
  have hΦY_ae : AEMeasurable ΦY P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (hgp_Y.aemeasurable (0, t)).prodMk (hgp_Y.aemeasurable (1, t))
  have hΦZ_ae : AEMeasurable ΦZ P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (hgp_Z.aemeasurable (0, t)).prodMk (hgp_Z.aemeasurable (1, t))
  have : IsFiniteMeasure (P.map ΦY) := Measure.isFiniteMeasure_map P ΦY
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]; intro I
  rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hΦY_ae,
    AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hΦZ_ae]
  let J : Finset (Fin 2 × ℝ) := (Finset.univ : Finset (Fin 2)) ×ˢ I
  let ψ : (J → ℝ) → (I → ℝ × ℝ) := fun x i ↦
    (x ⟨(0, i.1), Finset.mem_product.mpr ⟨Finset.mem_univ 0, i.2⟩⟩,
      x ⟨(1, i.1), Finset.mem_product.mpr ⟨Finset.mem_univ 1, i.2⟩⟩)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun _ ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmY : AEMeasurable (fun ω ↦ J.restrict (fun p ↦ rotate2D R Z p.1 p.2 ω)) P :=
    (hgp_Y.hasGaussianLaw J).aemeasurable
  have hmZ : AEMeasurable (fun ω ↦ J.restrict (fun p ↦ Z p.1 p.2 ω)) P :=
    (hgp_Z.hasGaussianLaw J).aemeasurable
  have hJY : ContinuousMap.evalFinset I ∘ ΦY =
      ψ ∘ fun ω ↦ J.restrict (fun p ↦ rotate2D R Z p.1 p.2 ω) := by
    ext ω i <;> simp [ΦY, ψ, ContinuousMap.evalFinset_apply]
  have hJZ : ContinuousMap.evalFinset I ∘ ΦZ =
      ψ ∘ fun ω ↦ J.restrict (fun p ↦ Z p.1 p.2 ω) := by
    ext ω i <;> simp [ΦZ, ψ, ContinuousMap.evalFinset_apply]
  rw [hJY, hJZ, ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hmY,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hmZ, hfin J]

/-- **Conclusions (Non-fBm marginals under rotation when `H₁ ≠ H₂`)**: for uncorrelated (`ρ = 0`)
causal 2D fBm with `H₁ ≠ H₂` and `σ₁, σ₂ ≠ 0`, `(cos θ) Z₀ + (sin θ) Z₁` (`cos θ, sin θ ≠ 0`)
does not have variance `c * |t| ^ (2 * H)` or covariance `c * twoSidedFbmCov H s t`. -/
theorem not_fbmCov_rotate_of_ne {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (hne : H₁ ≠ H₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ 0 j t)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let Y := fun t ω ↦ Real.cos θ * Z 0 t ω + Real.sin θ * Z 1 t ω
    (¬ ∃ c H : ℝ, ∀ t : ℝ, Var[Y t; P] = c * |t| ^ (2 * H)) ∧
    (¬ ∃ c H : ℝ, ∀ s t : ℝ, cov[Y s, Y t; P] = c * twoSidedFbmCov H s t) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp_Z, _⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ 0 hmod
  have hρ0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let u : ℝ := (Real.cos θ * σ₁) ^ 2 * causalConstSq H₁ *
    ‖fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) 1‖ ^ 2
  let v : ℝ := (Real.sin θ * σ₂) ^ 2 * causalConstSq H₂ *
    ‖fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) 1‖ ^ 2
  have hu : 0 < u := mul_pos (mul_pos (sq_pos_of_pos (abs_pos.mpr (mul_ne_zero hcos hσ₁)))
    (causalConstSq_pos hH₁) |>.trans_eq (by rw [sq_abs])) (norm_fPlusLp_one_pos _)
  have hv : 0 < v := mul_pos (mul_pos (sq_pos_of_pos (abs_pos.mpr (mul_ne_zero hsin hσ₂)))
    (causalConstSq_pos hH₂) |>.trans_eq (by rw [sq_abs])) (norm_fPlusLp_one_pos _)
  have hmem (t : ℝ) : MemLp (fun ω ↦ Real.cos θ * Z 0 t ω + Real.sin θ * Z 1 t ω) 2 P :=
    ((hgp_Z.hasGaussianLaw_eval (0, t)).memLp_two.const_mul _).add
      ((hgp_Z.hasGaussianLaw_eval (1, t)).memLp_two.const_mul _)
  have hvar (t : ℝ) : Var[fun ω ↦ Real.cos θ * Z 0 t ω + Real.sin θ * Z 1 t ω; P] =
      u * |t| ^ (2 * H₁) + v * |t| ^ (2 * H₂) := by
    let f₀ : Ω → ℝ := fun ω ↦ Real.cos θ * Z 0 t ω
    let f₁ : Ω → ℝ := fun ω ↦ Real.sin θ * Z 1 t ω
    have hf₀ : MemLp f₀ 2 P := (hgp_Z.hasGaussianLaw_eval (0, t)).memLp_two.const_mul _
    have hf₁ : MemLp f₁ 2 P := (hgp_Z.hasGaussianLaw_eval (1, t)).memLp_two.const_mul _
    change Var[f₀ + f₁; P] = _
    rw [← covariance_self (hf₀.add hf₁).aemeasurable, covariance_add_left hf₀ hf₁ (hf₀.add hf₁),
      covariance_add_right hf₀ hf₀ hf₁, covariance_add_right hf₁ hf₀ hf₁]
    simp only [f₀, f₁, covariance_const_mul_left, covariance_const_mul_right,
      TauCeti.covariance_congr_ae (hmod 0 t) (hmod 0 t),
      TauCeti.covariance_congr_ae (hmod 0 t) (hmod 1 t),
      TauCeti.covariance_congr_ae (hmod 1 t) (hmod 0 t),
      TauCeti.covariance_congr_ae (hmod 1 t) (hmod 1 t),
      covariance_causal2DFbmL2 hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ0, ↓reduceIte, Fin.reduceEq,
      one_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
      inner_fPlusLp_eq_twoSidedFbmCov hH₁ t t, inner_fPlusLp_eq_twoSidedFbmCov hH₂ t t,
      twoSidedFbmCov_self hH₁.1.ne', twoSidedFbmCov_self hH₂.1.ne']
    have hc₁ : causalConst H₁ * causalConst H₁ = causalConstSq H₁ := by
      rw [← sq, causalConst_sq hH₁]
    have hc₂ : causalConst H₂ * causalConst H₂ = causalConstSq H₂ := by
      rw [← sq, causalConst_sq hH₂]
    dsimp only [u, v]
    linear_combination
      (Real.cos θ) ^ 2 * σ₁ ^ 2 *
        ‖fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) 1‖ ^ 2 * |t| ^ (2 * H₁) * hc₁ +
      (Real.sin θ) ^ 2 * σ₂ ^ 2 *
        ‖fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) 1‖ ^ 2 * |t| ^ (2 * H₂) * hc₂
  have hno_pow : ¬ ∃ c H : ℝ, ∀ t : ℝ,
      u * |t| ^ (2 * H₁) + v * |t| ^ (2 * H₂) = c * |t| ^ (2 * H) := by
    rintro ⟨c, H, hc⟩
    have h1 := hc 1; have h2 := hc 2; have h4 := hc 4
    simp only [abs_one, Real.one_rpow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1 h2 h4
    set a : ℝ := (2 : ℝ) ^ (2 * H₁); set b : ℝ := (2 : ℝ) ^ (2 * H₂); set d : ℝ := (2 : ℝ) ^ (2 * H)
    have h4pow (x : ℝ) : (4 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        mul_comm (2 : ℝ) x, Real.rpow_mul zero_le_two, ← Real.rpow_two]
    rw [h4pow, h4pow, h4pow, ← h1] at h4; rw [← h1] at h2
    have hzero : u * v * (a - b) ^ 2 = 0 := by
      linear_combination (u + v) * h4 - (u * a + v * b + (u + v) * d) * h2
    have hab_ne : a ≠ b := fun hab ↦
      hne (by have := (Real.rpow_right_inj zero_lt_two (by norm_num)).mp hab; linarith)
    exact (mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab_ne))).ne' hzero
  refine ⟨fun ⟨c, H, h⟩ ↦ hno_pow ⟨c, H, fun t ↦ (hvar t).symm.trans (h t)⟩, ?_⟩
  rintro ⟨c, H, h⟩
  by_cases hH0 : H = 0
  · subst hH0; refine hno_pow ⟨c / 2, 0, fun t ↦ ?_⟩
    have ht := h t t; dsimp only at ht; rw [covariance_self (hmem t).aemeasurable] at ht
    have heq := (hvar t).symm.trans ht
    rw [twoSidedFbmCov_apply, sub_self, abs_zero, mul_zero, Real.rpow_zero, Real.rpow_zero] at heq
    rw [mul_zero, Real.rpow_zero, mul_one]; linarith [heq]
  · refine hno_pow ⟨c, H, fun t ↦ ?_⟩
    have ht := h t t; dsimp only at ht
    rw [covariance_self (hmem t).aemeasurable, twoSidedFbmCov_self hH0] at ht
    exact (hvar t).symm.trans ht

/-- Specialization of `not_fbmCov_rotate_of_ne` at `θ = π / 4`. -/
theorem not_fbmCov_rotate_pi_div_four {B₁ B₂ : ℝ → Ω → ℝ}
    (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (hne : H₁ ≠ H₂)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ 0 j t) :
    let Y := fun t ω ↦ Real.cos (Real.pi / 4) * Z 0 t ω + Real.sin (Real.pi / 4) * Z 1 t ω
    (¬ ∃ c H : ℝ, ∀ t : ℝ, Var[Y t; P] = c * |t| ^ (2 * H)) ∧
    (¬ ∃ c H : ℝ, ∀ s t : ℝ, cov[Y s, Y t; P] = c * twoSidedFbmCov H s t) :=
  not_fbmCov_rotate_of_ne hB₁ hB₂ hind hH₁ hH₂ hne hσ₁ hσ₂ hmod
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'

/-- **Non-vacuity witness**: product measure construction of two independent everywhere-continuous
two-sided standard Brownian motions on `(ℝ → ℝ) × (ℝ → ℝ)`. -/
theorem exists_indep_twoSidedFBM_half :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B₁ B₂ : ℝ → Ω → ℝ), IsTwoSidedFBM (1 / 2) B₁ P ∧ IsTwoSidedFBM (1 / 2) B₂ P ∧
        IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P := by
  obtain ⟨B, hB, hB_cont⟩ :=
    exists_continuous_isTwoSidedFBM (H := 1 / 2) (by norm_num) (by norm_num)
  set P₀ := gaussianProcessLaw 0 (twoSidedFbmCov (1 / 2))
    (isCovarianceKernel_twoSidedFbmCov (by norm_num) (by norm_num))
  have : IsProbabilityMeasure P₀ := hB.isProbabilityMeasure
  have hasm (r : ℝ) : AEStronglyMeasurable (B r) P₀ :=
    (hB.isGaussianProcess.hasGaussianLaw_eval r).aemeasurable.aestronglyMeasurable
  have hcomp (π : ((ℝ → ℝ) × (ℝ → ℝ)) → (ℝ → ℝ)) (hmp : MeasurePreserving π (P₀.prod P₀) P₀) :
      IsTwoSidedFBM (1 / 2) (fun t ω ↦ B t (π ω)) (P₀.prod P₀) := by
    refine
      { isGaussianProcess := ⟨fun I ↦ ?_⟩
        integral_eval := fun t ↦ ?_
        covariance_eval := fun s t ↦ ?_
        ae_continuous := .of_forall fun ω ↦ hB_cont (π ω) }
    · let f : (ℝ → ℝ) → (I → ℝ) := fun ω₀ ↦ I.restrict (B · ω₀)
      have hf : AEMeasurable f P₀ := (hB.isGaussianProcess.hasGaussianLaw I).aemeasurable
      have hmap : (P₀.prod P₀).map (f ∘ π) = P₀.map f := by
        rw [Measure.map_congr (hmp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk),
          ← Measure.map_map hf.measurable_mk hmp.measurable, hmp.map_eq,
          Measure.map_congr hf.ae_eq_mk]
      exact ⟨hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
        hmap ▸ (hB.isGaussianProcess.hasGaussianLaw I).isGaussian_map⟩
    · rw [← hB.integral_eval t]
      exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hasm t)).symm.trans
        (by rw [hmp.map_eq])
    · have hmap_cov := covariance_map (μ := P₀.prod P₀) (Z := π)
        (hmp.map_eq.symm ▸ hasm s) (hmp.map_eq.symm ▸ hasm t) hmp.measurable.aemeasurable
      rw [hmp.map_eq] at hmap_cov; exact hmap_cov.symm.trans (hB.covariance_eval s t)
  have hB_path : AEMeasurable (fun ω₀ s ↦ B s ω₀) P₀ := by
    rw [show (fun ω₀ s ↦ B s ω₀) = (fun γ : C(ℝ, ℝ) ↦ (γ : ℝ → ℝ)) ∘ IsTwoSidedFBM.pathMap B
      from funext fun ω₀ ↦ funext fun s ↦ (IsTwoSidedFBM.pathMap_apply_of_continuous
        (hB_cont ω₀) s).symm]
    exact (Measurable.of_eval fun s ↦ ContinuousMap.measurable_eval s).comp_aemeasurable
      hB.aemeasurable_pathMap
  exact ⟨(ℝ → ℝ) × (ℝ → ℝ), inferInstance, P₀.prod P₀, inferInstance,
    (fun t ω ↦ B t ω.1), (fun t ω ↦ B t ω.2),
    hcomp Prod.fst MeasureTheory.measurePreserving_fst,
    hcomp Prod.snd MeasureTheory.measurePreserving_snd, indepFun_prod₀ hB_path hB_path⟩

end RemarksAndConclusions

end Papers.arxiv_2509_07537
