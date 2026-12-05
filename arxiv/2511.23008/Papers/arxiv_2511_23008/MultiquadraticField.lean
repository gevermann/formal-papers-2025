module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_23008.Multiquadratic
public import Papers.arxiv_2511_23008.SphericalCovariance
public import Papers.arxiv_2511_23008.SphericalField
public import Papers.arxiv_2511_23008.SphericalIsotropic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Karhunen–Loève Multiquadratic Random Field on Hyperspheres

Constructs the canonical isotropic $\mathbb{R}^2$-valued Karhunen–Loève spherical random field on
$\mathbb{S}^d$ ($d \ge 2$) associated with the harmonic-mode normalized multiquadratic
$d$-Schoenberg operators `multiquadraticModeOp`, as needed for Proposition 3.3 of Caponera,
Ferreira, and Porcu, *Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian
Measures*.

## Main declarations

* `Papers.«arxiv-2511.23008».multiquadraticModeOp`,
  `Papers.«arxiv-2511.23008».isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode`, and
  `Papers.«arxiv-2511.23008».hasSum_multiquadraticMode_gegenbauer`: harmonic-mode normalized
  $d$-Schoenberg operators $b_n / h(d, n)$ and their normalized Gegenbauer expansion.
* `Papers.«arxiv-2511.23008».multiquadraticKLMeasure`,
  `Papers.«arxiv-2511.23008».multiquadraticKLField`,
  `Papers.«arxiv-2511.23008».isIsotropicSphericalField_multiquadraticKLField`,
  `Papers.«arxiv-2511.23008».crossCovOp_multiquadraticKLField_eq`, and
  `Papers.«arxiv-2511.23008».isotropicSchoenbergOp_multiquadraticKLField`: explicit canonical
  Karhunen–Loève isotropic $\mathbb{R}^2$-valued random field on $\mathbb{S}^d$ realizing the
  multiquadratic Schoenberg spectrum and kernel.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-! ### Section 1: Harmonic-mode normalization of multiquadratic Schoenberg operators -/

section ModeNormalization

/-- Harmonic-mode normalized $d$-Schoenberg operator $(h(d, n))^{-1}\,b_n$ on $\mathbb{R}^2$,
matching the `(2n + d - 1) / (d - 1)` spherical harmonic addition theorem normalization of
`SphericalCovariance.crossCovOp_eq_tsum_gegenbauer`. -/
def multiquadraticModeOp (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (sphericalHarmonicDim d n : ℝ)⁻¹ •
    multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂

/-- Definitional unfolding of `multiquadraticModeOp`. -/
theorem multiquadraticModeOp_def (d n : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    multiquadraticModeOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ =
      (sphericalHarmonicDim d n : ℝ)⁻¹ •
        multiquadraticSchoenbergOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ := by
  unfold multiquadraticModeOp; rfl

private lemma isPositive_smul_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 ≤ c) {T : H →L[ℝ] H} (hT : T.IsPositive) : (c • T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, hT.isSymmetric x y]
  · rw [smul_apply, real_inner_smul_left]; exact mul_nonneg hc (hT.inner_nonneg_left x)

private lemma ker_smul_eq_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : c ≠ 0) {T : H →L[ℝ] H} (hT : LinearMap.ker T.toLinearMap = ⊥) :
    LinearMap.ker (c • T : H →L[ℝ] H).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_zero] at hx
  exact (Submodule.eq_bot_iff _).mp hT x (hx.resolve_left hc)

/-- Under valid multiquadratic parameters, `multiquadraticModeOp` is a strictly positive
$d$-functional Schoenberg operator sequence on $\mathbb{R}^2$. -/
theorem isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode {d : ℕ}
    {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ} (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    IsStrictlyPositiveSchoenbergOperatorSeq d
      (fun n ↦ multiquadraticModeOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) := by
  have hd : 1 ≤ d :=
    le_trans (by decide : 1 ≤ 2) ((IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h).1
  have hs := isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic h
  have hdim_pos (n : ℕ) : (0 : ℝ) < (sphericalHarmonicDim d n : ℝ) := by
    exact_mod_cast one_le_sphericalHarmonicDim hd n
  have hdim_ge1 (n : ℕ) : (1 : ℝ) ≤ (sphericalHarmonicDim d n : ℝ) := by
    exact_mod_cast one_le_sphericalHarmonicDim hd n
  refine
    { isPositive := fun n ↦ isPositive_smul_of_nonneg (inv_nonneg.mpr (hdim_pos n).le)
        (hs.isPositive n)
      mem_traceClass := fun n ↦ Submodule.smul_mem _ _ (hs.mem_traceClass n)
      summable_dim_mul_trace := ?_
      ker_eq_bot := fun n ↦ ker_smul_eq_bot (inv_ne_zero (hdim_pos n).ne') (hs.ker_eq_bot n) }
  refine hs.summable_dim_mul_trace.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) ?_)
    fun n ↦ ?_
  · exact operatorTrace_nonneg_of_isPositive
      (isPositive_smul_of_nonneg (inv_nonneg.mpr (hdim_pos n).le) (hs.isPositive n))
  · rw [multiquadraticModeOp_def, ContinuousLinearMap.operatorTrace_smul,
      ← mul_assoc, mul_inv_cancel₀ (hdim_pos n).ne', one_mul]
    exact le_mul_of_one_le_left
      (operatorTrace_nonneg_of_isPositive (hs.isPositive n)) (hdim_ge1 n)

/-- Gegenbauer-normalized matrix expansion of `multiquadraticModeOp` matching Eq. (7) of
`SphericalCovariance`: summing $\frac{2n + d - 1}{d - 1} C_n^{(d-1)/2}(\langle x, y \rangle)\,
\langle \mathrm{multiquadraticModeOp}\,d\,n\,e_j, e_i \rangle$ recovers `multiquadraticExactKernel`.
-/
theorem hasSum_multiquadraticMode_gegenbauer {d : ℕ} (hd : 2 ≤ d)
    (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (hα₁₁ : |α₁₁| < 1) (hα₂₂ : |α₂₂| < 1) (hα₁₂ : |α₁₂| < 1)
    (x y : 𝕊 d) (i j : Fin 2) :
    HasSum
      (fun n : ℕ ↦
        ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (EuclideanSpace.single j 1),
            EuclideanSpace.single i 1⟫)
      (multiquadraticExactKernel d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j
        (Real.arccos
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫)) := by
  let t : ℝ := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have ht_abs : |t| ≤ 1 := by
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hy1 : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    simpa [t, hx1, hy1] using abs_real_inner_le_norm
      (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))
  have hcos : Real.cos (Real.arccos t) = t :=
    Real.cos_arccos (abs_le.mp ht_abs).1 (abs_le.mp ht_abs).2
  have hgen := hasSum_multiquadraticSchoenbergEntry_gegenbauer hd α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
    hα₁₁ hα₂₂ hα₁₂ i j (Real.arccos t)
  rw [hcos] at hgen
  refine hgen.congr_fun fun n ↦ ?_
  rw [multiquadraticModeOp_def, smul_apply, real_inner_smul_left,
    inner_multiquadraticSchoenbergOp_single]
  have heval1 : (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1 =
      ((d + n - 2).choose n : ℝ) := by
    rw [Polynomial.eval_one_gegenbauerPoly,
      show (n : ℝ) + 2 * (((d : ℝ) - 1) / 2) - 1 = ((d + n - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ d + n)]; push_cast; ring, Ring.choose_natCast]
  have hmul_dim : ((d : ℝ) - 1) * (sphericalHarmonicDim d n : ℝ) =
      (2 * (n : ℝ) + (d : ℝ) - 1) * ((d + n - 2).choose n : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (mul_sphericalHarmonicDim_eq hd n)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ 2 * n + d), Nat.cast_add, Nat.cast_mul] at hnat
    push_cast at hnat; rwa [show n + d - 2 = d + n - 2 by omega] at hnat
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hdim_ne : (sphericalHarmonicDim d n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_sphericalHarmonicDim (by omega : 1 ≤ d) n)).ne'
  have hcho_ne : ((d + n - 2).choose n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : n ≤ d + n - 2))).ne'
  have hratio : ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
      (sphericalHarmonicDim d n : ℝ)⁻¹ = ((d + n - 2).choose n : ℝ)⁻¹ := by
    field_simp [hd1_ne, hdim_ne, hcho_ne]; linarith
  rw [heval1]
  change ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t *
      ((sphericalHarmonicDim d n : ℝ)⁻¹ *
        multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j) =
    multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j *
      ((Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t /
        ((d + n - 2).choose n : ℝ))
  calc ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t *
        ((sphericalHarmonicDim d n : ℝ)⁻¹ *
          multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j)
    _ = (((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) * (sphericalHarmonicDim d n : ℝ)⁻¹) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t *
          multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j := by ring
    _ = ((d + n - 2).choose n : ℝ)⁻¹ *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t *
          multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j := by rw [hratio]
    _ = multiquadraticSchoenbergEntry d n α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ i j *
          ((Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t /
            ((d + n - 2).choose n : ℝ)) := by ring

end ModeNormalization

/-! ### Section 2: Infinite-product standard Gaussian and spherical harmonic helpers -/

section Helpers

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev Op2 := Vec2 →L[ℝ] Vec2

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

private lemma summable_dim_mul_sqrt_entry {d : ℕ}
    {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ} (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (k : Fin 2) :
    Summable fun l : ℕ ↦ (sphericalHarmonicDim d l : ℝ) *
      √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) := by
  rw [IsValidMultiquadraticParams_def] at h
  rcases h with ⟨hd, ⟨hα₁₁_0, hα₁₁_1⟩, ⟨hα₂₂_0, hα₂₂_1⟩, -, -, hσ₁, hσ₂, -⟩
  let α : ℝ := multiquadraticAlpha α₁₁ α₂₂ α₁₂ k k
  let σ : ℝ := multiquadraticSigma σ₁ σ₂ k
  have hα0 : 0 < α := by fin_cases k <;> simp [α, hα₁₁_0, hα₂₂_0]
  have hα1 : α < 1 := by fin_cases k <;> simp [α, hα₁₁_1, hα₂₂_1]
  have hσ0 : 0 < σ := by fin_cases k <;> simp [σ, hσ₁, hσ₂]
  let r : ℝ := √α
  have hr0 : 0 < r := Real.sqrt_pos.mpr hα0
  have hr1 : r < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hα0.le hα1
  let K : ℝ := ((1 - r) * (1 - r) / (1 - r / 2) ^ 2) ^ (((d : ℝ) - 1) / 2)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r / 2 := by linarith
  have hK : 0 < K := by dsimp only [K]; positivity
  have hvalid : IsValidMultiquadraticParams d r r (r / 2) (min (1 / 2) (K / 2)) 1 1 := by
    rw [IsValidMultiquadraticParams_def]
    refine ⟨hd, ⟨hr0, hr1⟩, ⟨hr0, hr1⟩, ⟨by positivity, by linarith⟩,
      ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · rw [Real.sqrt_mul_self hr0.le]; linarith
    · exact (min_le_right _ _).trans_lt (by dsimp only [K]; linarith)
  have htr_sum :=
    (isStrictlyPositiveSchoenbergOperatorSeq_multiquadratic hvalid).summable_dim_mul_trace
  let c : ℝ := 2 * (1 - r) ^ (d - 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hdim_choose : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * ((d + l - 2).choose l : ℝ) * r ^ l := by
    refine (htr_sum.div_const c).congr fun l ↦ ?_
    rw [operatorTrace_multiquadraticSchoenbergOp, multiquadraticSchoenbergEntry_def,
      multiquadraticSchoenbergEntry_def]
    simp only [multiquadraticRho_zero_zero, multiquadraticRho_one_one, multiquadraticSigma_zero,
      multiquadraticSigma_one, multiquadraticAlpha_zero_zero, multiquadraticAlpha_one_one]
    dsimp only [c]; field_simp [hc.ne']; ring
  let M₀ : ℝ := σ * √((1 - α) ^ (d - 1))
  refine (hdim_choose.mul_left M₀).of_nonneg_of_le (fun _ ↦ by positivity) fun l ↦ ?_
  have hcho1 : (1 : ℝ) ≤ ((d + l - 2).choose l : ℝ) :=
    Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
  have hsqrt_cho : √((d + l - 2).choose l : ℝ) ≤ ((d + l - 2).choose l : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨(by positivity), by nlinarith⟩
  have hsqrt_entry :
      √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) =
        M₀ * √((d + l - 2).choose l : ℝ) * r ^ l := by
    have hrho : multiquadraticRho ρ₁₂ k k = 1 := by fin_cases k <;> simp
    rw [multiquadraticSchoenbergEntry_def, hrho, one_mul]
    change √(σ * σ * ((d + l - 2).choose l : ℝ) * α ^ l * (1 - α) ^ (d - 1)) = _
    rw [show σ * σ * ((d + l - 2).choose l : ℝ) * α ^ l * (1 - α) ^ (d - 1) =
        (σ ^ 2 * (1 - α) ^ (d - 1)) * (((d + l - 2).choose l : ℝ) * α ^ l) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σ),
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hσ0.le, sqrt_pow_of_nonneg hα0.le l]
    dsimp only [M₀, r]; ring
  rw [hsqrt_entry]
  calc (sphericalHarmonicDim d l : ℝ) * (M₀ * √((d + l - 2).choose l : ℝ) * r ^ l)
    _ ≤ (sphericalHarmonicDim d l : ℝ) * (M₀ * ((d + l - 2).choose l : ℝ) * r ^ l) := by gcongr
    _ = M₀ * ((sphericalHarmonicDim d l : ℝ) * ((d + l - 2).choose l : ℝ) * r ^ l) := by ring

/-- Bilinear expansion of `B : Op2` via columns of `CFC.sqrt B`. -/
theorem hasSum_fin2_sqrt_inner (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hB : B.IsPositive) (v u : EuclideanSpace ℝ (Fin 2)) :
    (∑ k : Fin 2, ⟪CFC.sqrt B (EuclideanSpace.single k 1), v⟫ *
      ⟪CFC.sqrt B (EuclideanSpace.single k 1), u⟫) = ⟪B v, u⟫ := by
  have hS_pos : (CFC.sqrt B).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)
  have hS_sq : CFC.sqrt B ∘L CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)
  have hcoord' (w : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
      ⟪CFC.sqrt B (EuclideanSpace.single k 1), w⟫ = (CFC.sqrt B w).ofLp k := by
    calc ⟪CFC.sqrt B (EuclideanSpace.single k 1), w⟫
      _ = ⟪EuclideanSpace.single k 1, CFC.sqrt B w⟫ :=
          hS_pos.isSymmetric (EuclideanSpace.single k 1) w
      _ = (CFC.sqrt B w).ofLp k := by
          rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  simp_rw [hcoord']
  calc ∑ k : Fin 2, (CFC.sqrt B v).ofLp k * (CFC.sqrt B u).ofLp k
    _ = ⟪CFC.sqrt B u, CFC.sqrt B v⟫ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial]
    _ = ⟪u, CFC.sqrt B (CFC.sqrt B v)⟫ := (hS_pos.isSymmetric u (CFC.sqrt B v))
    _ = ⟪u, B v⟫ := by rw [← comp_apply, hS_sq]
    _ = ⟪B v, u⟫ := real_inner_comm _ _

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- L2 norm of each coordinate projection under an infinite product of standard Gaussians. -/
theorem eLpNorm_eval_infinitePi_gaussianReal {ι : Type*} (idx : ι) :
    eLpNorm (fun ω : ι → ℝ ↦ ω idx) 2 (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  change eLpNorm (id ∘ fun ω : ι → ℝ ↦ ω idx) 2
      (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 1
  rw [← MeasureTheory.eLpNorm_map_measure (f := fun ω : ι → ℝ ↦ ω idx) (g := id)
      aestronglyMeasurable_id (measurable_pi_apply idx).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ι ↦ gaussianReal 0 1) idx]
  have hid : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_norm_pow two_ne_zero
  have h2 : eLpNorm (id : ℝ → ℝ) 2 (gaussianReal 0 1) ^ (2 : ℝ) = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        aestronglyMeasurable_id, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hnorm_sq : (fun x : ℝ ↦ ‖(id x : ℝ)‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (x ^ 2) := by
      ext x; rw [id_eq, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hnorm_sq, ← ofReal_integral_eq_lintegral_ofReal hid (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_sq_gaussianReal_zero_one, ENNReal.ofReal_one]
  calc eLpNorm (id : ℝ → ℝ) 2 (gaussianReal 0 1)
    _ = (eLpNorm (id : ℝ → ℝ) 2 (gaussianReal 0 1) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    _ = 1 := by rw [h2, ENNReal.one_rpow]

/-- L2 membership of each coordinate projection under an infinite product of standard Gaussians. -/
theorem memLp_eval_infinitePi_gaussianReal {ι : Type*} (idx : ι) :
    MemLp (fun ω : ι → ℝ ↦ ω idx) 2 (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) := by
  have hm : AEMeasurable (fun ω : ι → ℝ ↦ ω idx)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) :=
    (measurable_pi_apply idx).aemeasurable
  have hid : MemLp (id : ℝ → ℝ) 2 (Measure.map (fun ω : ι → ℝ ↦ ω idx)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)) := by
    rw [Measure.infinitePi_map_eval (fun _ : ι ↦ gaussianReal 0 1) idx]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff (f := fun ω : ι → ℝ ↦ ω idx) (g := id)
    aestronglyMeasurable_id hm).mp hid

/-- Mean of each coordinate projection under an infinite product of standard Gaussians. -/
theorem integral_eval_infinitePi_gaussianReal {ι : Type*} (idx : ι) :
    ∫ ω : ι → ℝ, ω idx ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have h := @MeasureTheory.integral_map (ι → ℝ) ℝ _ _ _
    (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) ℝ _ (fun ω : ι → ℝ ↦ ω idx)
    (measurable_pi_apply idx).aemeasurable id aestronglyMeasurable_id
  dsimp only [id_eq] at h
  rw [Measure.infinitePi_map_eval (fun _ : ι ↦ gaussianReal 0 1) idx,
    integral_id_gaussianReal] at h
  exact h.symm

/-- Covariance of two coordinate projections under an infinite product of standard Gaussians. -/
theorem integral_eval_mul_eval_infinitePi_gaussianReal {ι : Type*} (idx₁ idx₂ : ι) :
    (∫ ω : ι → ℝ, ω idx₁ * ω idx₂ ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)) =
      @ite ℝ (idx₁ = idx₂) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : idx₁ = idx₂
  · subst h; rw [ite_eq_left_iff.mpr fun h_ne ↦ (h_ne rfl).elim]
    simp_rw [← sq]
    have hsq := @MeasureTheory.integral_map_of_stronglyMeasurable (ι → ℝ) ℝ _ _ _
      (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) ℝ _ (fun ω : ι → ℝ ↦ ω idx₁)
      (measurable_pi_apply idx₁) (fun x : ℝ ↦ x ^ 2) (continuous_pow 2).stronglyMeasurable
    rw [Measure.infinitePi_map_eval (fun _ : ι ↦ gaussianReal 0 1) idx₁,
      integral_sq_gaussianReal_zero_one] at hsq
    exact hsq.symm
  · rw [ite_eq_right_iff.mpr fun h_eq ↦ (h h_eq).elim]
    have hind :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply idx₁).aestronglyMeasurable
        (measurable_pi_apply idx₂).aestronglyMeasurable,
      integral_eval_infinitePi_gaussianReal idx₁, integral_eval_infinitePi_gaussianReal idx₂,
      mul_zero]

/-- Variance of a single coordinate projection under an infinite product of standard Gaussians. -/
theorem integral_eval_mul_self_infinitePi_gaussianReal {ι : Type*} (idx : ι) :
    ∫ ω : ι → ℝ, ω idx * ω idx ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 1 := by
  classical
  rw [integral_eval_mul_eval_infinitePi_gaussianReal]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Zero covariance between distinct coordinates under an infinite product of standard Gaussians. -/
theorem integral_eval_mul_ne_infinitePi_gaussianReal {ι : Type*} {idx₁ idx₂ : ι}
    (h : idx₁ ≠ idx₂) :
    ∫ ω : ι → ℝ, ω idx₁ * ω idx₂ ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  classical
  rw [integral_eval_mul_eval_infinitePi_gaussianReal]
  exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

private lemma abs_gegenbauer_coeff_le {d : ℕ} (hd : 2 ≤ d) (l : ℕ) (x y : 𝕊 d) :
    |((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫| ≤
      (sphericalHarmonicDim d l : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hY_sq (z : 𝕊 d) :
      ∑ m : Fin (sphericalHarmonicDim d l), sphericalHarmonicBasisFun d l m z ^ 2 =
        (sphericalHarmonicDim d l : ℝ) := sum_sphericalHarmonicBasisFun_sq hd1 l z
  rw [← sum_sphericalHarmonicBasisFun_mul_eq_gegenbauer hd l x y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsq (m : Fin (sphericalHarmonicDim d l)) :
      |sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y| ≤
        (sphericalHarmonicBasisFun d l m x ^ 2 + sphericalHarmonicBasisFun d l m y ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|sphericalHarmonicBasisFun d l m x| -
      |sphericalHarmonicBasisFun d l m y|), sq_abs (sphericalHarmonicBasisFun d l m x),
      sq_abs (sphericalHarmonicBasisFun d l m y)]
  refine (Finset.sum_le_sum fun m _ ↦ hsq m).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, hY_sq x, hY_sq y]; ring

end Helpers

/-! ### Section 3: Canonical Karhunen–Loève multiquadratic spherical field -/

section MultiquadraticKLField

variable {d : ℕ} {α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ}

/-- Infinite-product sample space of standard normal Karhunen–Loève coordinates for the bivariate
multiquadratic field on $\mathbb{S}^d$. -/
abbrev MultiquadraticKLIdx (d : ℕ) := Σ l : ℕ, Fin (sphericalHarmonicDim d l) × Fin 2

/-- Canonical i.i.d. $\mathcal{N}(0, 1)$ probability measure on `MultiquadraticKLIdx d → ℝ`. -/
def multiquadraticKLMeasure (d : ℕ) : Measure (MultiquadraticKLIdx d → ℝ) :=
  Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1

/-- Definitional unfolding of `multiquadraticKLMeasure`. -/
theorem multiquadraticKLMeasure_def (d : ℕ) :
    multiquadraticKLMeasure d =
      Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1 := by
  unfold multiquadraticKLMeasure; rfl

instance instIsProbabilityMeasureMultiquadraticKLMeasure (d : ℕ) :
    IsProbabilityMeasure (multiquadraticKLMeasure d) := by
  rw [multiquadraticKLMeasure_def]; infer_instance

/-- Square-root column vector $b_l^{1/2} e_k / \sqrt{h(d, l)}$ in $\mathbb{R}^2$. -/
def multiquadraticKLVec (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (k : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  CFC.sqrt (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (EuclideanSpace.single k 1)

/-- Definitional unfolding of `multiquadraticKLVec`. -/
theorem multiquadraticKLVec_def (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) (k : Fin 2) :
    multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k =
      CFC.sqrt (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (EuclideanSpace.single k 1) := by
  unfold multiquadraticKLVec; rfl

/-- Degree-$l$ Karhunen–Loève spherical harmonic summand. -/
def multiquadraticKLTerm (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (l : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) : EuclideanSpace ℝ (Fin 2) :=
  ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
    (sphericalHarmonicBasisFun d l m x * ω ⟨l, m, k⟩) •
      multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k

/-- Definitional unfolding of `multiquadraticKLTerm`. -/
theorem multiquadraticKLTerm_def (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (l : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x =
      ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
        (sphericalHarmonicBasisFun d l m x * ω ⟨l, m, k⟩) •
          multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k := by
  unfold multiquadraticKLTerm; rfl

/-- Truncated $L$-level Karhunen–Loève partial sum of the multiquadratic field. -/
def multiquadraticKLPartial (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) : EuclideanSpace ℝ (Fin 2) :=
  ∑ l ∈ Finset.range L, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x

/-- Definitional unfolding of `multiquadraticKLPartial`. -/
theorem multiquadraticKLPartial_def (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x =
      ∑ l ∈ Finset.range L, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x := by
  unfold multiquadraticKLPartial; rfl

/-- Levelwise envelope majorant bounding `‖multiquadraticKLTerm d ... l ω x‖` uniformly in `x`. -/
def multiquadraticKLMajorant (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (l : ℕ) (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
  ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
    |ω ⟨l, m, k⟩| * √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k)

/-- Almost-sure absolute convergence set of the Karhunen–Loève multiquadratic series. -/
def multiquadraticKLConvSet (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    Set (MultiquadraticKLIdx d → ℝ) :=
  {ω | ∑' l : ℕ, ENNReal.ofReal (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω) < ⊤}

/-- Summable $L^2(\mathbb{P})$ majorant bounding `multiquadraticKLField` and
`multiquadraticKLPartial` uniformly on $\mathbb{S}^d$. -/
def multiquadraticKLBound (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
  @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
    (∑' l : ℕ, ENNReal.ofReal (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω)).toReal 0

/-- Canonical Karhunen–Loève realization of the bivariate multiquadratic random field on
$\mathbb{S}^d$. -/
def multiquadraticKLField (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) : EuclideanSpace ℝ (Fin 2) :=
  @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
    (∑' l : ℕ, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x) 0

/-- Definitional expansion of `multiquadraticKLField` on `multiquadraticKLConvSet`. -/
theorem multiquadraticKLField_eq_tsum_of_mem {ω : MultiquadraticKLIdx d → ℝ}
    (hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (x : 𝕊 d) :
    multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x =
      ∑' l : ℕ, multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x := by
  unfold multiquadraticKLField
  classical
  exact ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim

theorem multiquadraticKLBound_nonneg (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (ω : MultiquadraticKLIdx d → ℝ) :
    0 ≤ multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
  dsimp only [multiquadraticKLBound]; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem measurable_multiquadraticKLPartial (d L : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    Measurable (Function.uncurry (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L)) := by
  change Measurable fun p : (MultiquadraticKLIdx d → ℝ) × 𝕊 d ↦
    ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
      (sphericalHarmonicBasisFun d l m p.2 * p.1 ⟨l, m, k⟩) •
        multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k
  exact Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun m _ ↦
    Finset.measurable_sum _ fun k _ ↦ Measurable.smul
      (((sphericalHarmonicBasisFun d l m).continuous.measurable.comp measurable_snd).mul
        ((measurable_pi_apply _).comp measurable_fst)) measurable_const

private lemma measurable_multiquadraticKLPartial_eval (d L : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (z : 𝕊 d) :
    Measurable (fun ω : MultiquadraticKLIdx d → ℝ ↦
      multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω z) := by
  change Measurable fun ω : MultiquadraticKLIdx d → ℝ ↦
    ∑ l ∈ Finset.range L, ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2,
      (sphericalHarmonicBasisFun d l m z * ω ⟨l, m, k⟩) •
        multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k
  exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦
      (measurable_const.mul (measurable_pi_apply _)).smul measurable_const

theorem multiquadraticKLMajorant_nonneg (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ)
    (ω : MultiquadraticKLIdx d → ℝ) :
    0 ≤ multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem measurable_multiquadraticKLMajorant (d l : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    Measurable (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l) :=
  Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    ((measurable_pi_apply _).norm.mul_const _)

theorem measurableSet_multiquadraticKLConvSet (d : ℕ) (α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ : ℝ) :
    MeasurableSet (multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :=
  measurableSet_lt (Measurable.tsum fun l ↦
    ENNReal.measurable_ofReal.comp (measurable_multiquadraticKLMajorant d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂))
    measurable_const

theorem norm_multiquadraticKLTerm_le
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (l : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    ‖multiquadraticKLTerm d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω x‖ ≤
      multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω := by
  have h2d : 2 ≤ d := (IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h |>.1
  have hd : 1 ≤ d := by omega
  have hY_le (m : Fin (sphericalHarmonicDim d l)) :
      |sphericalHarmonicBasisFun d l m x| ≤ √(sphericalHarmonicDim d l : ℝ) := by
    have hsq : sphericalHarmonicBasisFun d l m x ^ 2 ≤ (sphericalHarmonicDim d l : ℝ) := by
      rw [← sum_sphericalHarmonicBasisFun_sq hd l x]
      exact Finset.single_le_sum (f := fun m' ↦ sphericalHarmonicBasisFun d l m' x ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
    exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsq)
  have hvec_norm (k : Fin 2) :
      ‖multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k‖ =
        √((sphericalHarmonicDim d l : ℝ)⁻¹ *
          multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) := by
    have hpos := (isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h).isPositive l
    let S := CFC.sqrt (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    have hS_pos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
    have hS_sq : S ∘L S = multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ :=
      CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
    have hsq_eq : ‖multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k‖ ^ 2 =
        (sphericalHarmonicDim d l : ℝ)⁻¹ *
          multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪S (EuclideanSpace.single k 1), S (EuclideanSpace.single k 1)⟫
        _ = ⟪EuclideanSpace.single k 1, S (S (EuclideanSpace.single k 1))⟫ :=
            hS_pos.isSymmetric _ _
        _ = ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ (EuclideanSpace.single k 1),
              EuclideanSpace.single k 1⟫ := by
            rw [← comp_apply, hS_sq, real_inner_comm]
        _ = (sphericalHarmonicDim d l : ℝ)⁻¹ *
              multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k := by
            rw [multiquadraticModeOp_def, smul_apply, real_inner_smul_left,
              inner_multiquadraticSchoenbergOp_single]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]
  have hdim_pos : (0 : ℝ) < (sphericalHarmonicDim d l : ℝ) := by
    exact_mod_cast one_le_sphericalHarmonicDim hd l
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hvec_norm k]
  calc |sphericalHarmonicBasisFun d l m x| * |ω ⟨l, m, k⟩| *
        √((sphericalHarmonicDim d l : ℝ)⁻¹ *
          multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k)
    _ ≤ √(sphericalHarmonicDim d l : ℝ) * |ω ⟨l, m, k⟩| *
          √((sphericalHarmonicDim d l : ℝ)⁻¹ *
            multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) := by gcongr; exact hY_le m
    _ = |ω ⟨l, m, k⟩| *
          (√(sphericalHarmonicDim d l : ℝ) * √(sphericalHarmonicDim d l : ℝ)⁻¹ *
            √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k)) := by
        rw [Real.sqrt_mul (inv_nonneg.mpr hdim_pos.le)]; ring
    _ = |ω ⟨l, m, k⟩| *
          √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) := by
        rw [← Real.sqrt_mul hdim_pos.le, mul_inv_cancel₀ hdim_pos.ne', Real.sqrt_one, one_mul]

theorem multiquadraticKLBound_memLp_and_ae_conv
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    (∀ᵐ ω ∂(multiquadraticKLMeasure d), ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) ∧
      MemLp (multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) 2 (multiquadraticKLMeasure d) := by
  let P := multiquadraticKLMeasure d
  let C_l (l : ℕ) : ℝ := (sphericalHarmonicDim d l : ℝ) *
    (√(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0) +
      √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1))
  have hC_sum : Summable C_l :=
    ((summable_dim_mul_sqrt_entry h 0).add (summable_dim_mul_sqrt_entry h 1)).congr
      fun l ↦ by dsimp only [C_l]; ring
  let Ctot : ℝ := ∑' l : ℕ, C_l l
  let U (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) : ℝ := ∑ l ∈ Finset.range L,
    multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω
  have hU_elp (L : ℕ) : eLpNorm (U L) 2 P ≤ ENNReal.ofReal Ctot := by
    have hM_elp (l : ℕ) :
        eLpNorm (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l) 2 P ≤
          ENNReal.ofReal (C_l l) := by
      let term (m : Fin (sphericalHarmonicDim d l)) (k : Fin 2)
          (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
        |ω ⟨l, m, k⟩| * √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k)
      have hterm (m : Fin (sphericalHarmonicDim d l)) (k : Fin 2) :
          eLpNorm (term m k) 2 P =
            ENNReal.ofReal (√(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k)) := by
        have hrew : term m k =
            √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k k) •
              (fun ω : MultiquadraticKLIdx d → ℝ ↦ ‖ω ⟨l, m, k⟩‖) := by
          ext ω; simp [term, smul_eq_mul, mul_comm, Real.norm_eq_abs]
        rw [hrew, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),
          eLpNorm_norm _ (measurable_pi_apply _).aestronglyMeasurable]
        dsimp only [P, multiquadraticKLMeasure]
        rw [eLpNorm_eval_infinitePi_gaussianReal, mul_one]
      have hm_elp (m : Fin (sphericalHarmonicDim d l)) :
          eLpNorm (∑ k : Fin 2, term m k) 2 P ≤
            ENNReal.ofReal
              (√(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 0 0) +
                √(multiquadraticSchoenbergEntry d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ 1 1)) := by
        refine (eLpNorm_sum_le one_le_two).trans_eq ?_
        simp_rw [hterm, Fin.sum_univ_two,
          ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      have hM_eq : multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l =
          ∑ m : Fin (sphericalHarmonicDim d l), ∑ k : Fin 2, term m k := by
        ext ω; simp [multiquadraticKLMajorant, term]
      rw [hM_eq]
      refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun m _ ↦ hm_elp m).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hU_eq : U L = ∑ l ∈ Finset.range L,
        multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l := by
      ext ω; simp [U]
    calc eLpNorm (U L) 2 P
      _ = eLpNorm (∑ l ∈ Finset.range L,
            multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l) 2 P := by rw [hU_eq]
      _ ≤ ∑ l ∈ Finset.range L,
            eLpNorm (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l) 2 P :=
          eLpNorm_sum_le one_le_two
      _ ≤ ∑ l ∈ Finset.range L, ENNReal.ofReal (C_l l) := Finset.sum_le_sum fun l _ ↦ hM_elp l
      _ = ENNReal.ofReal (∑ l ∈ Finset.range L, C_l l) :=
          (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by dsimp only [C_l]; positivity).symm
      _ ≤ ENNReal.ofReal Ctot := ENNReal.ofReal_le_ofReal
          (sum_le_hasSum _ (fun _ _ ↦ by dsimp only [C_l]; positivity) hC_sum.hasSum)
  have hU_meas (L : ℕ) : Measurable (U L) :=
    Finset.measurable_sum _ fun l _ ↦
      measurable_multiquadraticKLMajorant d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  have hU_lint (L : ℕ) : ∫⁻ ω, (ENNReal.ofReal (U L ω)) ^ 2 ∂P ≤
      (ENNReal.ofReal Ctot) ^ 2 := by
    have hrew : (fun ω : MultiquadraticKLIdx d → ℝ ↦ (ENNReal.ofReal (U L ω)) ^ 2) =
        fun ω ↦ ‖U L ω‖ₑ ^ (2 : ℝ) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.sum_nonneg fun l _ ↦
        multiquadraticKLMajorant_nonneg d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω), ENNReal.rpow_two]
    have he2 : ∫⁻ ω, ‖U L ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (U L) 2 P ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hU_meas L).aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    rw [hrew, he2, ← ENNReal.rpow_two (ENNReal.ofReal Ctot)]
    exact ENNReal.rpow_le_rpow (hU_elp L) zero_le_two
  let S (ω : MultiquadraticKLIdx d → ℝ) : ℝ≥0∞ :=
    ∑' l : ℕ, ENNReal.ofReal (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω)
  have hS_eq (ω : MultiquadraticKLIdx d → ℝ) : S ω ^ 2 = ⨆ L : ℕ, (ENNReal.ofReal (U L ω)) ^ 2 := by
    have hmono : Monotone fun L : ℕ ↦ ENNReal.ofReal (U L ω) := fun _ _ hab ↦
      ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
        fun _ _ _ ↦ multiquadraticKLMajorant_nonneg d _ α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)
    have hU_ofReal (L : ℕ) : ENNReal.ofReal (U L ω) = ∑ l ∈ Finset.range L,
        ENNReal.ofReal (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω) :=
      ENNReal.ofReal_sum_of_nonneg fun l _ ↦
        multiquadraticKLMajorant_nonneg d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω
    have hsup : S ω = ⨆ L : ℕ, ENNReal.ofReal (U L ω) := by
      simp_rw [S, ENNReal.tsum_eq_iSup_nat, hU_ofReal]
    have ht1 : Tendsto (fun L : ℕ ↦ (ENNReal.ofReal (U L ω)) ^ 2) atTop (𝓝 (S ω ^ 2)) := by
      rw [hsup]; exact ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_atTop_iSup hmono)
    exact tendsto_nhds_unique ht1
      (tendsto_atTop_iSup fun _ _ hab ↦ pow_left_mono 2 (hmono hab))
  have hS_lint : ∫⁻ ω, S ω ^ 2 ∂P ≤ (ENNReal.ofReal Ctot) ^ 2 := by
    simp_rw [hS_eq]
    rw [lintegral_iSup (f := fun L ω ↦ ENNReal.ofReal (U L ω) ^ 2)
      (fun L ↦ (ENNReal.measurable_ofReal.comp (hU_meas L)).pow_const 2)
      (fun _ _ hab ω ↦ pow_left_mono 2 (ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
          fun _ _ _ ↦ multiquadraticKLMajorant_nonneg d _ α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)))]
    exact iSup_le hU_lint
  have hS_meas : Measurable S := Measurable.tsum fun l ↦
    ENNReal.measurable_ofReal.comp (measurable_multiquadraticKLMajorant d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
  have hS2_ne_top : ∫⁻ ω, S ω ^ 2 ∂P ≠ ⊤ :=
    (hS_lint.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne
  have hbound_meas : Measurable (multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :=
    Measurable.ite (measurableSet_multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
      hS_meas.ennreal_toReal measurable_const
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_lt_top (hS_meas.pow_const 2) hS2_ne_top] with ω hω
    change S ω < ⊤; by_contra htop
    rw [not_lt, top_le_iff] at htop; simp [htop] at hω
  · rw [memLp_iff]
    have hgnorm : ∀ ω : MultiquadraticKLIdx d → ℝ,
        ‖multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω‖ₑ ^ (2 : ℝ) ≤ S ω ^ 2 := fun ω ↦ by
      dsimp only [multiquadraticKLBound]; split_ifs with hω
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.rpow_two,
          ENNReal.ofReal_toReal (ne_top_of_lt hω)]
      · simp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hbound_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ((lintegral_mono hgnorm).trans_lt (hS_lint.trans_lt
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))).ne

theorem summable_multiquadraticKLMajorant_of_mem_conv {ω : MultiquadraticKLIdx d → ℝ}
    (hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    Summable (fun l : ℕ ↦ multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω) ∧
      (∑' l : ℕ, multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω) =
        multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
  have hnn (l : ℕ) := multiquadraticKLMajorant_nonneg d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω
  let f : ℕ → ℝ≥0 := fun l ↦
    (multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω).toNNReal
  have hcoe : (∑' l : ℕ, (f l : ℝ≥0∞)) ≠ ⊤ := hω.ne
  have hsum : Summable (fun l : ℕ ↦ (f l : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
  have hsumm : Summable (fun l : ℕ ↦ multiquadraticKLMajorant d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ l ω) :=
    hsum.congr fun l ↦ Real.coe_toNNReal _ (hnn l)
  classical
  exact ⟨hsumm, by
    rw [multiquadraticKLBound, ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim,
      ← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, ENNReal.toReal_ofReal (tsum_nonneg hnn)]⟩

theorem tendsto_multiquadraticKLPartial_eq
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    Tendsto (fun L : ℕ ↦
        @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
          (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0)
      atTop (𝓝 (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x)) := by
  by_cases hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  · obtain ⟨hsumm_maj, _⟩ := summable_multiquadraticKLMajorant_of_mem_conv hω
    simp only [multiquadraticKLField, multiquadraticKLPartial, hω, ↓reduceIte]
    exact (hsumm_maj.of_norm_bounded (norm_multiquadraticKLTerm_le h · ω x)).hasSum.tendsto_sum_nat
  · simp only [multiquadraticKLField, hω, ↓reduceIte, tendsto_const_nhds]

/-- Pointwise convergence of the Karhunen–Loève partial sums on `multiquadraticKLConvSet`. -/
theorem tendsto_multiquadraticKLPartial_of_mem
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    {ω : MultiquadraticKLIdx d → ℝ}
    (hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (x : 𝕊 d) :
    Tendsto (fun L : ℕ ↦ multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x)
      atTop (𝓝 (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x)) := by
  classical
  exact (tendsto_multiquadraticKLPartial_eq h ω x).congr fun _ ↦
    ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim

theorem measurable_multiquadraticKLField
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    Measurable (Function.uncurry (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)) := by
  have hm_ite (L : ℕ) : Measurable (fun p : (MultiquadraticKLIdx d → ℝ) × 𝕊 d ↦
      @ite _ (p.1 ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L p.1 p.2) 0) := by
    classical
    exact Measurable.ite
      ((measurableSet_multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).preimage measurable_fst)
      (measurable_multiquadraticKLPartial d L α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) measurable_const
  exact measurable_of_tendsto_metrizable
    (f := fun L (p : (MultiquadraticKLIdx d → ℝ) × 𝕊 d) ↦
      @ite _ (p.1 ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L p.1 p.2) 0)
    hm_ite (tendsto_pi_nhds.mpr fun p ↦ tendsto_multiquadraticKLPartial_eq h p.1 p.2)

theorem norm_multiquadraticKLField_le_bound
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    ‖multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x‖ ≤
      multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
  by_cases hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  · obtain ⟨hsumm_maj, heq_maj⟩ := summable_multiquadraticKLMajorant_of_mem_conv hω
    have hsumm := hsumm_maj.of_norm_bounded (norm_multiquadraticKLTerm_le h · ω x)
    classical
    rw [multiquadraticKLField, ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim, ← heq_maj]
    exact (norm_tsum_le_tsum_norm hsumm.norm).trans
      (hsumm.norm.tsum_le_tsum (fun l ↦ norm_multiquadraticKLTerm_le h l ω x) hsumm_maj)
  · simp [multiquadraticKLField, multiquadraticKLBound, hω]

theorem norm_multiquadraticKLPartial_le_bound
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) (x : 𝕊 d) :
    ‖@ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0‖ ≤
      multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
  by_cases hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  · obtain ⟨hsumm_maj, heq_maj⟩ := summable_multiquadraticKLMajorant_of_mem_conv hω
    classical
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim, ← heq_maj]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
      norm_multiquadraticKLTerm_le h l ω x).trans
      (hsumm_maj.sum_le_tsum _ fun _ _ ↦
        multiquadraticKLMajorant_nonneg d _ α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω))
  · simp [multiquadraticKLBound, hω]

/-- Uniform bound on Karhunen–Loève partial sums on `multiquadraticKLConvSet`. -/
theorem norm_multiquadraticKLPartial_le_bound_of_mem
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    {L : ℕ} {ω : MultiquadraticKLIdx d → ℝ}
    (hω : ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (x : 𝕊 d) :
    ‖multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x‖ ≤
      multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := by
  have hb := norm_multiquadraticKLPartial_le_bound h L ω x
  classical
  rwa [ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim] at hb

theorem memLp_multiquadraticKLPartial (L : ℕ) (x : 𝕊 d) :
    MemLp (fun ω ↦ multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 2
      (multiquadraticKLMeasure d) := by
  rw [multiquadraticKLMeasure_def]
  simp_rw [multiquadraticKLPartial_def, multiquadraticKLTerm_def]
  exact memLp_finsetSum _ fun l _ ↦ memLp_finsetSum _ fun m _ ↦ memLp_finsetSum _ fun k _ ↦
    ((memLp_eval_infinitePi_gaussianReal (⟨l, m, k⟩ : MultiquadraticKLIdx d)).const_mul
      (sphericalHarmonicBasisFun d l m x)).smul
      (memLp_const (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k) :
        MemLp _ ⊤ (Measure.infinitePi fun _ : MultiquadraticKLIdx d ↦ gaussianReal 0 1))

theorem memLp_multiquadraticKLField_eval
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (x : 𝕊 d) :
    MemLp (fun ω ↦ multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x) 2
      (multiquadraticKLMeasure d) :=
  (multiquadraticKLBound_memLp_and_ae_conv h).2.mono
    ((measurable_multiquadraticKLField h).comp measurable_prodMk_right).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (norm_multiquadraticKLField_le_bound h ω x).trans_eq
      (Real.norm_of_nonneg (multiquadraticKLBound_nonneg d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)).symm)

private lemma integral_multiquadraticKLPartial_eq_zero (L : ℕ) (x : 𝕊 d) :
    ∫ ω, multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x
      ∂(multiquadraticKLMeasure d) = 0 := by
  have hi (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (k : Fin 2) :
      Integrable (fun ω : MultiquadraticKLIdx d → ℝ ↦
        (sphericalHarmonicBasisFun d l m x * ω ⟨l, m, k⟩) •
          multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k) (multiquadraticKLMeasure d) := by
    rw [multiquadraticKLMeasure_def]
    exact (((memLp_eval_infinitePi_gaussianReal
      (⟨l, m, k⟩ : MultiquadraticKLIdx d)).integrable one_le_two).const_mul
      (sphericalHarmonicBasisFun d l m x)).smul_const
      (multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)
  simp_rw [multiquadraticKLPartial_def, multiquadraticKLTerm_def]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun k _ ↦ hi l m k]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hi l m k]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hi l m k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, multiquadraticKLMeasure_def,
    integral_eval_infinitePi_gaussianReal, mul_zero, zero_smul]

private lemma integral_multiquadraticKLField_eq_zero
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (x : 𝕊 d) :
    ∫ ω, multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x
      ∂(multiquadraticKLMeasure d) = 0 := by
  obtain ⟨hae_conv, hg_lp⟩ := multiquadraticKLBound_memLp_and_ae_conv h
  have hm_ite (L : ℕ) : Measurable (fun ω ↦
      @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0) := by
    classical
    exact Measurable.ite (measurableSet_multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
      (measurable_multiquadraticKLPartial_eval d L α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ x) measurable_const
  have htend := tendsto_integral_of_dominated_convergence
    (fun ω ↦ multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)
    (fun L ↦ (hm_ite L).aestronglyMeasurable)
    (hg_lp.integrable one_le_two)
    (fun L ↦ ae_of_all _ fun ω ↦ norm_multiquadraticKLPartial_le_bound h L ω x)
    (ae_of_all _ fun ω ↦ tendsto_multiquadraticKLPartial_eq h ω x)
  have heval (L : ℕ) :
      (∫ ω, @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
          (Classical.propDecidable _)
          (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0
          ∂(multiquadraticKLMeasure d)) = 0 := by
    have heq :
        (∫ ω, @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
            (Classical.propDecidable _)
            (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0
            ∂(multiquadraticKLMeasure d)) =
          ∫ ω, multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x
            ∂(multiquadraticKLMeasure d) := by
      refine integral_congr_ae ?_
      classical
      filter_upwards [hae_conv] with ω hω
      exact ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim
    rw [heq, integral_multiquadraticKLPartial_eq_zero]
  simp_rw [heval] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma inner_crossCovOp_multiquadraticKLPartial
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (L : ℕ) (x y : 𝕊 d) (v u : Vec2) :
    ⟪crossCovOp (multiquadraticKLMeasure d)
        (fun ω ↦ multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x)
        (fun ω ↦ multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω y) v, u⟫ =
      ∑ l ∈ Finset.range L,
        ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫ := by
  have h2d : 2 ≤ d := (IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h |>.1
  rw [inner_crossCovOp (memLp_multiquadraticKLPartial L x)
    (memLp_multiquadraticKLPartial L y) v u]
  let idxSet : Finset (MultiquadraticKLIdx d) := (Finset.range L).sigma fun l ↦
    (Finset.univ : Finset (Fin (sphericalHarmonicDim d l))) ×ˢ (Finset.univ : Finset (Fin 2))
  let w (z : 𝕊 d) (c : Vec2) (p : MultiquadraticKLIdx d) : ℝ :=
    sphericalHarmonicBasisFun d p.1 p.2.1 z *
      ⟪multiquadraticKLVec d p.1 α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ p.2.2, c⟫
  have hinner_eq (z : 𝕊 d) (c : Vec2) (ω : MultiquadraticKLIdx d → ℝ) :
      ⟪multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω z, c⟫ =
        ∑ p ∈ idxSet, w z c p * ω p := by
    dsimp only [multiquadraticKLPartial, multiquadraticKLTerm, idxSet]
    simp_rw [sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]; ring
  simp_rw [hinner_eq, Finset.sum_mul, Finset.mul_sum]
  have hint (p q : MultiquadraticKLIdx d) : Integrable (fun ω : MultiquadraticKLIdx d → ℝ ↦
      w y v p * ω p * (w x u q * ω q)) (multiquadraticKLMeasure d) := by
    rw [multiquadraticKLMeasure_def]
    exact (((memLp_eval_infinitePi_gaussianReal p).integrable_mul
      (memLp_eval_infinitePi_gaussianReal q)).const_mul (w y v p * w x u q)).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  have heval_p :
      (∑ p ∈ idxSet, ∫ ω : MultiquadraticKLIdx d → ℝ, ∑ q ∈ idxSet,
        w y v p * ω p * (w x u q * ω q) ∂(multiquadraticKLMeasure d)) =
      ∑ p ∈ idxSet, w y v p * w x u p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hint p q, multiquadraticKLMeasure_def]
    simp_rw [show ∀ q (ω : MultiquadraticKLIdx d → ℝ),
      w y v p * ω p * (w x u q * ω q) = (w y v p * w x u q) * (ω p * ω q) from fun _ _ ↦ by ring,
      integral_const_mul]
    rw [Finset.sum_eq_single p]
    · rw [integral_eval_mul_self_infinitePi_gaussianReal, mul_one]
    · intro q _ hqp; rw [integral_eval_mul_ne_infinitePi_gaussianReal hqp.symm, mul_zero]
    · intro hnp; exact (hnp hp).elim
  rw [heval_p]; dsimp only [idxSet]; rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_product]
  have hsum_k (m : Fin (sphericalHarmonicDim d l)) :
      (∑ k : Fin 2, w y v ⟨l, m, k⟩ * w x u ⟨l, m, k⟩) =
        sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫ := by
    dsimp only [w]
    calc ∑ k : Fin 2, (sphericalHarmonicBasisFun d l m y *
            ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫) *
            (sphericalHarmonicBasisFun d l m x *
              ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, u⟫)
      _ = (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) *
            (∑ k : Fin 2, ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫ *
              ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, u⟫) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l m y) *
            ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫ := by
          simp_rw [multiquadraticKLVec_def]
          rw [hasSum_fin2_sqrt_inner _
            ((isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h).isPositive l) v u]
  simp_rw [hsum_k, ← Finset.sum_mul, sum_sphericalHarmonicBasisFun_mul_eq_gegenbauer h2d l x y]

/-- Exact operator-valued Gegenbauer series for the cross-covariance of `multiquadraticKLField`. -/
theorem crossCovOp_multiquadraticKLField_eq
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (x y : 𝕊 d) (v u : EuclideanSpace ℝ (Fin 2)) :
    HasSum
      (fun l : ℕ ↦
        ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫)
      ⟪crossCovOp (multiquadraticKLMeasure d)
        (fun ω ↦ multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x)
        (fun ω ↦ multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω y) v, u⟫ := by
  have h2d : 2 ≤ d := (IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h |>.1
  obtain ⟨hae_conv, hg_lp⟩ := multiquadraticKLBound_memLp_and_ae_conv h
  rw [inner_crossCovOp (memLp_multiquadraticKLField_eval h x)
    (memLp_multiquadraticKLField_eval h y) v u]
  let F (L : ℕ) (ω : MultiquadraticKLIdx d → ℝ) : ℝ :=
    ⟪@ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω y) 0, v⟫ *
    ⟪@ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) 0, u⟫
  have hm_ite (L : ℕ) (z : 𝕊 d) : Measurable (fun ω ↦
      @ite _ (ω ∈ multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
        (Classical.propDecidable _)
        (multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω z) 0) := by
    classical
    exact Measurable.ite (measurableSet_multiquadraticKLConvSet d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
      (measurable_multiquadraticKLPartial_eval d L α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ z) measurable_const
  have htend := tendsto_integral_of_dominated_convergence
    (fun ω ↦ multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω ^ 2 * (‖v‖ * ‖u‖))
    (fun L ↦
      ((continuous_inner.measurable.comp
          ((hm_ite L y).prodMk (measurable_const : Measurable fun _ ↦ v))).mul
        (continuous_inner.measurable.comp
          ((hm_ite L x).prodMk (measurable_const : Measurable fun _ ↦ u)))).aestronglyMeasurable)
    (((hg_lp.integrable_norm_pow two_ne_zero).mul_const (‖v‖ * ‖u‖)).congr
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs]))
    (fun L ↦ ae_of_all _ fun ω ↦ by
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪_, v⟫| * |⟪_, u⟫|
        _ ≤ (multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω * ‖v‖) *
              (multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω * ‖u‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              (norm_multiquadraticKLPartial_le_bound h L ω y) (norm_nonneg _)))
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                (norm_multiquadraticKLPartial_le_bound h L ω x) (norm_nonneg _)))
              (abs_nonneg _) (mul_nonneg
                (multiquadraticKLBound_nonneg d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω) (norm_nonneg _))
        _ = multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω ^ 2 * (‖v‖ * ‖u‖) := by ring)
    (ae_of_all _ fun ω ↦
      ((tendsto_multiquadraticKLPartial_eq h ω y).inner tendsto_const_nhds).mul
        ((tendsto_multiquadraticKLPartial_eq h ω x).inner tendsto_const_nhds))
  have hF_eval (L : ℕ) : (∫ ω, F L ω ∂(multiquadraticKLMeasure d)) =
      ∑ l ∈ Finset.range L,
        ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫ := by
    have heq : (∫ ω, F L ω ∂(multiquadraticKLMeasure d)) =
        ∫ ω, ⟪multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω y, v⟫ *
          ⟪multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x, u⟫
          ∂(multiquadraticKLMeasure d) := by
      refine integral_congr_ae ?_
      classical
      filter_upwards [hae_conv] with ω hω
      dsimp only [F]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hω).elim]
    exact heq.trans (by
      rw [← inner_crossCovOp_multiquadraticKLPartial h L x y v u,
        inner_crossCovOp (memLp_multiquadraticKLPartial L x)
          (memLp_multiquadraticKLPartial L y) v u])
  have htend' : Tendsto (fun L : ℕ ↦ ∫ ω, F L ω ∂(multiquadraticKLMeasure d))
      atTop (𝓝 (∫ ω, ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω y, v⟫ *
        ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x, u⟫
        ∂(multiquadraticKLMeasure d))) := htend
  simp_rw [hF_eval] at htend'
  have htend : Tendsto (fun L : ℕ ↦
      ∑ l ∈ Finset.range L,
        ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫)
      atTop (𝓝 (∫ ω, ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω y, v⟫ *
        ⟪multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω x, u⟫
        ∂(multiquadraticKLMeasure d))) := htend'
  have hmode := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h
  have hsumm : Summable fun l : ℕ ↦
      ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫ := by
    refine Summable.of_norm ((hmode.summable_dim_mul_trace.mul_right (‖v‖ * ‖u‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hmode_le : |⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫| ≤
        (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).operatorTrace * (‖v‖ * ‖u‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_le_operatorTrace_of_isPositive (hmode.isPositive l)
            (hmode.mem_traceClass l)) (norm_nonneg v))) (norm_nonneg u) |>.trans_eq (by ring))
    calc |((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) * _| *
          |⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫|
      _ ≤ (sphericalHarmonicDim d l : ℝ) *
            ((multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).operatorTrace * (‖v‖ * ‖u‖)) :=
          mul_le_mul (abs_gegenbauer_coeff_le h2d l x y) hmode_le (abs_nonneg _)
            (Nat.cast_nonneg _)
      _ = (sphericalHarmonicDim d l : ℝ) *
            (multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂).operatorTrace * (‖v‖ * ‖u‖) := by
          ring
  exact (tendsto_nhds_unique htend hsumm.hasSum.tendsto_sum_nat) ▸ hsumm.hasSum

/-- `multiquadraticKLField` is a jointly measurable, zero-mean, geodesically isotropic
$\mathbb{R}^2$-valued spherical random field on $\mathbb{S}^d$. -/
theorem isIsotropicSphericalField_multiquadraticKLField
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) :
    IsIsotropicSphericalField (multiquadraticKLMeasure d) d
      (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) := by
  have h2d : 2 ≤ d := (IsValidMultiquadraticParams_def _ _ _ _ _ _ _).mp h |>.1
  refine ⟨measurable_multiquadraticKLField h, memLp_multiquadraticKLField_eval h,
    integral_multiquadraticKLField_eq_zero h, ?_⟩
  let R_iso (t : ℝ) : Op2 :=
    ∑' l : ℕ, (((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
      (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval t) •
        multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂
  refine ⟨R_iso, fun x y ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_⟩
  have hmode := isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h
  have hsum_op : Summable fun l : ℕ ↦
      (((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫) •
        multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ := by
    refine Summable.of_norm (hmode.summable_dim_mul_trace.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun l ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_gegenbauer_coeff_le h2d l x y)
      (norm_le_operatorTrace_of_isPositive (hmode.isPositive l) (hmode.mem_traceClass l))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hhas_inner : HasSum (fun l : ℕ ↦
      ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫)
      ⟪R_iso ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ v, u⟫ := by
    have h1 := ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ Vec2 v)).hasSum hsum_op.hasSum
    have h2 : HasSum (fun l : ℕ ↦
        ((2 * (l : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) l).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
          ⟪multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ v, u⟫)
        ⟪u, R_iso ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ v⟫ := by
      refine h1.congr_fun fun l ↦ ?_
      simp only [comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
        smul_apply, real_inner_smul_right, real_inner_comm u, mul_assoc]
    have hcomm :
        ⟪u, R_iso ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ v⟫ =
          ⟪R_iso ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ v, u⟫ :=
      real_inner_comm _ _
    exact hcomm ▸ h2
  exact (crossCovOp_multiquadraticKLField_eq h x y v u).unique hhas_inner

private lemma integral_basisFun_smul_multiquadraticKLPartial
    (L l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (hL : l < L) (ω : MultiquadraticKLIdx d → ℝ) :
    (∫ x : 𝕊 d, sphericalHarmonicBasisFun d l m x •
      multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x ∂(σₛ d)) =
      ∑ k : Fin 2, ω ⟨l, m, k⟩ • multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k := by
  have hint_k (l' : ℕ) (m' : Fin (sphericalHarmonicDim d l')) (k : Fin 2) :
      Integrable (fun x : 𝕊 d ↦
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l' m' x) •
          (ω ⟨l', m', k⟩ • multiquadraticKLVec d l' α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)) (σₛ d) :=
    have : IsFiniteMeasure (σₛ d) := TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure
    Continuous.integrable_of_hasCompactSupport
      (((sphericalHarmonicBasisFun d l m).continuous.mul
        (sphericalHarmonicBasisFun d l' m').continuous).smul continuous_const)
      (HasCompactSupport.of_compactSpace _)
  have hrew : (fun x : 𝕊 d ↦ sphericalHarmonicBasisFun d l m x •
        multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) =
      fun x ↦ ∑ l' ∈ Finset.range L, ∑ m' : Fin (sphericalHarmonicDim d l'), ∑ k : Fin 2,
        (sphericalHarmonicBasisFun d l m x * sphericalHarmonicBasisFun d l' m' x) •
          (ω ⟨l', m', k⟩ • multiquadraticKLVec d l' α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k) := by
    ext x; simp only [multiquadraticKLPartial, multiquadraticKLTerm, Finset.smul_sum, smul_smul,
      mul_assoc]
  rw [hrew, integral_finsetSum _ fun l' _ ↦ integrable_finsetSum _ fun m' _ ↦
      integrable_finsetSum _ fun k _ ↦ hint_k l' m' k,
    Finset.sum_eq_single l]
  · rw [integral_finsetSum _ fun m' _ ↦ integrable_finsetSum _ fun k _ ↦ hint_k l m' k,
      Finset.sum_eq_single m]
    · rw [integral_finsetSum _ fun k _ ↦ hint_k l m k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_smul_const, integral_sphericalHarmonicBasisFun_mul,
        ite_eq_left_iff.mpr (fun hc ↦ (hc rfl).elim), one_smul]
    · intro m' _ hm'
      rw [integral_finsetSum _ fun k _ ↦ hint_k l m' k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_smul_const, integral_sphericalHarmonicBasisFun_mul]
      split_ifs <;> simp_all
    · intro hn; exact (hn (Finset.mem_univ m)).elim
  · intro l' _ hl'
    rw [integral_finsetSum _ fun m' _ ↦ integrable_finsetSum _ fun k _ ↦ hint_k l' m' k]
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_k l' m' k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_smul_const, integral_sphericalHarmonicBasisFun_mul]
    split_ifs <;> simp_all
  · intro hl; exact (hl (Finset.mem_range.mpr hL)).elim

private lemma harmonicCoeff_multiquadraticKLField_ae
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    ∀ᵐ ω ∂(multiquadraticKLMeasure d),
      harmonicCoeff d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) l m ω =
        ∑ k : Fin 2, ω ⟨l, m, k⟩ • multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k := by
  obtain ⟨hae_conv, _⟩ := multiquadraticKLBound_memLp_and_ae_conv h
  filter_upwards [hae_conv] with ω hω
  rw [harmonicCoeff_apply]
  have hC : ∀ (L : ℕ) (x : 𝕊 d),
      ‖sphericalHarmonicBasisFun d l m x •
          multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x‖ ≤
        ‖sphericalHarmonicBasisFun d l m‖ *
          multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω := fun L x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ((sphericalHarmonicBasisFun d l m).norm_coe_le_norm x) ?_
      (norm_nonneg _) (norm_nonneg _)
    exact norm_multiquadraticKLPartial_le_bound_of_mem h hω x
  have : IsFiniteMeasure (σₛ d) := TauCeti.Probability.isFiniteMeasure_uniformSphereMeasure
  have hm_partial (L : ℕ) :
      Measurable (fun x : 𝕊 d ↦ multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x) := by
    change Measurable fun x : 𝕊 d ↦
      ∑ l' ∈ Finset.range L, ∑ m' : Fin (sphericalHarmonicDim d l'), ∑ k : Fin 2,
        (sphericalHarmonicBasisFun d l' m' x * ω ⟨l', m', k⟩) •
          multiquadraticKLVec d l' α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k
    exact Finset.measurable_sum _ fun l' _ ↦ Finset.measurable_sum _ fun m' _ ↦
      Finset.measurable_sum _ fun _ _ ↦
        (((sphericalHarmonicBasisFun d l' m').continuous.measurable).mul_const _).smul
          measurable_const
  have htend := tendsto_integral_of_dominated_convergence
    (fun _ ↦ ‖sphericalHarmonicBasisFun d l m‖ *
      multiquadraticKLBound d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ ω)
    (fun L ↦ ((sphericalHarmonicBasisFun d l m).continuous.measurable.smul
      (hm_partial L)).aestronglyMeasurable)
    (integrable_const _ : Integrable _ (σₛ d)) (fun L ↦ ae_of_all _ fun x ↦ hC L x)
    (ae_of_all _ fun x ↦
      (tendsto_const_nhds (x := sphericalHarmonicBasisFun d l m x)).smul
        (tendsto_multiquadraticKLPartial_of_mem h hω x))
  have htend_const : Tendsto (fun L : ℕ ↦
      ∫ x : 𝕊 d, sphericalHarmonicBasisFun d l m x •
        multiquadraticKLPartial d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ L ω x ∂(σₛ d)) atTop
      (𝓝 (∑ k : Fin 2, ω ⟨l, m, k⟩ •
        multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨l + 1, fun L hL ↦
        (integral_basisFun_smul_multiquadraticKLPartial L l m (by omega) ω).symm⟩)
  exact tendsto_nhds_unique htend htend_const

/-- The isotropic $d$-Schoenberg operator sequence of `multiquadraticKLField` equals
`multiquadraticModeOp` at every degree $l$. -/
theorem isotropicSchoenbergOp_multiquadraticKLField
    (h : IsValidMultiquadraticParams d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂)
    (hd : 1 ≤ d) (l : ℕ) :
    isotropicSchoenbergOp (multiquadraticKLMeasure d) hd
      (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) l =
      multiquadraticModeOp d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ := by
  have hZ := isIsotropicSphericalField_multiquadraticKLField h
  let m0 : Fin (sphericalHarmonicDim d l) := ⟨0, one_le_sphericalHarmonicDim hd l⟩
  have hcc := crossCovOp_harmonicCoeff hd hZ l l m0 m0
  simp only [↓reduceIte] at hcc
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [← hcc, inner_crossCovOp (memLp_harmonicCoeff hZ l m0)
    (memLp_harmonicCoeff hZ l m0) v u]
  have hae : (fun ω : MultiquadraticKLIdx d → ℝ ↦
      ⟪harmonicCoeff d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) l m0 ω, v⟫ *
        ⟪harmonicCoeff d (multiquadraticKLField d α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂) l m0 ω, u⟫) =ᵐ[
        multiquadraticKLMeasure d]
      fun ω ↦
        (∑ k : Fin 2, ω ⟨l, m0, k⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫) *
        (∑ k : Fin 2, ω ⟨l, m0, k⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, u⟫) := by
    filter_upwards [harmonicCoeff_multiquadraticKLField_ae h l m0] with ω hω
    rw [hω, sum_inner, sum_inner]
    refine congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.conj_to_real])
      (Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.conj_to_real])
  rw [integral_congr_ae hae]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hi (k k' : Fin 2) : Integrable (fun ω : MultiquadraticKLIdx d → ℝ ↦
      (ω ⟨l, m0, k⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫) *
        (ω ⟨l, m0, k'⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k', u⟫))
      (multiquadraticKLMeasure d) := by
    rw [multiquadraticKLMeasure_def]
    exact (((memLp_eval_infinitePi_gaussianReal
      (⟨l, m0, k⟩ : MultiquadraticKLIdx d)).integrable_mul
      (memLp_eval_infinitePi_gaussianReal
        (⟨l, m0, k'⟩ : MultiquadraticKLIdx d))).const_mul
        (⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫ *
          ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k', u⟫)).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hi k k']
  have heval_sum :
      (∑ k : Fin 2, ∫ ω : MultiquadraticKLIdx d → ℝ, ∑ k' : Fin 2,
        (ω ⟨l, m0, k⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫) *
          (ω ⟨l, m0, k'⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k', u⟫)
        ∂(multiquadraticKLMeasure d)) =
      ∑ k : Fin 2, ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫ *
        ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, u⟫ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun k' _ ↦ hi k k', multiquadraticKLMeasure_def]
    simp_rw [show ∀ k' (ω : MultiquadraticKLIdx d → ℝ),
        (ω ⟨l, m0, k⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫) *
          (ω ⟨l, m0, k'⟩ * ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k', u⟫) =
        (⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k, v⟫ *
          ⟪multiquadraticKLVec d l α₁₁ α₂₂ α₁₂ ρ₁₂ σ₁ σ₂ k', u⟫) *
          (ω ⟨l, m0, k⟩ * ω ⟨l, m0, k'⟩) from fun _ _ ↦ by ring,
      integral_const_mul]
    rw [Finset.sum_eq_single k]
    · rw [integral_eval_mul_self_infinitePi_gaussianReal, mul_one]
    · intro k' _ hk'
      rw [integral_eval_mul_ne_infinitePi_gaussianReal
        (show (⟨l, m0, k⟩ : MultiquadraticKLIdx d) ≠ ⟨l, m0, k'⟩ by
          intro heq; apply hk'.symm; cases heq; rfl), mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [heval_sum]
  exact hasSum_fin2_sqrt_inner _
    ((isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode h).isPositive l) v u

end MultiquadraticKLField

end Papers.arxiv_2511_23008
