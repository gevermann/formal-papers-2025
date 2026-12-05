module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_14741.ExponentialModel
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWM1
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! # Exponential Pseudo-Poisson Method of Moments Estimation and Lambert W Errata

Formalization of Section 2.2.1 (full, Case I/II/IV/V MMEs, Bernoulli expansion, and Case I
Lambert W erratum/repairs) and Appendix `thm: f(v) strict inc` of Jared N. Lakhani,
"Pseudo-Poisson Distributions with Nonlinear Conditional Rates" (arXiv:2511.14741).
Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open Filter Topology ProbabilityTheory
open scoped Nat

/-! ### Elementary exponential and ratio limit helpers -/

private lemma exp_rpow_eq (a b : ℝ) : (Real.exp a) ^ b = Real.exp (a * b) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]

private lemma exp_mul_one_sub_lt_one {t : ℝ} (ht : 0 < t) : Real.exp t * (1 - t) - 1 < 0 := by
  have h1 : 1 - t < Real.exp (-t) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos t)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith

private lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
  refine ((by simpa using Real.hasDerivAt_exp 0 :
    HasDerivAt Real.exp 1 0).tendsto_slope_zero).congr fun t ↦ ?_
  simp only [Real.exp_zero]; ring

private lemma tendsto_div_exp_sub_one_zero_right :
    Tendsto (fun t : ℝ ↦ t / (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_exp_sub_one_div_zero.inv₀ one_ne_zero).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht)
  rw [inv_one] at h; exact h.congr fun t ↦ inv_div _ _


/-! ### Moment ratio monotonicity, range, MME existence, and Bernoulli expansion -/

/-- Exact derivative of `expMomentRatio α` away from `ν = 1` (`main.tex:1653`). -/
theorem hasDerivAt_expMomentRatio {α ν : ℝ} (hα : 0 < α) (hν : ν ≠ 1) :
    HasDerivAt (expMomentRatio α)
      (2 * α ^ 2 * (ν - 1) * (Real.exp (α * (ν - 1) ^ 2) * (1 - α * (ν - 1) ^ 2) - 1) /
        (Real.exp (α * (ν - 1) ^ 2) - 1) ^ 2) ν := by
  have hden : Real.exp (α * (ν - 1) ^ 2) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos hα (sq_pos_of_ne_zero (sub_ne_zero.mpr hν))))).ne'
  have hs : HasDerivAt (fun x ↦ (x - 1) ^ 2) (2 * (ν - 1) ^ 1 * 1) ν :=
    ((hasDerivAt_id ν).sub_const 1).pow 2
  have h1 : HasDerivAt (fun x ↦ α ^ 2 * (x - 1) ^ 2) (2 * α ^ 2 * (ν - 1)) ν := by
    convert hs.const_mul (α ^ 2) using 1; ring
  have h2 : HasDerivAt (fun x ↦ Real.exp (α * (x - 1) ^ 2) - 1)
      (Real.exp (α * (ν - 1) ^ 2) * (2 * α * (ν - 1))) ν := by
    have ht : HasDerivAt (fun x ↦ α * (x - 1) ^ 2) (2 * α * (ν - 1)) ν := by
      convert hs.const_mul α using 1; ring
    simpa using ht.exp.sub_const 1
  have hq := h1.div h2 hden
  rw [show ((fun x ↦ α ^ 2 * (x - 1) ^ 2) / (fun x ↦ Real.exp (α * (x - 1) ^ 2) - 1)) =
      expMomentRatio α from funext fun x ↦ (expMomentRatio_def α x).symm] at hq
  convert hq using 1; ring

/-- Strict monotonicity of `expMomentRatio α` on `[0, 1)` for `0 < α`. -/
theorem expMomentRatio_strictMonoOn_Ico {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (expMomentRatio α) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun ν hν ↦ (hasDerivAt_expMomentRatio hα hν.2.ne).continuousAt.continuousWithinAt) ?_
  intro ν hν; rw [interior_Ico] at hν; rw [(hasDerivAt_expMomentRatio hα hν.2.ne).deriv]
  have ht : 0 < α * (ν - 1) ^ 2 := mul_pos hα (sq_pos_of_ne_zero (sub_ne_zero.mpr hν.2.ne))
  exact div_pos (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hα, hν.2])
    (exp_mul_one_sub_lt_one ht))
    (sq_pos_of_ne_zero (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne')

/-- **Theorem (`thm: f(v) strict inc`, `main.tex:1648-1657`)**: strict monotonicity on `(0, 1)`. -/
theorem expMomentRatio_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (expMomentRatio α) (Set.Ioo 0 1) :=
  (expMomentRatio_strictMonoOn_Ico hα).mono Set.Ioo_subset_Ico_self

/-- Right-hand limit of `expMomentRatio α` at `0` (`main.tex:316-318`). -/
theorem tendsto_expMomentRatio_zero_right {α : ℝ} (hα : 0 < α) :
    Tendsto (expMomentRatio α) (𝓝[>] 0) (𝓝 (α ^ 2 / (Real.exp α - 1))) := by
  have hc := (hasDerivAt_expMomentRatio hα zero_ne_one).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hval : expMomentRatio α 0 = α ^ 2 / (Real.exp α - 1) := by rw [expMomentRatio_def]; simp
  rwa [hval] at hc

/-- Left-hand limit of `expMomentRatio α` at `1` (`main.tex:316-318`). -/
theorem tendsto_expMomentRatio_one_left {α : ℝ} (hα : 0 < α) :
    Tendsto (expMomentRatio α) (𝓝[<] 1) (𝓝 α) := by
  have hc : ContinuousAt (fun ν : ℝ ↦ α * (ν - 1) ^ 2) 1 := by fun_prop
  have hsub : Tendsto (fun ν : ℝ ↦ α * (ν - 1) ^ 2) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with ν (hν : ν < 1)
         exact mul_pos hα (sq_pos_of_ne_zero (sub_ne_zero.mpr hν.ne))⟩
  have hcomp := (tendsto_div_exp_sub_one_zero_right.comp hsub).const_mul α
  rw [mul_one] at hcomp; refine hcomp.congr fun _ ↦ ?_
  simp only [Function.comp_apply, expMomentRatio_def]; ring

/-- Bounds on `expMomentRatio α ν` for `ν ∈ (0, 1)` (`eq: full bounds 2`, `main.tex:318`). -/
theorem expMomentRatio_bounds {α ν : ℝ} (hα : 0 < α) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    α ^ 2 / (Real.exp α - 1) < expMomentRatio α ν ∧ expMomentRatio α ν < α := by
  have h0 : expMomentRatio α 0 = α ^ 2 / (Real.exp α - 1) := by rw [expMomentRatio_def]; simp
  have hm : (ν + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hle : expMomentRatio α ((ν + 1) / 2) ≤ α := by
    refine ge_of_tendsto (tendsto_expMomentRatio_one_left hα) ?_
    filter_upwards [Ioo_mem_nhdsLT hm.2] with y hy
    exact (expMomentRatio_strictMonoOn hα hm ⟨hm.1.trans hy.1, hy.2⟩ hy.1).le
  exact ⟨h0 ▸ expMomentRatio_strictMonoOn_Ico hα (Set.left_mem_Ico.mpr zero_lt_one)
      (Set.Ioo_subset_Ico_self hν) hν.1,
    (expMomentRatio_strictMonoOn hα hν hm (by linarith [hν.2])).trans_le hle⟩

/-- Exact MME existence and uniqueness criterion (`eq: full bounds 2`, `main.tex:316-320`). -/
theorem expMomentRatio_existsUnique_iff {α r : ℝ} (hα : 0 < α) :
    α ^ 2 / (Real.exp α - 1) < r ∧ r < α ↔
      ∃! ν ∈ Set.Ioo (0 : ℝ) 1, expMomentRatio α ν = r := by
  constructor
  · rintro ⟨hr_lo, hr_hi⟩
    rcases (nhdsGT_basis 0).mem_iff.mp
      ((tendsto_expMomentRatio_zero_right hα).eventually (Iio_mem_nhds hr_lo)) with ⟨δ, hδ0, hδ⟩
    set a := min (δ / 2) (1 / 2)
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by linarith [min_le_right (δ / 2) (1 / 2)]⟩
    have hδ_le : a ≤ δ / 2 := min_le_left (δ / 2) (1 / 2)
    have ha_lt : expMomentRatio α a < r := hδ ⟨by positivity, by linarith⟩
    rcases (nhdsLT_basis 1).mem_iff.mp
      ((tendsto_expMomentRatio_one_left hα).eventually (Ioi_mem_nhds hr_hi)) with ⟨ε, hε, hεs⟩
    have hmax : max a ε < 1 := max_lt ha_mem.2 hε
    set b := (max a ε + 1) / 2
    have hle_a : a ≤ max a ε := le_max_left a ε
    have hle_ε : ε ≤ max a ε := le_max_right a ε
    have hb_mem : b ∈ Set.Ioo a 1 := ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩
    have hb_gt : r < expMomentRatio α b := hεs ⟨by dsimp only [b]; linarith, hb_mem.2⟩
    have hcont : ContinuousOn (expMomentRatio α) (Set.Icc a b) := fun x hx ↦
      (hasDerivAt_expMomentRatio hα (hx.2.trans_lt hb_mem.2).ne).continuousAt.continuousWithinAt
    obtain ⟨ν, hν_ab, hν_eq⟩ := intermediate_value_Ioo hb_mem.1.le hcont ⟨ha_lt, hb_gt⟩
    exact ⟨ν, ⟨⟨ha_mem.1.trans hν_ab.1, hν_ab.2.trans hb_mem.2⟩, hν_eq⟩,
      fun y ⟨hy_mem, hy_eq⟩ ↦ (expMomentRatio_strictMonoOn hα).injOn hy_mem
        ⟨ha_mem.1.trans hν_ab.1, hν_ab.2.trans hb_mem.2⟩ (hy_eq.trans hν_eq.symm)⟩
  · rintro ⟨ν, ⟨hν_mem, rfl⟩, -⟩; exact expMomentRatio_bounds hα hν_mem

/-- Bernoulli generating series expansion for `ζ / (exp ζ - 1)` (`main.tex:339`). -/
theorem hasSum_div_exp_sub_one_bernoulli {ζ : ℝ} (hζ0 : 0 < ζ) (hζpi : ζ < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℝ) * ζ ^ k / (k.factorial : ℝ))
      (ζ / (Real.exp ζ - 1)) := by
  have hnorm : ‖(ζ : ℂ)‖ < 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hζ0.le]; exact hζpi
  have hc := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) hnorm
  rw [show Bernoulli.bernoulliGenKernel (0 : ℂ) (ζ : ℂ) = ((ζ / (Real.exp ζ - 1) : ℝ) : ℂ) by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 (Complex.ofReal_ne_zero.mpr hζ0.ne'),
      zero_mul, Complex.exp_zero, mul_one]; push_cast; rfl] at hc
  refine (Complex.reCLM.hasSum hc).congr_fun fun k ↦ ?_
  have hcoeff : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) = ((bernoulli k : ℝ) : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.bernoulli_eval_zero]; simp
  rw [Complex.reCLM_apply, hcoeff,
    show ((bernoulli k : ℝ) : ℂ) * (ζ : ℂ) ^ k / (k.factorial : ℂ) =
      (((bernoulli k : ℝ) * ζ ^ k / (k.factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Bernoulli series representation of `expMomentRatio α ν` when `α (ν - 1)² < 2π`
(`main.tex:339`). -/
theorem expMomentRatio_eq_tsum_bernoulli {α ν : ℝ} (hα : 0 < α) (hν : ν ≠ 1)
    (hζ : α * (ν - 1) ^ 2 < 2 * Real.pi) :
    expMomentRatio α ν =
      α * ∑' k : ℕ, (bernoulli k : ℝ) * (α * (ν - 1) ^ 2) ^ k / (k.factorial : ℝ) := by
  have hζ0 : 0 < α * (ν - 1) ^ 2 := mul_pos hα (sq_pos_of_ne_zero (sub_ne_zero.mpr hν))
  rw [(hasSum_div_exp_sub_one_bernoulli hζ0 hζ).tsum_eq, expMomentRatio_def]; ring

/-! ### Explicit MME estimators and Case I Lambert W erratum (`main.tex:303-399`) -/

/-- Full-model MME for `α` (`eq: mme alpha exp`, `main.tex:303`): `α̃ = M₁`. -/
noncomputable def expMMEAlpha (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ := sampleMeanFst n x
/-- Unapplied definitional equality for `expMMEAlpha`. -/
theorem expMMEAlpha_def : expMMEAlpha = fun n x ↦ sampleMeanFst n x := by rfl
/-- Definitional simplification for `expMMEAlpha`. -/
@[simp] theorem expMMEAlpha_apply (n : ℕ) (x : Fin n → ℕ × ℕ) :
    expMMEAlpha n x = sampleMeanFst n x := by rfl

/-- Full-model MME for `β` (`eq: mme beta exp`, `main.tex:332`). -/
noncomputable def expMMEBeta (n : ℕ) (x : Fin n → ℕ × ℕ) (ν : ℝ) : ℝ :=
  sampleCov n x / (sampleMeanFst n x * (1 - ν) * (Real.exp (sampleMeanFst n x)) ^ (ν - 1))
/-- Unapplied definitional equality for `expMMEBeta`. -/
theorem expMMEBeta_def : expMMEBeta = fun n x ν ↦ sampleCov n x /
    (sampleMeanFst n x * (1 - ν) * (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by rfl
/-- Definitional simplification for `expMMEBeta`. -/
@[simp] theorem expMMEBeta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (ν : ℝ) : expMMEBeta n x ν =
    sampleCov n x / (sampleMeanFst n x * (1 - ν) * (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by
  rfl

/-- Full-model MME for `δ` (`eq: mme delta exp`, `main.tex:336`). -/
noncomputable def expMMEDelta (n : ℕ) (x : Fin n → ℕ × ℕ) (ν : ℝ) : ℝ :=
  sampleMeanSnd n x - expMMEBeta n x ν * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1))
/-- Unapplied definitional equality for `expMMEDelta`. -/
theorem expMMEDelta_def : expMMEDelta = fun n x ν ↦ sampleMeanSnd n x -
    expMMEBeta n x ν * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by rfl
/-- Definitional simplification for `expMMEDelta`. -/
@[simp] theorem expMMEDelta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (ν : ℝ) : expMMEDelta n x ν =
    sampleMeanSnd n x - expMMEBeta n x ν * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by
  rfl

/-- Algebraic moment matching of the full-model MME (`main.tex:301-338`). -/
theorem expMME_moment_matching_algebra {n : ℕ} {x : Fin n → ℕ × ℕ} {γ : ℝ}
    (hM1 : 0 < sampleMeanFst n x) (hγ : 0 < γ) (hS : sampleVarSnd n x ≠ sampleMeanSnd n x)
    (hnu : expMomentRatio (sampleMeanFst n x) (Real.exp (-γ)) =
      sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x)) :
    let α := expMMEAlpha n x; let ν := Real.exp (-γ)
    let β := expMMEBeta n x ν; let δ := expMMEDelta n x ν
    α = sampleMeanFst n x ∧
      δ + β * (1 - (Real.exp α) ^ (ν - 1)) = sampleMeanSnd n x ∧
      α * β * (1 - ν) * (Real.exp α) ^ (ν - 1) = sampleCov n x ∧
      β * (1 - (Real.exp α) ^ (ν - 1)) + δ +
        β ^ 2 * ((Real.exp α) ^ (ν ^ 2 - 1) - (Real.exp α) ^ (2 * ν - 2)) =
        sampleVarSnd n x := by
  intro α ν β δ
  have hν_ne : ν ≠ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)).ne
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν_ne.symm
  have hrpow : (Real.exp (sampleMeanFst n x)) ^ (ν - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  have hcov : α * β * (1 - ν) * (Real.exp α) ^ (ν - 1) = sampleCov n x := by
    dsimp only [α, β]; rw [expMMEAlpha_apply, expMMEBeta_apply]; field_simp
  have hmean : δ + β * (1 - (Real.exp α) ^ (ν - 1)) = sampleMeanSnd n x := by
    dsimp only [α, δ]; rw [expMMEAlpha_apply, expMMEDelta_apply]; ring
  refine ⟨rfl, hmean, hcov, ?_⟩
  have hden_exp : Real.exp (sampleMeanFst n x * (ν - 1) ^ 2) - 1 ≠ 0 := (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos hM1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hν_ne))))).ne'
  have hα_nu : sampleMeanFst n x ^ 2 * (ν - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (sq_pos_of_pos hM1).ne' (sq_pos_of_ne_zero (sub_ne_zero.mpr hν_ne)).ne'
  have hS12 : sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x) =
      sampleMeanFst n x ^ 2 * (ν - 1) ^ 2 / (Real.exp (sampleMeanFst n x * (ν - 1) ^ 2) - 1) := by
    rw [← hnu, expMomentRatio_def]
  have hcov_sq : sampleCov n x ^ 2 = β ^ 2 * Real.exp (sampleMeanFst n x * (2 * ν - 2)) *
      (sampleMeanFst n x ^ 2 * (ν - 1) ^ 2) := by
    rw [← hcov, show α = sampleMeanFst n x from rfl, exp_rpow_eq]
    have hsq : Real.exp (sampleMeanFst n x * (ν - 1)) ^ 2 =
        Real.exp (sampleMeanFst n x * (2 * ν - 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linear_combination β ^ 2 * (sampleMeanFst n x ^ 2 * (ν - 1) ^ 2) * hsq
  have hfactor : (Real.exp α) ^ (ν ^ 2 - 1) - (Real.exp α) ^ (2 * ν - 2) =
      Real.exp (sampleMeanFst n x * (2 * ν - 2)) *
        (Real.exp (sampleMeanFst n x * (ν - 1) ^ 2) - 1) := by
    rw [show α = sampleMeanFst n x from rfl, exp_rpow_eq, exp_rpow_eq]
    have he : Real.exp (sampleMeanFst n x * (ν ^ 2 - 1)) = Real.exp (sampleMeanFst n x *
        (2 * ν - 2)) * Real.exp (sampleMeanFst n x * (ν - 1) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  rw [hcov_sq, div_eq_div_iff (sub_ne_zero.mpr hS) hden_exp] at hS12
  have hvar_diff : β ^ 2 * Real.exp (sampleMeanFst n x * (2 * ν - 2)) *
      (Real.exp (sampleMeanFst n x * (ν - 1) ^ 2) - 1) =
      sampleVarSnd n x - sampleMeanSnd n x := sub_eq_zero.mp <| mul_right_cancel₀ hα_nu <| by
    linear_combination hS12
  rw [show β * (1 - (Real.exp α) ^ (ν - 1)) + δ = δ + β * (1 - (Real.exp α) ^ (ν - 1)) by ring,
    hmean, hfactor, ← mul_assoc, hvar_diff]; ring

/-- Measure-level moment matching of the full-model MME (`main.tex:301-338`) via
`exp_moment_ratio_eq`. -/
theorem expMME_moment_matching {n : ℕ} {x : Fin n → ℕ × ℕ} {γ : ℝ}
    (hM1 : 0 < sampleMeanFst n x) (hγ : 0 < γ) (hS : sampleVarSnd n x ≠ sampleMeanSnd n x)
    (hnu : expMomentRatio (sampleMeanFst n x) (Real.exp (-γ)) =
      sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x))
    (hparams : IsExpParams (expMMEAlpha n x) (expMMEBeta n x (Real.exp (-γ))) γ
      (expMMEDelta n x (Real.exp (-γ)))) :
    let P := expMeasure (expMMEAlpha n x) (expMMEBeta n x (Real.exp (-γ))) γ
      (expMMEDelta n x (Real.exp (-γ)))
    (∫ p : ℕ × ℕ, (p.1 : ℝ) ∂P) = sampleMeanFst n x ∧
      (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂P) = sampleMeanSnd n x ∧
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); P] = sampleCov n x ∧
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); P] = sampleVarSnd n x := by
  intro P
  obtain ⟨h1, h2, h3, _⟩ := expMME_moment_matching_algebra hM1 hγ hS hnu
  have hE1 := (integral_fst_expMeasure hparams.alpha_pos
    (expMMEBeta n x (Real.exp (-γ))) γ (expMMEDelta n x (Real.exp (-γ)))).trans h1
  have hE2 := (integral_snd_expMeasure hparams).trans h2
  have hCov := (covariance_expMeasure hparams).trans h3
  have hrat := exp_moment_ratio_eq hparams
  rw [show expMMEAlpha n x = sampleMeanFst n x from by rfl] at hrat
  change cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); P] ^ 2 /
      (Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); P] - ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂P) =
    expMomentRatio (sampleMeanFst n x) (Real.exp (-γ)) at hrat
  rw [hCov, hE2, hnu] at hrat
  have hcov_ne : sampleCov n x ≠ 0 := fun hz ↦ by
    have hpos := (expMomentRatio_bounds hM1
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)⟩).1
    have h0 : (0 : ℝ) < sampleMeanFst n x ^ 2 / (Real.exp (sampleMeanFst n x) - 1) :=
      div_pos (sq_pos_of_pos hM1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hM1))
    rw [hz, zero_pow two_ne_zero, zero_div] at hnu; linarith
  have hV_ne : Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); P] - sampleMeanSnd n x ≠ 0 := fun hz ↦ by
    rw [hz, div_zero] at hrat
    exact div_ne_zero (pow_ne_zero 2 hcov_ne) (sub_ne_zero.mpr hS) hrat.symm
  rw [div_eq_div_iff hV_ne (sub_ne_zero.mpr hS)] at hrat
  have hden := mul_left_cancel₀ (pow_ne_zero 2 hcov_ne) hrat
  exact ⟨hE1, hE2, hCov, by linarith⟩

/-- **Case I Lambert W Erratum (Disproof of `main.tex:368`)**: at `(α, S₁₂, s) = (2, 1/4, 1)`,
`Real.lambertW (-S₁₂ * s / α) + 1` fails to solve `α (1 - ν) exp(α (ν - 1)) s = S₁₂`. -/
theorem caseI_lambertW_line368_counterexample :
    let α : ℝ := 2; let S₁₂ : ℝ := 1 / 4; let s : ℝ := 1
    let ν := Real.lambertW (-S₁₂ * s / α) + 1
    α * (1 - ν) * Real.exp (α * (ν - 1)) * s ≠ S₁₂ := by
  intro α S₁₂ s ν
  have hexp_bound : -Real.exp (-1) ≤ -S₁₂ * s / α := by
    have hinv : (1 / 8 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).trans_le
        (by norm_num)
    dsimp only [S₁₂, s, α]; linarith
  have hw_lt : Real.lambertW (-S₁₂ * s / α) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hexp_bound (neg_nonpos.mpr (Real.exp_pos (-1 : ℝ)).le)
      (by dsimp only [S₁₂, s, α]; norm_num)
  have hmul := Real.lambertW_mul_exp hexp_bound
  have hexp2 : Real.exp (α * Real.lambertW (-S₁₂ * s / α)) =
      Real.exp (Real.lambertW (-S₁₂ * s / α)) * Real.exp (Real.lambertW (-S₁₂ * s / α)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
  rw [show ν - 1 = Real.lambertW (-S₁₂ * s / α) by dsimp only [ν]; ring,
    show 1 - ν = -Real.lambertW (-S₁₂ * s / α) by dsimp only [ν]; ring, hexp2,
    show α * -Real.lambertW (-S₁₂ * s / α) * (Real.exp (Real.lambertW (-S₁₂ * s / α)) *
        Real.exp (Real.lambertW (-S₁₂ * s / α))) * s =
      -α * (Real.lambertW (-S₁₂ * s / α) * Real.exp (Real.lambertW (-S₁₂ * s / α))) *
        Real.exp (Real.lambertW (-S₁₂ * s / α)) * s by ring, hmul,
    show -α * (-S₁₂ * s / α) * Real.exp (Real.lambertW (-S₁₂ * s / α)) * s =
      S₁₂ * Real.exp (Real.lambertW (-S₁₂ * s / α)) by dsimp only [α, s]; ring]
  have hS : 0 < S₁₂ := by dsimp only [S₁₂]; norm_num
  exact ne_of_lt (by nlinarith [Real.exp_lt_one_iff.mpr hw_lt])

/-- **Case I Lambert W Erratum (Disproof of `main.tex:370` necessity claim)**:
at `(M₁, S₁₂, s) = (1/2, 1/4, 1)`, `M₁ / S₁₂ * s = 2 < exp 1`, yet the repaired principal
branch formula produces `ν ∈ (0, 1)` solving `M₁ * (1 - ν) * exp (M₁ * (ν - 1)) * s = S₁₂`. -/
theorem caseI_lambertW_line370_necessity_counterexample :
    let M₁ : ℝ := 1 / 2; let S₁₂ : ℝ := 1 / 4; let s : ℝ := 1
    let ν := Real.lambertW (-S₁₂ * s) / M₁ + 1
    M₁ / S₁₂ * s < Real.exp 1 ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      M₁ * (1 - ν) * Real.exp (M₁ * (ν - 1)) * s = S₁₂ := by
  intro M₁ S₁₂ s ν
  have hexp_half : 1 / 2 < Real.exp (-1 / 2 : ℝ) := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_one_lt_d9]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    simpa [one_div] using inv_strictAnti₀ hpos hlt2
  have hlow_arg : (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) < -S₁₂ * s := by
    dsimp only [S₁₂, s]; nlinarith
  have hneg_e : -Real.exp (-1) ≤ (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by
    have hsq : Real.exp (-1) = Real.exp (-1 / 2 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hp : 0 < Real.exp (-1 / 2 : ℝ) * (Real.exp (-1 / 2 : ℝ) - 1 / 2) :=
      mul_pos (Real.exp_pos _) (by linarith)
    linarith
  have hlow_w : (-1 / 2 : ℝ) < Real.lambertW (-S₁₂ * s) :=
    calc (-1 / 2 : ℝ) = Real.lambertW ((-1 / 2 : ℝ) * Real.exp (-1 / 2)) :=
          (Real.lambertW_mul_exp_self (w := (-1 / 2 : ℝ)) (by norm_num)).symm
      _ < Real.lambertW (-S₁₂ * s) :=
          Real.lambertW_strictMonoOn hneg_e (hneg_e.trans hlow_arg.le) hlow_arg
  have hhi_w : Real.lambertW (-S₁₂ * s) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn (hneg_e.trans hlow_arg.le)
      (neg_nonpos.mpr (Real.exp_pos (-1 : ℝ)).le) (by dsimp only [S₁₂, s]; norm_num)
  have hmul := Real.lambertW_mul_exp (hneg_e.trans hlow_arg.le)
  refine ⟨by dsimp only [M₁, S₁₂, s]; linarith [Real.exp_one_gt_d9], ?_, ?_⟩
  · rw [show ν = 2 * Real.lambertW (-S₁₂ * s) + 1 by dsimp only [ν, M₁]; ring]
    exact ⟨calc (0 : ℝ) = 2 * (-1 / 2 : ℝ) + 1 := by norm_num
      _ < 2 * Real.lambertW (-S₁₂ * s) + 1 := by gcongr, by linarith⟩
  · rw [show M₁ * (ν - 1) = Real.lambertW (-S₁₂ * s) by dsimp only [ν, M₁]; ring,
      show M₁ * (1 - ν) = -Real.lambertW (-S₁₂ * s) by dsimp only [ν, M₁]; ring]
    calc -Real.lambertW (-S₁₂ * s) * Real.exp (Real.lambertW (-S₁₂ * s)) * s
        = -(-S₁₂ * s) * s := by rw [neg_mul, hmul]
      _ = S₁₂ := by dsimp only [s]; ring

/-- **Case I Lambert W repair (algebraic equivalence)**: for `s² = 1`,
`α (1 - ν) exp(α (ν - 1)) s = S₁₂ ↔ (ν - 1) α exp((ν - 1) α) = -S₁₂ s`. -/
theorem caseI_lambertW_eq_iff {α ν S₁₂ s : ℝ} (hs : s ^ 2 = 1) :
    α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ ↔
      (ν - 1) * α * Real.exp ((ν - 1) * α) = -S₁₂ * s := by
  have hs2 : s * s = 1 := by linear_combination hs
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, mul_comm (ν - 1) α]; linear_combination -((ν - 1) * α * Real.exp (α * (ν - 1))) * hs2
  · rw [mul_comm α (ν - 1)]
    have he : α * (1 - ν) * Real.exp ((ν - 1) * α) * s =
        -((ν - 1) * α * Real.exp ((ν - 1) * α)) * s := by ring
    rw [he, h]; linear_combination S₁₂ * hs2

/-- **Case I Lambert W repair (principal branch `W₀`)**: for `-1 ≤ α (ν - 1)` and
`-exp (-1) ≤ -S₁₂ s`, the unique solution on that branch is `ν = W(-S₁₂ s) / α + 1`. -/
theorem caseI_lambertW_principal_iff {α ν S₁₂ s : ℝ} (hα : α ≠ 0) (hs : s ^ 2 = 1)
    (harg : -Real.exp (-1) ≤ -S₁₂ * s) (hw : -1 ≤ α * (ν - 1)) :
    α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ ↔ ν = Real.lambertW (-S₁₂ * s) / α + 1 := by
  rw [caseI_lambertW_eq_iff hs, mul_comm (ν - 1) α, ← Real.lambertW_eq_iff harg hw]
  exact ⟨fun h ↦ by rw [h]; field_simp; ring, fun h ↦ by rw [h]; field_simp; ring⟩

/-- **Case I Lambert W repair (secondary branch `W₋₁`)**: for `α (ν - 1) ≤ -1` and
`0 < S₁₂ s ≤ exp (-1)` (relevant when `1 < α`), the secondary branch gives
`ν = W₋₁(-S₁₂ s) / α + 1`. -/
theorem caseI_lambertWM1_secondary_iff {α ν S₁₂ s : ℝ} (hα : α ≠ 0) (hs : s ^ 2 = 1)
    (hpos : 0 < S₁₂ * s) (harg : S₁₂ * s ≤ Real.exp (-1)) (hw : α * (ν - 1) ≤ -1) :
    α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ ↔ ν = Real.lambertWM1 (-S₁₂ * s) / α + 1 := by
  rw [caseI_lambertW_eq_iff hs, mul_comm (ν - 1) α,
    ← Real.lambertWM1_eq_iff (by linarith) (by linarith) hw]
  exact ⟨fun h ↦ by rw [h]; field_simp; ring, fun h ↦ by rw [h]; field_simp; ring⟩

/-- **Case I Lambert W repair (sharp existence criterion)**: for `α ≠ 0` and `s² = 1`,
a real solution `ν` exists iff `S₁₂ s ≤ exp (-1)`. -/
theorem caseI_lambertW_exists_iff {α S₁₂ s : ℝ} (hα : α ≠ 0) (hs : s ^ 2 = 1) :
    (∃ ν : ℝ, α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂) ↔ S₁₂ * s ≤ Real.exp (-1) := by
  constructor
  · rintro ⟨ν, hν⟩
    rw [caseI_lambertW_eq_iff hs] at hν; set w := (ν - 1) * α
    have h1 : -w ≤ Real.exp (-w - 1) := by linarith [Real.add_one_le_exp (-w - 1)]
    rw [show -w - 1 = -w + (-1) by ring, Real.exp_add, Real.exp_neg] at h1
    have h3 : -w * Real.exp w ≤ Real.exp (-1) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le).trans_eq (by field_simp)
    linarith
  · intro hle; refine ⟨Real.lambertW (-S₁₂ * s) / α + 1, ?_⟩
    rw [caseI_lambertW_eq_iff hs,
      show (Real.lambertW (-S₁₂ * s) / α + 1 - 1) * α = Real.lambertW (-S₁₂ * s) by
        field_simp; ring]
    exact Real.lambertW_mul_exp (by linarith)

private lemma mul_exp_ge_neg_exp_neg_one (w : ℝ) : -Real.exp (-1) ≤ w * Real.exp w := by
  by_cases hw : 0 ≤ w
  · exact le_trans (neg_nonpos.mpr (Real.exp_pos (-1 : ℝ)).le) (mul_nonneg hw (Real.exp_pos w).le)
  · have h1 : -w ≤ Real.exp (-w - 1) := by linarith [Real.add_one_le_exp (-w - 1)]
    rw [show -w - 1 = -w + (-1) by ring, Real.exp_add, Real.exp_neg] at h1
    have h2 : -w * Real.exp w ≤ Real.exp (-1) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le).trans_eq (by field_simp)
    linarith

private lemma three_halves_lt_exp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : (3 / 2 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [hsq]; linarith [Real.exp_one_gt_d9]
  exact (sq_lt_sq₀ (by norm_num) (Real.exp_pos _).le).mp hlt

/-- **Case I Lambert W Erratum (Disproof of `main.tex:370` `W₀` / `sign(β) * S₁₂ > 0` claim for
`0 < α ≤ 1`)**: at `(α, S₁₂, s) = (1 / 2, 1 / 3, 1)`, `0 < S₁₂ * s ≤ exp (-1)` holds, yet the
principal branch formula `W₀(-S₁₂ * s) / α + 1` falls at or below `0` (outside `(0, 1)`), and no
admissible `ν ∈ (0, 1)` solves `α * (1 - ν) * exp (α * (ν - 1)) * s = S₁₂`. -/
theorem caseI_lambertW_line370_W0_inadmissible_counterexample :
    let α : ℝ := 1 / 2; let S₁₂ : ℝ := 1 / 3; let s : ℝ := 1
    (0 < S₁₂ * s ∧ S₁₂ * s ≤ Real.exp (-1)) ∧
      Real.lambertW (-S₁₂ * s) / α + 1 ≤ 0 ∧
      ¬ ∃ ν ∈ Set.Ioo (0 : ℝ) 1, α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ := by
  intro α S₁₂ s
  have hexp_half_lt : Real.exp (-1 / 2 : ℝ) < 2 / 3 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    have hi := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 2) three_halves_lt_exp_half
    simpa [one_div] using hi
  have hlt_arg : -S₁₂ * s < (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by
    dsimp only [S₁₂, s]; linarith
  have hge_neg_e : -Real.exp (-1) ≤ -S₁₂ * s := by
    have hlt_e : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])).trans_le
        (by norm_num)
    dsimp only [S₁₂, s]; linarith
  have hW_lt : Real.lambertW (-S₁₂ * s) < -1 / 2 :=
    calc Real.lambertW (-S₁₂ * s)
        < Real.lambertW ((-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ)) :=
          Real.lambertW_strictMonoOn hge_neg_e
            (mul_exp_ge_neg_exp_neg_one (-1 / 2)) hlt_arg
      _ = -1 / 2 := Real.lambertW_mul_exp_self (by norm_num)
  refine ⟨⟨by dsimp only [S₁₂, s]; norm_num, by linarith⟩, by dsimp only [α]; linarith, ?_⟩
  rintro ⟨ν, ⟨hν0, _⟩, hν⟩
  rw [caseI_lambertW_eq_iff (show s ^ 2 = 1 by dsimp only [s]; norm_num)] at hν
  have hw_gt : (-1 / 2 : ℝ) < (ν - 1) * α := by dsimp only [α]; linarith
  have hw_ge : (-1 : ℝ) ≤ (ν - 1) * α := by dsimp only [α]; linarith
  have hW_eq : Real.lambertW (-S₁₂ * s) = (ν - 1) * α :=
    (Real.lambertW_eq_iff hge_neg_e hw_ge).mpr hν
  rw [hW_eq] at hW_lt; linarith

/-- **Case I Lambert W Erratum (Disproof of `main.tex:370` `W₀` restriction for `α > 1`)**: at
`(α, ν, s, S₁₂) = (2, 1 / 4, 1, (3 / 2) * exp (-3 / 2))`, `ν ∈ (0, 1)` is a valid admissible
solution lying strictly on the secondary branch `W₋₁`, whereas `W₀(-S₁₂ * s) / α + 1 ≥ 1 / 2 ≠ ν`.
-/
theorem caseI_lambertW_line370_WM1_omitted_counterexample :
    let α : ℝ := 2; let ν : ℝ := 1 / 4; let s : ℝ := 1
    let S₁₂ : ℝ := (3 / 2) * Real.exp (-3 / 2)
    ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      (0 < S₁₂ * s ∧ S₁₂ * s ≤ Real.exp (-1)) ∧
      α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ ∧
      ν = Real.lambertWM1 (-S₁₂ * s) / α + 1 ∧
      1 / 2 ≤ Real.lambertW (-S₁₂ * s) / α + 1 ∧
      Real.lambertW (-S₁₂ * s) / α + 1 ≠ ν := by
  intro α ν s S₁₂
  have hS_pos : 0 < S₁₂ * s := by dsimp only [S₁₂, s]; positivity
  have harg : S₁₂ * s ≤ Real.exp (-1) := by
    have hexp : Real.exp (-3 / 2 : ℝ) = Real.exp (-1) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_half_lt : Real.exp (-1 / 2 : ℝ) < 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      simpa [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 2) three_halves_lt_exp_half
    have hmul : (3 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) < 1 := by linarith
    dsimp only [S₁₂, s]; rw [hexp, mul_one, mul_left_comm]
    exact mul_le_of_le_one_right (Real.exp_pos (-1 : ℝ)).le hmul.le
  have hsol : α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂ := by
    dsimp only [α, ν, s, S₁₂]; norm_num
  have hwm1 : ν = Real.lambertWM1 (-S₁₂ * s) / α + 1 :=
    (caseI_lambertWM1_secondary_iff (by norm_num : α ≠ 0) (by dsimp only [s]; norm_num)
      hS_pos harg (by dsimp only [α, ν]; norm_num)).mp hsol
  have hw0 : 1 / 2 ≤ Real.lambertW (-S₁₂ * s) / α + 1 := by
    have hge := Real.lambertW_ge_neg_one (by linarith : -Real.exp (-1) ≤ -S₁₂ * s)
    dsimp only [α]; linarith
  exact ⟨⟨by dsimp only [ν]; norm_num, by dsimp only [ν]; norm_num⟩,
    ⟨hS_pos, harg⟩, hsol, hwm1, hw0, by dsimp only [ν]; linarith⟩

/-- **Case I Lambert W repair (sharp `(0, 1)` existence for `0 < α ≤ 1`)**: when `0 < α ≤ 1` and
`s² = 1`, an admissible solution `ν ∈ (0, 1)` exists iff `0 < S₁₂ * s < α * exp (-α)`. -/
theorem caseI_lambertW_Ioo_exists_iff_of_le_one {α S₁₂ s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs : s ^ 2 = 1) :
    (∃ ν ∈ Set.Ioo (0 : ℝ) 1, α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂) ↔
      0 < S₁₂ * s ∧ S₁₂ * s < α * Real.exp (-α) := by
  constructor
  · rintro ⟨ν, ⟨hν0, hν1⟩, hν⟩
    rw [caseI_lambertW_eq_iff hs] at hν
    set w := (ν - 1) * α
    have hw_neg : w < 0 := mul_neg_of_neg_of_pos (by linarith) hα0
    have hS_pos : 0 < S₁₂ * s := by
      have hw_mul : w * Real.exp w < 0 := mul_neg_of_neg_of_pos hw_neg (Real.exp_pos w)
      linarith
    have hw_gt : -α < w := by dsimp only [w]; nlinarith
    have hge1 : -1 ≤ -α := by linarith
    have harg_lt : (-α) * Real.exp (-α) < w * Real.exp w := by
      by_contra hle; push Not at hle
      have hmono := Real.lambertW_monoOn (mul_exp_ge_neg_exp_neg_one w)
        (mul_exp_ge_neg_exp_neg_one (-α)) hle
      rw [Real.lambertW_mul_exp_self hge1,
        Real.lambertW_mul_exp_self (by linarith : -1 ≤ w)] at hmono
      linarith
    exact ⟨hS_pos, by linarith⟩
  · rintro ⟨hS_pos, hS_lt⟩
    set w := Real.lambertW (-S₁₂ * s)
    have hlow : -α < w := by
      rw [← Real.lambertW_mul_exp_self (w := -α) (by linarith)]
      exact Real.lambertW_strictMonoOn (mul_exp_ge_neg_exp_neg_one (-α))
        ((mul_exp_ge_neg_exp_neg_one (-α)).trans (by linarith)) (by linarith)
    have hhi : w < 0 := by
      rw [← Real.lambertW_zero]
      exact Real.lambertW_strictMonoOn ((mul_exp_ge_neg_exp_neg_one (-α)).trans (by linarith))
        (neg_nonpos.mpr (Real.exp_pos (-1 : ℝ)).le) (by linarith)
    refine ⟨w / α + 1, ⟨?_, ?_⟩, ?_⟩
    · rw [show w / α + 1 = (w + α) / α by field_simp [hα0.ne']]
      exact div_pos (by linarith) hα0
    · linarith [div_neg_of_neg_of_pos hhi hα0]
    · rw [caseI_lambertW_eq_iff hs,
        show (w / α + 1 - 1) * α = w by field_simp [hα0.ne']; ring]
      exact Real.lambertW_mul_exp ((mul_exp_ge_neg_exp_neg_one (-α)).trans (by linarith))

/-- **Case I Lambert W repair (sharp `(0, 1)` existence for `1 < α`)**: when `1 < α` and `s² = 1`,
an admissible solution `ν ∈ (0, 1)` exists iff `0 < S₁₂ * s ≤ exp (-1)`. -/
theorem caseI_lambertW_Ioo_exists_iff_of_one_lt {α S₁₂ s : ℝ} (hα : 1 < α) (hs : s ^ 2 = 1) :
    (∃ ν ∈ Set.Ioo (0 : ℝ) 1, α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂) ↔
      0 < S₁₂ * s ∧ S₁₂ * s ≤ Real.exp (-1) := by
  constructor
  · rintro ⟨ν, ⟨_, hν1⟩, hν⟩
    have hle := (caseI_lambertW_exists_iff (by linarith) hs).mp ⟨ν, hν⟩
    rw [caseI_lambertW_eq_iff hs] at hν
    have hw_neg : (ν - 1) * α * Real.exp ((ν - 1) * α) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (Real.exp_pos _)
    exact ⟨by linarith, hle⟩
  · rintro ⟨hS_pos, hS_le⟩
    set w := Real.lambertW (-S₁₂ * s)
    have hge : -1 ≤ w := Real.lambertW_ge_neg_one (by linarith)
    have hlt : w < 0 := by
      rw [← Real.lambertW_zero]
      exact Real.lambertW_strictMonoOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (neg_nonpos.mpr (Real.exp_pos (-1 : ℝ)).le)) (by linarith)
    have hα_pos : 0 < α := by linarith
    refine ⟨w / α + 1, ⟨?_, ?_⟩, ?_⟩
    · rw [show w / α + 1 = (w + α) / α by field_simp [hα_pos.ne']]
      exact div_pos (by linarith) hα_pos
    · linarith [div_neg_of_neg_of_pos hlt hα_pos]
    · rw [caseI_lambertW_eq_iff hs,
        show (w / α + 1 - 1) * α = w by field_simp [hα_pos.ne']; ring]
      exact Real.lambertW_mul_exp (by linarith)

/-- **Case I Lambert W repair (unified `(0, 1)` existence criterion)**: for `0 < α` and `s² = 1`,
an admissible solution `ν ∈ (0, 1)` exists iff `0 < S₁₂ * s` and either `S₁₂ * s < α * exp (-α)`
(when `α ≤ 1`) or `S₁₂ * s ≤ exp (-1)` (when `1 < α`). -/
theorem caseI_lambertW_Ioo_exists_iff {α S₁₂ s : ℝ} (hα : 0 < α) (hs : s ^ 2 = 1) :
    (∃ ν ∈ Set.Ioo (0 : ℝ) 1, α * (1 - ν) * Real.exp (α * (ν - 1)) * s = S₁₂) ↔
      0 < S₁₂ * s ∧ if α ≤ 1 then S₁₂ * s < α * Real.exp (-α) else S₁₂ * s ≤ Real.exp (-1) := by
  by_cases h1 : α ≤ 1
  · simp only [h1, ↓reduceIte]; exact caseI_lambertW_Ioo_exists_iff_of_le_one hα h1 hs
  · simp only [h1, ↓reduceIte]; exact caseI_lambertW_Ioo_exists_iff_of_one_lt (lt_of_not_ge h1) hs

/-- Case I MME for `δ` (`main.tex:374`) given `s = sign(β)` and `ν`. -/
noncomputable def expMMECaseIDelta (n : ℕ) (x : Fin n → ℕ × ℕ) (s ν : ℝ) : ℝ :=
  sampleMeanSnd n x - s * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1))
/-- Unapplied definitional equality for `expMMECaseIDelta`. -/
theorem expMMECaseIDelta_def : expMMECaseIDelta = fun n x s ν ↦
    sampleMeanSnd n x - s * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by
  rfl
/-- Definitional simplification for `expMMECaseIDelta`. -/
@[simp] theorem expMMECaseIDelta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (s ν : ℝ) :
    expMMECaseIDelta n x s ν =
      sampleMeanSnd n x - s * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) := by
  rfl
/-- Moment matching for Case I `δ̃` (`main.tex:374`). -/
theorem expMMECaseIDelta_matches_mean_snd (n : ℕ) (x : Fin n → ℕ × ℕ) (s ν : ℝ) :
    expMMECaseIDelta n x s ν + s * (1 - (Real.exp (sampleMeanFst n x)) ^ (ν - 1)) =
      sampleMeanSnd n x := by rw [expMMECaseIDelta_apply]; ring

/-- Case II (`γ = 1`) MME for `β` (`main.tex:380`). -/
noncomputable def expMMECaseIIBeta (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  sampleCov n x / (sampleMeanFst n x * (1 - Real.exp (-1)) *
    (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1))
/-- Unapplied definitional equality for `expMMECaseIIBeta`. -/
theorem expMMECaseIIBeta_def : expMMECaseIIBeta = fun n x ↦ sampleCov n x /
    (sampleMeanFst n x * (1 - Real.exp (-1)) *
      (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Definitional simplification for `expMMECaseIIBeta`. -/
@[simp] theorem expMMECaseIIBeta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) :
    expMMECaseIIBeta n x = sampleCov n x / (sampleMeanFst n x * (1 - Real.exp (-1)) *
      (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl

/-- Case II (`γ = 1`) MME for `δ` (`main.tex:384`). -/
noncomputable def expMMECaseIIDelta (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  sampleMeanSnd n x - expMMECaseIIBeta n x *
    (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1))
/-- Unapplied definitional equality for `expMMECaseIIDelta`. -/
theorem expMMECaseIIDelta_def : expMMECaseIIDelta = fun n x ↦ sampleMeanSnd n x -
    expMMECaseIIBeta n x * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Definitional simplification for `expMMECaseIIDelta`. -/
@[simp] theorem expMMECaseIIDelta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) :
    expMMECaseIIDelta n x = sampleMeanSnd n x -
      expMMECaseIIBeta n x * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl

/-- Moment matching for Case II (`γ = 1`) MMEs (`main.tex:380-384`). -/
theorem expMMECaseII_matches_moments {n : ℕ} {x : Fin n → ℕ × ℕ} (hM1 : 0 < sampleMeanFst n x) :
    sampleMeanFst n x * expMMECaseIIBeta n x * (1 - Real.exp (-1)) *
        (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1) = sampleCov n x ∧
      expMMECaseIIDelta n x +
        expMMECaseIIBeta n x * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) =
        sampleMeanSnd n x := by
  have h1e : 1 - Real.exp (-1) ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne'
  have hrpow : (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  exact ⟨by rw [expMMECaseIIBeta_apply]; field_simp, by rw [expMMECaseIIDelta_apply]; ring⟩

/-- Case IV (`γ = 1, β = ±1`) MME for `δ` (`main.tex:390`). -/
noncomputable def expMMECaseIVDelta (n : ℕ) (x : Fin n → ℕ × ℕ) (s : ℝ) : ℝ :=
  sampleMeanSnd n x - s * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1))
/-- Unapplied definitional equality for `expMMECaseIVDelta`. -/
theorem expMMECaseIVDelta_def : expMMECaseIVDelta = fun n x s ↦ sampleMeanSnd n x -
    s * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Definitional simplification for `expMMECaseIVDelta`. -/
@[simp] theorem expMMECaseIVDelta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (s : ℝ) :
    expMMECaseIVDelta n x s = sampleMeanSnd n x -
      s * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Moment matching for Case IV `δ̃` (`main.tex:390`). -/
theorem expMMECaseIVDelta_matches_mean_snd (n : ℕ) (x : Fin n → ℕ × ℕ) (s : ℝ) :
    expMMECaseIVDelta n x s + s * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) =
      sampleMeanSnd n x := by rw [expMMECaseIVDelta_apply]; ring

/-- Case V (`δ = 0, γ = 1`) MME for `β` (`main.tex:397`). -/
noncomputable def expMMECaseVBeta (n : ℕ) (x : Fin n → ℕ × ℕ) : ℝ :=
  sampleMeanSnd n x / (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1))
/-- Unapplied definitional equality for `expMMECaseVBeta`. -/
theorem expMMECaseVBeta_def : expMMECaseVBeta = fun n x ↦ sampleMeanSnd n x /
    (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Definitional simplification for `expMMECaseVBeta`. -/
@[simp] theorem expMMECaseVBeta_apply (n : ℕ) (x : Fin n → ℕ × ℕ) : expMMECaseVBeta n x =
    sampleMeanSnd n x / (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) := by
  rfl
/-- Moment matching for Case V `β̃` (`main.tex:397`). -/
theorem expMMECaseVBeta_matches_mean_snd {n : ℕ} {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) :
    expMMECaseVBeta n x * (1 - (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1) - 1)) =
      sampleMeanSnd n x := by
  have hrpow : (Real.exp (sampleMeanFst n x)) ^ (Real.exp (-1 : ℝ) - 1) < 1 := by
    rw [exp_rpow_eq, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hM1 (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  rw [expMMECaseVBeta_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr hrpow.ne')]


end Papers.arxiv_2511_14741
