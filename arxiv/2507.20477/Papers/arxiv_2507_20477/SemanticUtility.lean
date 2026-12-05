module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Semantic Utility, Similarity Metrics, and MM Fractional Surrogate

Generalized logistic semantic utility, power-budget absorption (`P1`–`P2`), piecewise
majorization-minimization fractional surrogate (`P4`), and CLIP cosine similarity with group-aware
semantic interference weights in `SGDJSCC_arxiv.tex` Sections III-C and IV of Zhang, Zhu, Chen,
Huang, and Zhang (`arXiv:2507.20477v1`), proved under standard Lean axioms.

## Main declarations
* `logisticUtility`, `gammaToDb`, `logisticUtility_db_eq`, `logisticUtility_eq_rpow_div`,
  `logisticUtility_strictMono`, `logisticUtility_mono_nonneg`: guarded logistic utility and
  monotonicity on `[0, ∞)`.
* `userSinr`, `equivSinr`, `normalizePower`, `p2_maximizer_solves_p1`: downlink SINR, power-budget
  absorption, and `P1`–`P2` global optimality equivalence.
* `mmCoeffD`..`mmCoeffG`, `mmSurrogate`, `mmSurrogate_self`, `mmSurrogate_le_logisticUtility`,
  `mmSurrogate_gt_logisticUtility_counterexample`: piecewise MM fractional surrogate.
* `cosineSimilarity`, `abs_cosineSimilarity_le_one`, `cosineSimilarity_self`,
  `cosineSimilarity_symm`, `semanticInterferenceWeight`, `semanticInterferenceWeight_bounds`,
  `semanticInterferenceWeight_symm`: embedding cosine similarity and semantic interference weights.

## Source correspondence
* Section III-C, generalized logistic approximation (`SGDJSCC_arxiv.tex`, lines 398–404):
  `logisticUtility`, `gammaToDb`, `logisticUtility_db_eq`, `logisticUtility_eq_rpow_div`,
  `logisticUtility_strictMono`, `logisticUtility_mono_nonneg`.
* Section III-C, `P1`–`P2`, `\label{eq: equivalent SINR}` (`SGDJSCC_arxiv.tex`, lines 405–421):
  `userSinr`, `equivSinr`, `normalizePower`, `equivSinr_smul`, `userSinr_phase_rotate`,
  `equivSinr_phase_rotate`, `userSinr_le_equivSinr`, `p2_maximizer_solves_p1`.
* Section III-C, MM surrogate and `P4` (`SGDJSCC_arxiv.tex`, lines 422–432): `mmCoeffD`..`mmCoeffG`,
  `mmSurrogate`, `mmSurrogate_div`, `mmCoeff_pos`, `mmSurrogate_self`,
  `mmSurrogate_le_logisticUtility`, `mmSurrogate_gt_logisticUtility_counterexample`.
* Section IV-A and Section IV-C (`SGDJSCC_arxiv.tex`, lines 508–512 and 594–598):
  `cosineSimilarity`, `abs_cosineSimilarity_le_one`, `cosineSimilarity_self`,
  `cosineSimilarity_symm`, `semanticInterferenceWeight`, `semanticInterferenceWeight_bounds`,
  `semanticInterferenceWeight_symm`.

## Mathematical notes
* **MM surrogate for `1 < e` (`SGDJSCC_arxiv.tex`, Section III-C, line 427, `arXiv:2507.20477v1`)**:
  `ζ(γ, γ₀) ≤ S(γ)` requires `1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1`
  (`mmSurrogate_le_logisticUtility`); when negative, the bound reverses
  (`mmSurrogate_gt_logisticUtility_counterexample`).
-/

public section

namespace Papers.arxiv_2507_20477

open scoped BigOperators InnerProductSpace

variable {K Nt : ℕ}

/-- Generalized logistic semantic utility of linear SINR `γ`, guarded to equal `a` on `(-∞, 0]`. -/
noncomputable def logisticUtility (a b c e γ : ℝ) : ℝ :=
  if 0 < γ then a + b / (c + γ ^ (-e)) else a
theorem logisticUtility_def (a b c e γ : ℝ) :
    logisticUtility a b c e γ = if 0 < γ then a + b / (c + γ ^ (-e)) else a := by rfl
@[simp] theorem logisticUtility_of_pos (a b c e : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    logisticUtility a b c e γ = a + b / (c + γ ^ (-e)) := by
  rw [logisticUtility_def, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
@[simp] theorem logisticUtility_of_nonpos (a b c e : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    logisticUtility a b c e γ = a := by
  rw [logisticUtility_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ)]

/-- Rational power-law form `a + b * γ ^ e / (c * γ ^ e + 1)` on `[0, ∞)`, continuous at `0`. -/
theorem logisticUtility_eq_rpow_div (a b : ℝ) {c e γ : ℝ} (hc : 0 < c) (he : 0 < e) (hγ : 0 ≤ γ) :
    logisticUtility a b c e γ = a + b * γ ^ e / (c * γ ^ e + 1) := by
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · simp [Real.zero_rpow he.ne']
  · rw [logisticUtility_of_pos a b c e hγpos]
    have hd₁ : 0 < c + γ ^ (-e) := add_pos hc (Real.rpow_pos_of_pos hγpos (-e))
    have hd₂ : 0 < c * γ ^ e + 1 :=
      add_pos (mul_pos hc (Real.rpow_pos_of_pos hγpos e)) zero_lt_one
    have hrp : γ ^ (-e) * γ ^ e = 1 := by
      rw [← Real.rpow_add hγpos, neg_add_cancel, Real.rpow_zero]
    congr 1; rw [div_eq_div_iff hd₁.ne' hd₂.ne']; linear_combination -b * hrp

/-- Conversion from linear ratio `γ` to decibels `10 * log(γ) / log(10)`. -/
noncomputable def gammaToDb (γ : ℝ) : ℝ := 10 * Real.log γ / Real.log 10
theorem gammaToDb_def (γ : ℝ) : gammaToDb γ = 10 * Real.log γ / Real.log 10 := by rfl

/-- Equivalence between the decibel-domain logistic approximation and `logisticUtility` with
exponent `10 * d / Real.log 10` for `0 < γ`. -/
theorem logisticUtility_db_eq {a b c d γ : ℝ} (hγ : 0 < γ) :
    a + b / (c + Real.exp (-d * gammaToDb γ)) =
      logisticUtility a b c (10 * d / Real.log 10) γ := by
  rw [logisticUtility_of_pos _ _ _ _ hγ, gammaToDb_def, Real.rpow_def_of_pos hγ]; congr 4; ring

/-- Strict monotonicity of `logisticUtility` on `[0, ∞)` when `0 < b`, `0 < c`, and `0 < e`. -/
theorem logisticUtility_strictMono {a b c e γ₁ γ₂ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) :
    logisticUtility a b c e γ₁ < logisticUtility a b c e γ₂ := by
  rw [logisticUtility_eq_rpow_div a b hc he hγ₁,
    logisticUtility_eq_rpow_div a b hc he (hγ₁.trans hγ.le)]
  have hx₁ : 0 ≤ γ₁ ^ e := Real.rpow_nonneg hγ₁ e
  have hlt : γ₁ ^ e < γ₂ ^ e := Real.rpow_lt_rpow hγ₁ hγ he
  have hd₁ : 0 < c * γ₁ ^ e + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hc.le hx₁) zero_lt_one
  have hd₂ : 0 < c * γ₂ ^ e + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hx₁.trans hlt.le)) zero_lt_one
  linarith [(div_lt_div_iff₀ hd₁ hd₂).mpr (by nlinarith :
    b * γ₁ ^ e * (c * γ₂ ^ e + 1) < b * γ₂ ^ e * (c * γ₁ ^ e + 1))]

/-- Monotonicity of `logisticUtility` on `[0, ∞)` when `0 ≤ b`, `0 < c`, and `0 < e`. -/
theorem logisticUtility_mono_nonneg {a b c e γ₁ γ₂ : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (he : 0 < e) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    logisticUtility a b c e γ₁ ≤ logisticUtility a b c e γ₂ := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · rw [logisticUtility_eq_rpow_div a 0 hc he hγ₁,
      logisticUtility_eq_rpow_div a 0 hc he (hγ₁.trans hγ)]; simp
  · rcases eq_or_lt_of_le hγ with rfl | hlt
    · exact le_rfl
    · exact (logisticUtility_strictMono hbpos hc he hγ₁ hlt).le

/-- Downlink SINR for user `k` with channels `h`, precoders `v`, and noise variance `σsq`. -/
noncomputable def userSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σsq : ℝ) (k : Fin K) : ℝ :=
  ‖inner ℂ (h k) (v k)‖ ^ 2 / (σsq + ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2)
theorem userSinr_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σsq : ℝ) (k : Fin K) :
    userSinr h v σsq k = ‖inner ℂ (h k) (v k)‖ ^ 2 /
      (σsq + ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2) := by rfl

/-- Nonnegativity of `userSinr` for nonnegative noise variance `0 ≤ σsq`. -/
theorem userSinr_nonneg (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (k : Fin K) : 0 ≤ userSinr h v σsq k :=
  div_nonneg (sq_nonneg _) (add_nonneg hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Equivalent unconstrained SINR absorbing the power budget `P_T` into the noise term. -/
noncomputable def equivSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σsq P_T : ℝ)
    (k : Fin K) : ℝ := ‖inner ℂ (h k) (v k)‖ ^ 2 /
  ((∑ j, ‖v j‖ ^ 2) / P_T * σsq + ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2)
theorem equivSinr_def (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σsq P_T : ℝ) (k : Fin K) :
    equivSinr h v σsq P_T k = ‖inner ℂ (h k) (v k)‖ ^ 2 /
      ((∑ j, ‖v j‖ ^ 2) / P_T * σsq + ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2) := by
  rfl

/-- Transmit-power normalization scaling all precoding vectors to total power budget `P_T`. -/
noncomputable def normalizePower (P_T : ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    EuclideanSpace ℂ (Fin Nt) := (Real.sqrt (P_T / ∑ j, ‖v j‖ ^ 2) : ℂ) • v k
theorem normalizePower_def (P_T : ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    normalizePower P_T v = fun k ↦ (Real.sqrt (P_T / ∑ j, ‖v j‖ ^ 2) : ℂ) • v k := by rfl
@[simp] theorem normalizePower_apply (P_T : ℝ) (v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) : normalizePower P_T v k = (Real.sqrt (P_T / ∑ j, ‖v j‖ ^ 2) : ℂ) • v k := by rfl

/-- Scale invariance of `equivSinr` under any nonzero common complex scalar multiple `t • v`. -/
theorem equivSinr_smul (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σsq P_T : ℝ) {t : ℂ}
    (ht : t ≠ 0) (k : Fin K) :
    equivSinr h (fun j ↦ t • v j) σsq P_T k = equivSinr h v σsq P_T k := by
  rw [equivSinr_def, equivSinr_def]
  have htn : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
  simp_rw [inner_smul_right, norm_mul, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [show (‖t‖ ^ 2 * ∑ j, ‖v j‖ ^ 2) / P_T * σsq +
      ‖t‖ ^ 2 * ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 =
    ‖t‖ ^ 2 * ((∑ j, ‖v j‖ ^ 2) / P_T * σsq +
      ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2) by ring, mul_div_mul_left _ _ htn]

/-- Invariance of `userSinr` under independent per-user unit-modulus phase rotations. -/
theorem userSinr_phase_rotate (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (θ : Fin K → ℝ)
    (σsq : ℝ) (k : Fin K) :
    userSinr h (fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) • v m) σsq k = userSinr h v σsq k := by
  simp_rw [userSinr_def, inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Invariance of `equivSinr` under independent per-user unit-modulus phase rotations. -/
theorem equivSinr_phase_rotate (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (θ : Fin K → ℝ)
    (σsq P_T : ℝ) (k : Fin K) :
    equivSinr h (fun m ↦ Complex.exp ((θ m : ℂ) * Complex.I) • v m) σsq P_T k =
      equivSinr h v σsq P_T k := by
  simp_rw [equivSinr_def, inner_smul_right, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-- Domination of constrained `userSinr` by unconstrained `equivSinr` whenever total transmit
power satisfies `∑ j, ‖v j‖ ^ 2 ≤ P_T` (`0 < P_T`, `0 ≤ σsq`). -/
theorem userSinr_le_equivSinr (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) {σsq P_T : ℝ}
    (hP : 0 < P_T) (hσ : 0 ≤ σsq) (hv : ∑ j, ‖v j‖ ^ 2 ≤ P_T) (k : Fin K) :
    userSinr h v σsq k ≤ equivSinr h v σsq P_T k := by
  rw [userSinr_def, equivSinr_def]
  by_cases hnum : ‖inner ℂ (h k) (v k)‖ ^ 2 = 0
  · simp [hnum]
  · rcases eq_or_lt_of_le hσ with rfl | hσpos
    · simp
    · have hvk : v k ≠ 0 := fun hz ↦ hnum (by simp [hz])
      have hS : 0 < ∑ j, ‖v j‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hvk))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k))
      have hd : 0 < (∑ j, ‖v j‖ ^ 2) / P_T * σsq +
          ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos (div_pos hS hP) hσpos)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hd (by nlinarith [(div_le_one hP).mpr hv])

/-- Exact total transmit power `P_T` after applying `normalizePower P_T` to any nonzero precoder
family. -/
theorem sum_norm_sq_normalizePower {P_T : ℝ} {v : Fin K → EuclideanSpace ℂ (Fin Nt)}
    (hP : 0 ≤ P_T) (hv : 0 < ∑ j, ‖v j‖ ^ 2) : ∑ k, ‖normalizePower P_T v k‖ ^ 2 = P_T := by
  have hterm : ∀ k, ‖normalizePower P_T v k‖ ^ 2 =
      (P_T / ∑ j, ‖v j‖ ^ 2) * ‖v k‖ ^ 2 := fun k ↦ by
    rw [normalizePower_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (div_nonneg hP hv.le)]
  simp_rw [hterm, ← Finset.mul_sum]; exact div_mul_cancel₀ P_T hv.ne'

/-- Exact equality `userSinr h (normalizePower P_T v) σsq k = equivSinr h v σsq P_T k` when
`0 < P_T` and `0 < ∑ j, ‖v j‖ ^ 2`. -/
theorem userSinr_normalizePower (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {v : Fin K → EuclideanSpace ℂ (Fin Nt)} (σsq : ℝ) {P_T : ℝ}
    (hP : 0 < P_T) (hv : 0 < ∑ j, ‖v j‖ ^ 2) (k : Fin K) :
    userSinr h (normalizePower P_T v) σsq k = equivSinr h v σsq P_T k := by
  have ht : (Real.sqrt (P_T / ∑ j, ‖v j‖ ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (div_pos hP hv)).ne'
  rw [← equivSinr_smul h v σsq P_T ht k, ← normalizePower_def, equivSinr_def, userSinr_def,
    sum_norm_sq_normalizePower hP.le hv, div_self hP.ne', one_mul]

/-- Equality of summed `logisticUtility` values between `userSinr` at `normalizePower P_T v` and
`equivSinr` at `v`. -/
theorem sum_logisticUtility_normalizePower (a b c e σsq : ℝ) {P_T : ℝ}
    (h : Fin K → EuclideanSpace ℂ (Fin Nt)) {v : Fin K → EuclideanSpace ℂ (Fin Nt)}
    (hP : 0 < P_T) (hv : 0 < ∑ j, ‖v j‖ ^ 2) :
    ∑ k, logisticUtility a b c e (userSinr h (normalizePower P_T v) σsq k) =
      ∑ k, logisticUtility a b c e (equivSinr h v σsq P_T k) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [userSinr_normalizePower h σsq hP hv k]

/-- Power-normalizing any nonzero global maximizer `v` of the equivalent-SINR sum objective yields
a budget-saturating global maximizer over all precoders `w` with `∑ k, ‖w k‖ ^ 2 ≤ P_T`. -/
theorem p2_maximizer_solves_p1 {a b c e σsq P_T : ℝ} (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    {v : Fin K → EuclideanSpace ℂ (Fin Nt)} (hb : 0 ≤ b) (hc : 0 < c) (he : 0 < e) (hP : 0 < P_T)
    (hσ : 0 ≤ σsq) (hv : 0 < ∑ j, ‖v j‖ ^ 2)
    (hmax : ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), 0 < ∑ j, ‖w j‖ ^ 2 →
      ∑ k, logisticUtility a b c e (equivSinr h w σsq P_T k) ≤
        ∑ k, logisticUtility a b c e (equivSinr h v σsq P_T k)) :
    ∑ k, ‖normalizePower P_T v k‖ ^ 2 = P_T ∧
      ∀ w : Fin K → EuclideanSpace ℂ (Fin Nt), ∑ k, ‖w k‖ ^ 2 ≤ P_T →
        ∑ k, logisticUtility a b c e (userSinr h w σsq k) ≤
          ∑ k, logisticUtility a b c e (userSinr h (normalizePower P_T v) σsq k) := by
  refine ⟨sum_norm_sq_normalizePower hP.le hv, fun w hw_pow ↦ ?_⟩
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖w j‖) with
    hw_zero | hw_pos
  · have hw_eq : ∀ k, w k = 0 := fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖w j‖).mp hw_zero.symm k
        (Finset.mem_univ k)))
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show userSinr h w σsq k = 0 by simp [userSinr_def, hw_eq k]]
    exact logisticUtility_mono_nonneg hb hc he le_rfl (userSinr_nonneg h _ hσ k)
  · rw [sum_logisticUtility_normalizePower a b c e σsq h hP hv]
    exact (Finset.sum_le_sum fun k _ ↦ logisticUtility_mono_nonneg hb hc he
      (userSinr_nonneg h w hσ k) (userSinr_le_equivSinr h w hP hσ hw_pow k)).trans (hmax w hw_pos)

/-- Constant offset coefficient `D(γ₀)` of the MM surrogate. -/
noncomputable def mmCoeffD (a b c e γ₀ : ℝ) : ℝ :=
  if e ≤ 1 then a else a + b * (1 - e) * γ₀ ^ e / (c * (1 - e) * γ₀ ^ e + 1)
/-- Numerator scale coefficient `E(γ₀)` of the MM surrogate. -/
noncomputable def mmCoeffE (b c e γ₀ : ℝ) : ℝ :=
  if e ≤ 1 then b else b * e * γ₀ ^ (e - 1) / (c * (1 - e) * γ₀ ^ e + 1)
/-- Signal-power denominator weight `F(γ₀)` of the MM surrogate. -/
noncomputable def mmCoeffF (c e γ₀ : ℝ) : ℝ :=
  if e ≤ 1 then c + (1 - e) * γ₀ ^ (-e) else c * e * γ₀ ^ (e - 1)
/-- Interference-plus-noise denominator weight `G(γ₀)` of the MM surrogate. -/
noncomputable def mmCoeffG (c e γ₀ : ℝ) : ℝ :=
  if e ≤ 1 then e * γ₀ ^ (1 - e) else c * (1 - e) * γ₀ ^ e + 1
/-- Fractional MM surrogate `ζ(γ, γ₀)` minorizing `logisticUtility`. -/
noncomputable def mmSurrogate (a b c e γ₀ γ : ℝ) : ℝ :=
  mmCoeffD a b c e γ₀ + mmCoeffE b c e γ₀ * γ / (mmCoeffF c e γ₀ * γ + mmCoeffG c e γ₀)
theorem mmCoeffD_def (a b c e γ₀ : ℝ) : mmCoeffD a b c e γ₀ =
    if e ≤ 1 then a else a + b * (1 - e) * γ₀ ^ e / (c * (1 - e) * γ₀ ^ e + 1) := by rfl
theorem mmCoeffE_def (b c e γ₀ : ℝ) : mmCoeffE b c e γ₀ =
    if e ≤ 1 then b else b * e * γ₀ ^ (e - 1) / (c * (1 - e) * γ₀ ^ e + 1) := by rfl
theorem mmCoeffF_def (c e γ₀ : ℝ) :
    mmCoeffF c e γ₀ = if e ≤ 1 then c + (1 - e) * γ₀ ^ (-e) else c * e * γ₀ ^ (e - 1) := by rfl
theorem mmCoeffG_def (c e γ₀ : ℝ) :
    mmCoeffG c e γ₀ = if e ≤ 1 then e * γ₀ ^ (1 - e) else c * (1 - e) * γ₀ ^ e + 1 := by rfl
theorem mmSurrogate_def (a b c e γ₀ γ : ℝ) : mmSurrogate a b c e γ₀ γ =
    mmCoeffD a b c e γ₀ + mmCoeffE b c e γ₀ * γ / (mmCoeffF c e γ₀ * γ + mmCoeffG c e γ₀) := by
  rfl

/-- Fraction-cleared evaluation of `mmSurrogate` at a ratio `A / B` (`B ≠ 0`). -/
theorem mmSurrogate_div {a b c e γ₀ A B : ℝ} (hB : B ≠ 0) :
    mmSurrogate a b c e γ₀ (A / B) = mmCoeffD a b c e γ₀ +
      mmCoeffE b c e γ₀ * A / (mmCoeffF c e γ₀ * A + mmCoeffG c e γ₀ * B) := by
  rw [mmSurrogate_def, ← mul_div_mul_right (mmCoeffE b c e γ₀ * (A / B)) _ hB,
    add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hB]

/-- Sign bounds `0 < mmCoeffE`, `0 ≤ mmCoeffF`, and `0 < mmCoeffG` under positive model parameters
and `1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1`. -/
theorem mmCoeff_pos {b c e γ₀ : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hγ₀ : 0 < γ₀)
    (hden : 1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1) :
    0 < mmCoeffE b c e γ₀ ∧ 0 ≤ mmCoeffF c e γ₀ ∧ 0 < mmCoeffG c e γ₀ := by
  rw [mmCoeffE_def, mmCoeffF_def, mmCoeffG_def]; split_ifs with he1
  · exact ⟨hb, (add_pos_of_pos_of_nonneg hc
      (mul_nonneg (sub_nonneg.mpr he1) (Real.rpow_nonneg hγ₀.le _))).le,
      mul_pos he (Real.rpow_pos_of_pos hγ₀ _)⟩
  · have hd := hden (lt_of_not_ge he1)
    exact ⟨div_pos (mul_pos (mul_pos hb he) (Real.rpow_pos_of_pos hγ₀ _)) hd,
      (mul_pos (mul_pos hc he) (Real.rpow_pos_of_pos hγ₀ _)).le, hd⟩

/-- Tangent tightness `mmSurrogate a b c e γ₀ γ₀ = logisticUtility a b c e γ₀` at `0 < γ₀`. -/
theorem mmSurrogate_self {a b c e γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hc : c + γ₀ ^ (-e) ≠ 0)
    (hden : 1 < e → c * (1 - e) * γ₀ ^ e + 1 ≠ 0) :
    mmSurrogate a b c e γ₀ γ₀ = logisticUtility a b c e γ₀ := by
  rw [mmSurrogate_def, mmCoeffD_def, mmCoeffE_def, mmCoeffF_def, mmCoeffG_def,
    logisticUtility_of_pos a b c e hγ₀]; split_ifs with he1
  · have hrpow : γ₀ ^ (-e) * γ₀ = γ₀ ^ (1 - e) := by
      rw [← Real.rpow_add_one hγ₀.ne', show -e + 1 = 1 - e by ring]
    rw [show (c + (1 - e) * γ₀ ^ (-e)) * γ₀ + e * γ₀ ^ (1 - e) = γ₀ * (c + γ₀ ^ (-e)) by
      linear_combination (1 - e - 1) * hrpow, mul_comm b γ₀, mul_div_mul_left _ _ hγ₀.ne']
  · have hd : c * (1 - e) * γ₀ ^ e + 1 ≠ 0 := hden (lt_of_not_ge he1)
    have hrpow1 : γ₀ ^ (e - 1) * γ₀ = γ₀ ^ e := by
      rw [← Real.rpow_add_one hγ₀.ne', sub_add_cancel]
    have hcpos : (c + γ₀ ^ (-e)) * γ₀ ^ e = c * γ₀ ^ e + 1 := by
      rw [add_mul, ← Real.rpow_add hγ₀, neg_add_cancel, Real.rpow_zero]
    have hγe_ne : γ₀ ^ e ≠ 0 := (Real.rpow_pos_of_pos hγ₀ e).ne'
    have hc_ne : c * γ₀ ^ e + 1 ≠ 0 := hcpos ▸ mul_ne_zero hc hγe_ne
    rw [show c * e * γ₀ ^ (e - 1) * γ₀ + (c * (1 - e) * γ₀ ^ e + 1) = c * γ₀ ^ e + 1 by
      linear_combination c * e * hrpow1, div_mul_eq_mul_div, mul_assoc (b * e), hrpow1,
      ← mul_div_mul_right b (c + γ₀ ^ (-e)) hγe_ne, hcpos, add_assoc]
    congr 1
    rw [div_div, ← mul_div_mul_right (b * (1 - e) * γ₀ ^ e) _ hc_ne, ← add_div,
      div_eq_div_iff (mul_ne_zero hd hc_ne) hc_ne]; ring

/-- Global lower bound `mmSurrogate a b c e γ₀ γ ≤ logisticUtility a b c e γ` on `[0, ∞)` across
`0 < e ≤ 1` and `1 < e` when `1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1`. -/
theorem mmSurrogate_le_logisticUtility {a b c e γ₀ γ : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (he : 0 < e)
    (hγ₀ : 0 < γ₀) (hγ : 0 ≤ γ) (hden : 1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1) :
    mmSurrogate a b c e γ₀ γ ≤ logisticUtility a b c e γ := by
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · rw [mmSurrogate_def, mmCoeffD_def, mmCoeffE_def, mmCoeffF_def, mmCoeffG_def,
      logisticUtility_of_nonpos a b c e le_rfl]
    split_ifs with he1
    · simp
    · have h1e : 1 < e := lt_of_not_ge he1
      have hd : 0 < c * (1 - e) * γ₀ ^ e + 1 := hden h1e
      have hnum_nonpos : b * (1 - e) * γ₀ ^ e ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h1e.le))
          (Real.rpow_nonneg hγ₀.le e)
      simp only [mul_zero, zero_div, add_zero]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hnum_nonpos hd.le)
  · rw [mmSurrogate_def, mmCoeffD_def, mmCoeffE_def, mmCoeffF_def, mmCoeffG_def]; split_ifs with he1
    · rw [logisticUtility_of_pos a b c e hγpos]
      have hratio : 0 < γ / γ₀ := div_pos hγpos hγ₀
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr he1) he.le
        hratio.le zero_le_one (sub_add_cancel 1 e)
      rw [Real.one_rpow, mul_one, mul_one] at hamgm
      have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos hγ₀ (1 - e)).le
      have hrp : γ₀ ^ (1 - e) / γ₀ = γ₀ ^ (-e) := by
        rw [← Real.rpow_sub_one hγ₀.ne', show 1 - e - 1 = -e by ring]
      rw [← Real.mul_rpow hratio.le hγ₀.le, div_mul_cancel₀ _ hγ₀.ne',
        show ((1 - e) * (γ / γ₀) + e) * γ₀ ^ (1 - e) = (1 - e) * γ₀ ^ (-e) * γ +
          e * γ₀ ^ (1 - e) by linear_combination (1 - e) * γ * hrp] at hmul
      rw [show b / (c + γ ^ (-e)) = b * γ / (c * γ + γ ^ (1 - e)) by
        rw [← mul_div_mul_right b _ hγpos.ne', add_mul, ← Real.rpow_add_one hγpos.ne',
          show -e + 1 = 1 - e by ring]]
      linarith [div_le_div_of_nonneg_left (mul_nonneg hb hγpos.le)
        (add_pos (mul_pos hc hγpos) (Real.rpow_pos_of_pos hγpos (1 - e)))
        (show c * γ + γ ^ (1 - e) ≤ (c + (1 - e) * γ₀ ^ (-e)) * γ + e * γ₀ ^ (1 - e) by linarith)]
    · rw [logisticUtility_eq_rpow_div a b hc he hγpos.le]
      have h1e : 1 < e := lt_of_not_ge he1
      have hd : 0 < c * (1 - e) * γ₀ ^ e + 1 := hden h1e
      set L : ℝ := e * γ₀ ^ (e - 1) * γ + (1 - e) * γ₀ ^ e
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one he.le)
        (div_nonneg (sub_nonneg.mpr h1e.le) he.le) (Real.rpow_pos_of_pos hγpos e).le
        (Real.rpow_pos_of_pos hγ₀ e).le
        (by rw [← add_div, add_sub_cancel, div_self he.ne'] : 1 / e + (e - 1) / e = 1)
      rw [← Real.rpow_mul hγpos.le, mul_one_div_cancel he.ne', Real.rpow_one,
        ← Real.rpow_mul hγ₀.le, mul_div_cancel₀ _ he.ne'] at hamgm
      have hL_le : L ≤ γ ^ e := by
        have hmul := mul_le_mul_of_nonneg_left hamgm he.le
        have he0 : e ≠ 0 := he.ne'; field_simp [he0] at hmul; dsimp only [L]; linarith
      have hcL_eq : c * e * γ₀ ^ (e - 1) * γ + (c * (1 - e) * γ₀ ^ e + 1) = c * L + 1 := by
        dsimp only [L]; ring
      have hcL_pos : 0 < c * L + 1 := hcL_eq ▸
        add_pos (mul_pos (mul_pos (mul_pos hc he) (Real.rpow_pos_of_pos hγ₀ _)) hγpos) hd
      have hsurr_eq : b * (1 - e) * γ₀ ^ e / (c * (1 - e) * γ₀ ^ e + 1) +
          b * e * γ₀ ^ (e - 1) / (c * (1 - e) * γ₀ ^ e + 1) * γ /
            (c * e * γ₀ ^ (e - 1) * γ + (c * (1 - e) * γ₀ ^ e + 1)) = b * L / (c * L + 1) := by
        rw [hcL_eq, div_mul_eq_mul_div, div_div,
          ← mul_div_mul_right (b * (1 - e) * γ₀ ^ e) _ hcL_pos.ne', ← add_div,
          div_eq_div_iff (mul_ne_zero hd.ne' hcL_pos.ne') hcL_pos.ne']
        dsimp only [L]; ring
      rw [add_assoc, hsurr_eq]
      have hcγ_pos : 0 < c * γ ^ e + 1 :=
        add_pos (mul_pos hc (Real.rpow_pos_of_pos hγpos e)) zero_lt_one
      linarith [(div_le_div_iff₀ hcL_pos hcγ_pos).mpr
        (by nlinarith : b * L * (c * γ ^ e + 1) ≤ b * γ ^ e * (c * L + 1))]

/-- Counterexample in the `1 < e` regime (`K = 2, Nt = 2, a = 0, b = 1, c = 1, e = 2`): nonzero
multi-user precoders `v₀, v₁` realize `γ₀ = equivSinr h v₀ (2 / 5) 1 0 = 2` and
`γ = equivSinr h v₁ (2 / 5) 1 0 = 1 / 4`, where `c * (1 - e) * γ₀ ^ e + 1 = -3 < 0` and
`logisticUtility = 1 / 17 < 3 / 2 = mmSurrogate`. -/
theorem mmSurrogate_gt_logisticUtility_counterexample :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let v₀ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    let v₁ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 3]]
    equivSinr h v₀ (2 / 5) 1 0 = 2 ∧ equivSinr h v₁ (2 / 5) 1 0 = 1 / 4 ∧
      (1 : ℝ) * (1 - 2) * (2 : ℝ) ^ (2 : ℝ) + 1 = -3 ∧
      logisticUtility 0 1 1 2 (equivSinr h v₁ (2 / 5) 1 0) = 1 / 17 ∧
      mmSurrogate 0 1 1 2 (equivSinr h v₀ (2 / 5) 1 0) (equivSinr h v₁ (2 / 5) 1 0) = 3 / 2 ∧
      logisticUtility 0 1 1 2 (equivSinr h v₁ (2 / 5) 1 0) <
        mmSurrogate 0 1 1 2 (equivSinr h v₀ (2 / 5) 1 0) (equivSinr h v₁ (2 / 5) 1 0) := by
  dsimp only
  set h : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  set v₀ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
  set v₁ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 3]]
  have hn : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ ^ 2 = (inner ℂ x x).re := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hγ₀ : equivSinr h v₀ (2 / 5) 1 0 = 2 := by
    simp only [equivSinr_def, he0, Finset.sum_singleton, Fin.sum_univ_two, hn,
      EuclideanSpace.inner_eq_star_dotProduct, h, v₀, dotProduct, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hγ₁ : equivSinr h v₁ (2 / 5) 1 0 = 1 / 4 := by
    simp only [equivSinr_def, he0, Finset.sum_singleton, Fin.sum_univ_two, hn,
      EuclideanSpace.inner_eq_star_dotProduct, h, v₁, dotProduct, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hlog : logisticUtility 0 1 1 2 (1 / 4) = 1 / 17 := by
    rw [logisticUtility_of_pos 0 1 1 2 (by norm_num), Real.rpow_neg (by norm_num)]; norm_num
  have hsurr : mmSurrogate 0 1 1 2 2 (1 / 4) = 3 / 2 := by
    rw [mmSurrogate_def, mmCoeffD_def, mmCoeffE_def, mmCoeffF_def, mmCoeffG_def]; norm_num
  rw [hγ₀, hγ₁]
  exact ⟨rfl, rfl, by norm_num, hlog, hsurr, by rw [hlog, hsurr]; norm_num⟩

/-! ### CLIP Embedding Cosine Similarity and Semantic Interference Weights -/

/-- Cosine similarity `⟪x, y⟫ / (‖x‖ * ‖y‖)` between real semantic feature embeddings. -/
noncomputable def cosineSimilarity {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ x y / (‖x‖ * ‖y‖)
theorem cosineSimilarity_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    cosineSimilarity x y = inner ℝ x y / (‖x‖ * ‖y‖) := by rfl

/-- Cauchy-Schwarz bound `|cosineSimilarity x y| ≤ 1` for all real feature vectors `x, y`. -/
theorem abs_cosineSimilarity_le_one {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    |cosineSimilarity x y| ≤ 1 := by
  rw [cosineSimilarity_def, abs_div, abs_mul, abs_norm, abs_norm]
  by_cases hxy : ‖x‖ * ‖y‖ = 0
  · simp [hxy]
  · rw [div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm hxy))]
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y

/-- Unit self-similarity `cosineSimilarity x x = 1` for every nonzero feature vector `x ≠ 0`. -/
@[simp] theorem cosineSimilarity_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    cosineSimilarity x x = 1 := by
  rw [cosineSimilarity_def, real_inner_self_eq_norm_mul_norm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))

/-- Symmetry `cosineSimilarity x y = cosineSimilarity y x` of cosine similarity. -/
theorem cosineSimilarity_symm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    cosineSimilarity x y = cosineSimilarity y x := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_comm, mul_comm ‖x‖ ‖y‖]

/-- Group-aware semantic interference weight `1 - cosineSimilarity (emb i) (emb j)` within the
same cooperative group, and `1` across distinct groups. -/
noncomputable def semanticInterferenceWeight {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (sameGroup : Fin K → Fin K → Bool) (i j : Fin K) : ℝ :=
  if sameGroup i j then 1 - cosineSimilarity (emb i) (emb j) else 1
theorem semanticInterferenceWeight_def {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (sameGroup : Fin K → Fin K → Bool) (i j : Fin K) :
    semanticInterferenceWeight emb sameGroup i j =
      if sameGroup i j then 1 - cosineSimilarity (emb i) (emb j) else 1 := by rfl

/-- Semantic interference weights lie in `[0, 2]`. -/
theorem semanticInterferenceWeight_bounds {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d))
    (sameGroup : Fin K → Fin K → Bool) (i j : Fin K) :
    0 ≤ semanticInterferenceWeight emb sameGroup i j ∧
      semanticInterferenceWeight emb sameGroup i j ≤ 2 := by
  rw [semanticInterferenceWeight_def]; split_ifs
  · have habs := abs_le.mp (abs_cosineSimilarity_le_one (emb i) (emb j))
    constructor <;> linarith
  · constructor <;> norm_num

/-- Symmetry of `semanticInterferenceWeight` whenever `sameGroup` is symmetric. -/
theorem semanticInterferenceWeight_symm {K d : ℕ}
    (emb : Fin K → EuclideanSpace ℝ (Fin d)) {sameGroup : Fin K → Fin K → Bool}
    (hsym : ∀ i j, sameGroup i j = sameGroup j i) (i j : Fin K) :
    semanticInterferenceWeight emb sameGroup i j =
      semanticInterferenceWeight emb sameGroup j i := by
  rw [semanticInterferenceWeight_def, semanticInterferenceWeight_def, hsym i j,
    cosineSimilarity_symm]

end Papers.arxiv_2507_20477
