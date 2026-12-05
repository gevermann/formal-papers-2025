module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.Defs

/-!
# Antitonicity in `b` and Lemma 2 Asymptotic Bounds

Monotonicity in the residual ratio `b`, kernel representation of `bayesFactorIP`, and Lemma 2
(`\label{LBnLarge}`) Gamma and lower-incomplete-Gamma bounds (alongside the Discrepancy 2
null-scale non-uniformity counterexample), proved under standard Lean axioms for
`arXiv:2505.11705v1`.

## Main declarations

- **Antitonicity and kernel formulas**: `gPriorKernel_anti_b`, `bayesFactor*_anti_b` for all nine
  Bayes factors, and `bayesFactorIP_eq_integral_gPriorKernel`.
- **Lemma 2 (`\label{LBnLarge}`) and Discrepancy 2**:
  `liangLowerBoundFormula_le_bayesFactorLiang`,
  `bayesFactorLiang_lt_liangLowerBoundFormula_nullScale`, and
  `tendsto_bayesFactorBayarri_div_bayarriApproxFormula`.

## Source correspondence

From `Consistency_of_Bayes_factors_for_linear_models.tex`
(`arXiv:2505.11705v1`): Lemma 2 (`\label{LBnLarge}`, Appendix A.1 `\label{secA1}`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 1: Antitonicity in `b` and `IP` Kernel Representation -/

section Antitonicity

/-- Antitonicity of `gPriorKernel n p b g` in `b ∈ (0, ∞)` when `1 ≤ n` and `0 ≤ g`. -/
theorem gPriorKernel_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ g : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) (hg : 0 ≤ g) :
    gPriorKernel n p b₂ g ≤ gPriorKernel n p b₁ g := by
  have h1gb₁ : 0 < 1 + g * b₁ := by nlinarith
  have h1gb₂ : 1 + g * b₁ ≤ 1 + g * b₂ := by nlinarith
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hden : (1 + g * b₁) ^ (((n : ℝ) - 1) / 2) ≤ (1 + g * b₂) ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow h1gb₁.le h1gb₂ hexp
  rw [gPriorKernel_def, gPriorKernel_def]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_pos_of_pos h1gb₁ _) hden

/-- Antitonicity of `bayesFactorIPH n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorIPH_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorIPH n p b₂ ≤ bayesFactorIPH n p b₁ := by
  simp only [bayesFactorIPH_eq_gPriorKernel]
  exact gPriorKernel_anti_b hn hb₁ hb (by positivity)

/-- Antitonicity of `bayesFactorFS n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorFS_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorFS n p b₂ ≤ bayesFactorFS n p b₁ := by
  simp only [bayesFactorFS_eq_gPriorKernel]
  exact gPriorKernel_anti_b hn hb₁ hb (Nat.cast_nonneg n)

/-- Antitonicity of `bayesFactorZS n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorZS_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorZS n p b₂ ≤ bayesFactorZS n p b₁ := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  rw [bayesFactorZS_def, bayesFactorZS_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_bayesFactorZS hn hb₂)
    (integrableOn_bayesFactorZS hn hb₁) measurableSet_Ioi fun g hg ↦ ?_
  have hg0 : 0 < g := mem_Ioi.mp hg
  have hw : 0 ≤ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (gPriorKernel_anti_b hn hb₁ hb hg0.le) hw

/-- Antitonicity of `bayesFactorRobust a d ρ n p b` in `b ∈ (0, ∞)` for `a, d > 0`,
`d / (d + n) ≤ ρ`, and `1 ≤ n`. -/
theorem bayesFactorRobust_anti_b {a d ρ : ℝ} {n p : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hρ : d / (d + (n : ℝ)) ≤ ρ) (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    bayesFactorRobust a d ρ n p b₂ ≤ bayesFactorRobust a d ρ n p b₁ := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  have hd_le : d ≤ ρ * (d + (n : ℝ)) := (div_le_iff₀ (by positivity)).mp hρ
  have hρdn_nn : 0 ≤ ρ * (d + (n : ℝ)) := le_trans hd.le hd_le
  rw [bayesFactorRobust_def, bayesFactorRobust_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha.le (Real.rpow_nonneg hρdn_nn a))
  refine setIntegral_mono_on (integrableOn_bayesFactorRobust ha hd hρ hn hb₂)
    (integrableOn_bayesFactorRobust ha hd hρ hn hb₁) measurableSet_Ioi fun g hg ↦ ?_
  have hg0 : 0 ≤ g := by linarith [mem_Ioi.mp hg]
  have hgd : 0 ≤ (g + d) ^ (-(a + 1)) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (gPriorKernel_anti_b hn hb₁ hb hg0) hgd

/-- Antitonicity of `bayesFactorLiangUnscaled n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorLiangUnscaled_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorLiangUnscaled n p b₂ ≤ bayesFactorLiangUnscaled n p b₁ := by
  simp only [← bayesFactorRobust_eq_bayesFactorLiangUnscaled]
  exact bayesFactorRobust_anti_b (by norm_num) zero_lt_one le_rfl hn hb₁ hb

/-- Antitonicity of `bayesFactorCG n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorCG_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorCG n p b₂ ≤ bayesFactorCG n p b₁ := by
  simp only [← bayesFactorRobust_eq_bayesFactorCG]
  exact bayesFactorRobust_anti_b zero_lt_one zero_lt_one le_rfl hn hb₁ hb

/-- Antitonicity of `bayesFactorBayarri n p b` in `b ∈ (0, ∞)` for `1 ≤ n` and `p ≤ n`. -/
theorem bayesFactorBayarri_anti_b {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    bayesFactorBayarri n p b₂ ≤ bayesFactorBayarri n p b₁ := by
  simp only [← bayesFactorRobust_eq_bayesFactorBayarri]
  refine bayesFactorRobust_anti_b (by norm_num) zero_lt_one ?_ hn hb₁ hb
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by exact_mod_cast Nat.add_le_add_left hpn 1)

/-- Antitonicity of `bayesFactorLiang n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorLiang_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorLiang n p b₂ ≤ bayesFactorLiang n p b₁ := by
  simp only [← bayesFactorRobust_eq_bayesFactorLiang hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine bayesFactorRobust_anti_b (by norm_num) hn_pos ?_ hn hb₁ hb
  exact (show (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 by field_simp [hn_pos.ne']; ring).le

/-- Antitonicity of `bayesFactorIP n p b` in `b ∈ (0, ∞)` for `1 ≤ n`. -/
theorem bayesFactorIP_anti_b {n p : ℕ} (hn : 1 ≤ n) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ ≤ b₂) :
    bayesFactorIP n p b₂ ≤ bayesFactorIP n p b₁ := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  rw [bayesFactorIP_def, bayesFactorIP_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (by positivity)
    (intervalIntegrable_bayesFactorIP hn hb₂) (intervalIntegrable_bayesFactorIP hn hb₁) ?_
  intro φ hφ
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hden₁_pos : 0 < ((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b₁ := by positivity
  have hden_le : ((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b₁ ≤
      ((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b₂ := by nlinarith
  have hnum_nn : 0 ≤ Real.sin φ ^ p *
      ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) := by
    refine mul_nonneg (pow_nonneg hsin p) (Real.rpow_nonneg (by positivity) _)
  exact div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hden₁_pos _)
    (Real.rpow_le_rpow hden₁_pos.le hden_le hexp)

/-- Pointwise equality rewriting the `bayesFactorIP` integrand via `gPriorKernel` when
`0 < Real.sin φ` and `0 ≤ b`. -/
lemma bayesFactorIP_integrand_eq_gPriorKernel {n p : ℕ} {b φ : ℝ} (hb : 0 ≤ b)
    (hsin : 0 < Real.sin φ) :
    ((p : ℝ) + 2) ^ ((p : ℝ) / 2) *
        (Real.sin φ ^ p *
          ((n : ℝ) + ((p : ℝ) + 2) * Real.sin φ ^ 2) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
          (((p : ℝ) + 2) * Real.sin φ ^ 2 + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2)) =
      gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2) := by
  set c : ℝ := ((p : ℝ) + 2) * Real.sin φ ^ 2
  have hc : 0 < c := by positivity
  have h1g : 1 + (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 = ((n : ℝ) + c) / c := by
    dsimp only [c]; field_simp [hsin.ne']; ring
  have h1gb : 1 + (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 * b = (c + (n : ℝ) * b) / c := by
    dsimp only [c]; field_simp [hsin.ne']
  have hnum_nn : 0 ≤ (n : ℝ) + c := by positivity
  have hden_pos : 0 < c + (n : ℝ) * b := by positivity
  have hcp : c ^ ((p : ℝ) / 2) = ((p : ℝ) + 2) ^ ((p : ℝ) / 2) * Real.sin φ ^ p := by
    dsimp only [c]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Real.sin φ) 2,
      ← Real.rpow_mul hsin.le, ← Real.rpow_natCast (Real.sin φ) p]
    congr 2; push_cast; ring
  have hpow : c ^ (((n : ℝ) - 1) / 2) =
      c ^ ((p : ℝ) / 2) * c ^ (((n : ℝ) - (p : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  rw [gPriorKernel_def, h1g, h1gb, Real.div_rpow hnum_nn hc.le, Real.div_rpow hden_pos.le hc.le,
    div_div_div_eq, hpow]
  have hden_ne : c ^ (((n : ℝ) - (p : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  calc
    ((p : ℝ) + 2) ^ ((p : ℝ) / 2) *
        (Real.sin φ ^ p * ((n : ℝ) + c) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) /
          (c + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2))
        = (c ^ ((p : ℝ) / 2) * ((n : ℝ) + c) ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) /
            (c + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) := by rw [hcp]; ring
    _ = ((c ^ ((p : ℝ) / 2) * ((n : ℝ) + c) ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) *
            c ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) /
          ((c + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2) * c ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) := by
          rw [mul_div_mul_right _ _ hden_ne]
    _ = ((n : ℝ) + c) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) *
          (c ^ ((p : ℝ) / 2) * c ^ (((n : ℝ) - (p : ℝ) - 1) / 2)) /
          (c ^ (((n : ℝ) - (p : ℝ) - 1) / 2) * (c + (n : ℝ) * b) ^ (((n : ℝ) - 1) / 2)) := by ring

/-- Kernel integral representation of `bayesFactorIP n p b` on `0..(π / 2)` for `0 ≤ b`. -/
theorem bayesFactorIP_eq_integral_gPriorKernel (n p : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    bayesFactorIP n p b = (Real.pi / 2)⁻¹ *
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2) := by
  rw [bayesFactorIP_def, div_eq_mul_inv, mul_comm (((p : ℝ) + 2) ^ _), mul_assoc,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦ ?_
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_lt hφ.2 (by linarith [Real.pi_pos]))
  exact bayesFactorIP_integrand_eq_gPriorKernel hb hsin

end Antitonicity

/-! ### Section 2: Lemma 2 (`\label{LBnLarge}`) and Discrepancy 2 Counterexample -/

section Lemma2

/-- Lower bound on an `Ioc` set integral from a pointwise lower bound. -/
theorem setIntegral_Ioc_ge_const {a b L : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioc a b)) (hpt : ∀ x ∈ Set.Ioc a b, L ≤ f x) :
    (b - a) * L ≤ ∫ x in Set.Ioc a b, f x := by
  rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hf
    measurableSet_Ioc hpt

/-- Upper bound on an `Ioc` set integral from a pointwise upper bound. -/
theorem setIntegral_Ioc_le_const {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioc a b)) (hpt : ∀ x ∈ Set.Ioc a b, f x ≤ M) :
    ∫ x in Set.Ioc a b, f x ≤ (b - a) * M := by
  rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab, ← setIntegral_const]
  exact setIntegral_mono_on hf (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    measurableSet_Ioc hpt

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    (by nlinarith : (1 : ℝ) ≤ (1 + 2 * x) * (1 - x)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith))
  rw [neg_mul, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))).mpr (by linarith)

/-- Factorization of `gPriorKernel n p b g` pulling out `b ^ (-((n - 1) / 2))`. -/
theorem gPriorKernel_eq_factor_b {n p : ℕ} {b g : ℝ} (hb₀ : 0 < b) (hg : 0 ≤ g) :
    gPriorKernel n p b g =
      b ^ (-(((n : ℝ) - 1) / 2)) * (1 + g) ^ (-((p : ℝ) / 2)) *
        (1 - (1 - b) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) := by
  have h1g : 0 < 1 + g := by linarith
  have h1gb : 0 < 1 + g * b := by nlinarith
  have hsub : 1 - (1 - b) / (1 + g * b) = b * (1 + g) / (1 + g * b) := by
    field_simp [h1gb.ne']; ring
  rw [gPriorKernel_def, hsub, Real.div_rpow (mul_nonneg hb₀.le h1g.le) h1gb.le,
    Real.mul_rpow hb₀.le h1g.le]
  have hpow_b : b ^ (-(((n : ℝ) - 1) / 2)) * b ^ (((n : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add hb₀, neg_add_cancel, Real.rpow_zero]
  have hpow_g : (1 + g) ^ (-((p : ℝ) / 2)) * (1 + g) ^ (((n : ℝ) - 1) / 2) =
      (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add h1g]; congr 1; ring
  calc (1 + g) ^ (((n : ℝ) - (p : ℝ) - 1) / 2) / (1 + g * b) ^ (((n : ℝ) - 1) / 2)
      = (b ^ (-(((n : ℝ) - 1) / 2)) * b ^ (((n : ℝ) - 1) / 2)) *
          ((1 + g) ^ (-((p : ℝ) / 2)) * (1 + g) ^ (((n : ℝ) - 1) / 2)) /
          (1 + g * b) ^ (((n : ℝ) - 1) / 2) := by rw [hpow_b, hpow_g, one_mul]
    _ = b ^ (-(((n : ℝ) - 1) / 2)) * (1 + g) ^ (-((p : ℝ) / 2)) *
          (b ^ (((n : ℝ) - 1) / 2) * (1 + g) ^ (((n : ℝ) - 1) / 2) /
            (1 + g * b) ^ (((n : ℝ) - 1) / 2)) := by ring

/-- Closed-form integral of `(1 + g) ^ r` over `(c, ∞)` for `-1 < c` and `r < -1`. -/
theorem integral_Ioi_one_add_rpow {c r : ℝ} (hc : -1 < c) (hr : r < -1) :
    ∫ g in Set.Ioi c, (1 + g) ^ r = -(1 + c) ^ (r + 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ici c,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (r + 1) / (r + 1)) ((1 + x) ^ r) x := fun x hx ↦ by
    have hd := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r + 1)
      (Or.inl (by linarith [mem_Ici.mp hx]))
    refine (hd.div_const (r + 1)).congr_deriv ?_
    rw [show r + 1 - 1 = r by ring]; field_simp [hr1]
  have h0 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(-(r + 1)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(r + 1))).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦ (1 + t) ^ (r + 1) / (r + 1)) atTop (𝓝 0) := by
    simpa [neg_neg] using h0.div_const (r + 1)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _) hlim]
  ring

/-- Closed-form integral of `(1 + g) ^ (-q)` over `(0, ∞)` for `1 < q`. -/
theorem integral_Ioi_one_add_rpow_neg {q : ℝ} (hq : 1 < q) :
    ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-q) = (q - 1)⁻¹ := by
  rw [integral_Ioi_one_add_rpow (by norm_num) (by linarith), add_zero, Real.one_rpow]
  have hne : -q + 1 ≠ 0 := by linarith
  field_simp [hne]; ring

/-- Integrability of `(1 + g) ^ (-3 / 2)` on `(c, ∞)` for `-1 < c`. -/
theorem integrableOn_one_add_rpow_neg_three_halves {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun g : ℝ ↦ (1 + g) ^ (-3 / 2 : ℝ)) (Set.Ioi c) :=
  (integrableOn_add_rpow_Ioi_of_lt (a := (-3 / 2 : ℝ)) (m := 1) (by norm_num)
    (by linarith)).congr_fun (fun g _ ↦ by rw [add_comm 1 g]) measurableSet_Ioi

private lemma bayesFactorLiang_ge_of_mul_ge_two {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) (hnb : 2 ≤ (n : ℝ) * b) :
    (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (-((1 - b) / b)) *
        (3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2)) *
        b ^ (-(((n : ℝ) - 1) / 2)) ≤
      bayesFactorLiang n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hint_full := integrableOn_bayesFactorLiang (p := p) hn hb₀
  have hsub : Set.Ioc (n : ℝ) (2 * (n : ℝ)) ⊆ Set.Ioi 0 := fun _ hg ↦ lt_of_lt_of_le hn_pos hg.1.le
  set L : ℝ := (3 : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (-((1 - b) / b)) *
    (3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2)) * b ^ (-(((n : ℝ) - 1) / 2))
  have hmono_int : (2 * (n : ℝ) - (n : ℝ)) * L ≤
      ∫ g in Set.Ioc (n : ℝ) (2 * (n : ℝ)),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
    refine setIntegral_Ioc_ge_const (by linarith) (hint_full.mono_set hsub) fun g hg ↦ ?_
    have hg0 : 0 ≤ g := (lt_trans hn_pos hg.1).le
    have h1gn : (3 : ℝ) ^ (-3 / 2 : ℝ) ≤ (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(div_le_iff₀ hn_pos).mpr hg.2])
        (by norm_num)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hp_le : (3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2)) ≤
        (1 + g) ^ (-((p : ℝ) / 2)) := by
      rw [← Real.mul_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hg.2])
        (neg_nonpos.mpr (by positivity))
    have h1nb : 0 < 1 + (n : ℝ) * b := by positivity
    have hx_half : (1 - b) / (1 + (n : ℝ) * b) ≤ 1 / 2 := (div_le_iff₀ h1nb).mpr (by linarith)
    have hx_le : (1 - b) / (1 + g * b) ≤ (1 - b) / (1 + (n : ℝ) * b) :=
      div_le_div_of_nonneg_left (by linarith) h1nb (by nlinarith [hg.1])
    have hexp2 : -((1 - b) / b) ≤ -2 * ((1 - b) / (1 + (n : ℝ) * b)) * (((n : ℝ) - 1) / 2) := by
      have hmul : ((n : ℝ) - 1) / (1 + (n : ℝ) * b) ≤ b⁻¹ := by
        have hinv : b⁻¹ * ((n : ℝ) * b) = (n : ℝ) := by field_simp [hb₀.ne']
        rw [div_le_iff₀ h1nb, mul_add, mul_one, hinv]; linarith [inv_pos.mpr hb₀]
      rw [show -((1 - b) / b) = -(1 - b) * b⁻¹ by ring,
        show -2 * ((1 - b) / (1 + (n : ℝ) * b)) * (((n : ℝ) - 1) / 2) =
          -(1 - b) * (((n : ℝ) - 1) / (1 + (n : ℝ) * b)) by ring]
      exact mul_le_mul_of_nonpos_left hmul (by linarith)
    have hrpow_exp : Real.exp (-((1 - b) / b)) ≤
        (1 - (1 - b) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) :=
      ((Real.exp_le_exp.mpr hexp2).trans_eq (Real.exp_mul _ _)).trans
        ((Real.rpow_le_rpow (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub (div_nonneg (by linarith) h1nb.le) hx_half) hexp).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) hexp))
    have hker : b ^ (-(((n : ℝ) - 1) / 2)) *
        ((3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2))) *
        Real.exp (-((1 - b) / b)) ≤ gPriorKernel n p b g := by
      rw [gPriorKernel_eq_factor_b hb₀ hg0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le (Real.rpow_nonneg hb₀.le _)) hrpow_exp
        (Real.exp_pos _).le (by positivity)
    calc L = (b ^ (-(((n : ℝ) - 1) / 2)) *
            ((3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2))) *
            Real.exp (-((1 - b) / b))) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by dsimp [L]; ring
      _ ≤ gPriorKernel n p b g * (3 : ℝ) ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hker (Real.rpow_nonneg (by norm_num) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1gn (gPriorKernel_pos hb₀ hg0).le
  have hset_le : ∫ g in Set.Ioc (n : ℝ) (2 * (n : ℝ)),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
      ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    exact mul_nonneg (gPriorKernel_pos hb₀ hg0.le).le (by positivity)
  rw [bayesFactorLiang_def]
  calc (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (-((1 - b) / b)) *
        (3 : ℝ) ^ (-((p : ℝ) / 2)) * (n : ℝ) ^ (-((p : ℝ) / 2)) * b ^ (-(((n : ℝ) - 1) / 2))
      = (1 / (2 * (n : ℝ))) * ((2 * (n : ℝ) - (n : ℝ)) * L) := by
          dsimp [L]; field_simp [hn_pos.ne']; ring
    _ ≤ (1 / (2 * (n : ℝ))) * ∫ g in Set.Ioi (0 : ℝ),
          gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hmono_int.trans hset_le) (by positivity)

/-- Lemma 2(i) (`\label{LBnLarge}`): for fixed `p : ℕ` and fixed `b ∈ (0, 1)`, the Gamma
lower-bound formula `liangLowerBoundFormula n p b` holds below `bayesFactorLiang n p b` for all
sufficiently large `n`. -/
theorem liangLowerBoundFormula_le_bayesFactorLiang (p : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    ∀ᶠ n in atTop, liangLowerBoundFormula n p b ≤ bayesFactorLiang n p b := by
  set C_lo : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * Real.exp (-((1 - b) / b)) *
    (3 : ℝ) ^ (-((p : ℝ) / 2))
  set C_hi : ℝ := (1 / 2 : ℝ) * ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) *
    Real.Gamma (((p : ℝ) + 1) / 2)
  have hten : Tendsto (fun n : ℕ ↦ C_hi * (n : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C_hi
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 2 ≤ (n : ℝ) * b := by
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / b)] with n hn1 hn2
    exact ⟨hn1, (div_le_iff₀ hb₀).mp hn2⟩
  filter_upwards [hten.eventually (Iic_mem_nhds (by positivity : 0 < C_lo)), hev_n] with
    n hC ⟨hn1, hnb⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) =
      (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ (-((p : ℝ) / 2)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hform : liangLowerBoundFormula n p b =
      (C_hi * (n : ℝ) ^ (-3 / 2 : ℝ)) * (n : ℝ) ^ (-((p : ℝ) / 2)) *
        b ^ (-(((n : ℝ) - 1) / 2)) := by
    rw [liangLowerBoundFormula_def, hpow]; dsimp [C_hi]; ring
  rw [hform]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
    (by positivity)).trans (bayesFactorLiang_ge_of_mul_ge_two (p := p) hn1 hb₀ hb₁.le hnb)

/-- Discrepancy 2 counterexample: along the null scale `b = 1 - n⁻¹` (`p = 3`), the Lemma 2(i)
inequality fails for every `n ≥ 4`. -/
theorem bayesFactorLiang_lt_liangLowerBoundFormula_nullScale {n : ℕ} (hn : 4 ≤ n) :
    bayesFactorLiang n 3 (1 - (n : ℝ)⁻¹) < liangLowerBoundFormula n 3 (1 - (n : ℝ)⁻¹) := by
  set b : ℝ := 1 - (n : ℝ)⁻¹
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb₀ : 0 < b := by dsimp [b]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith [inv_pos.mpr hn_pos]
  have hle_int : ∫ g in Set.Ioi (0 : ℝ),
        gPriorKernel n 3 b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
      b ^ (-(((n : ℝ) - 1) / 2)) * ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_bayesFactorLiang hn1 hb₀)
      ((integrableOn_one_add_rpow_neg_three_halves (by norm_num)).const_mul _)
      measurableSet_Ioi fun g hg ↦ ?_
    have hg0 : 0 < g := mem_Ioi.mp hg
    have hgn : (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg hg0.le hn_pos.le])
        (by norm_num)
    have hk := gPriorKernel_le_rpow_inv (p := 3) hn1 hb₀ hb₁.le hg0.le
    rw [show -(((3 : ℕ) : ℝ) / 2) = (-3 / 2 : ℝ) by norm_num] at hk
    exact (mul_le_of_le_one_right (gPriorKernel_pos hb₀ hg0.le).le hgn).trans hk
  have hint_val : ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) = 2 := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      integral_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)
  have hbf_le : bayesFactorLiang n 3 b ≤ (n : ℝ)⁻¹ * b ^ (-(((n : ℝ) - 1) / 2)) := by
    rw [bayesFactorLiang_def]
    calc 1 / (2 * (n : ℝ)) * ∫ g in Set.Ioi (0 : ℝ), _
        ≤ 1 / (2 * (n : ℝ)) * (b ^ (-(((n : ℝ) - 1) / 2)) * 2) :=
          mul_le_mul_of_nonneg_left (hle_int.trans_eq (by rw [hint_val])) (by positivity)
      _ = (n : ℝ)⁻¹ * b ^ (-(((n : ℝ) - 1) / 2)) := by field_simp [hn_pos.ne']
  have h1b : (1 - b) / (2 * b) = 1 / (2 * ((n : ℝ) - 1)) := by
    dsimp [b]; field_simp [hn_pos.ne']; ring
  have hG_val : Real.Gamma ((((3 : ℕ) : ℝ) + 1) / 2) = 1 := by
    rw [show ((((3 : ℕ) : ℝ) + 1) / 2) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  have hform : liangLowerBoundFormula n 3 b =
      (2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 3) * b ^ (-(((n : ℝ) - 1) / 2)) := by
    rw [liangLowerBoundFormula_def, h1b, hG_val,
      show -((((3 : ℕ) : ℝ) + 3) / 2) = (-3 : ℝ) by norm_num,
      show -((((3 : ℕ) : ℝ) + 1) / 2) = (-2 : ℝ) by norm_num,
      show (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ 3)⁻¹ by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg hn_pos.le]; norm_num,
      show (1 / (2 * ((n : ℝ) - 1))) ^ (-2 : ℝ) = (2 * ((n : ℝ) - 1)) ^ 2 by
        have hpos : 0 < 2 * ((n : ℝ) - 1) := by linarith
        rw [one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv,
          ← Real.rpow_natCast _ 2]; norm_num]
    ring
  have hcoeff : (n : ℝ)⁻¹ < 2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 3 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hn_pos (pow_pos hn_pos 3)]; nlinarith
  exact hbf_le.trans_lt (hform ▸ mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos hb₀ _))

private lemma lowerIncompleteGamma_bayarri_eq (p : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) :
    ((1 - b) / (2 * b)) ^ (-(((p : ℝ) + 1) / 2)) *
        TauCeti.lowerIncompleteGamma (((p : ℝ) + 1) / 2) ((1 - b) / b * (((p : ℝ) + 1) / 2)) =
      ∫ y in Set.Ioi (1 / ((p : ℝ) + 1)),
        y ^ (-(((p : ℝ) + 3) / 2)) * Real.exp (-((1 - b) / (2 * b * y))) := by
  set c : ℝ := (1 - b) / (2 * b)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  set a₀ : ℝ := 1 / ((p : ℝ) + 1)
  have ha₀ : 0 < a₀ := by positivity
  rw [show (1 - b) / b * (((p : ℝ) + 1) / 2) = c * a₀⁻¹ by dsimp [c, a₀]; field_simp [hb₀.ne'],
    TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hc.le (inv_nonneg.mpr ha₀.le))]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ t ^ ((((p : ℝ) + 1) / 2) - 1) * Real.exp (-t)) hc.ne' (a := 0) (b := a₀⁻¹)
  rw [mul_zero, smul_eq_mul] at hcomp
  have hmul : c ^ (-(((p : ℝ) + 1) / 2)) *
      ∫ t in (0 : ℝ)..(c * a₀⁻¹), t ^ ((((p : ℝ) + 1) / 2) - 1) * Real.exp (-t) =
      ∫ z in (0 : ℝ)..a₀⁻¹, z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z) := by
    have heq : ∫ z in (0 : ℝ)..a₀⁻¹, (c * z) ^ ((((p : ℝ) + 1) / 2) - 1) * Real.exp (-(c * z)) =
        c ^ (((p : ℝ) - 1) / 2) *
          ∫ z in (0 : ℝ)..a₀⁻¹, z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (inv_nonneg.mpr ha₀.le),
        intervalIntegral.integral_of_le (inv_nonneg.mpr ha₀.le)]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      rw [show (((p : ℝ) + 1) / 2) - 1 = ((p : ℝ) - 1) / 2 by ring,
        Real.mul_rpow hc.le hz.1.le, neg_mul]; ring
    have hpow : c ^ (-(((p : ℝ) + 1) / 2)) * (c * c ^ (((p : ℝ) - 1) / 2)) = 1 := by
      conv_lhs => rhs; lhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc, ← Real.rpow_add hc,
        show -(((p : ℝ) + 1) / 2) + (1 + ((p : ℝ) - 1) / 2) = 0 by ring, Real.rpow_zero]
    rw [show ∫ t in (0 : ℝ)..(c * a₀⁻¹), t ^ ((((p : ℝ) + 1) / 2) - 1) * Real.exp (-t) =
        c * ∫ z in (0 : ℝ)..a₀⁻¹, _ by rw [hcomp]; field_simp [hc.ne'], heq]
    calc c ^ (-(((p : ℝ) + 1) / 2)) * (c * (c ^ (((p : ℝ) - 1) / 2) *
            ∫ z in (0 : ℝ)..a₀⁻¹, z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z)))
        = (c ^ (-(((p : ℝ) + 1) / 2)) * (c * c ^ (((p : ℝ) - 1) / 2))) *
            ∫ z in (0 : ℝ)..a₀⁻¹, z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z) := by ring
      _ = ∫ z in (0 : ℝ)..a₀⁻¹, z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z) := by
            rw [hpow, one_mul]
  set F : ℝ → ℝ := fun y ↦ y ^ (-(((p : ℝ) + 3) / 2)) * Real.exp (-(c / y))
  have hcomp_inv := integral_comp_rpow_Ioi ((Set.Ioi a₀).indicator F) (p := -1) (by norm_num)
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ha₀.le)] at hcomp_inv
  have hcongr_fun :
      ∫ z in Set.Ioi (0 : ℝ), (|(-1 : ℝ)| * z ^ (-1 - 1 : ℝ)) •
          ((Set.Ioi a₀).indicator F (z ^ (-1 : ℝ))) =
      ∫ z in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) a₀⁻¹).indicator
          (fun z ↦ z ^ (((p : ℝ) - 1) / 2) * Real.exp (-c * z)) z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : 0 < z := mem_Ioi.mp hz
    have hmem : z ^ (-1 : ℝ) ∈ Set.Ioi a₀ ↔ z ∈ Set.Ioo (0 : ℝ) a₀⁻¹ := by
      rw [mem_Ioi, Real.rpow_neg_one, mem_Ioo, lt_inv_comm₀ ha₀ hz0]
      exact ⟨fun h ↦ ⟨hz0, h⟩, fun h ↦ h.2⟩
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul, indicator_apply, hmem]
    split_ifs with h
    · dsimp [F]
      rw [Real.rpow_neg_one, Real.inv_rpow hz0.le, Real.rpow_neg hz0.le, inv_inv, div_inv_eq_mul,
        neg_mul, ← mul_assoc, ← Real.rpow_add hz0]
      congr 2; ring
    · ring
  rw [hmul, intervalIntegral.integral_of_le (inv_nonneg.mpr ha₀.le),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← Set.inter_eq_right.mpr (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) a₀⁻¹ ⊆ Set.Ioi 0),
    ← setIntegral_indicator measurableSet_Ioo, ← hcongr_fun, hcomp_inv]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [F, c]; congr 2; ring

private lemma tendsto_one_sub_div_rpow_exp {b y : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2)) atTop
      (𝓝 (Real.exp (-((1 - b) / (2 * b * y))))) := by
  set u : ℕ → ℝ := fun n ↦ (1 - b) / (1 + (n : ℝ) * y * b)
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop 1
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hy).atTop_mul_const hb₀))
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) (0 : ℝ) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp
        (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ))
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hu_ne : ∀ᶠ n : ℕ in atTop, u n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    exact (div_pos (by linarith) (by positivity)).ne'
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (1 - u n) / u n) atTop (𝓝 (-1)) :=
    hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hu0, hu_ne⟩)
  have hcoef : Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / 2) * u n) atTop
      (𝓝 ((1 - b) / (2 * b * y))) := by
    have hrew : (fun n : ℕ ↦ (((n : ℝ) - 1) / 2) * u n) =ᶠ[atTop]
        (fun n : ℕ ↦ ((1 - (n : ℝ)⁻¹) / 2) * ((1 - b) / ((n : ℝ)⁻¹ + y * b))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [u]; field_simp [hn_pos.ne']
    have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0).div_const 2
    have h2 : Tendsto (fun n : ℕ ↦ (1 - b) / ((n : ℝ)⁻¹ + y * b)) atTop
        (𝓝 ((1 - b) / (y * b))) :=
      tendsto_const_nhds.div (by simpa using hinv0.add (tendsto_const_nhds (x := y * b)))
        (mul_pos hy hb₀).ne'
    have hmul := h1.mul h2
    rw [show (1 / 2 : ℝ) * ((1 - b) / (y * b)) = (1 - b) / (2 * b * y) by ring] at hmul
    exact hmul.congr' hrew.symm
  have harg : Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / 2) * Real.log (1 - u n)) atTop
      (𝓝 (-((1 - b) / (2 * b * y)))) := by
    have heq : (fun n : ℕ ↦ (((n : ℝ) - 1) / 2) * Real.log (1 - u n)) =ᶠ[atTop]
        (fun n : ℕ ↦ ((((n : ℝ) - 1) / 2) * u n) * (Real.log (1 - u n) / u n)) := by
      filter_upwards [hu_ne] with n hne; field_simp [hne]
    have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / 2 * u n) * (Real.log (1 - u n) / u n))
        atTop (𝓝 (-((1 - b) / (2 * b * y)))) := by simpa [mul_neg_one] using hcoef.mul hlog_div
    exact hlim.congr' heq.symm
  have heq_rpow : (fun n : ℕ ↦ (1 - u n) ^ (((n : ℝ) - 1) / 2)) =ᶠ[atTop]
      (fun n : ℕ ↦ Real.exp ((((n : ℝ) - 1) / 2) * Real.log (1 - u n))) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have h1u : 0 < 1 - u n := by
      have : u n ≤ 1 - b :=
        div_le_self (by linarith) (by linarith [show 0 ≤ (n : ℝ) * y * b by positivity])
      linarith
    rw [Real.rpow_def_of_pos h1u, mul_comm]
  exact ((Real.continuous_exp.tendsto _).comp harg).congr' heq_rpow.symm

/-- Lemma 2(ii) (`\label{LBnLarge}`): for fixed `p : ℕ` and fixed `b ∈ (0, 1)`,
`bayesFactorBayarri n p b / bayarriApproxFormula n p b → 1` as `n → ∞`. -/
theorem tendsto_bayesFactorBayarri_div_bayarriApproxFormula (p : ℕ) {b : ℝ}
    (hb₀ : 0 < b) (hb₁ : b < 1) :
    Tendsto (fun n ↦ bayesFactorBayarri n p b / bayarriApproxFormula n p b) atTop (𝓝 1) := by
  set a₀ : ℝ := 1 / ((p : ℝ) + 1)
  have ha₀ : 0 < a₀ := by positivity
  have ha2 : 0 < a₀ / 2 := by positivity
  set c : ℝ := (1 - b) / (2 * b)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have hp_lt : -(((p : ℝ) + 3) / 2) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  set G : ℕ → ℝ → ℝ := fun n y ↦ (y + (n : ℝ)⁻¹) ^ (-(((p : ℝ) + 3) / 2)) *
    (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2)
  set G₀ : ℝ → ℝ := fun y ↦ y ^ (-(((p : ℝ) + 3) / 2)) * Real.exp (-(c / y))
  set a_seq : ℕ → ℝ := fun n ↦ (1 - (p : ℝ) / (n : ℝ)) / ((p : ℝ) + 1)
  set F_seq : ℕ → ℝ → ℝ := fun n y ↦ (Set.Ioi (a_seq n)).indicator (G n) y
  set F_lim : ℝ → ℝ := fun y ↦ (Set.Ioi a₀).indicator G₀ y
  set μ : Measure ℝ := volume.restrict (Set.Ioi (a₀ / 2))
  set N₀ : ℕ := 2 * p + 1
  have hbound_int : Integrable (fun y : ℝ ↦ y ^ (-(((p : ℝ) + 3) / 2))) μ :=
    integrableOn_Ioi_rpow_of_lt hp_lt ha2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F_seq (k + N₀)) μ := fun k ↦
    (Measurable.stronglyMeasurable (Measurable.indicator (Measurable.mul
      ((measurable_id.add measurable_const).pow_const _) ((measurable_const.sub
      (measurable_const.div (measurable_const.add ((measurable_const.mul measurable_id).mul
      measurable_const)))).pow_const _)) measurableSet_Ioi)).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ y ∂μ, ‖F_seq (k + N₀) y‖ ≤ y ^ (-(((p : ℝ) + 3) / 2)) := fun k ↦ by
    set n := k + N₀
    have hn1 : 1 ≤ n := by dsimp [n, N₀]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := lt_trans ha2 (mem_Ioi.mp hy)
    rw [Real.norm_eq_abs]; dsimp [F_seq, G]
    by_cases hmem : y ∈ Set.Ioi (a_seq n)
    · rw [Set.indicator_of_mem hmem]
      have h1_pos : 0 < y + (n : ℝ)⁻¹ := by positivity
      have hy_le : y ≤ y + (n : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hn_pos.le]
      have hpow1 := Real.rpow_le_rpow_of_nonpos hy_pos hy_le
        (neg_nonpos.mpr (by positivity) : -(((p : ℝ) + 3) / 2) ≤ 0)
      have hdiv_nn : 0 ≤ (1 - b) / (1 + (n : ℝ) * y * b) := by positivity
      have hdiv_le : (1 - b) / (1 + (n : ℝ) * y * b) ≤ 1 - b :=
        div_le_self (by linarith) (by linarith [show 0 ≤ (n : ℝ) * y * b by positivity])
      have hbase_nn : 0 ≤ 1 - (1 - b) / (1 + (n : ℝ) * y * b) := by linarith
      have hpow2 : (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2) ≤ 1 :=
        Real.rpow_le_one hbase_nn (by linarith)
          (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1])
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1_pos.le _) (Real.rpow_nonneg hbase_nn _))]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg h1_pos.le _) hpow2).trans hpow1
    · rw [Set.indicator_of_notMem hmem, abs_zero]; exact Real.rpow_nonneg hy_pos.le _
  have ha_tend : Tendsto a_seq atTop (𝓝 a₀) := by
    simpa [a_seq, a₀] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div_const ((p : ℝ) + 1)
  have hF_lim : ∀ᵐ y ∂μ, Tendsto (fun k ↦ F_seq (k + N₀) y) atTop (𝓝 (F_lim y)) := by
    have hne : ∀ᵐ y ∂μ, y ≠ a₀ := by
      rw [ae_iff, ← nonpos_iff_eq_zero]
      exact (measure_mono (fun x hx ↦ by simpa using hx : {y | ¬y ≠ a₀} ⊆ {a₀})).trans
        ((Measure.restrict_apply_le _ _).trans (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with y hy hy_ne
    have hy_pos : 0 < y := lt_trans ha2 (mem_Ioi.mp hy)
    refine (tendsto_add_atTop_iff_nat (f := fun n ↦ F_seq n y) N₀).mpr ?_
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · rw [show F_lim y = 0 by dsimp [F_lim]; rw [indicator_of_notMem (notMem_Ioi.mpr hlt.le)]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tend.eventually (Ioi_mem_nhds hlt)] with n hn
      dsimp [F_seq]; rw [indicator_of_notMem (notMem_Ioi.mpr hn.le)]
    · rw [show F_lim y = G₀ y by dsimp [F_lim]; rw [indicator_of_mem hgt]]
      have hsum : Tendsto (fun n : ℕ ↦ y + (n : ℝ)⁻¹) atTop (𝓝 y) := by
        simpa using (tendsto_const_nhds (x := y)).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hpow_lim := hsum.rpow_const (p := -(((p : ℝ) + 3) / 2)) (Or.inl hy_pos.ne')
      have hexp_lim : Tendsto
          (fun n : ℕ ↦ (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2)) atTop
          (𝓝 (Real.exp (-(c / y)))) := by
        simpa [c, show (1 - b) / (2 * b * y) = (1 - b) / (2 * b) / y by ring] using
          tendsto_one_sub_div_rpow_exp hb₀ hb₁ hy_pos
      refine (hpow_lim.mul hexp_lim).congr' ?_
      filter_upwards [ha_tend.eventually (Iio_mem_nhds hgt)] with n hn
      dsimp [F_seq, G]; rw [indicator_of_mem hn]
  have hJ_lim : Tendsto (fun n : ℕ ↦ ∫ y in Set.Ioi (a_seq n), G n y) atTop
      (𝓝 (∫ y in Set.Ioi a₀, G₀ y)) := by
    have hL : ∫ y, F_lim y ∂μ = ∫ y in Set.Ioi a₀, G₀ y := by
      dsimp [μ, F_lim]
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by linarith))]
    have hS : ∀ᶠ n : ℕ in atTop, ∫ y, F_seq n y ∂μ = ∫ y in Set.Ioi (a_seq n), G n y := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by dsimp [N₀] at hn; omega)
      have hpn : (p : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]; linarith [(by exact_mod_cast hn : (2 * (p : ℝ) + 1) ≤ (n : ℝ))]
      have ha_le : a₀ / 2 ≤ a_seq n := by
        dsimp [a₀, a_seq]; rw [div_right_comm]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      dsimp [μ, F_seq]
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ha_le)]
    rw [← hL]
    exact ((tendsto_add_atTop_iff_nat N₀).mp (tendsto_integral_of_dominated_convergence _
      hF_meas hbound_int hF_bound hF_lim)).congr' hS
  have hrewrite_bay : (fun n : ℕ ↦ bayesFactorBayarri n p b / bayarriApproxFormula n p b) =ᶠ[atTop]
      (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) *
        ((∫ y in Set.Ioi (a_seq n), G n y) / (∫ y in Set.Ioi a₀, G₀ y))) := by
    filter_upwards [eventually_ge_atTop (max 1 p)] with n hn
    have hpn : p ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (by have := le_trans (le_max_left 1 p) hn; omega)
    have hscale := integral_comp_mul_left_Ioi
      (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ)) (a_seq n) hn_pos
    rw [show (n : ℝ) * a_seq n = (1 + (n : ℝ)) / ((p : ℝ) + 1) - 1 by
      dsimp [a_seq]; field_simp [hn_pos.ne']; ring, smul_eq_mul] at hscale
    have hcongr_int :
        ∫ y in Set.Ioi (a_seq n),
          gPriorKernel n p b ((n : ℝ) * y) * (1 + (n : ℝ) * y) ^ (-3 / 2 : ℝ) =
        (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * b ^ (-(((n : ℝ) - 1) / 2)) *
          ∫ y in Set.Ioi (a_seq n), G n y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy_nn : 0 ≤ a_seq n := by
        dsimp [a_seq]
        exact div_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hpn)))
          (by positivity)
      have hny_pos : 0 < (n : ℝ) * y := mul_pos hn_pos (lt_of_le_of_lt hy_nn (mem_Ioi.mp hy))
      have h1ny_pos : 0 < 1 + (n : ℝ) * y := by linarith
      have hy_inv_nn : 0 ≤ y + (n : ℝ)⁻¹ :=
        add_nonneg (hy_nn.trans (mem_Ioi.mp hy).le) (by positivity)
      have hp_comb : (1 + (n : ℝ) * y) ^ (-((p : ℝ) / 2)) * (1 + (n : ℝ) * y) ^ (-3 / 2 : ℝ) =
          (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * (y + (n : ℝ)⁻¹) ^ (-(((p : ℝ) + 3) / 2)) := by
        rw [← Real.rpow_add h1ny_pos,
          show 1 + (n : ℝ) * y = (n : ℝ) * (y + (n : ℝ)⁻¹) by field_simp [hn_pos.ne']; ring,
          Real.mul_rpow hn_pos.le hy_inv_nn]
        congr 1 <;> congr 1 <;> ring
      rw [gPriorKernel_eq_factor_b hb₀ hny_pos.le]
      dsimp [G]
      calc b ^ (-(((n : ℝ) - 1) / 2)) * (1 + (n : ℝ) * y) ^ (-((p : ℝ) / 2)) *
              (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2) *
              (1 + (n : ℝ) * y) ^ (-3 / 2 : ℝ)
          = b ^ (-(((n : ℝ) - 1) / 2)) *
              ((1 + (n : ℝ) * y) ^ (-((p : ℝ) / 2)) * (1 + (n : ℝ) * y) ^ (-3 / 2 : ℝ)) *
              (1 - (1 - b) / (1 + (n : ℝ) * y * b)) ^ (((n : ℝ) - 1) / 2) := by ring
        _ = _ := by rw [hp_comb]; ring
    have hint_eq : ∫ g in Set.Ioi ((1 + (n : ℝ)) / (1 + (p : ℝ)) - 1),
          gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) =
        (n : ℝ) * ((n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * b ^ (-(((n : ℝ) - 1) / 2)) *
          ∫ y in Set.Ioi (a_seq n), G n y) := by
      rw [show 1 + (p : ℝ) = (p : ℝ) + 1 by ring, ← hcongr_int, hscale]; field_simp [hn_pos.ne']
    have h1n : ((1 + (n : ℝ)) / (1 + (p : ℝ))) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ (1 / 2 : ℝ) * (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        show 1 + (n : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) by field_simp [hn_pos.ne']; ring,
        Real.mul_rpow hn_pos.le (by positivity), show 1 + (p : ℝ) = (p : ℝ) + 1 by ring]
    have hnpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) =
        (n : ℝ) ^ (-((p : ℝ) / 2)) := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    set P := (1 / 2 : ℝ) * ((n : ℝ) ^ (-((p : ℝ) / 2)) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) *
      b ^ (-(((n : ℝ) - 1) / 2))
    have hP_ne : P ≠ 0 := by dsimp [P]; positivity
    set I_n : ℝ := ∫ y in Set.Ioi (a_seq n), G n y
    have hbay_eq : bayesFactorBayarri n p b = (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) * P * I_n := by
      rw [bayesFactorBayarri_def, hint_eq, h1n]
      calc 1 / 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) /
              ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ((n : ℝ) * ((n : ℝ) ^ (-(((p : ℝ) + 3) / 2)) * b ^ (-(((n : ℝ) - 1) / 2)) * I_n))
          = 1 / 2 * ((1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) *
              ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(((p : ℝ) + 3) / 2))) /
              ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) * b ^ (-(((n : ℝ) - 1) / 2)) * I_n := by ring
        _ = (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) * P * I_n := by rw [hnpow]; dsimp [P]; ring
    have happ_eq : bayarriApproxFormula n p b = P * ∫ y in Set.Ioi a₀, G₀ y := by
      rw [bayarriApproxFormula_def, mul_assoc (_ * _ * _),
        lowerIncompleteGamma_bayarri_eq p hb₀ hb₁]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp [G₀, c]; congr 2; ring
    rw [hbay_eq, happ_eq, mul_assoc ((1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ)), mul_div_assoc,
      mul_div_mul_left _ _ hP_ne]
  have hlim_pos : 0 < ∫ y in Set.Ioi a₀, G₀ y := by
    have hint : IntegrableOn G₀ (Set.Ioi a₀) := by
      refine (integrableOn_Ioi_rpow_of_lt hp_lt ha₀).mono'
        ((Measurable.stronglyMeasurable (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := lt_trans ha₀ (mem_Ioi.mp hy)
      dsimp [G₀]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (Real.rpow_nonneg (lt_trans ha₀ (mem_Ioi.mp hy)).le _) (Real.exp_pos _).le
    · rw [Set.inter_eq_right.mpr fun y hy ↦ (mul_pos (Real.rpow_pos_of_pos (lt_trans ha₀ hy) _)
        (Real.exp_pos _)).ne', Real.volume_Ioi]
      simp
  have h1n_lim : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).rpow_const
      (p := 1 / 2) (Or.inl (by norm_num))
  refine Tendsto.congr' hrewrite_bay.symm ?_
  simpa [div_self hlim_pos.ne'] using h1n_lim.mul (hJ_lim.div_const (∫ y in Set.Ioi a₀, G₀ y))

end Lemma2

end Papers.arxiv_2505_11705

end
