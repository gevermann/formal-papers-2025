module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf and Humberto Rafeiro,
   "Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11494.CentralMorrey

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weight Classes $\Phi_{r, q}$, $\Phi_{r, q}^{\mathrm{sm}}$, Function Membership, and Dilations

Over a nonarchimedean local field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$ and
power weight $\omega_\alpha(x) = \lvert x \rvert_K^\alpha$ ($\alpha > 0$), a positive weight
$\phi : \mathbb{Z} \to (0, \infty)$ belongs to the class $\Phi_{r, q}$
(`Papers.arxiv_2506_11494.IsMorreyWeightClass`) if there exists $C > 0$ such that
$\phi(k) \le C$ for $k \ge 0$ and $\phi(k) \le C q^{-k/r}$ for $k < 0$.

For $\phi \in \Phi_{r, q}$, every fractional valuation ball indicator $\chi_{B^\eta}$ satisfies
$$\lVert \chi_{B^\eta} \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \left(\frac{\omega_\alpha(B^\eta)}{\mu_K(B^\eta)}\right)^{1/r} \max\{1, q^{-\eta/r}\},$$
every bounded compactly supported measurable function lies in $M_{r,\phi}(\omega_\alpha)$, and the
Japanese-bracket decay weight $\langle y \rangle^{-N} = \max\{1, \lvert y \rvert_K\}^{-N}$ belongs
to $M_{r,\phi}(\omega_\alpha)$ whenever $N > (\alpha + 1) / r$. When $\phi$ is additionally
submultiplicative ($\phi \in \Phi_{r, q}^{\mathrm{sm}}$,
`Papers.arxiv_2506_11494.IsSubmultiplicativeMorreyWeight`), the dilation operator
$(\mathcal{D}_\tau f)(x) = f(\tau x)$ ($\tau \in K^\times$) satisfies quantitative operator norm
bounds on $M_{r,\phi}(\omega_\alpha)$ in the regimes $0 < \lvert \tau \rvert_K < 1$ and
$1 \le \lvert \tau \rvert_K$.

## Main declarations

* `Papers.arxiv_2506_11494.IsMorreyWeightClass`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_indicator_valuationBall_le`,
  `Papers.arxiv_2506_11494.memCentralMorrey_indicator_valuationBall`,
  `Papers.arxiv_2506_11494.exists_centralMorreyNorm_indicator_valuationBall_le`,
  `Papers.arxiv_2506_11494.memCentralMorrey_of_hasCompactSupport`,
  `Papers.arxiv_2506_11494.memCentralMorrey_of_continuous_hasCompactSupport`,
  `Papers.arxiv_2506_11494.japaneseBracket`,
  `Papers.arxiv_2506_11494.memCentralMorrey_japaneseBracket_rpow`: weight class $\Phi_{r,q}$,
  ball-indicator norm estimate, compactly supported and $C_c(K)$ inclusions, and
  $\langle y \rangle^{-N}$ membership.
* `Papers.arxiv_2506_11494.dilationOp`,
  `Papers.arxiv_2506_11494.IsSubmultiplicativeMorreyWeight`,
  `Papers.arxiv_2506_11494.centralMorreyWeight_add`,
  `Papers.arxiv_2506_11494.isSubmultiplicativeMorreyWeight_centralMorreyWeight`,
  `Papers.arxiv_2506_11494.dilationOp_eCentralMorreyNorm_le_of_lt_one`,
  `Papers.arxiv_2506_11494.dilationOp_eCentralMorreyNorm_le_of_one_le`,
  `Papers.arxiv_2506_11494.dilationOp_centralMorreyNorm_le_of_lt_one`,
  `Papers.arxiv_2506_11494.dilationOp_centralMorreyNorm_le_of_one_le`,
  `Papers.arxiv_2506_11494.exists_dilationOp_centralMorreyNorm_le`: dilation operator
  $\mathcal{D}_\tau$, submultiplicative weight class $\Phi_{r,q}^{\mathrm{sm}}$, classical weight
  membership, and quantitative dilation norm estimates.

## Source correspondence

* `Central_Morrey_spaces_with_power_weights.tex`
  (`arXiv:2506.11494v1`):
  - Section 3 (`\label{sec:3}`, `\label{Condition1}`, `\label{Condition2}`, `\label{char_norm}`):
    weight class $\Phi_{r,q}$, norm bound for $\chi_{B^\eta}$, Remark on $C_c(K)$, and Corollary
    on $\langle y \rangle^{-N}$.
  - Subsection 3.1 (`\label{submultiplicative}`, `\label{Dilation}`, `\label{111}`, `\label{222}`):
    dilation operator $\mathcal{D}_\tau$, submultiplicative class $\Phi_{r,q}^{\mathrm{sm}}$, and
    dilation norm estimates on $M_{r,\phi}(\omega_\alpha)$.
-/

public section

open Filter Function MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

namespace Papers.arxiv_2506_11494

open scoped Papers.arxiv_2506_11494

/-! ### 1. Weight Class $\Phi_{r, q}$, Ball Indicators, $C_c(K)$, and $\langle y \rangle^{-N}$ -/

section WeightClassAndExamples

/-- The weight class $\Phi_{r, q}$ of functions $\phi : \mathbb{Z} \to (0, \infty)$ for which
there exists $C > 0$ such that $\phi(k) \le C$ for $k \ge 0$ and $\phi(k) \le C q^{-k/r}$ for
$k < 0$. -/
@[expose] def IsMorreyWeightClass (r : ℝ) (q : ℕ) (φ : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, 0 < φ k) ∧ ∃ C > 0,
    (∀ k : ℤ, 0 ≤ k → φ k ≤ C) ∧ (∀ k : ℤ, k < 0 → φ k ≤ C * (q : ℝ) ^ (-(k : ℝ) / r))

/-- Defining formula for `IsMorreyWeightClass`. -/
theorem isMorreyWeightClass_def (r : ℝ) (q : ℕ) (φ : ℤ → ℝ) :
    IsMorreyWeightClass r q φ = ((∀ k : ℤ, 0 < φ k) ∧ ∃ C > 0,
      (∀ k : ℤ, 0 ≤ k → φ k ≤ C) ∧ (∀ k : ℤ, k < 0 → φ k ≤ C * (q : ℝ) ^ (-(k : ℝ) / r))) :=
  rfl

@[simp, grind =] theorem isMorreyWeightClass_iff {r : ℝ} {q : ℕ} {φ : ℤ → ℝ} :
    IsMorreyWeightClass r q φ ↔ (∀ k : ℤ, 0 < φ k) ∧ ∃ C > 0,
      (∀ k : ℤ, 0 ≤ k → φ k ≤ C) ∧ (∀ k : ℤ, k < 0 → φ k ≤ C * (q : ℝ) ^ (-(k : ℝ) / r)) :=
  Iff.rfl

/-- Every function $\phi \in \Phi_{r, q}$ is strictly positive on $\mathbb{Z}$. -/
theorem IsMorreyWeightClass.pos {r : ℝ} {q : ℕ} {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r q φ)
    (k : ℤ) : 0 < φ k := hφ.1 k

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma weightMeasureReal_valuationBall_mono {α : ℝ} (hα : 0 < α) {m n : ℤ} (hmn : m ≤ n) :
    weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K n) ≤
      weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m) := by
  rw [weightMeasureReal_def, weightMeasureReal_def]
  exact setIntegral_mono_set (integrableOn_valuationBall_powerWeight hα m)
    (ae_of_all _ (powerWeight_nonneg α))
    (Filter.Eventually.of_forall (valuationBall_antitone hmn))

private lemma div_localAddHaar_valuationBall_powerWeight_mono {α : ℝ} (hα : 0 < α) {m n : ℤ}
    (hmn : m ≤ n) :
    weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K n) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K n) ≤
      weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K m) := by
  rw [weightMeasureReal_def, weightMeasureReal_def,
    div_localAddHaar_valuationBall_powerWeight hα n,
    div_localAddHaar_valuationBall_powerWeight hα m]
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real
  have hq0 : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_residueCard_real
  have hden : 0 < (Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
  have hpref : 0 ≤ ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ α /
      ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (Real.rpow_nonneg hq0.le _)) hden.le
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) hpref
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  nlinarith

/-- Quantitative Morrey `eCentralMorreyNorm` bound for characteristic functions of fractional
valuation balls $\chi_{B^\eta}$ ($\eta \in \mathbb{Z}$) under growth bounds with constant $C > 0$:
$$\lVert \chi_{B^\eta} \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \left(\frac{\omega_\alpha(B^\eta)}{\mu_K(B^\eta)}\right)^{1/r} \max\{1, q^{-\eta/r}\}.$$ -/
theorem eCentralMorreyNorm_indicator_valuationBall_le {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C : ℝ} (hC : 0 < C)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r)) (η : ℤ) :
    eCentralMorreyNorm K r φ α ((TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))) ≤
      ENNReal.ofReal (C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r) *
        max 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(η : ℝ) / r))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq0 : 0 < q := zero_lt_residueCard_real
  set B_η : ℝ := (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
      (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r)
  have hω_pos : 0 < weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) := by
    rw [weightMeasureReal_valuationBall_powerWeight hα η]
    have hq1 : 1 < q := one_lt_residueCard_real
    have hden : 0 < q ^ (α + 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
    exact div_pos (mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 _)) hden
  have hB_η_nn : 0 ≤ B_η := Real.rpow_nonneg (div_nonneg hω_pos.le
    (localAddHaar_real_valuationBall_pos η).le) _
  have hB_η_mul : B_η * q ^ (-(η : ℝ) / r) =
      (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η)) ^ (1 / r) := by
    have hball_eq : (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η) =
        q ^ (-(η : ℝ)) := by
      rw [localAddHaar_real_valuationBall, ← Real.rpow_intCast, Int.cast_neg]
    have hpow_eq : q ^ (-(η : ℝ) / r) =
        ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r) := by
      rw [hball_eq, ← Real.rpow_mul hq0.le, mul_one_div]
    rw [hpow_eq, ← Real.mul_rpow (div_nonneg hω_pos.le (localAddHaar_real_valuationBall_pos η).le)
      (localAddHaar_real_valuationBall_pos η).le,
      div_mul_cancel₀ _ (localAddHaar_real_valuationBall_pos η).ne']
  have hω_nn (m : ℤ) :
      0 ≤ weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m) := by
    rw [weightMeasureReal_def]
    exact integral_nonneg fun y ↦ powerWeight_nonneg α y
  have hint : ∀ k : ℤ, IntegrableOn
      (fun y ↦ |(TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ)) y| ^ r *
        powerWeight K α y) (TauCeti.valuationBall K k) (TauCeti.localAddHaar K) := by
    intro k
    refine ((integrableOn_valuationBall_powerWeight hα k).indicator
      (measurableSet_valuationBall η)).congr_fun_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ TauCeti.valuationBall K η <;> simp [hy, Real.zero_rpow hr0.ne']
  refine eCentralMorreyNorm_le_of_forall hr0 hφ_pos hint fun k ↦ ?_
  have hint_eq : ∫ y in TauCeti.valuationBall K k,
        |(TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ)) y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K) =
      weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K (max η k)) := by
    have hcongr : (fun y ↦ |(TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ)) y| ^ r *
          powerWeight K α y) =
        (TauCeti.valuationBall K η).indicator (powerWeight K α) := by
      ext y; by_cases hy : y ∈ TauCeti.valuationBall K η <;> simp [hy, Real.zero_rpow hr0.ne']
    rw [hcongr, integral_indicator (measurableSet_valuationBall η), Measure.restrict_restrict
      (measurableSet_valuationBall η), inter_comm, valuationBall_inter_valuationBall,
      weightMeasureReal_def, max_comm k η]
  rw [hint_eq]
  rcases le_or_gt 0 k with hk0 | hk0
  · rcases le_or_gt η k with hηk | hkη
    · rw [max_eq_right hηk]
      have h1 : φ k ≤ C := hC₁ k hk0
      have h2 : (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K k) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / r) ≤ B_η :=
        Real.rpow_le_rpow (div_nonneg (hω_nn k) (localAddHaar_real_valuationBall_pos k).le)
          (div_localAddHaar_valuationBall_powerWeight_mono hα hηk) (one_div_nonneg.mpr hr0.le)
      have havg_nn : 0 ≤ (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K k) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / r) :=
        Real.rpow_nonneg (div_nonneg (hω_nn k) (localAddHaar_real_valuationBall_pos k).le) _
      calc φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
              weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K k)) ^ (1 / r)
          ≤ C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K k) /
              (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / r) := by
            rw [inv_mul_eq_div]; exact mul_le_mul_of_nonneg_right h1 havg_nn
        _ ≤ C * B_η := mul_le_mul_of_nonneg_left h2 hC.le
        _ ≤ C * B_η * max 1 (q ^ (-(η : ℝ) / r)) :=
            le_mul_of_one_le_right (mul_nonneg hC.le hB_η_nn) (le_max_left _ _)
    · rw [max_eq_left hkη.le]
      have h1 : φ k ≤ C := hC₁ k hk0
      have hball_le : (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η) ≤
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) := by
        rw [localAddHaar_real_valuationBall, localAddHaar_real_valuationBall]
        exact zpow_le_zpow_right₀ one_lt_residueCard_real.le (by omega)
      have hdiv_le : weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) ≤
          weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η) :=
        div_le_div_of_nonneg_left hω_pos.le (localAddHaar_real_valuationBall_pos η) hball_le
      have havg_nn : 0 ≤ (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / r) :=
        Real.rpow_nonneg (div_nonneg hω_pos.le (localAddHaar_real_valuationBall_pos k).le) _
      calc φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
              weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η)) ^ (1 / r)
          ≤ C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
              (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / r) := by
            rw [inv_mul_eq_div]; exact mul_le_mul_of_nonneg_right h1 havg_nn
        _ ≤ C * B_η := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hω_pos.le (localAddHaar_real_valuationBall_pos k).le)
              hdiv_le (one_div_nonneg.mpr hr0.le)) hC.le
        _ ≤ C * B_η * max 1 (q ^ (-(η : ℝ) / r)) :=
            le_mul_of_one_le_right (mul_nonneg hC.le hB_η_nn) (le_max_left _ _)
  · have hcancel : q ^ (-(k : ℝ) / r) *
        (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) = 1 := by
      have hball_inv : ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ =
          q ^ (k : ℝ) := by
        rw [localAddHaar_real_valuationBall, ← Real.rpow_intCast, ← Real.rpow_neg hq0.le,
          Int.cast_neg, neg_neg]
      rw [hball_inv, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
      have hexp : -(k : ℝ) / r + (k : ℝ) * (1 / r) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hterm_eq (m : ℤ) :
        C * q ^ (-(k : ℝ) / r) *
          (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
            weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m)) ^ (1 / r) =
        C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m)) ^ (1 / r) := by
      rw [Real.mul_rpow (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le) (hω_nn m),
        ← mul_assoc, mul_assoc C, hcancel, mul_one]
    have havg_nn (m : ℤ) : 0 ≤ (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K m)) ^ (1 / r) :=
      Real.rpow_nonneg (mul_nonneg
        (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le) (hω_nn m)) _
    calc φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
            weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K (max η k))) ^ (1 / r)
        ≤ (C * q ^ (-(k : ℝ) / r)) *
            (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
              weightMeasureReal K (powerWeight K α)
                (TauCeti.valuationBall K (max η k))) ^ (1 / r) :=
          mul_le_mul_of_nonneg_right (hC₂ k hk0) (havg_nn (max η k))
      _ = C * (weightMeasureReal K (powerWeight K α)
            (TauCeti.valuationBall K (max η k))) ^ (1 / r) := hterm_eq (max η k)
      _ ≤ C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η)) ^ (1 / r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hω_nn (max η k))
            (weightMeasureReal_valuationBall_mono hα (le_max_left η k))
            (one_div_nonneg.mpr hr0.le)) hC.le
      _ = C * (B_η * q ^ (-(η : ℝ) / r)) := by rw [hB_η_mul]
      _ ≤ C * B_η * max 1 (q ^ (-(η : ℝ) / r)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hB_η_nn) hC.le

/-- Quantitative Morrey norm bound for characteristic functions of fractional valuation balls
$\chi_{B^\eta}$ ($\eta \in \mathbb{Z}$) under growth bounds with constant $C > 0$:
$$\lVert \chi_{B^\eta} \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \left(\frac{\omega_\alpha(B^\eta)}{\mu_K(B^\eta)}\right)^{1/r} \max\{1, q^{-\eta/r}\}.$$ -/
theorem centralMorreyNorm_indicator_valuationBall_le {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C : ℝ} (hC : 0 < C)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r)) (η : ℤ) :
    centralMorreyNorm K r φ α ((TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))) ≤
      C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r) *
        max 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(η : ℝ) / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hle := eCentralMorreyNorm_indicator_valuationBall_le hr hα hφ_pos hC hC₁ hC₂ η
  have hnn : 0 ≤ C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
      (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r) *
      max 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(η : ℝ) / r)) := by
    refine mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg ?_
      (localAddHaar_real_valuationBall_pos η).le) _))
      (zero_le_one.trans (le_max_left _ _))
    rw [weightMeasureReal_def]
    exact integral_nonneg fun y ↦ powerWeight_nonneg α y
  rw [centralMorreyNorm_def]
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle

/-- Every fractional valuation ball indicator $\chi_{B^\eta}$ ($\eta \in \mathbb{Z}$) belongs to
$M_{r,\phi}(\omega_\alpha)$ whenever $\phi \in \Phi_{r, q}$. -/
theorem memCentralMorrey_indicator_valuationBall {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ) (η : ℤ) :
    MemCentralMorrey K r φ α ((TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))) := by
  obtain ⟨hφ_pos, C, hC, hC₁, hC₂⟩ := hφ
  exact ⟨aestronglyMeasurable_const.indicator (measurableSet_valuationBall η),
    (eCentralMorreyNorm_indicator_valuationBall_le hr hα hφ_pos hC hC₁ hC₂ η).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Bundled ball-indicator norm estimate (Lemma 3.1, `\label{char_norm}`): for
$1 \le r < \infty$, $\alpha > 0$, and $\phi \in \Phi_{r, q}$, there exists $C > 0$ such that
every fractional valuation ball indicator $\chi_{B^\eta}$ ($\eta \in \mathbb{Z}$) belongs to
$M_{r,\phi}(\omega_\alpha)$ with
$$\lVert \chi_{B^\eta} \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \left(\frac{\omega_\alpha(B^\eta)}{\mu_K(B^\eta)}\right)^{1/r} \max\{1, q^{-\eta/r}\}.$$
-/
theorem exists_centralMorreyNorm_indicator_valuationBall_le {r : ℝ} (hr : 1 ≤ r) {α : ℝ}
    (hα : 0 < α) {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ) :
    ∃ C > 0, ∀ η : ℤ,
      MemCentralMorrey K r φ α ((TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))) ∧
      centralMorreyNorm K r φ α ((TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))) ≤
        C * (weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
          (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η)) ^ (1 / r) *
          max 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(η : ℝ) / r)) := by
  have ⟨hφ_pos, C, hC, hC₁, hC₂⟩ := hφ
  exact ⟨C, hC, fun η ↦ ⟨memCentralMorrey_indicator_valuationBall hr hα hφ η,
    centralMorreyNorm_indicator_valuationBall_le hr hα hφ_pos hC hC₁ hC₂ η⟩⟩

/-- Every bounded compactly supported measurable function on $K$ belongs to
$M_{r,\phi}(\omega_\alpha)$ when $\phi \in \Phi_{r, q}$ (Remark 3.1 of the source). -/
theorem memCentralMorrey_of_hasCompactSupport {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ) {f : K → ℝ}
    (hf_meas : AEStronglyMeasurable f (TauCeti.localAddHaar K))
    (hf_supp : HasCompactSupport f) {M : ℝ} (hM : ∀ y : K, |f y| ≤ M) :
    MemCentralMorrey K r φ α f := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨η, hη⟩ := exists_subset_valuationBall_of_isCompact hf_supp.isCompact
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hdom : ∀ y : K, |f y| ≤
      |M • (TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ)) y| := by
    intro y
    by_cases hy : y ∈ TauCeti.valuationBall K η
    · simp only [indicator_of_mem hy, smul_eq_mul, mul_one, abs_of_nonneg hM0]
      exact hM y
    · have hy0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun hts ↦ hy (hη hts))
      simp [hy0, hy]
  exact ((memCentralMorrey_indicator_valuationBall hr hα hφ η).smul hr0 M).mono hr0 hf_meas
    (ae_of_all _ hdom)

/-- Every continuous compactly supported function $f \in C_c(K)$ belongs to
$M_{r,\phi}(\omega_\alpha)$ when $1 \le r < \infty$, $\alpha > 0$, and $\phi \in \Phi_{r, q}$
(Remark 3.1 of the source, with no extra boundedness binder). -/
theorem memCentralMorrey_of_continuous_hasCompactSupport {r : ℝ} (hr : 1 ≤ r) {α : ℝ}
    (hα : 0 < α) {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ) {f : K → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemCentralMorrey K r φ α f := by
  obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  exact memCentralMorrey_of_hasCompactSupport hr hα hφ hf_cont.aestronglyMeasurable hf_supp
    fun y ↦ by simpa only [Real.norm_eq_abs] using hM y

variable (K) in
/-- The nonarchimedean Japanese bracket $\langle y \rangle = \max\{1, \lvert y \rvert_K\}$ on $K$.
-/
@[expose] noncomputable def japaneseBracket (y : K) : ℝ :=
  max 1 (TauCeti.normalizedAbsoluteValue K y : ℝ)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Defining formula for `japaneseBracket`. -/
theorem japaneseBracket_def (y : K) :
    japaneseBracket K y = max 1 (TauCeti.normalizedAbsoluteValue K y : ℝ) := rfl

omit [MeasurableSpace K] [BorelSpace K] in
/-- `1 ≤ japaneseBracket K y` for every $y \in K$. -/
theorem one_le_japaneseBracket (y : K) : 1 ≤ japaneseBracket K y :=
  le_max_left _ _

omit [MeasurableSpace K] [BorelSpace K] in
/-- `0 < japaneseBracket K y` for every $y \in K$. -/
theorem zero_lt_japaneseBracket (y : K) : 0 < japaneseBracket K y :=
  zero_lt_one.trans_le (one_le_japaneseBracket y)

omit [MeasurableSpace K] [BorelSpace K] in
/-- `japaneseBracket K` is continuous on $K$. -/
@[fun_prop] theorem continuous_japaneseBracket : Continuous (japaneseBracket K) :=
  continuous_const.max continuous_coe_normalizedAbsoluteValue

/-- `japaneseBracket K` is Borel measurable on $K$. -/
@[fun_prop] theorem measurable_japaneseBracket : Measurable (japaneseBracket K) :=
  continuous_japaneseBracket.measurable

omit [MeasurableSpace K] [BorelSpace K] in
/-- On the unit valuation ball $B^0$, $\langle y \rangle = 1$. -/
theorem japaneseBracket_eq_one_of_mem_valuationBall_zero {y : K}
    (hy : y ∈ TauCeti.valuationBall K 0) : japaneseBracket K y = 1 := by
  have hle : (TauCeti.normalizedAbsoluteValue K y : ℝ) ≤ 1 := by
    simpa using mem_valuationBall_iff_coe_normalizedAbsoluteValue_le.mp hy
  rw [japaneseBracket_def, max_eq_left hle]

omit [MeasurableSpace K] [BorelSpace K] in
/-- On an exterior valuation sphere $S^{-(m + 1)}$ ($m \in \mathbb{N}$),
$\langle y \rangle = q^{m + 1}$. -/
theorem japaneseBracket_eq_of_mem_valuationSphere_neg_succ {m : ℕ} {y : K}
    (hy : y ∈ TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ))) :
    japaneseBracket K y = (Nat.card 𝓀[K] : ℝ) ^ (m + 1 : ℕ) := by
  have heq : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (m + 1 : ℕ) := by
    have h := mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hy
    simpa only [neg_neg, zpow_natCast] using h
  have hge : (1 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (m + 1 : ℕ) :=
    one_le_pow₀ one_lt_residueCard_real.le
  rw [japaneseBracket_def, heq, max_eq_right hge]

/-- Decay membership corollary (Corollary 3.1 of the source): for $1 \le r < \infty$, $\alpha > 0$,
and $\phi \in \Phi_{r, q}$, the function $y \mapsto \langle y \rangle^{-N}$ belongs to
$M_{r,\phi}(\omega_\alpha)$ whenever $N > (\alpha + 1) / r$. -/
theorem memCentralMorrey_japaneseBracket_rpow {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ) {N : ℝ}
    (hN : (α + 1) / r < N) :
    MemCentralMorrey K r φ α (fun y ↦ (japaneseBracket K y) ^ (-N)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq1 : 1 < q := one_lt_residueCard_real
  have hq0 : 0 < q := zero_lt_residueCard_real
  have hmeas : Measurable (fun y : K ↦ (japaneseBracket K y) ^ (-N)) :=
    measurable_japaneseBracket.pow_const (-N)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  let χ : ℤ → K → ℝ := fun η ↦ (TauCeti.valuationBall K η).indicator (fun _ ↦ (1 : ℝ))
  let a : ℕ → ℝ := fun m ↦ q ^ (-((m + 1 : ℝ) * N))
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m ↦ Real.rpow_nonneg hq0.le _
  have hpt : ∀ y : K, ‖(japaneseBracket K y) ^ (-N)‖ₑ ≤
      ‖χ 0 y‖ₑ + ∑' m : ℕ, ENNReal.ofReal (a m) * ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ := by
    intro y
    by_cases hy0 : y ∈ TauCeti.valuationBall K 0
    · have hval : (japaneseBracket K y) ^ (-N) = 1 := by
        rw [japaneseBracket_eq_one_of_mem_valuationBall_zero hy0, Real.one_rpow]
      have hχ0 : χ 0 y = 1 := indicator_of_mem hy0 _
      rw [hval, hχ0, Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one]
      exact le_self_add
    · have hy_compl : y ∈ (TauCeti.valuationBall K 0)ᶜ := hy0
      rw [compl_valuationBall_zero_eq_iUnion_valuationSphere_neg, mem_iUnion] at hy_compl
      obtain ⟨m₀, hym₀⟩ := hy_compl
      have hval : (japaneseBracket K y) ^ (-N) = a m₀ := by
        rw [japaneseBracket_eq_of_mem_valuationSphere_neg_succ hym₀,
          ← Real.rpow_natCast q (m₀ + 1), ← Real.rpow_mul hq0.le]
        dsimp only [a]
        congr 1
        push_cast
        ring
      have hym₀_ball : y ∈ TauCeti.valuationBall K (-((m₀ + 1 : ℕ) : ℤ)) :=
        valuationSphere_subset_valuationBall _ hym₀
      have hχm : χ (-((m₀ + 1 : ℕ) : ℤ)) y = 1 := indicator_of_mem hym₀_ball _
      rw [hval, Real.eNorm_eq_ofReal (ha_nn m₀)]
      have hterm_le : ENNReal.ofReal (a m₀) ≤
          ∑' m : ℕ, ENNReal.ofReal (a m) * ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ := by
        have heq : ENNReal.ofReal (a m₀) =
            ENNReal.ofReal (a m₀) * ‖χ (-((m₀ + 1 : ℕ) : ℤ)) y‖ₑ := by
          rw [hχm, Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, mul_one]
        rw [heq]
        exact le_tsum
          (fun m : ℕ ↦ ENNReal.ofReal (a m) * ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ) m₀
      exact hterm_le.trans le_add_self
  have hnorm_le : eCentralMorreyNorm K r φ α (fun y ↦ (japaneseBracket K y) ^ (-N)) ≤
      eCentralMorreyNorm K r φ α (χ 0) +
        ∑' m : ℕ, ENNReal.ofReal (a m) * eCentralMorreyNorm K r φ α (χ (-((m + 1 : ℕ) : ℤ))) := by
    rw [eCentralMorreyNorm_def]
    refine iSup_le fun k ↦ ?_
    set μ_w : Measure K := (powerWeightMeasure K α).restrict (TauCeti.valuationBall K k)
    have hac : μ_w ≪ TauCeti.localAddHaar K := by
      dsimp only [μ_w]
      rw [powerWeightMeasure_def]
      exact ((withDensity_absolutelyContinuous _ _).restrict _).trans
        Measure.restrict_le_self.absolutelyContinuous
    let g_m : ℕ → K → ℝ≥0∞ := fun m y ↦
      ENNReal.ofReal (a m) * ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ
    have hg_meas : ∀ m : ℕ, AEMeasurable (g_m m) μ_w := fun m ↦
      AEMeasurable.const_mul
        ((aestronglyMeasurable_const.indicator
          (measurableSet_valuationBall _)).eNorm.mono_ac hac) _
    have hχ0_meas : AEMeasurable (fun y : K ↦ ‖χ 0 y‖ₑ) μ_w :=
      ((aestronglyMeasurable_const.indicator
        (measurableSet_valuationBall 0)).eNorm.mono_ac hac)
    have hsum_meas : ∀ M : ℕ, AEMeasurable
        (fun y : K ↦ ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) μ_w := by
      intro M
      have hfin : AEMeasurable (fun y : K ↦ ∑ m ∈ Finset.range M, g_m m y) μ_w := by
        have hsum := Finset.aemeasurable_sum (Finset.range M) fun m _ ↦ hg_meas m
        convert hsum using 1
        ext y
        simp
      exact hχ0_meas.add hfin
    have hpartial : ∀ M : ℕ,
        (∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w) ^ (1 / r) ≤
          (∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
            ∑ m ∈ Finset.range M, ENNReal.ofReal (a m) *
              (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hstep := ENNReal.lintegral_Lp_add_le (hsum_meas M) (hg_meas M) hr
        have htermM : (∫⁻ y, (g_m M y) ^ r ∂μ_w) ^ (1 / r) =
            ENNReal.ofReal (a M) *
              (∫⁻ y, ‖χ (-((M + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
          have hcongr : (fun y ↦ (g_m M y) ^ r) =
              fun y ↦ ENNReal.ofReal (a M) ^ r * ‖χ (-((M + 1 : ℕ) : ℤ)) y‖ₑ ^ r := by
            ext y; dsimp only [g_m]; rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          rw [hcongr, lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        have hlhs_congr : (fun y : K ↦ (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range (M + 1), g_m m y) ^ r) =
            fun y : K ↦
              (((fun z : K ↦ ‖χ 0 z‖ₑ + ∑ m ∈ Finset.range M, g_m m z) + g_m M) y) ^ r := by
          ext y; simp [Finset.sum_range_succ, add_assoc]
        rw [hlhs_congr, Finset.sum_range_succ, ← add_assoc]
        exact hstep.trans (add_le_add ih htermM.le)
    have hmon_sum : ∀ y : K, Monotone fun M : ℕ ↦
        (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r := by
      intro y M₁ M₂ hM
      refine ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) hr0.le
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hM)
    have hlim_sum : (⨆ M : ℕ, fun y : K ↦
          (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r) =
        fun y : K ↦ (‖χ 0 y‖ₑ + ∑' m : ℕ, g_m m y) ^ r := by
      ext y
      simp_rw [iSup_apply]
      have hsup_eq : (⨆ M : ℕ, ∑ m ∈ Finset.range M, g_m m y) = ∑' m : ℕ, g_m m y :=
        ENNReal.tsum_eq_iSup_nat.symm
      have hsup_add : (⨆ M : ℕ, ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) =
          ‖χ 0 y‖ₑ + ∑' m : ℕ, g_m m y := by
        rw [← ENNReal.add_iSup, hsup_eq]
      rw [← hsup_add]
      refine le_antisymm (iSup_le fun M ↦ ENNReal.rpow_le_rpow
          (le_iSup (fun n : ℕ ↦ ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) M) hr0.le) ?_
      have hsub : (⨆ M : ℕ, ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ≤
          (⨆ n : ℕ, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) ^ r) ^ (1 / r) := by
        refine iSup_le fun M ↦ ?_
        calc ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y
              = ((‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r) ^ (1 / r) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
            _ ≤ (⨆ n : ℕ, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) ^ r) ^ (1 / r) :=
                ENNReal.rpow_le_rpow
                  (le_iSup (fun n : ℕ ↦ (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) ^ r) M)
                  (one_div_nonneg.mpr hr0.le)
      calc (⨆ M : ℕ, ‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r
          ≤ ((⨆ n : ℕ, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) ^ r) ^ (1 / r)) ^ r :=
            ENNReal.rpow_le_rpow hsub hr0.le
        _ = ⨆ n : ℕ, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range n, g_m m y) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    have hμw_eq : ∀ (h : K → ℝ≥0∞),
        AEMeasurable h ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)) →
        ∫⁻ y in TauCeti.valuationBall K k,
          h y * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
        ∫⁻ y, h y ∂μ_w := by
      intro h hh
      dsimp only [μ_w]
      rw [powerWeightMeasure_def, restrict_withDensity (measurableSet_valuationBall k),
        lintegral_withDensity_eq_lintegral_mul₀
          (μ := (TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k))
          ((measurable_powerWeight α).ennreal_ofReal.aemeasurable.restrict) hh]
      congr 1
      ext y
      simp only [Pi.mul_apply, mul_comm]
    have havg_le : eBallWeightedAvg K r α (fun y ↦ (japaneseBracket K y) ^ (-N)) k ≤
        eBallWeightedAvg K r α (χ 0) k +
          ∑' m : ℕ, ENNReal.ofReal (a m) *
            eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) k := by
      have hfull : (∫⁻ y, (‖χ 0 y‖ₑ + ∑' m : ℕ, g_m m y) ^ r ∂μ_w) ^ (1 / r) ≤
          (∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
            ∑' m : ℕ, ENNReal.ofReal (a m) *
              (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
        have hlint_iSup :
            lintegral μ_w (⨆ M : ℕ, fun y : K ↦ (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r) =
              ⨆ M : ℕ, ∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w := by
          change ∫⁻ y, (⨆ M : ℕ, fun y' : K ↦
            (‖χ 0 y'‖ₑ + ∑ m ∈ Finset.range M, g_m m y') ^ r) y ∂μ_w = _
          simp_rw [iSup_apply]
          exact lintegral_iSup' (fun M ↦ (hsum_meas M).pow_const r)
            (Filter.Eventually.of_forall hmon_sum)
        rw [← hlim_sum, hlint_iSup]
        have hsup_rpow : (⨆ M : ℕ, ∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w) ≤
            ((∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
              ∑' m : ℕ, ENNReal.ofReal (a m) *
                (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) ^ r := by
          refine iSup_le fun M ↦ ?_
          calc ∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w
              = ((∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w) ^ (1 / r)) ^ r := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
            _ ≤ ((∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
                  ∑ m ∈ Finset.range M, ENNReal.ofReal (a m) *
                    (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) ^ r :=
                ENNReal.rpow_le_rpow (hpartial M) hr0.le
            _ ≤ ((∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
                  ∑' m : ℕ, ENNReal.ofReal (a m) *
                    (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) ^ r :=
                ENNReal.rpow_le_rpow (add_le_add le_rfl (sum_le_tsum (Finset.range M))) hr0.le
        calc (⨆ M : ℕ, ∫⁻ y, (‖χ 0 y‖ₑ + ∑ m ∈ Finset.range M, g_m m y) ^ r ∂μ_w) ^ (1 / r)
            ≤ (((∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
                ∑' m : ℕ, ENNReal.ofReal (a m) *
                  (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) ^ r) ^ (1 / r) :=
              ENNReal.rpow_le_rpow hsup_rpow (one_div_nonneg.mpr hr0.le)
          _ = (∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
                ∑' m : ℕ, ENNReal.ofReal (a m) *
                  (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      have hf_meas : AEMeasurable (fun y ↦ ‖(japaneseBracket K y) ^ (-N)‖ₑ ^ r)
          ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)) :=
        (hmeas.aemeasurable.eNorm.pow_const r).restrict
      have hχ_meas : ∀ η : ℤ, AEMeasurable (fun y ↦ ‖χ η y‖ₑ ^ r)
          ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)) := fun η ↦
        ((measurable_const.indicator (measurableSet_valuationBall η)).aemeasurable.eNorm.pow_const
          r).restrict
      rw [eBallWeightedAvg_def, eBallWeightedAvg_def,
        hμw_eq _ hf_meas, hμw_eq _ (hχ_meas 0),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)]
      have hfactor : ∀ m : ℕ,
          (TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ ^ (1 / r) *
            (ENNReal.ofReal (a m) *
              (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) =
          ENNReal.ofReal (a m) * eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) k := by
        intro m
        rw [eBallWeightedAvg_def, hμw_eq _ (hχ_meas _),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), mul_left_comm]
      calc ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
              (∫⁻ y, ‖(japaneseBracket K y) ^ (-N)‖ₑ ^ r ∂μ_w) ^ (1 / r)
          ≤ ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
              (∫⁻ y, (‖χ 0 y‖ₑ + ∑' m : ℕ, g_m m y) ^ r ∂μ_w) ^ (1 / r) :=
            mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
              (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hpt y) hr0.le)
              (one_div_nonneg.mpr hr0.le)) (by positivity)
        _ ≤ ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
              ((∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
                ∑' m : ℕ, ENNReal.ofReal (a m) *
                  (∫⁻ y, ‖χ (-((m + 1 : ℕ) : ℤ)) y‖ₑ ^ r ∂μ_w) ^ (1 / r)) :=
            mul_le_mul_of_nonneg_left hfull (by positivity)
        _ = ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
              (∫⁻ y, ‖χ 0 y‖ₑ ^ r ∂μ_w) ^ (1 / r) +
              ∑' m : ℕ, ENNReal.ofReal (a m) *
                eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) k := by
            rw [mul_add, ← ENNReal.tsum_mul_left]
            congr 1
            exact tsum_congr hfactor
    calc ENNReal.ofReal (φ k) *
            eBallWeightedAvg K r α (fun y ↦ (japaneseBracket K y) ^ (-N)) k
        ≤ ENNReal.ofReal (φ k) * (eBallWeightedAvg K r α (χ 0) k +
            ∑' m : ℕ, ENNReal.ofReal (a m) *
              eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) k) :=
          mul_le_mul_of_nonneg_left havg_le (by positivity)
      _ = ENNReal.ofReal (φ k) * eBallWeightedAvg K r α (χ 0) k +
            ∑' m : ℕ, ENNReal.ofReal (a m) *
              (ENNReal.ofReal (φ k) * eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) k) := by
          rw [mul_add, ← ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun m ↦ by rw [mul_left_comm]
      _ ≤ eCentralMorreyNorm K r φ α (χ 0) +
            ∑' m : ℕ, ENNReal.ofReal (a m) *
              eCentralMorreyNorm K r φ α (χ (-((m + 1 : ℕ) : ℤ))) :=
          add_le_add
            (le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α (χ 0) j) k)
            (tsum_le_tsum fun m ↦ mul_le_mul_of_nonneg_left
              (le_iSup (fun j : ℤ ↦
                ENNReal.ofReal (φ j) * eBallWeightedAvg K r α (χ (-((m + 1 : ℕ) : ℤ))) j) k)
              (by positivity))
  refine hnorm_le.trans_lt (ENNReal.add_lt_top.mpr
    ⟨(memCentralMorrey_indicator_valuationBall hr hα hφ 0).2, ?_⟩)
  obtain ⟨hφ_pos, C, hC, hC₁, hC₂⟩ := hφ
  set c₀ : ℝ := (q - 1) * q ^ α / (q ^ (α + 1) - 1)
  have hc₀_pos : 0 < c₀ := by
    have hden : 0 < q ^ (α + 1) - 1 := sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
    exact div_pos (mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 _)) hden
  let b : ℕ → ℝ := fun m ↦ C * c₀ ^ (1 / r) * q ^ (-((m + 1 : ℝ) * (N - (α + 1) / r)))
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hc₀_pos.le _)) (Real.rpow_nonneg hq0.le _)
  have hb_sum : Summable b := by
    set u : ℝ := q ^ (-(N - (α + 1) / r))
    have hu0 : 0 ≤ u := Real.rpow_nonneg hq0.le _
    have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr (sub_pos.mpr hN))
    have hgeom : Summable (fun m : ℕ ↦ (C * c₀ ^ (1 / r) * u) * u ^ m) :=
      (hasSum_geometric_of_lt_one hu0 hu1).summable.mul_left _
    refine hgeom.congr fun m ↦ ?_
    dsimp only [b, u]
    rw [mul_assoc (C * c₀ ^ (1 / r)), ← pow_succ', ← Real.rpow_natCast (q ^ _) (m + 1),
      ← Real.rpow_mul hq0.le]
    congr 2
    push_cast
    ring
  have hterm_bound : ∀ m : ℕ,
      ENNReal.ofReal (a m) * eCentralMorreyNorm K r φ α (χ (-((m + 1 : ℕ) : ℤ))) ≤
        ENNReal.ofReal (b m) := by
    intro m
    set η : ℤ := -((m + 1 : ℕ) : ℤ)
    have hfin := (memCentralMorrey_indicator_valuationBall hr hα
      ⟨hφ_pos, C, hC, hC₁, hC₂⟩ η).2
    have hbound := centralMorreyNorm_indicator_valuationBall_le hr hα hφ_pos hC hC₁ hC₂ η
    have hmax_eq : max 1 (q ^ (-(η : ℝ) / r)) = q ^ (((m + 1 : ℝ)) / r) := by
      have hexp : -(η : ℝ) / r = ((m + 1 : ℝ)) / r := by dsimp only [η]; push_cast; ring
      rw [hexp]
      exact max_eq_right (Real.one_le_rpow hq1.le (by positivity))
    have hω_div : weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K η) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K η) =
        c₀ * q ^ ((m + 1 : ℝ) * α) := by
      rw [weightMeasureReal_def, div_localAddHaar_valuationBall_powerWeight hα η]
      dsimp only [c₀, η]
      congr 2
      push_cast
      ring
    have hnorm_b : centralMorreyNorm K r φ α (χ η) ≤
        C * c₀ ^ (1 / r) * q ^ ((m + 1 : ℝ) * ((α + 1) / r)) := by
      refine hbound.trans_eq ?_
      rw [hω_div, hmax_eq, Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hq0.le _),
        ← Real.rpow_mul hq0.le]
      calc C * (c₀ ^ (1 / r) * q ^ ((m + 1 : ℝ) * α * (1 / r))) * q ^ ((m + 1 : ℝ) / r)
          = C * c₀ ^ (1 / r) * (q ^ ((m + 1 : ℝ) * α * (1 / r)) * q ^ ((m + 1 : ℝ) / r)) := by
              ring
        _ = C * c₀ ^ (1 / r) * q ^ ((m + 1 : ℝ) * ((α + 1) / r)) := by
              rw [← Real.rpow_add hq0]
              congr 2
              ring
    rw [← ofReal_centralMorreyNorm hfin, ← ENNReal.ofReal_mul (ha_nn m)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc a m * centralMorreyNorm K r φ α (χ η)
        ≤ a m * (C * c₀ ^ (1 / r) * q ^ ((m + 1 : ℝ) * ((α + 1) / r))) :=
          mul_le_mul_of_nonneg_left hnorm_b (ha_nn m)
      _ = b m := by
          dsimp only [a, b]
          calc q ^ (-((m + 1 : ℝ) * N)) * (C * c₀ ^ (1 / r) * q ^ ((m + 1 : ℝ) * ((α + 1) / r)))
              = C * c₀ ^ (1 / r) *
                  (q ^ (-((m + 1 : ℝ) * N)) * q ^ ((m + 1 : ℝ) * ((α + 1) / r))) := by ring
            _ = C * c₀ ^ (1 / r) * q ^ (-((m + 1 : ℝ) * (N - (α + 1) / r))) := by
                  rw [← Real.rpow_add hq0]
                  congr 2
                  ring
  refine (tsum_le_tsum hterm_bound).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum]
  exact ENNReal.ofReal_lt_top

end WeightClassAndExamples

/-! ### 2. Dilation Operator $\mathcal{D}_\tau$ and Submultiplicative Weights -/

section DilationOperator

/-- The dilation operator $(\mathcal{D}_\tau f)(x) = f(\tau x)$ on $K$. -/
@[expose] def dilationOp {K : Type*} [Mul K] (τ : K) (f : K → ℝ) (x : K) : ℝ :=
  f (τ * x)

/-- Defining formula for `dilationOp`. -/
theorem dilationOp_def {K : Type*} [Mul K] (τ : K) (f : K → ℝ) (x : K) :
    dilationOp τ f x = f (τ * x) := rfl

@[simp, grind =] theorem dilationOp_apply {K : Type*} [Mul K] (τ : K) (f : K → ℝ) (x : K) :
    dilationOp τ f x = f (τ * x) := rfl

/-- The submultiplicative weight class $\Phi_{r, q}^{\mathrm{sm}}$: functions
$\phi \in \Phi_{r, q}$ satisfying $\phi(s + t) \le C_{\mathrm{sm}} \phi(s)\phi(t)$ for some
$C_{\mathrm{sm}} > 0$ and all $s, t \in \mathbb{Z}$. -/
@[expose] def IsSubmultiplicativeMorreyWeight (r : ℝ) (q : ℕ) (φ : ℤ → ℝ) : Prop :=
  IsMorreyWeightClass r q φ ∧ ∃ C_sm > 0, ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t

/-- Defining formula for `IsSubmultiplicativeMorreyWeight`. -/
theorem isSubmultiplicativeMorreyWeight_def (r : ℝ) (q : ℕ) (φ : ℤ → ℝ) :
    IsSubmultiplicativeMorreyWeight r q φ =
      (IsMorreyWeightClass r q φ ∧ ∃ C_sm > 0, ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t) := rfl

@[simp, grind =] theorem isSubmultiplicativeMorreyWeight_iff {r : ℝ} {q : ℕ} {φ : ℤ → ℝ} :
    IsSubmultiplicativeMorreyWeight r q φ ↔
      IsMorreyWeightClass r q φ ∧ ∃ C_sm > 0, ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t := Iff.rfl

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Almost-everywhere strong measurability is preserved by `dilationOp τ` for $\tau \ne 0$. -/
theorem AEStronglyMeasurable.dilationOp {τ : K} (hτ : τ ≠ 0) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) :
    AEStronglyMeasurable (dilationOp τ f) (TauCeti.localAddHaar K) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_mulLeft_localAddHaar hτ)

/-- Exact shell shift identity for `eBallWeightedAvg` under `dilationOp τ` when $\tau \in S^l$. -/
theorem eBallWeightedAvg_dilationOp_of_mem_valuationSphere {r : ℝ} (hr : 0 < r) (α : ℝ)
    {τ : K} {l : ℤ} (hτ : τ ∈ TauCeti.valuationSphere K l) (f : K → ℝ) (k : ℤ) :
    eBallWeightedAvg K r α (dilationOp τ f) k =
      ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
        eBallWeightedAvg K r α f (k + l) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
  have hτ_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K τ : ℝ) := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hτ0
  have hτ_enn : (TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) ≠ 0 := by
    change (((TauCeti.normalizedAbsoluteValue K τ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ≠ 0
    exact ENNReal.coe_ne_zero.mpr (by exact_mod_cast hτ_pos.ne')
  have hball_rel : (TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ =
      (TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) *
        (TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ := by
    have hτ_val : (TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) =
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-l : ℤ) := by
      change (((TauCeti.normalizedAbsoluteValue K τ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hτ, NNRat.cast_zpow,
        NNRat.cast_natCast, ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
        ENNReal.coe_natCast]
    rw [TauCeti.localAddHaar_valuationBall, TauCeti.localAddHaar_valuationBall, hτ_val,
      ← ENNReal.zpow_neg, ← ENNReal.zpow_neg, ← ENNReal.zpow_add
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)]
    congr 1
    omega
  have hw_rel (y : K) : ENNReal.ofReal (powerWeight K α y) =
      ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
        ENNReal.ofReal (powerWeight K α (τ * y)) := by
    have hw : powerWeight K α y =
        (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α) * powerWeight K α (τ * y) := by
      rw [powerWeight_mul, powerWeight_def α τ, ← mul_assoc, ← Real.rpow_add hτ_pos,
        neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hw, ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _)]
  have hint_shift : ∫⁻ y in TauCeti.valuationBall K k,
        ‖dilationOp τ f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
      ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
        ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹ *
        ∫⁻ z in TauCeti.valuationBall K (k + l),
          ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K) := by
    have hcongr : (fun y ↦ ‖dilationOp τ f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y)) =
        fun y ↦ ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
          (‖f (τ * y)‖ₑ ^ r * ENNReal.ofReal (powerWeight K α (τ * y))) := by
      ext y; dsimp only [dilationOp]; rw [hw_rel y, mul_left_comm]
    rw [setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ congrFun hcongr y,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_valuationBall_mulLeft hτ k
        (fun z ↦ ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z)),
      mul_assoc]
  rw [eBallWeightedAvg_def, eBallWeightedAvg_def, hball_rel, hint_shift]
  have hcancel : (TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) *
      (TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ *
      (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
        ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹ *
        ∫⁻ z in TauCeti.valuationBall K (k + l),
          ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K)) =
      ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
        ((TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ *
          ∫⁻ z in TauCeti.valuationBall K (k + l),
            ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K)) := by
    calc (TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) *
            (TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ *
            (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
              ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹ *
              ∫⁻ z in TauCeti.valuationBall K (k + l),
                ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K))
        = ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞) *
            ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹) *
            (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
              ((TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ *
                ∫⁻ z in TauCeti.valuationBall K (k + l),
                  ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K))) := by
          ring
      _ = ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α)) *
            ((TauCeti.localAddHaar K (TauCeti.valuationBall K (k + l)))⁻¹ *
              ∫⁻ z in TauCeti.valuationBall K (k + l),
                ‖f z‖ₑ ^ r * ENNReal.ofReal (powerWeight K α z) ∂(TauCeti.localAddHaar K)) := by
          rw [ENNReal.mul_inv_cancel hτ_enn ENNReal.coe_ne_top, one_mul]
  rw [hcancel, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hτ_pos.le _) (one_div_nonneg.mpr hr.le),
    ← Real.rpow_mul hτ_pos.le, ← div_eq_mul_one_div]

/-- Dilation estimate in the regime $0 < \lvert \tau \rvert_K < 1$ with explicit constants
$C_{\mathrm{sm}} C_\phi$. -/
theorem dilationOp_eCentralMorreyNorm_le_of_lt_one {r : ℝ} (hr : 0 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : (TauCeti.normalizedAbsoluteValue K τ : ℝ) < 1) (f : K → ℝ) :
    eCentralMorreyNorm K r φ α (dilationOp τ f) ≤
      ENNReal.ofReal (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r)) *
        eCentralMorreyNorm K r φ α f := by
  obtain ⟨l, hτl⟩ := exists_mem_valuationSphere_of_ne_zero hτ0
  have hτ_eq : (TauCeti.normalizedAbsoluteValue K τ : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-l) :=
    mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hτl
  have hτ_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K τ : ℝ) := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hτ0
  have hl_pos : 0 < l := by
    rw [hτ_eq] at hτ1
    by_contra hle
    have hge : (1 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-l) :=
      one_le_zpow₀ one_lt_residueCard_real.le (by omega)
    linarith
  have hφ_neg_l : φ (-l) ≤ C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r) := by
    refine (hC₂ (-l) (by omega)).trans_eq ?_
    rw [hτ_eq, ← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_mul zero_lt_residueCard_real.le]
    congr 2
    ring
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun k ↦ ?_
  rw [eBallWeightedAvg_dilationOp_of_mem_valuationSphere hr α hτl f k]
  have hφk : φ k ≤ (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r)) *
      φ (k + l) := by
    calc φ k = φ (k + l + -l) := by ring_nf
      _ ≤ C_sm * φ (k + l) * φ (-l) := hsm (k + l) (-l)
      _ ≤ C_sm * φ (k + l) *
            (C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r)) :=
          mul_le_mul_of_nonneg_left hφ_neg_l (mul_nonneg hC_sm.le (hφ_pos (k + l)).le)
      _ = (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r)) *
            φ (k + l) := by ring
  have hpow_comb :
      (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r)) *
        (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r) =
      C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r) := by
    rw [mul_assoc, ← Real.rpow_add hτ_pos]
    congr 2
    ring
  have hle_sup : ENNReal.ofReal (φ (k + l)) * eBallWeightedAvg K r α f (k + l) ≤
      ⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j :=
    le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) (k + l)
  calc ENNReal.ofReal (φ k) *
          (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
            eBallWeightedAvg K r α f (k + l))
      ≤ ENNReal.ofReal ((C_sm * C_φ *
            (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r)) * φ (k + l)) *
          (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
            eBallWeightedAvg K r α f (k + l)) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hφk) (by positivity)
    _ = ENNReal.ofReal (C_sm * C_φ *
          (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r)) *
          (ENNReal.ofReal (φ (k + l)) * eBallWeightedAvg K r α f (k + l)) := by
        have hnn1 : 0 ≤ C_sm * C_φ *
            (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 : ℝ) / r) :=
          mul_nonneg (mul_nonneg hC_sm.le hC_φ.le) (Real.rpow_nonneg hτ_pos.le _)
        rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul hnn1,
          mul_right_comm _ (ENNReal.ofReal (φ (k + l))),
          ← ENNReal.ofReal_mul hnn1, hpow_comb]
    _ ≤ ENNReal.ofReal (C_sm * C_φ *
          (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r)) *
          ⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j :=
        mul_le_mul_of_nonneg_left hle_sup (by positivity)
    _ = ⨆ j : ℤ, ENNReal.ofReal (C_sm * C_φ *
          (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r)) *
          (ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) :=
        ENNReal.mul_iSup _ _

/-- Dilation estimate in the regime $1 \le \lvert \tau \rvert_K$ with explicit constants
$C_{\mathrm{sm}} C_\phi$. -/
theorem dilationOp_eCentralMorreyNorm_le_of_one_le {r : ℝ} (hr : 0 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : 1 ≤ (TauCeti.normalizedAbsoluteValue K τ : ℝ)) (f : K → ℝ) :
    eCentralMorreyNorm K r φ α (dilationOp τ f) ≤
      ENNReal.ofReal (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
        eCentralMorreyNorm K r φ α f := by
  obtain ⟨l, hτl⟩ := exists_mem_valuationSphere_of_ne_zero hτ0
  have hτ_eq : (TauCeti.normalizedAbsoluteValue K τ : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-l) :=
    mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hτl
  have hl_nonpos : l ≤ 0 := by
    rw [hτ_eq] at hτ1
    by_contra hgt
    have hlt : (Nat.card 𝓀[K] : ℝ) ^ (-l) < 1 :=
      zpow_lt_one_of_neg₀ one_lt_residueCard_real (by omega)
    linarith
  have hφ_neg_l : φ (-l) ≤ C_φ := hC₁ (-l) (by omega)
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun k ↦ ?_
  rw [eBallWeightedAvg_dilationOp_of_mem_valuationSphere hr α hτl f k]
  have hφk : φ k ≤ (C_sm * C_φ) * φ (k + l) := by
    calc φ k = φ (k + l + -l) := by ring_nf
      _ ≤ C_sm * φ (k + l) * φ (-l) := hsm (k + l) (-l)
      _ ≤ C_sm * φ (k + l) * C_φ :=
          mul_le_mul_of_nonneg_left hφ_neg_l (mul_nonneg hC_sm.le (hφ_pos (k + l)).le)
      _ = (C_sm * C_φ) * φ (k + l) := by ring
  have hle_sup : ENNReal.ofReal (φ (k + l)) * eBallWeightedAvg K r α f (k + l) ≤
      ⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j :=
    le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) (k + l)
  calc ENNReal.ofReal (φ k) *
          (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
            eBallWeightedAvg K r α f (k + l))
      ≤ ENNReal.ofReal ((C_sm * C_φ) * φ (k + l)) *
          (ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
            eBallWeightedAvg K r α f (k + l)) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hφk) (by positivity)
    _ = ENNReal.ofReal (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
          (ENNReal.ofReal (φ (k + l)) * eBallWeightedAvg K r α f (k + l)) := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hC_sm.le hC_φ.le),
          mul_right_comm _ (ENNReal.ofReal (φ (k + l))),
          ← ENNReal.ofReal_mul (mul_nonneg hC_sm.le hC_φ.le)]
    _ ≤ ENNReal.ofReal (C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
          ⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j :=
        mul_le_mul_of_nonneg_left hle_sup (by positivity)
    _ = ⨆ j : ℤ, ENNReal.ofReal (C_sm * C_φ *
          (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
          (ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) :=
        ENNReal.mul_iSup _ _

/-- Real-valued dilation estimate in the regime $0 < \lvert \tau \rvert_K < 1$ with explicit
constants $C_{\mathrm{sm}} C_\phi$. -/
theorem dilationOp_centralMorreyNorm_le_of_lt_one {r : ℝ} (hr : 0 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : (TauCeti.normalizedAbsoluteValue K τ : ℝ) < 1)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (dilationOp τ f) ≤
      C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r) *
        centralMorreyNorm K r φ α f := by
  have hle := dilationOp_eCentralMorreyNorm_le_of_lt_one hr α hφ_pos hC_φ hC_sm hC₂ hsm hτ0 hτ1 f
  have hne : ENNReal.ofReal (C_sm * C_φ *
      (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r)) *
      eCentralMorreyNorm K r φ α f ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne
  have hconst_nn : 0 ≤ C_sm * C_φ *
      (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r) :=
    mul_nonneg (mul_nonneg hC_sm.le hC_φ.le) (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
  rw [centralMorreyNorm_def, centralMorreyNorm_def]
  refine (ENNReal.toReal_mono hne hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn]

/-- Real-valued dilation estimate in the regime $1 \le \lvert \tau \rvert_K$ with explicit
constants $C_{\mathrm{sm}} C_\phi$. -/
theorem dilationOp_centralMorreyNorm_le_of_one_le {r : ℝ} (hr : 0 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {τ : K} (hτ0 : τ ≠ 0) (hτ1 : 1 ≤ (TauCeti.normalizedAbsoluteValue K τ : ℝ))
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (dilationOp τ f) ≤
      C_sm * C_φ * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r) *
        centralMorreyNorm K r φ α f := by
  have hle := dilationOp_eCentralMorreyNorm_le_of_one_le hr α hφ_pos hC_φ hC_sm hC₁ hsm hτ0 hτ1 f
  have hne : ENNReal.ofReal (C_sm * C_φ *
      (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r)) *
      eCentralMorreyNorm K r φ α f ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne
  have hconst_nn : 0 ≤ C_sm * C_φ *
      (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r) :=
    mul_nonneg (mul_nonneg hC_sm.le hC_φ.le) (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
  rw [centralMorreyNorm_def, centralMorreyNorm_def]
  refine (ENNReal.toReal_mono hne hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn]

/-- Dilation boundedness lemma (Lemma 3.2, `\label{Dilation}` of the source): for $1 < r < \infty$,
$\alpha \in \mathbb{R}$, and $\phi \in \Phi_{r, q}^{\mathrm{sm}}$, there exists $C > 0$ (depending
only on $\phi$) such that for every $\tau \in K \setminus \{0\}$ and
$f \in M_{r,\phi}(\omega_\alpha)$, $\mathcal{D}_\tau f \in M_{r,\phi}(\omega_\alpha)$ with
$$\lVert \mathcal{D}_\tau f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \lvert \tau \rvert_K^{-(1+\alpha)/r} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \quad (0 < \lvert \tau \rvert_K < 1)$$
and
$$\lVert \mathcal{D}_\tau f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C \lvert \tau \rvert_K^{-\alpha/r} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \quad (1 \le \lvert \tau \rvert_K).$$ -/
theorem exists_dilationOp_centralMorreyNorm_le {r : ℝ} (hr : 1 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ) :
    ∃ C > 0, ∀ {τ : K}, τ ≠ 0 → ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (dilationOp τ f) ∧
      ((TauCeti.normalizedAbsoluteValue K τ : ℝ) < 1 →
        centralMorreyNorm K r φ α (dilationOp τ f) ≤
          C * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-(1 + α) / r) *
            centralMorreyNorm K r φ α f) ∧
      (1 ≤ (TauCeti.normalizedAbsoluteValue K τ : ℝ) →
        centralMorreyNorm K r φ α (dilationOp τ f) ≤
          C * (TauCeti.normalizedAbsoluteValue K τ : ℝ) ^ (-α / r) *
            centralMorreyNorm K r φ α f) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩ := hφ
  refine ⟨C_sm * C_φ, mul_pos hC_sm hC_φ, fun {τ} hτ0 {f} hf ↦ ?_⟩
  refine ⟨⟨AEStronglyMeasurable.dilationOp hτ0 hf.1, ?_⟩,
    fun hτ1 ↦ dilationOp_centralMorreyNorm_le_of_lt_one hr0 α hφ_pos hC_φ hC_sm hC₂ hsm hτ0 hτ1 hf,
    fun hτ1 ↦ dilationOp_centralMorreyNorm_le_of_one_le hr0 α hφ_pos hC_φ hC_sm hC₁ hsm hτ0 hτ1 hf⟩
  rcases lt_or_ge (TauCeti.normalizedAbsoluteValue K τ : ℝ) 1 with hτ1 | hτ1
  · exact (dilationOp_eCentralMorreyNorm_le_of_lt_one hr0 α hφ_pos hC_φ hC_sm hC₂ hsm hτ0 hτ1
      f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
  · exact (dilationOp_eCentralMorreyNorm_le_of_one_le hr0 α hφ_pos hC_φ hC_sm hC₁ hsm hτ0 hτ1
      f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

/-- The classical central Morrey weight $\phi(k) = \mu_K(B^k)^{1/t}$ is strictly positive for
every $k \in \mathbb{Z}$. -/
theorem centralMorreyWeight_pos (t : ℝ) (k : ℤ) :
    0 < centralMorreyWeight K t k := by
  rw [centralMorreyWeight_eq_rpow]
  exact Real.rpow_pos_of_pos zero_lt_residueCard_real _

/-- For $t > 0$ and $k \ge 0$, the classical central Morrey weight satisfies
$\mu_K(B^k)^{1/t} \le 1$. -/
theorem centralMorreyWeight_le_one {t : ℝ} (ht : 0 < t) {k : ℤ} (hk : 0 ≤ k) :
    centralMorreyWeight K t k ≤ 1 := by
  rw [centralMorreyWeight_eq_rpow]
  refine Real.rpow_le_one_of_one_le_of_nonpos one_lt_residueCard_real.le ?_
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk') ht.le

/-- For $0 < r \le t$ and $k < 0$, the classical central Morrey weight satisfies
$\mu_K(B^k)^{1/t} \le q^{-k/r}$. -/
theorem centralMorreyWeight_le_rpow {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) {k : ℤ} (hk : k < 0) :
    centralMorreyWeight K t k ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r) := by
  rw [centralMorreyWeight_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le one_lt_residueCard_real.le ?_
  have hk' : (0 : ℝ) < -(k : ℝ) := neg_pos.mpr (by exact_mod_cast hk)
  exact div_le_div_of_nonneg_left hk'.le hr hrt

/-- Multiplicativity of the classical central Morrey weight:
$\mu_K(B^{s + u})^{1/t} = \mu_K(B^s)^{1/t} \mu_K(B^u)^{1/t}$ for all $s, u \in \mathbb{Z}$. -/
theorem centralMorreyWeight_add (t : ℝ) (s u : ℤ) :
    centralMorreyWeight K t (s + u) = centralMorreyWeight K t s * centralMorreyWeight K t u := by
  rw [centralMorreyWeight_eq_rpow, centralMorreyWeight_eq_rpow, centralMorreyWeight_eq_rpow,
    ← Real.rpow_add zero_lt_residueCard_real]
  congr 1
  push_cast
  ring

/-- The classical power-weighted central Morrey weight $\phi(k) = \mu_K(B^k)^{1/t}$ belongs to the
normalized submultiplicative class $\Phi_{r, q}^{\mathrm{sm}}$ (with $C_\phi = C_{\mathrm{sm}} = 1$)
whenever $1 \le r \le t$. -/
theorem isSubmultiplicativeMorreyWeight_centralMorreyWeight {r t : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t) :
    IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) (centralMorreyWeight K t) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ht0 : 0 < t := hr0.trans_le hrt
  refine ⟨⟨centralMorreyWeight_pos t, 1, zero_lt_one,
    fun k hk ↦ centralMorreyWeight_le_one ht0 hk,
    fun k hk ↦ by rw [one_mul]; exact centralMorreyWeight_le_rpow hr0 hrt hk⟩,
    1, zero_lt_one, fun s u ↦ by rw [one_mul, centralMorreyWeight_add]⟩

end DilationOperator

end Papers.arxiv_2506_11494
