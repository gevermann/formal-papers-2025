module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Safder, Bum Jun Kim, "MAGDrop:
   Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees", arXiv:2510.18410
   (v3), https://arxiv.org/abs/2510.18410. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18410.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAGDrop Adaptation Dynamics and Variance Boundedness

Section 3 (`sec:method`) gradient-momentum adaptation, zero-safe momentum normalization
(`eq:momentum-normalization`), clamped variance multiplier update (`eq:gamma_update`), Phase-2
trajectory multiplier initialized at $m_0 = 0$ and $\gamma_0 = 1$, and Lemma 1 (`lem:stability`,
Variance Boundedness) for both the full-head and subspace MAGDrop variants in Adeel Safder and
Bum Jun Kim, *"MAGDrop: Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees"*
(`arXiv:2510.18410v3`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open Real Set
open scoped BigOperators

/-! ### Hyperparameter Positivity and Interval Bounds -/

/-- Default full-head base variance $\sigma_{\mathrm{base}}^2 = 10^{-4}$ is positive. -/
theorem defaultSigmaBaseSq_pos : 0 < defaultSigmaBaseSq := by rw [defaultSigmaBaseSq_def]; norm_num

/-- Default EMA momentum coefficient $\beta = 0.9$ is positive. -/
theorem defaultBeta_pos : 0 < defaultBeta := by rw [defaultBeta_def]; norm_num

/-- Default EMA momentum coefficient $\beta = 0.9$ is strictly less than $1$. -/
theorem defaultBeta_lt_one : defaultBeta < 1 := by rw [defaultBeta_def]; norm_num

/-- Default EMA momentum coefficient $\beta = 0.9$ lies in $(0, 1)$. -/
theorem defaultBeta_mem_Ioo : defaultBeta ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨defaultBeta_pos, defaultBeta_lt_one⟩

/-- Default variance-multiplier adaptation coefficient $c = 0.30$ is positive. -/
theorem defaultAdaptCoeff_pos : 0 < defaultAdaptCoeff := by rw [defaultAdaptCoeff_def]; norm_num

/-- Default minimum variance multiplier $\gamma_{\min} = 0.95$ is positive. -/
theorem defaultGammaMin_pos : 0 < defaultGammaMin := by rw [defaultGammaMin_def]; norm_num

/-- Default minimum variance multiplier $\gamma_{\min} = 0.95$ is strictly less than $1$. -/
theorem defaultGammaMin_lt_one : defaultGammaMin < 1 := by rw [defaultGammaMin_def]; norm_num

/-- Default maximum variance multiplier $\gamma_{\max} = 1.05$ exceeds $1$. -/
theorem one_lt_defaultGammaMax : 1 < defaultGammaMax := by rw [defaultGammaMax_def]; norm_num

/-- Default variance multiplier bounds satisfy $\gamma_{\min} \le \gamma_{\max}$. -/
theorem defaultGammaMin_le_defaultGammaMax : defaultGammaMin ≤ defaultGammaMax := by
  rw [defaultGammaMin_def, defaultGammaMax_def]; norm_num

/-- Default latent-mean learning rate $\eta_z = 10^{-5}$ is positive. -/
theorem defaultLatentLR_pos : 0 < defaultLatentLR := by rw [defaultLatentLR_def]; norm_num

/-- Full-head prior variance $\sigma_{\mathrm{prior}}^2 = 1 / d$ is nonnegative. -/
theorem fullHeadPriorVar_nonneg (d : ℕ) : 0 ≤ fullHeadPriorVar d := by
  rw [fullHeadPriorVar_def]; positivity

/-- Full-head prior variance $\sigma_{\mathrm{prior}}^2 = 1 / d$ is positive for $d > 0$. -/
theorem fullHeadPriorVar_pos {d : ℕ} (hd : 0 < d) : 0 < fullHeadPriorVar d := by
  rw [fullHeadPriorVar_def]; exact div_pos one_pos (Nat.cast_pos.mpr hd)

/-- Latent subspace prior variance $\tau^2 = 1 / r$ is nonnegative. -/
theorem subspacePriorVar_nonneg (r : ℕ) : 0 ≤ subspacePriorVar r := by
  rw [subspacePriorVar_def]; positivity

/-- Latent subspace prior variance $\tau^2 = 1 / r$ is positive for $r > 0$. -/
theorem subspacePriorVar_pos {r : ℕ} (hr : 0 < r) : 0 < subspacePriorVar r := by
  rw [subspacePriorVar_def]; exact div_pos one_pos (Nat.cast_pos.mpr hr)

/-- Latent subspace base variance $\sigma_{z,\mathrm{base}}^2 = 1 / (2r)$ is nonnegative. -/
theorem subspaceBaseVar_nonneg (r : ℕ) : 0 ≤ subspaceBaseVar r := by
  rw [subspaceBaseVar_def]; positivity

/-- Latent subspace base variance $\sigma_{z,\mathrm{base}}^2 = 1 / (2r)$ is positive for
$r > 0$. -/
theorem subspaceBaseVar_pos {r : ℕ} (hr : 0 < r) : 0 < subspaceBaseVar r := by
  rw [subspaceBaseVar_def]; exact div_pos one_pos (mul_pos two_pos (Nat.cast_pos.mpr hr))

/-- Latent subspace base variance equals half the latent prior variance:
$\sigma_{z,\mathrm{base}}^2 = \tau^2 / 2$. -/
theorem subspaceBaseVar_eq_half_subspacePriorVar (r : ℕ) :
    subspaceBaseVar r = subspacePriorVar r / 2 := by
  rw [subspaceBaseVar_def, subspacePriorVar_def]; ring

/-! ### Mean Absolute Gradient and EMA Momentum Recurrence -/

/-- Per-unit mean absolute gradient $g_j = \frac{1}{d} \sum_{i=1}^d |\mathrm{grad}_{j,i}|$ is
nonnegative. -/
theorem meanAbsGrad_nonneg {K d : ℕ} (grad : Matrix (Fin K) (Fin d) ℝ) (j : Fin K) :
    0 ≤ meanAbsGrad grad j := by
  rw [meanAbsGrad_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Per-unit mean absolute gradient is bounded above by any coordinatewise bound on
$|\mathrm{grad}_{j,i}|$ when $d > 0$. -/
theorem meanAbsGrad_le {K d : ℕ} {grad : Matrix (Fin K) (Fin d) ℝ} {j : Fin K} {B : ℝ}
    (hd : 0 < d) (hB : ∀ i : Fin d, |grad j i| ≤ B) : meanAbsGrad grad j ≤ B := by
  rw [meanAbsGrad_def]
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc
    (d : ℝ)⁻¹ * ∑ i : Fin d, |grad j i|
        ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, B := by
          gcongr with i
          exact hB i
    _ = (d : ℝ)⁻¹ * ((d : ℝ) * B) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = B := by
          rw [← mul_assoc, inv_mul_cancel₀ hdPos.ne', one_mul]

/-- A single EMA momentum step preserves nonnegativity when $\beta \in [0, 1]$. -/
theorem momentumStep_nonneg {β m g : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : 0 ≤ m) (hg : 0 ≤ g) : 0 ≤ momentumStep β m g := by
  rw [momentumStep_def]
  exact add_nonneg (mul_nonneg hβ0 hm) (mul_nonneg (sub_nonneg.mpr hβ1) hg)

/-- A single EMA momentum step is monotone in both the previous momentum and new gradient when
$\beta \in [0, 1]$. -/
theorem momentumStep_mono {β m₁ m₂ g₁ g₂ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : m₁ ≤ m₂) (hg : g₁ ≤ g₂) : momentumStep β m₁ g₁ ≤ momentumStep β m₂ g₂ := by
  rw [momentumStep_def, momentumStep_def]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hβ0)
    (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hβ1))

/-- A single EMA momentum step preserves any common upper bound when $\beta \in [0, 1]$. -/
theorem momentumStep_le {β m g B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : m ≤ B) (hg : g ≤ B) : momentumStep β m g ≤ B := by
  rw [momentumStep_def]
  calc
    β * m + (1 - β) * g ≤ β * B + (1 - β) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hm hβ0)
        (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hβ1))
    _ = B := by ring

/-- Multi-step EMA momentum remains nonnegative whenever $\beta \in [0, 1]$, the initial buffer
is nonnegative, and the gradient stream is nonnegative along steps $1, \dots, t$. -/
theorem momentumSeq_nonneg {K : ℕ} {β : ℝ} {m₀ : Fin K → ℝ} {g : ℕ → Fin K → ℝ}
    {t : ℕ} {j : Fin K} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hm₀ : 0 ≤ m₀ j)
    (hg : ∀ s, 1 ≤ s → s ≤ t → 0 ≤ g s j) :
    0 ≤ momentumSeq β m₀ g t j := by
  induction t with
  | zero =>
    rw [momentumSeq_zero]
    exact hm₀
  | succ t ih =>
    rw [momentumSeq_succ]
    exact momentumStep_nonneg hβ0 hβ1
      (ih fun s hs1 hst ↦ hg s hs1 (Nat.le_succ_of_le hst))
      (hg (t + 1) (Nat.succ_pos t) le_rfl)

/-- Convex weights of the $t$-step EMA geometric expansion sum to $1$:
$\beta^t + (1 - \beta) \sum_{k=0}^{t-1} \beta^k = 1$. -/
theorem geom_weights_sum_eq_one (β : ℝ) (t : ℕ) :
    β ^ t + (1 - β) * ∑ k ∈ Finset.range t, β ^ k = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    linarith [show β ^ (t + 1) = β * β ^ t by ring]

/-- Closed-form geometric sum expansion of the $t$-step EMA trajectory:
$m_j^{(t)} = \beta^t m_{0,j} + (1 - \beta) \sum_{k=0}^{t-1} \beta^k g_j^{(t - k)}$. -/
theorem momentumSeq_eq_geom_sum {K : ℕ} (β : ℝ) (m₀ : Fin K → ℝ) (g : ℕ → Fin K → ℝ)
    (t : ℕ) (j : Fin K) :
    momentumSeq β m₀ g t j =
      β ^ t * m₀ j + (1 - β) * ∑ k ∈ Finset.range t, β ^ k * g (t - k) j := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [momentumSeq_succ]
    rw [momentumStep_def, ih, Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.succ_sub_succ_eq_sub]
    have hmul :
        β * ∑ k ∈ Finset.range t, β ^ k * g (t - k) j =
          ∑ k ∈ Finset.range t, β ^ (k + 1) * g (t - k) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    calc
      β * (β ^ t * m₀ j + (1 - β) * ∑ k ∈ Finset.range t, β ^ k * g (t - k) j) +
          (1 - β) * g (t + 1) j
          = β ^ (t + 1) * m₀ j +
              (1 - β) * (β * ∑ k ∈ Finset.range t, β ^ k * g (t - k) j + g (t + 1) j) := by
            rw [pow_succ']
            ring
      _ = β ^ (t + 1) * m₀ j +
            (1 - β) * (∑ k ∈ Finset.range t, β ^ (k + 1) * g (t - k) j + g (t + 1) j) := by
            rw [hmul]

/-- Multi-step EMA momentum stays below any common upper bound on the initial momentum and
gradients at steps $1, \dots, t$ when $\beta \in [0, 1]$. -/
theorem momentumSeq_le {K : ℕ} {β : ℝ} {m₀ : Fin K → ℝ} {g : ℕ → Fin K → ℝ}
    {t : ℕ} {j : Fin K} {B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hm₀ : m₀ j ≤ B)
    (hg : ∀ s, 1 ≤ s → s ≤ t → g s j ≤ B) :
    momentumSeq β m₀ g t j ≤ B := by
  induction t with
  | zero =>
    rw [momentumSeq_zero]
    exact hm₀
  | succ t ih =>
    simp only [momentumSeq_succ]
    exact momentumStep_le hβ0 hβ1
      (ih fun s hs1 hst ↦ hg s hs1 (Nat.le_succ_of_le hst))
      (hg (t + 1) (Nat.succ_pos t) le_rfl)

/-! ### Momentum Normalization and Zero-Safe Fallback (Eq. `eq:momentum-normalization` & Remark) -/

/-- Cross-unit mean momentum $\bar{m}$ is nonnegative when all unit momenta are nonnegative. -/
theorem meanMomentum_nonneg {K : ℕ} {m : Fin K → ℝ} (hm : ∀ j, 0 ≤ m j) :
    0 ≤ meanMomentum m := by
  rw [meanMomentum_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ hm k)

/-- For $K > 0$ and nonnegative unit momenta, the cross-unit mean momentum vanishes if and only
if every unit momentum vanishes (Remark after Lemma `lem:stability`). -/
theorem meanMomentum_eq_zero_iff {K : ℕ} {m : Fin K → ℝ} (hK : 0 < K) (hm : ∀ j, 0 ≤ m j) :
    meanMomentum m = 0 ↔ ∀ j, m j = 0 := by
  rw [meanMomentum_def]
  have hKPos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [mul_eq_zero, inv_eq_zero, or_iff_right hKPos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hm k]
  simp

/-- Zero-safe fallback: whenever $\bar{m} = 0$, normalized momentum equals $1$ on every unit. -/
theorem normMomentum_of_meanMomentum_eq_zero {K : ℕ} {m : Fin K → ℝ}
    (hm : meanMomentum m = 0) (j : Fin K) : normMomentum m j = 1 := by
  rw [normMomentum_def, hm, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]

/-- Whenever every unit momentum is zero, normalized momentum equals $1$ on every unit. -/
theorem normMomentum_of_all_zero {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, m k = 0) (j : Fin K) :
    normMomentum m j = 1 := by
  apply normMomentum_of_meanMomentum_eq_zero
  rw [meanMomentum_def]
  simp [hm]

/-- Normalized momentum is nonnegative whenever the unit momentum is nonnegative. -/
theorem normMomentum_nonneg {K : ℕ} {m : Fin K → ℝ} {j : Fin K} (hm : 0 ≤ m j) :
    0 ≤ normMomentum m j := by
  rw [normMomentum_def]
  split_ifs with h
  · exact div_nonneg hm h.le
  · exact zero_le_one

/-- Whenever $K > 0$ and $\bar{m} > 0$, the normalized momenta average to $1$ across all units. -/
theorem meanMomentum_normMomentum_eq_one {K : ℕ} {m : Fin K → ℝ}
    (hK : 0 < K) (hm : 0 < meanMomentum m) :
    (K : ℝ)⁻¹ * ∑ j : Fin K, normMomentum m j = 1 := by
  have hKNe : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hsum_m : ∑ j : Fin K, m j = (K : ℝ) * meanMomentum m := by
    rw [meanMomentum_def, ← mul_assoc, mul_inv_cancel₀ hKNe, one_mul]
  have hsum : ∑ j : Fin K, normMomentum m j = (∑ j : Fin K, m j) / meanMomentum m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normMomentum_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  rw [hsum, hsum_m, mul_div_cancel_right₀ _ hm.ne', inv_mul_cancel₀ hKNe]

/-! ### Clamping and Variance Multiplier Dynamics (Eq. `eq:gamma_update`) -/

/-- Clamping into $[\mathrm{lo}, \mathrm{hi}]$ lands in `Set.Icc lo hi` whenever
$\mathrm{lo} \le \mathrm{hi}$. -/
theorem clampVal_mem_Icc {x lo hi : ℝ} (h : lo ≤ hi) : clampVal x lo hi ∈ Set.Icc lo hi := by
  rw [clampVal_def, Set.mem_Icc]
  exact ⟨le_min (le_max_right x lo) h, min_le_right _ _⟩

/-- Values already in $[\mathrm{lo}, \mathrm{hi}]$ are fixed by `clampVal`. -/
theorem clampVal_eq_self {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clampVal x lo hi = x := by
  rw [clampVal_def, max_eq_left hlo, min_eq_left hhi]

/-- Updated variance multiplier always lies in $[\gamma_{\min}, \gamma_{\max}]$ whenever
$\gamma_{\min} \le \gamma_{\max}$. -/
theorem gammaUpdate_mem_Icc {K : ℕ} {c γMin γMax : ℝ} (hγ : γMin ≤ γMax)
    (m : Fin K → ℝ) (j : Fin K) :
    gammaUpdate c γMin γMax m j ∈ Set.Icc γMin γMax := by
  rw [gammaUpdate_def]
  exact clampVal_mem_Icc hγ

/-- Updated variance multiplier is positive whenever $0 < \gamma_{\min} \le \gamma_{\max}$. -/
theorem gammaUpdate_pos {K : ℕ} {c γMin γMax : ℝ} (hPos : 0 < γMin) (hγ : γMin ≤ γMax)
    (m : Fin K → ℝ) (j : Fin K) :
    0 < gammaUpdate c γMin γMax m j :=
  lt_of_lt_of_le hPos (gammaUpdate_mem_Icc hγ m j).1

/-- When $\tilde{m}_j = 1$ and $\gamma_{\min} \le 1 \le \gamma_{\max}$, the variance multiplier
update outputs $1$. -/
theorem gammaUpdate_eq_one_of_eq_one {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ} {j : Fin K}
    (hMin : γMin ≤ 1) (hMax : 1 ≤ γMax) (hm : normMomentum m j = 1) :
    gammaUpdate c γMin γMax m j = 1 := by
  rw [gammaUpdate_def, hm, show 1 - c * (1 - 1) = (1 : ℝ) by ring]
  exact clampVal_eq_self hMin hMax

/-- When $\bar{m} = 0$ and $\gamma_{\min} \le 1 \le \gamma_{\max}$, the zero-safe fallback gives
$\gamma_j = 1$. -/
theorem gammaUpdate_of_meanMomentum_eq_zero {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ}
    (hMin : γMin ≤ 1) (hMax : 1 ≤ γMax) (hm : meanMomentum m = 0) (j : Fin K) :
    gammaUpdate c γMin γMax m j = 1 :=
  gammaUpdate_eq_one_of_eq_one hMin hMax (normMomentum_of_meanMomentum_eq_zero hm j)

/-- Above-average gradient activity ($\tilde{m}_j > 1$) reduces the multiplier strictly below $1$
whenever $c > 0$ and $\gamma_{\min} < 1 \le \gamma_{\max}$. -/
theorem gammaUpdate_lt_one_of_gt_one {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ} {j : Fin K}
    (hc : 0 < c) (hMin : γMin < 1) (hMax : 1 ≤ γMax) (hm : 1 < normMomentum m j) :
    gammaUpdate c γMin γMax m j < 1 := by
  have hDiff : 0 < c * (normMomentum m j - 1) := mul_pos hc (sub_pos.mpr hm)
  have hLinear : 1 - c * (normMomentum m j - 1) < 1 := sub_lt_self 1 hDiff
  have hMaxClamp : max (1 - c * (normMomentum m j - 1)) γMin ≤ γMax :=
    max_le (hLinear.le.trans hMax) (hMin.le.trans hMax)
  rw [gammaUpdate_def, clampVal_def, min_eq_left hMaxClamp]
  exact max_lt hLinear hMin

/-- Below-average gradient activity ($\tilde{m}_j < 1$) increases the multiplier strictly above $1$
whenever $c > 0$ and $\gamma_{\min} \le 1 < \gamma_{\max}$. -/
theorem one_lt_gammaUpdate_of_lt_one {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ} {j : Fin K}
    (hc : 0 < c) (hMin : γMin ≤ 1) (hMax : 1 < γMax) (hm : normMomentum m j < 1) :
    1 < gammaUpdate c γMin γMax m j := by
  have hDiff : c * (normMomentum m j - 1) < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hm)
  have hLinear : 1 < 1 - c * (normMomentum m j - 1) := by linarith
  have hMinClamp : γMin ≤ 1 - c * (normMomentum m j - 1) := hMin.trans hLinear.le
  rw [gammaUpdate_def, clampVal_def, max_eq_left hMinClamp]
  exact lt_min hLinear hMax

/-- Above-average unit momentum ($m_j > \bar{m} > 0$) gives $\gamma_j < 1$ under $c > 0$ and
$\gamma_{\min} < 1 \le \gamma_{\max}$. -/
theorem gammaUpdate_lt_one_of_above_mean {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ} {j : Fin K}
    (hc : 0 < c) (hMin : γMin < 1) (hMax : 1 ≤ γMax)
    (hMean : 0 < meanMomentum m) (hj : meanMomentum m < m j) :
    gammaUpdate c γMin γMax m j < 1 := by
  apply gammaUpdate_lt_one_of_gt_one hc hMin hMax
  rw [normMomentum_def, ite_eq_left_iff.mpr fun h ↦ absurd hMean h, one_lt_div hMean]
  exact hj

/-- Below-average unit momentum ($m_j < \bar{m}$ with $\bar{m} > 0$) gives $\gamma_j > 1$ under
$c > 0$ and $\gamma_{\min} \le 1 < \gamma_{\max}$. -/
theorem one_lt_gammaUpdate_of_below_mean {K : ℕ} {c γMin γMax : ℝ} {m : Fin K → ℝ} {j : Fin K}
    (hc : 0 < c) (hMin : γMin ≤ 1) (hMax : 1 < γMax)
    (hMean : 0 < meanMomentum m) (hj : m j < meanMomentum m) :
    1 < gammaUpdate c γMin γMax m j := by
  apply one_lt_gammaUpdate_of_lt_one hc hMin hMax
  rw [normMomentum_def, ite_eq_left_iff.mpr fun h ↦ absurd hMean h, div_lt_one hMean]
  exact hj

/-! ### Phase-2 Trajectory Multiplier ($m_0 = 0, \gamma_0 = 1$) -/

/-- Phase-2 variance multiplier trajectory initialized at $m_0 = 0$ and $\gamma_0 = 1$ at $t = 0$,
and updated via `gammaUpdate` along the zero-initialized EMA sequence `momentumSeq β 0 g t` for
$t \ge 1$. -/
def phase2Gamma {K : ℕ} (c γMin γMax β : ℝ) (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) : ℝ :=
  if t = 0 then 1 else gammaUpdate c γMin γMax (momentumSeq β 0 g t) j

@[simp] theorem phase2Gamma_def {K : ℕ} (c γMin γMax β : ℝ) (g : ℕ → Fin K → ℝ)
    (t : ℕ) (j : Fin K) :
    phase2Gamma c γMin γMax β g t j =
      if t = 0 then 1 else gammaUpdate c γMin γMax (momentumSeq β 0 g t) j := by rfl

/-- At Phase-2 initialization $t = 0$, the variance multiplier equals $1$. -/
theorem phase2Gamma_zero {K : ℕ} (c γMin γMax β : ℝ) (g : ℕ → Fin K → ℝ) (j : Fin K) :
    phase2Gamma c γMin γMax β g 0 j = 1 := by
  simp

/-- At any Phase-2 step $t$, `phase2Gamma` stays in $[\gamma_{\min}, \gamma_{\max}]$ whenever
$\gamma_{\min} \le 1 \le \gamma_{\max}$. -/
theorem phase2Gamma_mem_Icc {K : ℕ} {c γMin γMax β : ℝ} (hMin : γMin ≤ 1) (hMax : 1 ≤ γMax)
    (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    phase2Gamma c γMin γMax β g t j ∈ Set.Icc γMin γMax := by
  rw [phase2Gamma_def]
  split_ifs
  · exact ⟨hMin, hMax⟩
  · exact gammaUpdate_mem_Icc (hMin.trans hMax) _ _

/-- At any Phase-2 step $t$, `phase2Gamma` is positive whenever
$0 < \gamma_{\min} \le \gamma_{\max}$. -/
theorem phase2Gamma_pos {K : ℕ} {c γMin γMax β : ℝ} (hPos : 0 < γMin) (hγ : γMin ≤ γMax)
    (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    0 < phase2Gamma c γMin γMax β g t j := by
  rw [phase2Gamma_def]
  split_ifs
  · exact one_pos
  · exact gammaUpdate_pos hPos hγ _ _

/-! ### Lemma 1 (`lem:stability`): Variance Boundedness -/

/-- Full-head variance boundedness (Lemma `lem:stability`): for any $\sigma_{\mathrm{base}}^2 \ge 0$
and $\gamma \in [\gamma_{\min}, \gamma_{\max}] = [0.95, 1.05]$, the unit posterior variance
satisfies
$0.95 \sigma_{\mathrm{base}}^2 \le \sigma_j^2 \le 1.05 \sigma_{\mathrm{base}}^2$. -/
theorem unitPosteriorVar_mem_Icc_of_gamma_mem {σBaseSq γ : ℝ} (hσ : 0 ≤ σBaseSq)
    (hγ : γ ∈ Set.Icc defaultGammaMin defaultGammaMax) :
    unitPosteriorVar σBaseSq γ ∈
      Set.Icc ((19 / 20 : ℝ) * σBaseSq) ((21 / 20 : ℝ) * σBaseSq) := by
  rw [unitPosteriorVar_def, Set.mem_Icc]
  rw [Set.mem_Icc, defaultGammaMin_def, defaultGammaMax_def] at hγ
  exact ⟨by nlinarith [hγ.1], by nlinarith [hγ.2]⟩

/-- Full-head posterior variance is positive whenever $\sigma_{\mathrm{base}}^2 > 0$ and
$\gamma > 0$. -/
theorem unitPosteriorVar_pos_of_pos {σBaseSq γ : ℝ} (hσ : 0 < σBaseSq) (hγ : 0 < γ) :
    0 < unitPosteriorVar σBaseSq γ := by
  rw [unitPosteriorVar_def]
  exact mul_pos hσ hγ

/-- Trajectory version of Lemma `lem:stability` for Phase-2 initialization
($m_0 = 0, \gamma_0 = 1$): at every training step $t$ and unit $j$,
$0.95 \sigma_{\mathrm{base}}^2 \le \sigma_j^{(t)\,2} \le 1.05 \sigma_{\mathrm{base}}^2$. -/
theorem unitPosteriorVar_phase2Gamma_mem_Icc {K : ℕ} {σBaseSq : ℝ} (hσ : 0 ≤ σBaseSq)
    (c β : ℝ) (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    unitPosteriorVar σBaseSq
        (phase2Gamma c defaultGammaMin defaultGammaMax β g t j) ∈
      Set.Icc ((19 / 20 : ℝ) * σBaseSq) ((21 / 20 : ℝ) * σBaseSq) :=
  unitPosteriorVar_mem_Icc_of_gamma_mem hσ
    (phase2Gamma_mem_Icc defaultGammaMin_lt_one.le one_lt_defaultGammaMax.le g t j)

/-- Trajectory version of Lemma `lem:stability` for an arbitrary initial momentum buffer $m_0$,
gradient trajectory $g$, and finite step $t$. -/
theorem unitPosteriorVar_trajectory_mem_Icc {K : ℕ} {σBaseSq : ℝ} (hσ : 0 ≤ σBaseSq)
    (c β : ℝ) (m₀ : Fin K → ℝ) (g : ℕ → Fin K → ℝ) (t : ℕ) (j : Fin K) :
    unitPosteriorVar σBaseSq
        (gammaUpdate c defaultGammaMin defaultGammaMax (momentumSeq β m₀ g t) j) ∈
      Set.Icc ((19 / 20 : ℝ) * σBaseSq) ((21 / 20 : ℝ) * σBaseSq) :=
  unitPosteriorVar_mem_Icc_of_gamma_mem hσ
    (gammaUpdate_mem_Icc defaultGammaMin_le_defaultGammaMax _ _)

/-- Latent subspace variance boundedness (Lemma `lem:stability` for MAGDrop-Subspace): for
$\tau^2 \ge 0$ and $\gamma \in [0.95, 1.05]$, the latent variance satisfies
$0.95 (\tau^2 / 2) \le \sigma_{z,i}^2 \le 1.05 (\tau^2 / 2)$. -/
theorem subspacePosteriorVar_mem_Icc_of_gamma_mem {τSq γ : ℝ} (hτ : 0 ≤ τSq)
    (hγ : γ ∈ Set.Icc defaultGammaMin defaultGammaMax) :
    subspacePosteriorVar τSq γ ∈
      Set.Icc ((19 / 20 : ℝ) * (τSq / 2)) ((21 / 20 : ℝ) * (τSq / 2)) := by
  rw [subspacePosteriorVar_def, Set.mem_Icc]
  rw [Set.mem_Icc, defaultGammaMin_def, defaultGammaMax_def] at hγ
  have hHalf : 0 ≤ τSq / 2 := by positivity
  exact ⟨by nlinarith [hγ.1], by nlinarith [hγ.2]⟩

/-- Latent subspace posterior variance is positive whenever $\tau^2 > 0$ and $\gamma > 0$. -/
theorem subspacePosteriorVar_pos_of_pos {τSq γ : ℝ} (hτ : 0 < τSq) (hγ : 0 < γ) :
    0 < subspacePosteriorVar τSq γ := by
  rw [subspacePosteriorVar_def]
  exact mul_pos (half_pos hτ) hγ

/-- Trajectory version of Lemma `lem:stability` for the MAGDrop-Subspace Phase-2 multiplier
trajectory ($m_0 = 0, \gamma_0 = 1$). -/
theorem subspacePosteriorVar_phase2Gamma_mem_Icc {r : ℕ} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (c β : ℝ) (g : ℕ → Fin r → ℝ) (t : ℕ) (i : Fin r) :
    subspacePosteriorVar τSq
        (phase2Gamma c defaultGammaMin defaultGammaMax β g t i) ∈
      Set.Icc ((19 / 20 : ℝ) * (τSq / 2)) ((21 / 20 : ℝ) * (τSq / 2)) :=
  subspacePosteriorVar_mem_Icc_of_gamma_mem hτ
    (phase2Gamma_mem_Icc defaultGammaMin_lt_one.le one_lt_defaultGammaMax.le g t i)

/-- Trajectory version of Lemma `lem:stability` for the MAGDrop-Subspace variance multiplier along
an arbitrary initial momentum buffer $m_0$, gradient trajectory $g$, and finite step $t$. -/
theorem subspacePosteriorVar_trajectory_mem_Icc {r : ℕ} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (c β : ℝ) (m₀ : Fin r → ℝ) (g : ℕ → Fin r → ℝ) (t : ℕ) (i : Fin r) :
    subspacePosteriorVar τSq
        (gammaUpdate c defaultGammaMin defaultGammaMax (momentumSeq β m₀ g t) i) ∈
      Set.Icc ((19 / 20 : ℝ) * (τSq / 2)) ((21 / 20 : ℝ) * (τSq / 2)) :=
  subspacePosteriorVar_mem_Icc_of_gamma_mem hτ
    (gammaUpdate_mem_Icc defaultGammaMin_le_defaultGammaMax _ _)

end Papers.arxiv_2510_18410
