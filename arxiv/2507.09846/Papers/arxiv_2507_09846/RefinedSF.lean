module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhak Song, Beomhan Baek, Kwangjun Ahn,
   Chulhee Yun, "Through the River: Understanding the Benefit of Schedule-Free Methods for
   Language Model Training", arXiv:2507.09846 (v4), https://arxiv.org/abs/2507.09846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_09846.Reformulation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Refined Schedule-Free AdamW and Power-Law Averaging Weight Asymptotics

Coordinatewise `SF-AdamW` and `Refined SF-AdamW` algorithms, exact iterate recovery at
$C = (1 - \beta_1)^{-1}$, and non-asymptotic and asymptotic power-law decoupling of the unrolled
averaging weights $\alpha_t$ under $c_t = (1 - \beta) C / t$ from `arXiv:2507.09846v4`, proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».sfWarmupLR`, `Papers.«arxiv-2507.09846».sfAdamWWeight`,
  `Papers.«arxiv-2507.09846».sfRefinedAdamWWeight`: warmup learning rate and averaging schedules.
- `Papers.«arxiv-2507.09846».sfAdamWX`, `Papers.«arxiv-2507.09846».sfRefinedAdamWX`,
  `Papers.«arxiv-2507.09846».sfRefinedAdamW_inv_one_sub_eq_sfAdamW`: 1-indexed coordinatewise
  `SF-AdamW` and `Refined SF-AdamW` iterates and exact specialization at $C = 1 / (1 - \beta_1)$.
- `Papers.«arxiv-2507.09846».sfAlpha_refinedWeight_eq`,
  `Papers.«arxiv-2507.09846».refinedPowerLawWeight`,
  `Papers.«arxiv-2507.09846».sfAlpha_refinedWeight_log_approx_bound`,
  `Papers.«arxiv-2507.09846».tendsto_mul_sfAlpha_refinedWeight`: exact $(1 - \beta)$-canceled
  reduction, explicit $O(1 / t)$ logarithmic error bound, and power-law limit $C u^{C - 1}$.
- `Papers.«arxiv-2507.09846».sfAlpha_min_refinedWeight_eq_sfAlpha_refinedWeight`,
  `Papers.«arxiv-2507.09846».sfX_min_refinedWeight_eq_sum_sfAlpha_sfY`,
  `Papers.«arxiv-2507.09846».tendsto_mul_sfAlpha_min_refinedWeight`: exact unrolled averaging
  and power-law limit $C u^{C - 1}$ for the clamped schedule
  $s \mapsto \min(\mathrm{refinedWeight}\;\beta\;C\;s, 1)$.

## Source correspondence

- `appendix.tex` lines 1–47 (`\label{alg:sf_adamw}`,
  `\label{alg:sf_adamw_refined}`): pseudocode of `SF-AdamW` and `Refined SF-AdamW`.
- `main.tex` lines 457–506 (`\label{sec:refined}`) and
  `appendix.tex` lines 488–526 (`\label{appendix:refined}`):
  decoupled averaging schedule $c_t = (1 - \beta) C / t$ and power-law weight asymptotics.
-/

public section

namespace Papers.arxiv_2507_09846

open Filter Topology

/-! ### Warmup Learning Rate and Averaging Weight Schedules -/

/-- Linear warmup learning rate $\gamma_t = \gamma \min(1, t / T_{\mathrm{warmup}})$. -/
noncomputable def sfWarmupLR (γ T_warmup : ℝ) (t : ℕ) : ℝ := γ * min 1 ((t : ℝ) / T_warmup)

theorem sfWarmupLR_def (γ T_warmup : ℝ) (t : ℕ) :
    sfWarmupLR γ T_warmup t = γ * min 1 ((t : ℝ) / T_warmup) := by rfl

@[simp] theorem sfWarmupLR_zero (γ T_warmup : ℝ) : sfWarmupLR γ T_warmup 0 = 0 := by
  simp [sfWarmupLR_def]

/-- Positivity of `sfWarmupLR` for $\gamma > 0$, $T_{\mathrm{warmup}} > 0$, and $t \ge 1$. -/
theorem sfWarmupLR_pos {γ T_warmup : ℝ} (hγ : 0 < γ) (hTw : 0 < T_warmup) {t : ℕ} (ht : 1 ≤ t) :
    0 < sfWarmupLR γ T_warmup t := by
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  rw [sfWarmupLR_def]; exact mul_pos hγ (lt_min one_pos (div_pos ht' hTw))

/-- Squared-learning-rate averaging weight $c_{t+1} = \gamma_t^2 / \sum_{i=1}^t \gamma_i^2$ of
`SF-AdamW`. -/
noncomputable def sfAdamWWeight (γ T_warmup : ℝ) (t : ℕ) : ℝ :=
  (sfWarmupLR γ T_warmup t) ^ 2 / ∑ i ∈ Finset.Icc 1 t, (sfWarmupLR γ T_warmup i) ^ 2

theorem sfAdamWWeight_def (γ T_warmup : ℝ) (t : ℕ) :
    sfAdamWWeight γ T_warmup t =
      (sfWarmupLR γ T_warmup t) ^ 2 / ∑ i ∈ Finset.Icc 1 t, (sfWarmupLR γ T_warmup i) ^ 2 := by
  rfl

@[simp] theorem sfAdamWWeight_zero (γ T_warmup : ℝ) : sfAdamWWeight γ T_warmup 0 = 0 := by
  simp [sfAdamWWeight_def]

/-- Non-negativity of `sfAdamWWeight`. -/
theorem sfAdamWWeight_nonneg (γ T_warmup : ℝ) (t : ℕ) : 0 ≤ sfAdamWWeight γ T_warmup t := by
  rw [sfAdamWWeight_def]; exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `sfAdamWWeight γ T_warmup t ≤ 1`. -/
theorem sfAdamWWeight_le_one (γ T_warmup : ℝ) (t : ℕ) : sfAdamWWeight γ T_warmup t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rw [sfAdamWWeight_def]
    set S := ∑ i ∈ Finset.Icc 1 t, (sfWarmupLR γ T_warmup i) ^ 2
    have hS0_le : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hS0_le with hS0 | hS_pos
    · rw [← hS0, div_zero]; exact zero_le_one
    · exact (div_le_one hS_pos).mpr (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ht0, le_rfl⟩))

/-- At step $t = 1$ ($\gamma > 0$, $T_{\mathrm{warmup}} > 0$), `sfAdamWWeight` equals $1$. -/
theorem sfAdamWWeight_one {γ T_warmup : ℝ} (hγ : 0 < γ) (hTw : 0 < T_warmup) :
    sfAdamWWeight γ T_warmup 1 = 1 := by
  rw [sfAdamWWeight_def, Finset.Icc_self, Finset.sum_singleton,
    div_self (pow_ne_zero 2 (sfWarmupLR_pos hγ hTw le_rfl).ne')]

/-- For $\gamma > 0$, $T_{\mathrm{warmup}} > 0$, $t \ge 1$, `sfAdamWWeight` lies in $(0, 1]$. -/
theorem sfAdamWWeight_mem_Icc {γ T_warmup : ℝ} (hγ : 0 < γ) (hTw : 0 < T_warmup)
    {t : ℕ} (ht : 1 ≤ t) :
    0 < sfAdamWWeight γ T_warmup t ∧ sfAdamWWeight γ T_warmup t ≤ 1 := by
  refine ⟨?_, sfAdamWWeight_le_one γ T_warmup t⟩
  have hnum : 0 < (sfWarmupLR γ T_warmup t) ^ 2 := sq_pos_of_pos (sfWarmupLR_pos hγ hTw ht)
  have hle := Finset.single_le_sum (f := fun i ↦ (sfWarmupLR γ T_warmup i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
  rw [sfAdamWWeight_def]; exact div_pos hnum (hnum.trans_le hle)

/-- Decoupled averaging weight $c_{t+1} = \min(\mathrm{sfAdamWWeight}_t (1 - \beta_1) C, 1)$. -/
noncomputable def sfRefinedAdamWWeight (γ T_warmup β₁ C : ℝ) (t : ℕ) : ℝ :=
  min (sfAdamWWeight γ T_warmup t * (1 - β₁) * C) 1

theorem sfRefinedAdamWWeight_def (γ T_warmup β₁ C : ℝ) (t : ℕ) :
    sfRefinedAdamWWeight γ T_warmup β₁ C t =
      min (sfAdamWWeight γ T_warmup t * (1 - β₁) * C) 1 := by rfl

@[simp] theorem sfRefinedAdamWWeight_zero (γ T_warmup β₁ C : ℝ) :
    sfRefinedAdamWWeight γ T_warmup β₁ C 0 = 0 := by simp [sfRefinedAdamWWeight_def]

/-- When $\beta_1 \le 1$ and $C \ge 0$, `sfRefinedAdamWWeight` lies in $[0, 1]$. -/
theorem sfRefinedAdamWWeight_mem_Icc (γ T_warmup : ℝ) {β₁ C : ℝ}
    (hβ₁ : β₁ ≤ 1) (hC : 0 ≤ C) (t : ℕ) :
    0 ≤ sfRefinedAdamWWeight γ T_warmup β₁ C t ∧ sfRefinedAdamWWeight γ T_warmup β₁ C t ≤ 1 := by
  rw [sfRefinedAdamWWeight_def]
  exact ⟨le_min (mul_nonneg (mul_nonneg (sfAdamWWeight_nonneg γ T_warmup t)
    (sub_nonneg.mpr hβ₁)) hC) zero_le_one, min_le_right _ 1⟩

/-- For $0 < T_{\mathrm{warmup}} \le 1$ and $t \ge 1$, `sfWarmupLR` equals $\gamma$. -/
theorem sfWarmupLR_of_warmup_le_one (γ : ℝ) {T_warmup : ℝ}
    (hTw₀ : 0 < T_warmup) (hTw₁ : T_warmup ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    sfWarmupLR γ T_warmup t = γ := by
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [sfWarmupLR_def, min_eq_left ((one_le_div hTw₀).mpr (hTw₁.trans ht')), mul_one]

/-- Without warmup ($0 < T_{\mathrm{warmup}} \le 1$, $\gamma \neq 0$), `sfAdamWWeight` equals
`vanillaWeight` ($1 / t$) for $t \ge 1$. -/
theorem sfAdamWWeight_eq_vanillaWeight {γ T_warmup : ℝ} (hγ : γ ≠ 0)
    (hTw₀ : 0 < T_warmup) (hTw₁ : T_warmup ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    sfAdamWWeight γ T_warmup t = vanillaWeight t := by
  have hsum : ∑ i ∈ Finset.Icc 1 t, (sfWarmupLR γ T_warmup i) ^ 2 = (t : ℝ) * γ ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [sfWarmupLR_of_warmup_le_one γ hTw₀ hTw₁ (Finset.mem_Icc.mp hi).1],
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  rw [sfAdamWWeight_def, sfWarmupLR_of_warmup_le_one γ hTw₀ hTw₁ ht, hsum, vanillaWeight_def]
  field_simp [hγ2]

/-- Without warmup ($0 < T_{\mathrm{warmup}} \le 1$, $\gamma \neq 0$), `sfRefinedAdamWWeight`
reduces to $\min(\mathrm{refinedWeight}\;\beta_1\;C\;t, 1)$ for $t \ge 1$. -/
theorem sfRefinedAdamWWeight_eq_min_refinedWeight {γ T_warmup : ℝ} (β₁ C : ℝ) (hγ : γ ≠ 0)
    (hTw₀ : 0 < T_warmup) (hTw₁ : T_warmup ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    sfRefinedAdamWWeight γ T_warmup β₁ C t = min (refinedWeight β₁ C t) 1 := by
  rw [sfRefinedAdamWWeight_def, sfAdamWWeight_eq_vanillaWeight hγ hTw₀ hTw₁ ht,
    vanillaWeight_def, refinedWeight_def]; congr 1; ring

/-- Setting $C = 1 / (1 - \beta_1)$ ($\beta_1 \neq 1$) recovers `sfAdamWWeight`. -/
theorem sfRefinedAdamWWeight_inv_one_sub (γ T_warmup : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 1) (t : ℕ) :
    sfRefinedAdamWWeight γ T_warmup β₁ (1 / (1 - β₁)) t = sfAdamWWeight γ T_warmup t := by
  rw [sfRefinedAdamWWeight_def, mul_assoc, mul_one_div_cancel (sub_ne_zero.mpr hβ₁.symm),
    mul_one, min_eq_left (sfAdamWWeight_le_one γ T_warmup t)]

/-! ### Coordinatewise `SF-AdamW` and `Refined SF-AdamW` Algorithms -/

section AdamWCore

variable {ι : Type*}

private noncomputable def sfAdamWIter (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ β₂ eps : ℝ) (cNext : ℕ → ℝ) (x₁ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₁, x₁, 0)
  | n + 1 =>
    let cur := sfAdamWIter g γ lam T_warmup β₁ β₂ eps cNext x₁ n
    let t := n + 1
    let y := (1 - β₁) • cur.2.1 + β₁ • cur.1
    let gt := g t y
    let vt := β₂ • cur.2.2 + (1 - β₂) • WithLp.toLp 2 (fun i ↦ (gt i) ^ 2)
    let vHat := (1 - β₂ ^ t)⁻¹ • vt
    let γt := sfWarmupLR γ T_warmup t
    let step := WithLp.toLp 2 (fun i ↦ gt i / (Real.sqrt (vHat i) + eps))
    let zNext := cur.2.1 - γt • step - (γt * lam) • y
    ((1 - cNext t) • cur.1 + cNext t • zNext, zNext, vt)

private lemma sfAdamWIter_congr_cNext (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ β₂ eps : ℝ) {c₁ c₂ : ℕ → ℝ} (hc : ∀ t, 1 ≤ t → c₁ t = c₂ t)
    (x₁ : EuclideanSpace ℝ ι) : ∀ n,
    sfAdamWIter g γ lam T_warmup β₁ β₂ eps c₁ x₁ n =
      sfAdamWIter g γ lam T_warmup β₁ β₂ eps c₂ x₁ n
  | 0 => rfl
  | n + 1 => by
    simp only [sfAdamWIter, sfAdamWIter_congr_cNext g γ lam T_warmup β₁ β₂ eps hc x₁ n,
      hc (n + 1) (Nat.succ_pos n)]

private lemma sfAdamWIter_v_nonneg (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ : ℝ) {β₂ : ℝ} (eps : ℝ) (cNext : ℕ → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) :
    ∀ n (i : ι), 0 ≤ (sfAdamWIter g γ lam T_warmup β₁ β₂ eps cNext x₁ n).2.2 i
  | 0, _ => le_rfl
  | n + 1, i => by
    have ih := sfAdamWIter_v_nonneg g γ lam T_warmup β₁ eps cNext x₁ hβ₂₀ hβ₂₁ n i
    dsimp only [sfAdamWIter]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hβ₂₀ ih) (mul_nonneg (sub_nonneg.mpr hβ₂₁) (sq_nonneg _))

section VanillaAdamW

variable (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (γ lam T_warmup β₁ β₂ eps : ℝ) (x₁ : EuclideanSpace ℝ ι)

/-- Averaged iterate sequence $\mathbf{x}_t$ of `SF-AdamW` initialized at $\mathbf{x}_1$. -/
noncomputable def sfAdamWX (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfAdamWWeight γ T_warmup) x₁ (t - 1)).1

/-- Base iterate sequence $\mathbf{z}_t$ of `SF-AdamW` initialized at $\mathbf{x}_1$. -/
noncomputable def sfAdamWZ (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfAdamWWeight γ T_warmup) x₁ (t - 1)).2.1

/-- Evaluation sequence $\mathbf{y}_t = (1 - \beta_1)\mathbf{z}_t + \beta_1\mathbf{x}_t$ of
`SF-AdamW`. -/
noncomputable def sfAdamWY (t : ℕ) : EuclideanSpace ℝ ι :=
  (1 - β₁) • sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ t +
    β₁ • sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ t

/-- Second-moment accumulator sequence $\mathbf{v}_t$ of `SF-AdamW` ($\mathbf{v}_0 = 0$). -/
noncomputable def sfAdamWV (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfAdamWWeight γ T_warmup) x₁ t).2.2

/-- Bias-corrected second-moment sequence $\hat{\mathbf{v}}_t = (1 - \beta_2^t)^{-1}\mathbf{v}_t$
of `SF-AdamW`. -/
noncomputable def sfAdamWVHat (t : ℕ) : EuclideanSpace ℝ ι :=
  (1 - β₂ ^ t)⁻¹ • sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t

theorem sfAdamWY_def (t : ℕ) : sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ t =
    (1 - β₁) • sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ t +
      β₁ • sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ t := by rfl

theorem sfAdamWVHat_def (t : ℕ) : sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t =
    (1 - β₂ ^ t)⁻¹ • sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t := by rfl

@[simp] theorem sfAdamWX_zero : sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ 0 = x₁ := by rfl
@[simp] theorem sfAdamWZ_zero : sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ 0 = x₁ := by rfl
@[simp] theorem sfAdamWX_one : sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ 1 = x₁ := by rfl
@[simp] theorem sfAdamWZ_one : sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ 1 = x₁ := by rfl
@[simp] theorem sfAdamWV_zero : sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ 0 = 0 := by rfl

@[simp] theorem sfAdamWY_zero : sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ 0 = x₁ := by
  rw [sfAdamWY_def, sfAdamWZ_zero, sfAdamWX_zero, ← add_smul, sub_add_cancel, one_smul]

@[simp] theorem sfAdamWY_one : sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ 1 = x₁ := by
  rw [sfAdamWY_def, sfAdamWZ_one, sfAdamWX_one, ← add_smul, sub_add_cancel, one_smul]

@[simp] theorem sfAdamWVHat_zero : sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ 0 = 0 := by
  rw [sfAdamWVHat_def, sfAdamWV_zero, smul_zero]

@[simp] theorem sfAdamWVHat_apply (t : ℕ) (i : ι) :
    sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t i =
      sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t i / (1 - β₂ ^ t) := by
  rw [sfAdamWVHat_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Second-moment update of `SF-AdamW`. -/
theorem sfAdamWV_succ (t : ℕ) :
    sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ (t + 1) =
      β₂ • sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t + (1 - β₂) • WithLp.toLp 2 (fun i ↦
        (g (t + 1) (sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ (t + 1)) i) ^ 2) := by rfl

/-- Base-iterate update of `SF-AdamW` for $t \ge 1$. -/
theorem sfAdamWZ_succ {t : ℕ} (ht : 1 ≤ t) :
    sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ (t + 1) =
      sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ t -
        sfWarmupLR γ T_warmup t • WithLp.toLp 2 (fun i ↦
          g t (sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ t) i /
            (Real.sqrt (sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t i) + eps)) -
        (sfWarmupLR γ T_warmup t * lam) • sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ t := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- Averaged-iterate update of `SF-AdamW` for $t \ge 1$. -/
theorem sfAdamWX_succ {t : ℕ} (ht : 1 ≤ t) :
    sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ (t + 1) =
      (1 - sfAdamWWeight γ T_warmup t) • sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ t +
        sfAdamWWeight γ T_warmup t • sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ (t + 1) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

end VanillaAdamW

/-- Coordinatewise non-negativity of $\mathbf{v}_t$ in `SF-AdamW` for $\beta_2 \in [0, 1]$. -/
theorem sfAdamWV_nonneg (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ : ℝ) {β₂ : ℝ} (eps : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (t : ℕ) (i : ι) :
    0 ≤ sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t i :=
  sfAdamWIter_v_nonneg g γ lam T_warmup β₁ eps (sfAdamWWeight γ T_warmup) x₁ hβ₂₀ hβ₂₁ t i

/-- Coordinatewise non-negativity of $\hat{\mathbf{v}}_t$ in `SF-AdamW` for $\beta_2 \in [0, 1)$
and $t \ge 1$. -/
theorem sfAdamWVHat_nonneg (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ : ℝ) {β₂ : ℝ} (eps : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    0 ≤ sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t i := by
  rw [sfAdamWVHat_apply]
  exact div_nonneg (sfAdamWV_nonneg g γ lam T_warmup β₁ eps x₁ hβ₂₀ hβ₂₁.le t i)
    (sub_pos.mpr (pow_lt_one₀ hβ₂₀ hβ₂₁ (Nat.one_le_iff_ne_zero.mp ht))).le

/-- Positivity of `SF-AdamW` denominator $\sqrt{\hat{v}_{t,i}} + \epsilon$ ($\epsilon > 0$). -/
theorem sfAdamW_denom_pos (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ β₂ : ℝ) {eps : ℝ} (x₁ : EuclideanSpace ℝ ι)
    (heps : 0 < eps) (t : ℕ) (i : ι) :
    0 < Real.sqrt (sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t i) + eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

section RefinedAdamW

variable (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (γ lam T_warmup β₁ β₂ eps C : ℝ) (x₁ : EuclideanSpace ℝ ι)

/-- Averaged iterate sequence $\mathbf{x}_t$ of `Refined SF-AdamW` with parameter $C$. -/
noncomputable def sfRefinedAdamWX (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfRefinedAdamWWeight γ T_warmup β₁ C) x₁ (t - 1)).1

/-- Base iterate sequence $\mathbf{z}_t$ of `Refined SF-AdamW` initialized at $\mathbf{x}_1$. -/
noncomputable def sfRefinedAdamWZ (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfRefinedAdamWWeight γ T_warmup β₁ C) x₁ (t - 1)).2.1

/-- Evaluation sequence $\mathbf{y}_t = (1 - \beta_1)\mathbf{z}_t + \beta_1\mathbf{x}_t$ of
`Refined SF-AdamW`. -/
noncomputable def sfRefinedAdamWY (t : ℕ) : EuclideanSpace ℝ ι :=
  (1 - β₁) • sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ t +
    β₁ • sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ t

/-- Second-moment sequence $\mathbf{v}_t$ of `Refined SF-AdamW` ($\mathbf{v}_0 = 0$). -/
noncomputable def sfRefinedAdamWV (t : ℕ) : EuclideanSpace ℝ ι :=
  (sfAdamWIter g γ lam T_warmup β₁ β₂ eps (sfRefinedAdamWWeight γ T_warmup β₁ C) x₁ t).2.2

/-- Bias-corrected second-moment sequence $\hat{\mathbf{v}}_t = (1 - \beta_2^t)^{-1}\mathbf{v}_t$
of `Refined SF-AdamW`. -/
noncomputable def sfRefinedAdamWVHat (t : ℕ) : EuclideanSpace ℝ ι :=
  (1 - β₂ ^ t)⁻¹ • sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ t

theorem sfRefinedAdamWY_def (t : ℕ) : sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ t =
    (1 - β₁) • sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ t +
      β₁ • sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ t := by rfl

theorem sfRefinedAdamWVHat_def (t : ℕ) : sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ t =
    (1 - β₂ ^ t)⁻¹ • sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ t := by rfl

@[simp] theorem sfRefinedAdamWX_zero :
    sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ 0 = x₁ := by rfl
@[simp] theorem sfRefinedAdamWZ_zero :
    sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ 0 = x₁ := by rfl
@[simp] theorem sfRefinedAdamWX_one :
    sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ 1 = x₁ := by rfl
@[simp] theorem sfRefinedAdamWZ_one :
    sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ 1 = x₁ := by rfl
@[simp] theorem sfRefinedAdamWV_zero :
    sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ 0 = 0 := by rfl

@[simp] theorem sfRefinedAdamWY_zero :
    sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ 0 = x₁ := by
  rw [sfRefinedAdamWY_def, sfRefinedAdamWZ_zero, sfRefinedAdamWX_zero, ← add_smul, sub_add_cancel,
    one_smul]

@[simp] theorem sfRefinedAdamWY_one :
    sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ 1 = x₁ := by
  rw [sfRefinedAdamWY_def, sfRefinedAdamWZ_one, sfRefinedAdamWX_one, ← add_smul, sub_add_cancel,
    one_smul]

@[simp] theorem sfRefinedAdamWVHat_zero :
    sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ 0 = 0 := by
  rw [sfRefinedAdamWVHat_def, sfRefinedAdamWV_zero, smul_zero]

@[simp] theorem sfRefinedAdamWVHat_apply (t : ℕ) (i : ι) :
    sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ t i =
      sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ t i / (1 - β₂ ^ t) := by
  rw [sfRefinedAdamWVHat_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Second-moment update of `Refined SF-AdamW`. -/
theorem sfRefinedAdamWV_succ (t : ℕ) :
    sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ (t + 1) =
      β₂ • sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ t + (1 - β₂) • WithLp.toLp 2 (fun i ↦
        (g (t + 1) (sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ (t + 1)) i) ^ 2) := by rfl

/-- Base-iterate update of `Refined SF-AdamW` for $t \ge 1$. -/
theorem sfRefinedAdamWZ_succ {t : ℕ} (ht : 1 ≤ t) :
    sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ (t + 1) =
      sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ t -
        sfWarmupLR γ T_warmup t • WithLp.toLp 2 (fun i ↦
          g t (sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ t) i /
            (Real.sqrt (sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ t i) + eps)) -
        (sfWarmupLR γ T_warmup t * lam) • sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps C x₁ t := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- Averaged-iterate update of `Refined SF-AdamW` for $t \ge 1$. -/
theorem sfRefinedAdamWX_succ {t : ℕ} (ht : 1 ≤ t) :
    sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ (t + 1) =
      (1 - sfRefinedAdamWWeight γ T_warmup β₁ C t) •
          sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps C x₁ t +
        sfRefinedAdamWWeight γ T_warmup β₁ C t •
          sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps C x₁ (t + 1) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

end RefinedAdamW

/-- Coordinatewise non-negativity of $\mathbf{v}_t$ in `Refined SF-AdamW` for
$\beta_2 \in [0, 1]$. -/
theorem sfRefinedAdamWV_nonneg (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ : ℝ) {β₂ : ℝ} (eps C : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (t : ℕ) (i : ι) :
    0 ≤ sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps C x₁ t i :=
  sfAdamWIter_v_nonneg g γ lam T_warmup β₁ eps (sfRefinedAdamWWeight γ T_warmup β₁ C) x₁
    hβ₂₀ hβ₂₁ t i

/-- Coordinatewise non-negativity of $\hat{\mathbf{v}}_t$ in `Refined SF-AdamW` for
$\beta_2 \in [0, 1)$ and $t \ge 1$. -/
theorem sfRefinedAdamWVHat_nonneg (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ : ℝ) {β₂ : ℝ} (eps C : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    0 ≤ sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ t i := by
  rw [sfRefinedAdamWVHat_apply]
  exact div_nonneg (sfRefinedAdamWV_nonneg g γ lam T_warmup β₁ eps C x₁ hβ₂₀ hβ₂₁.le t i)
    (sub_pos.mpr (pow_lt_one₀ hβ₂₀ hβ₂₁ (Nat.one_le_iff_ne_zero.mp ht))).le

/-- Positivity of the `Refined SF-AdamW` denominator $\sqrt{\hat{v}_{t,i}} + \epsilon$ for
$\epsilon > 0$. -/
theorem sfRefinedAdamW_denom_pos (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup β₁ β₂ : ℝ) {eps : ℝ} (C : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (heps : 0 < eps) (t : ℕ) (i : ι) :
    0 < Real.sqrt (sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps C x₁ t i) + eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

/-- Setting $C = 1 / (1 - \beta_1)$ ($\beta_1 \neq 1$) in `Refined SF-AdamW` recovers every
iterate stream $(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t, \mathbf{v}_t, \hat{\mathbf{v}}_t)$ of
vanilla `SF-AdamW` identically for all $t \in \mathbb{N}$. -/
theorem sfRefinedAdamW_inv_one_sub_eq_sfAdamW (g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ lam T_warmup : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 1) (β₂ eps : ℝ)
    (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
        sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ t ∧
      sfRefinedAdamWY g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
        sfAdamWY g γ lam T_warmup β₁ β₂ eps x₁ t ∧
      sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
        sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ t ∧
      sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
        sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t ∧
      sfRefinedAdamWVHat g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
        sfAdamWVHat g γ lam T_warmup β₁ β₂ eps x₁ t := by
  have hc : ∀ s, 1 ≤ s →
      sfRefinedAdamWWeight γ T_warmup β₁ (1 / (1 - β₁)) s = sfAdamWWeight γ T_warmup s :=
    fun s _ ↦ sfRefinedAdamWWeight_inv_one_sub γ T_warmup hβ₁ s
  have h1 := sfAdamWIter_congr_cNext g γ lam T_warmup β₁ β₂ eps hc x₁ (t - 1)
  have h2 := sfAdamWIter_congr_cNext g γ lam T_warmup β₁ β₂ eps hc x₁ t
  have hx : sfRefinedAdamWX g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
      sfAdamWX g γ lam T_warmup β₁ β₂ eps x₁ t := congrArg Prod.fst h1
  have hz : sfRefinedAdamWZ g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
      sfAdamWZ g γ lam T_warmup β₁ β₂ eps x₁ t := congrArg (fun p ↦ p.2.1) h1
  have hv : sfRefinedAdamWV g γ lam T_warmup β₁ β₂ eps (1 / (1 - β₁)) x₁ t =
      sfAdamWV g γ lam T_warmup β₁ β₂ eps x₁ t := congrArg (fun p ↦ p.2.2) h2
  exact ⟨hx, by rw [sfRefinedAdamWY_def, sfAdamWY_def, hz, hx], hz, hv,
    by rw [sfRefinedAdamWVHat_def, sfAdamWVHat_def, hv]⟩

end AdamWCore

/-! ### Exact Reduction and Power-Law Asymptotics of Refined Averaging Weights -/

/-- Exact $(1 - \beta)$-canceled product formula for $\alpha_t$ under `refinedWeight β C`
($\beta \neq 1$). -/
theorem sfAlpha_refinedWeight_eq {β C : ℝ} (hβ : β ≠ 1) (T t : ℕ) :
    sfAlpha β (refinedWeight β C) T t =
      ((C / (t : ℝ)) / (1 - (1 - β) * C / (t : ℝ) + C / (t : ℝ))) *
        ∏ s ∈ Finset.Icc (t + 1) T,
          (1 - (1 - β) * C / (s : ℝ)) / (1 + β * C / (s : ℝ)) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [sfAlpha_def]; congr 1
  · rw [sfWeightDenom_def, refinedWeight_def]
    have hlead : (1 - β) * C / (t : ℝ) = (1 - β) * (C / (t : ℝ)) := mul_div_assoc (1 - β) C _
    have hden : (1 - (1 - β) * C / (t : ℝ)) * (1 - β) + (1 - β) * C / (t : ℝ) =
        (1 - β) * (1 - (1 - β) * C / (t : ℝ) + C / (t : ℝ)) := by ring
    rw [hden, hlead, mul_div_mul_left _ _ h1β]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [sfWeightDenom_def, refinedWeight_def]
    have hnum : (1 - (1 - β) * C / (s : ℝ)) * (1 - β) =
        (1 - β) * (1 - (1 - β) * C / (s : ℝ)) := by ring
    have hden : (1 - (1 - β) * C / (s : ℝ)) * (1 - β) + (1 - β) * C / (s : ℝ) =
        (1 - β) * (1 + β * C / (s : ℝ)) := by ring
    rw [hden, hnum, mul_div_mul_left _ _ h1β]

/-- Simplified rational product formula
$\alpha_t = \frac{C}{t + \beta C} \prod_{s = t + 1}^T \frac{s - (1 - \beta) C}{s + \beta C}$ for
$t \ge 1$ and $\beta \neq 1$. -/
theorem sfAlpha_refinedWeight_eq_div {β C : ℝ} (hβ : β ≠ 1) (T : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    sfAlpha β (refinedWeight β C) T t =
      (C / ((t : ℝ) + β * C)) *
        ∏ s ∈ Finset.Icc (t + 1) T, ((s : ℝ) - (1 - β) * C) / ((s : ℝ) + β * C) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [sfAlpha_refinedWeight_eq hβ T t]; congr 1
  · have hden : 1 - (1 - β) * C / (t : ℝ) + C / (t : ℝ) = ((t : ℝ) + β * C) / (t : ℝ) := by
      field_simp [ht0]; ring
    rw [hden, div_div_div_cancel_right₀ ht0]
  · refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have hnum : 1 - (1 - β) * C / (s : ℝ) = ((s : ℝ) - (1 - β) * C) / (s : ℝ) := by field_simp
    have hden : 1 + β * C / (s : ℝ) = ((s : ℝ) + β * C) / (s : ℝ) := by field_simp
    rw [hnum, hden, div_div_div_cancel_right₀ hs0]

/-- Setting $C = 1 / (1 - \beta)$ ($\beta \neq 1$) recovers `sfAlpha β vanillaWeight`. -/
theorem sfAlpha_refinedWeight_inv_one_sub {β : ℝ} (hβ : β ≠ 1) (T t : ℕ) :
    sfAlpha β (refinedWeight β (1 / (1 - β))) T t = sfAlpha β vanillaWeight T t := by
  rw [funext (refinedWeight_inv_one_sub hβ)]

/-- At $\beta = 0$ and $C = 1$, every weight $\alpha_t$ ($1 \le t \le T$) equals $1 / T$. -/
theorem sfAlpha_refinedWeight_zero_one {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    sfAlpha 0 (refinedWeight 0 1) T t = 1 / (T : ℝ) := by
  induction T, htT using Nat.le_induction with
  | base =>
    rw [sfAlpha_refinedWeight_eq_div zero_ne_one t ht, Finset.Icc_eq_empty (by omega),
      Finset.prod_empty]; ring
  | succ k hk ih =>
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    rw [sfAlpha_refinedWeight_eq_div zero_ne_one (k + 1) ht,
      Finset.prod_Icc_succ_top (Nat.succ_le_succ hk), ← mul_assoc,
      ← sfAlpha_refinedWeight_eq_div zero_ne_one k ht, ih]
    push_cast; field_simp [hk0]; ring

/-- Target power-law averaging weight profile $\frac{C}{T}(t / T)^{C - 1}$. -/
noncomputable def refinedPowerLawWeight (C : ℝ) (T t : ℕ) : ℝ :=
  (C / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) ^ (C - 1)

theorem refinedPowerLawWeight_def (C : ℝ) (T t : ℕ) :
    refinedPowerLawWeight C T t = (C / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) ^ (C - 1) := by rfl

/-- Strict positivity of `refinedPowerLawWeight C T t` for $C > 0$ and $1 \le t \le T$. -/
theorem refinedPowerLawWeight_pos {C : ℝ} (hC : 0 < C) {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    0 < refinedPowerLawWeight C T t := by
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  have hT' : (0 : ℝ) < (T : ℝ) := ht'.trans_le (by exact_mod_cast htT)
  rw [refinedPowerLawWeight_def]
  exact mul_pos (div_pos hC hT') (Real.rpow_pos_of_pos (div_pos ht' hT') (C - 1))

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : -1 / 2 ≤ x) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) - x ≤ 2 * x ^ 2 := by
    nlinarith [Real.log_le_sub_one_of_pos hpos, sq_nonneg x]
  have hlow : -(2 * x ^ 2) ≤ Real.log (1 + x) - x := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hfrac : 1 - (1 + x)⁻¹ = x - x ^ 2 / (1 + x) := by field_simp [hpos.ne']; ring
    have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

private lemma sum_neg_log_one_sub_inv_Icc {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    ∑ s ∈ Finset.Icc (t + 1) T, (-Real.log (1 - 1 / (s : ℝ))) =
      Real.log (T : ℝ) - Real.log (t : ℝ) := by
  induction T, htT using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (ht.trans hk)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hk), ih]
    have h1 : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [h1, Real.log_div hk_pos.ne' hk1_pos.ne']; ring

private lemma sum_inv_sq_Icc_le {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    ∑ s ∈ Finset.Icc (t + 1) T, 1 / (s : ℝ) ^ 2 ≤ 1 / (t : ℝ) := by
  have htel : ∑ s ∈ Finset.Icc (t + 1) T, (1 / ((s : ℝ) - 1) - 1 / (s : ℝ)) =
      1 / (t : ℝ) - 1 / (T : ℝ) := by
    induction T, htT using Nat.le_induction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ k hk ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hk), ih]; push_cast; ring
  have hterm : ∀ s ∈ Finset.Icc (t + 1) T,
      1 / (s : ℝ) ^ 2 ≤ 1 / ((s : ℝ) - 1) - 1 / (s : ℝ) := by
    intro s hs
    have hs_ge : (2 : ℝ) ≤ (s : ℝ) := by
      have : 2 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      exact_mod_cast this
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have hdiff : 1 / ((s : ℝ) - 1) - 1 / (s : ℝ) = 1 / (((s : ℝ) - 1) * (s : ℝ)) := by
      field_simp [hs1_pos.ne', hs_pos.ne']; ring
    rw [hdiff]; exact one_div_le_one_div_of_le (mul_pos hs1_pos hs_pos) (by nlinarith)
  linarith [Finset.sum_le_sum hterm, (by positivity : 0 ≤ 1 / (T : ℝ))]

/-- Non-asymptotic logarithmic error bound: for $\beta \in [0, 1)$, $C > 0$, $t \le T$, and
$t > 2 \max((1 - \beta) C, \max(\beta C, 1))$, both `sfAlpha β (refinedWeight β C) T t` and
`refinedPowerLawWeight C T t` are strictly positive and their log-ratio is bounded by
$(2 C^2 + 3 C) / t$. -/
theorem sfAlpha_refinedWeight_log_approx_bound {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) {T t : ℕ}
    (ht : 2 * max ((1 - β) * C) (max (β * C) 1) < (t : ℝ)) (htT : t ≤ T) :
    0 < sfAlpha β (refinedWeight β C) T t ∧
      0 < refinedPowerLawWeight C T t ∧
      |Real.log (sfAlpha β (refinedWeight β C) T t / refinedPowerLawWeight C T t)| ≤
        (2 * C ^ 2 + 3 * C) / (t : ℝ) := by
  have hmax1 : 1 ≤ max ((1 - β) * C) (max (β * C) 1) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hmax_a : (1 - β) * C ≤ max ((1 - β) * C) (max (β * C) 1) := le_max_left _ _
  have ht_gt2 : (2 : ℝ) < (t : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : 1 ≤ t := by
    by_contra hlt; have h0 : t = 0 := by omega
    subst h0; norm_num at ht_gt2
  have hT_pos : (0 : ℝ) < (T : ℝ) := ht_pos.trans_le (by exact_mod_cast htT)
  set a := (1 - β) * C
  set b := β * C
  have ha_pos : 0 < a := mul_pos (sub_pos.mpr hβ₁) hC
  have hb_nonneg : 0 ≤ b := mul_nonneg hβ₀ hC.le
  have hab_sum : a + b = C := by simp [a, b]; ring
  have hab_sq : 2 * a ^ 2 + 2 * b ^ 2 ≤ 2 * C ^ 2 := by
    nlinarith [mul_nonneg ha_pos.le hb_nonneg, hab_sum]
  have hlead_den : 0 < 1 + b / (t : ℝ) := by positivity
  have hfac_pos : ∀ s ∈ Finset.Icc (t + 1) T, 0 < 1 - a / (s : ℝ) ∧ 0 < 1 + b / (s : ℝ) := by
    intro s hs
    have hs_gt : (t : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := ht_pos.trans hs_gt
    have ha_lt : a / (s : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hs_pos two_pos]; linarith
    exact ⟨by linarith, by positivity⟩
  have halpha_eq : sfAlpha β (refinedWeight β C) T t =
      ((C / (t : ℝ)) / (1 + b / (t : ℝ))) *
        ∏ s ∈ Finset.Icc (t + 1) T, (1 - a / (s : ℝ)) / (1 + b / (s : ℝ)) := by
    rw [sfAlpha_refinedWeight_eq hβ₁.ne T t]
    have hd : 1 - (1 - β) * C / (t : ℝ) + C / (t : ℝ) = 1 + b / (t : ℝ) := by simp [b]; ring
    rw [hd]
  have hprod_pos : 0 < ∏ s ∈ Finset.Icc (t + 1) T, (1 - a / (s : ℝ)) / (1 + b / (s : ℝ)) :=
    Finset.prod_pos fun s hs ↦ div_pos (hfac_pos s hs).1 (hfac_pos s hs).2
  have hCt_pos : 0 < C / (t : ℝ) := div_pos hC ht_pos
  have halpha_pos : 0 < sfAlpha β (refinedWeight β C) T t := by
    rw [halpha_eq]; exact mul_pos (div_pos hCt_pos hlead_den) hprod_pos
  have hpow_pos : 0 < refinedPowerLawWeight C T t := refinedPowerLawWeight_pos hC ht1 htT
  refine ⟨halpha_pos, hpow_pos, ?_⟩
  let d (s : ℕ) : ℝ :=
    Real.log (1 - a / (s : ℝ)) - Real.log (1 + b / (s : ℝ)) - C * Real.log (1 - 1 / (s : ℝ))
  have hlog_alpha : Real.log (sfAlpha β (refinedWeight β C) T t) =
      Real.log (C / (t : ℝ)) - Real.log (1 + b / (t : ℝ)) +
        ∑ s ∈ Finset.Icc (t + 1) T,
          (Real.log (1 - a / (s : ℝ)) - Real.log (1 + b / (s : ℝ))) := by
    rw [halpha_eq, Real.log_mul (div_pos hCt_pos hlead_den).ne' hprod_pos.ne',
      Real.log_div hCt_pos.ne' hlead_den.ne',
      Real.log_prod (fun s hs ↦ (div_pos (hfac_pos s hs).1 (hfac_pos s hs).2).ne')]
    exact congrArg _ (Finset.sum_congr rfl fun s hs ↦
      Real.log_div (hfac_pos s hs).1.ne' (hfac_pos s hs).2.ne')
  have hlog_pow : Real.log (refinedPowerLawWeight C T t) =
      Real.log (C / (t : ℝ)) + ∑ s ∈ Finset.Icc (t + 1) T, C * Real.log (1 - 1 / (s : ℝ)) := by
    rw [refinedPowerLawWeight_def, Real.log_mul (div_pos hC hT_pos).ne'
        (Real.rpow_pos_of_pos (div_pos ht_pos hT_pos) (C - 1)).ne',
      Real.log_rpow (div_pos ht_pos hT_pos), Real.log_div hC.ne' hT_pos.ne',
      Real.log_div ht_pos.ne' hT_pos.ne', Real.log_div hC.ne' ht_pos.ne']
    have hsum := congrArg (fun x ↦ -C * x) (sum_neg_log_one_sub_inv_Icc ht1 htT)
    simp only [Finset.mul_sum, mul_neg, neg_mul, neg_neg] at hsum; linarith
  have hlog_ratio : Real.log (sfAlpha β (refinedWeight β C) T t / refinedPowerLawWeight C T t) =
      -Real.log (1 + b / (t : ℝ)) + ∑ s ∈ Finset.Icc (t + 1) T, d s := by
    rw [Real.log_div halpha_pos.ne' hpow_pos.ne', hlog_alpha, hlog_pow]
    simp only [d, Finset.sum_sub_distrib]; ring
  have hlead_bound : |-Real.log (1 + b / (t : ℝ))| ≤ C / (t : ℝ) := by
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg hb_nonneg ht_pos.le]))]
    have hle_bt : Real.log (1 + b / (t : ℝ)) ≤ b / (t : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlead_den]
    exact hle_bt.trans (div_le_div_of_nonneg_right (by linarith [ha_pos]) ht_pos.le)
  have hterm_bound : ∀ s ∈ Finset.Icc (t + 1) T,
      |d s| ≤ (2 * C ^ 2 + 2 * C) * (1 / (s : ℝ) ^ 2) := by
    intro s hs
    have hs_gt : (t : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := ht_pos.trans hs_gt
    have ha_half : -1 / 2 ≤ -(a / (s : ℝ)) := by
      have : a / (s : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hs_pos two_pos]; linarith
      linarith
    have hb_half : -1 / 2 ≤ b / (s : ℝ) := by linarith [div_nonneg hb_nonneg hs_pos.le]
    have h1_half : -1 / 2 ≤ -(1 / (s : ℝ)) := by
      have : 1 / (s : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hs_pos two_pos]; linarith
      linarith
    have hdecomp : d s = (Real.log (1 + -(a / (s : ℝ))) - -(a / (s : ℝ))) -
          (Real.log (1 + b / (s : ℝ)) - b / (s : ℝ)) -
          C * (Real.log (1 + -(1 / (s : ℝ))) - -(1 / (s : ℝ))) := by
      have hlin : -(a / (s : ℝ)) - b / (s : ℝ) - C * -(1 / (s : ℝ)) = 0 := by rw [← hab_sum]; ring
      dsimp only [d]; linear_combination -hlin
    have htri : |d s| ≤ |Real.log (1 + -(a / (s : ℝ))) - -(a / (s : ℝ))| +
          |Real.log (1 + b / (s : ℝ)) - b / (s : ℝ)| +
          C * |Real.log (1 + -(1 / (s : ℝ))) - -(1 / (s : ℝ))| := by
      rw [hdecomp]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hC]
      linarith [abs_sub (Real.log (1 + -(a / (s : ℝ))) - -(a / (s : ℝ)))
        (Real.log (1 + b / (s : ℝ)) - b / (s : ℝ))]
    calc |d s|
        ≤ 2 * (-(a / (s : ℝ))) ^ 2 + 2 * (b / (s : ℝ)) ^ 2 +
            C * (2 * (-(1 / (s : ℝ))) ^ 2) := by
          linarith [abs_log_one_add_sub_le ha_half, abs_log_one_add_sub_le hb_half,
            mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le h1_half) hC.le]
      _ = (2 * a ^ 2 + 2 * b ^ 2 + 2 * C) * (1 / (s : ℝ) ^ 2) := by ring
      _ ≤ (2 * C ^ 2 + 2 * C) * (1 / (s : ℝ) ^ 2) := by gcongr
  have hsum_bound : |∑ s ∈ Finset.Icc (t + 1) T, d s| ≤ (2 * C ^ 2 + 2 * C) / (t : ℝ) := by
    calc |∑ s ∈ Finset.Icc (t + 1) T, d s|
        ≤ ∑ s ∈ Finset.Icc (t + 1) T, (2 * C ^ 2 + 2 * C) * (1 / (s : ℝ) ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bound)
      _ = (2 * C ^ 2 + 2 * C) * ∑ s ∈ Finset.Icc (t + 1) T, 1 / (s : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * C ^ 2 + 2 * C) * (1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le ht1 htT) (by positivity)
      _ = (2 * C ^ 2 + 2 * C) / (t : ℝ) := mul_one_div _ _
  rw [hlog_ratio]; refine (abs_add_le _ _).trans ?_
  linarith [hlead_bound, hsum_bound,
    show C / (t : ℝ) + (2 * C ^ 2 + 2 * C) / (t : ℝ) = (2 * C ^ 2 + 3 * C) / (t : ℝ) by ring]

/-- Asymptotic power-law limit $T \alpha_{t(T)} \to C u^{C - 1}$ for `refinedWeight β C` as
$T \to \infty$ along any index sequence $t(T) \le T$ with $t(T) / T \to u > 0$. -/
theorem tendsto_mul_sfAlpha_refinedWeight {β C u : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) (hu₀ : 0 < u)
    {tSeq : ℕ → ℕ} (ht_le : ∀ᶠ T in atTop, tSeq T ≤ T)
    (ht_lim : Tendsto (fun T : ℕ ↦ (tSeq T : ℝ) / (T : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * sfAlpha β (refinedWeight β C) T (tSeq T))
      atTop (𝓝 (C * u ^ (C - 1))) := by
  have ht_atTop : Tendsto (fun T : ℕ ↦ (tSeq T : ℝ)) atTop atTop := by
    have hev : ∀ᶠ T : ℕ in atTop, (u / 2) * (T : ℝ) ≤ (tSeq T : ℝ) := by
      filter_upwards [ht_lim.eventually (eventually_gt_nhds (half_lt_self hu₀)),
        eventually_ge_atTop 1] with T hgt hT1
      exact le_of_lt ((lt_div_iff₀ (by exact_mod_cast hT1 : (0 : ℝ) < (T : ℝ))).mp hgt)
    exact tendsto_atTop_mono' atTop hev
      (Tendsto.const_mul_atTop (half_pos hu₀) tendsto_natCast_atTop_atTop)
  have herr_zero : Tendsto (fun T : ℕ ↦ (2 * C ^ 2 + 3 * C) / (tSeq T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht_atTop
  have herr_neg := herr_zero.neg; rw [neg_zero] at herr_neg
  have hev_bd := (ht_atTop.eventually_gt_atTop (2 * max ((1 - β) * C) (max (β * C) 1))).and ht_le
  have hlog_zero : Tendsto (fun T : ℕ ↦
      Real.log (sfAlpha β (refinedWeight β C) T (tSeq T) /
        refinedPowerLawWeight C T (tSeq T))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_neg herr_zero
      (hev_bd.mono fun _ h ↦
        neg_le_of_abs_le (sfAlpha_refinedWeight_log_approx_bound hβ₀ hβ₁ hC h.1 h.2).2.2)
      (hev_bd.mono fun _ h ↦
        le_of_abs_le (sfAlpha_refinedWeight_log_approx_bound hβ₀ hβ₁ hC h.1 h.2).2.2)
  have hratio_one : Tendsto (fun T : ℕ ↦
      sfAlpha β (refinedWeight β C) T (tSeq T) / refinedPowerLawWeight C T (tSeq T))
      atTop (𝓝 1) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_zero
    rw [Real.exp_zero] at hexp
    exact hexp.congr' (hev_bd.mono fun _ h ↦ by
      obtain ⟨ha, hp, _⟩ := sfAlpha_refinedWeight_log_approx_bound hβ₀ hβ₁ hC h.1 h.2
      exact Real.exp_log (div_pos ha hp))
  have hpow_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) * refinedPowerLawWeight C T (tSeq T))
      atTop (𝓝 (C * u ^ (C - 1))) := by
    have hrpow : Tendsto (fun T : ℕ ↦ ((tSeq T : ℝ) / (T : ℝ)) ^ (C - 1))
        atTop (𝓝 (u ^ (C - 1))) :=
      (Real.continuousAt_rpow_const u (C - 1) (Or.inl hu₀.ne')).tendsto.comp ht_lim
    refine (tendsto_const_nhds.mul hrpow).congr' ((eventually_ge_atTop 1).mono fun T hT1 ↦ ?_)
    have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    change C * ((tSeq T : ℝ) / (T : ℝ)) ^ (C - 1) = (T : ℝ) * refinedPowerLawWeight C T (tSeq T)
    rw [refinedPowerLawWeight_def]; field_simp [hT0]
  have hmul := hpow_lim.mul hratio_one; rw [mul_one] at hmul
  refine hmul.congr' (hev_bd.mono fun T h ↦ ?_)
  have hp_pos := (sfAlpha_refinedWeight_log_approx_bound hβ₀ hβ₁ hC h.1 h.2).2.1
  change (T : ℝ) * refinedPowerLawWeight C T (tSeq T) *
    (sfAlpha β (refinedWeight β C) T (tSeq T) / refinedPowerLawWeight C T (tSeq T)) = _
  rw [mul_assoc, mul_div_cancel₀ _ hp_pos.ne']

/-- Asymptotic $\beta$-decoupling: for any $\beta, \beta' \in [0, 1)$, the ratio of unrolled
refined weights `sfAlpha β (refinedWeight β C)` and `sfAlpha β' (refinedWeight β' C)` converges to
$1$ as $t(T) / T \to u > 0$. -/
theorem tendsto_sfAlpha_refinedWeight_div_sfAlpha_refinedWeight {β β' C u : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hβ'₀ : 0 ≤ β') (hβ'₁ : β' < 1) (hC : 0 < C) (hu₀ : 0 < u)
    {tSeq : ℕ → ℕ} (ht_le : ∀ᶠ T in atTop, tSeq T ≤ T)
    (ht_lim : Tendsto (fun T : ℕ ↦ (tSeq T : ℝ) / (T : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun T : ℕ ↦
      sfAlpha β (refinedWeight β C) T (tSeq T) / sfAlpha β' (refinedWeight β' C) T (tSeq T))
      atTop (𝓝 1) := by
  have hL_pos : 0 < C * u ^ (C - 1) := mul_pos hC (Real.rpow_pos_of_pos hu₀ (C - 1))
  have hdiv := (tendsto_mul_sfAlpha_refinedWeight hβ₀ hβ₁ hC hu₀ ht_le ht_lim).div
    (tendsto_mul_sfAlpha_refinedWeight hβ'₀ hβ'₁ hC hu₀ ht_le ht_lim) hL_pos.ne'
  rw [div_self hL_pos.ne'] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop 1).mono fun T hT1 ↦ ?_)
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  exact mul_div_mul_left _ _ hT0

/-- When $C > 1$, the limiting power-law density $u \mapsto C u^{C - 1}$ is strictly increasing on
$(0, 1]$, concentrating weight on recent iterates. -/
theorem strictMonoOn_refinedPowerLawDensity {C : ℝ} (hC : 1 < C) :
    StrictMonoOn (fun u : ℝ ↦ C * u ^ (C - 1)) (Set.Ioc 0 1) := fun _ ha _ _ hab ↦
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.1.le hab (sub_pos.mpr hC)) (zero_lt_one.trans hC)

/-- When $0 < C < 1$, the limiting power-law density $u \mapsto C u^{C - 1}$ strictly decreases
on $(0, 1]$, stretching weight toward early iterates. -/
theorem strictAntiOn_refinedPowerLawDensity {C : ℝ} (hC₀ : 0 < C) (hC₁ : C < 1) :
    StrictAntiOn (fun u : ℝ ↦ C * u ^ (C - 1)) (Set.Ioc 0 1) := fun _ ha _ _ hab ↦
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha.1 hab (sub_neg.mpr hC₁)) hC₀

/-- For $\beta < 1$, $C > 0$, and $t \ge (1 - \beta) C$, the unrolled averaging weights
`sfAlpha` of the clamped schedule $s \mapsto \min(\mathrm{refinedWeight}\;\beta\;C\;s, 1)$ coincide
with those of `refinedWeight β C`. -/
theorem sfAlpha_min_refinedWeight_eq_sfAlpha_refinedWeight {β C : ℝ}
    (hβ₁ : β < 1) (hC : 0 < C) {T t : ℕ} (ht : (1 - β) * C ≤ (t : ℝ)) :
    sfAlpha β (fun s ↦ min (refinedWeight β C s) 1) T t =
      sfAlpha β (refinedWeight β C) T t := by
  have hmin : ∀ s : ℕ, t ≤ s → min (refinedWeight β C s) 1 = refinedWeight β C s := by
    intro s hts
    have hle : (1 - β) * C ≤ (s : ℝ) := ht.trans (Nat.cast_le.mpr hts)
    have hs_pos : (0 : ℝ) < (s : ℝ) := (mul_pos (sub_pos.mpr hβ₁) hC).trans_le hle
    rw [refinedWeight_def]
    exact min_eq_left ((div_le_one hs_pos).mpr hle)
  rw [sfAlpha_def, sfAlpha_def, sfWeightDenom_def, sfWeightDenom_def, hmin t le_rfl]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [sfWeightDenom_def, sfWeightDenom_def, hmin s (Nat.le_of_succ_le (Finset.mem_Icc.mp hs).1)]

/-- Under the clamped schedule $s \mapsto \min(\mathrm{refinedWeight}\;\beta\;C\;s, 1)$ with
$\beta \in [0, 1)$, $C > 0$, $(1 - \beta) C \ge 1$, and $T \ge 1$, the unrolled weights sum to $1$
and $\mathbf{x}_T = \sum_{t=1}^T \alpha_t \mathbf{y}_t$ holds with zero initial remainder. -/
theorem sfX_min_refinedWeight_eq_sum_sfAlpha_sfY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (stepDir : ℕ → E → E) {β C : ℝ} (γ : ℝ) (x₁ : E) {T : ℕ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) (h1 : 1 ≤ (1 - β) * C) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, sfAlpha β (fun s ↦ min (refinedWeight β C s) 1) T t = 1) ∧
      sfX stepDir β γ (fun s ↦ min (refinedWeight β C s) 1) x₁ T =
        ∑ t ∈ Finset.Icc 1 T,
          sfAlpha β (fun s ↦ min (refinedWeight β C s) 1) T t •
            sfY stepDir β γ (fun s ↦ min (refinedWeight β C s) 1) x₁ t := by
  let c : ℕ → ℝ := fun s ↦ min (refinedWeight β C s) 1
  have hc₁ : c 1 = 1 := by
    dsimp only [c]
    rw [refinedWeight_def, Nat.cast_one, div_one, min_eq_right h1]
  have hc₀ : ∀ s, 0 ≤ c s := fun s ↦ by
    dsimp only [c]
    rw [refinedWeight_def]
    exact le_min (div_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁.le) hC.le) (Nat.cast_nonneg s))
      zero_le_one
  have hdenom : ∀ s ∈ Finset.Icc 2 T, sfWeightDenom β c s ≠ 0 := fun s _ ↦
    (sfWeightDenom_pos hβ₀ hβ₁ (hc₀ s)).ne'
  exact ⟨sum_sfAlpha_eq_one_of_c_one hT hc₁ hdenom,
    sfX_eq_sum_sfAlpha_sfY_of_c_one stepDir β γ c x₁ hT hc₁ hdenom⟩

/-- Asymptotic power-law limit $T \alpha_{t(T)} \to C u^{C - 1}$ for the clamped schedule
$s \mapsto \min(\mathrm{refinedWeight}\;\beta\;C\;s, 1)$ as $T \to \infty$ along any index
sequence $t(T) \le T$ with $t(T) / T \to u > 0$. -/
theorem tendsto_mul_sfAlpha_min_refinedWeight {β C u : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hC : 0 < C) (hu₀ : 0 < u)
    {tSeq : ℕ → ℕ} (ht_le : ∀ᶠ T in atTop, tSeq T ≤ T)
    (ht_lim : Tendsto (fun T : ℕ ↦ (tSeq T : ℝ) / (T : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun T : ℕ ↦
      (T : ℝ) * sfAlpha β (fun s ↦ min (refinedWeight β C s) 1) T (tSeq T))
      atTop (𝓝 (C * u ^ (C - 1))) := by
  have ht_atTop : Tendsto (fun T : ℕ ↦ (tSeq T : ℝ)) atTop atTop := by
    have hev : ∀ᶠ T : ℕ in atTop, (u / 2) * (T : ℝ) ≤ (tSeq T : ℝ) := by
      filter_upwards [ht_lim.eventually (eventually_gt_nhds (half_lt_self hu₀)),
        eventually_ge_atTop 1] with T hgt hT1
      exact le_of_lt ((lt_div_iff₀ (by exact_mod_cast hT1 : (0 : ℝ) < (T : ℝ))).mp hgt)
    exact tendsto_atTop_mono' atTop hev
      (Tendsto.const_mul_atTop (half_pos hu₀) tendsto_natCast_atTop_atTop)
  refine (tendsto_mul_sfAlpha_refinedWeight hβ₀ hβ₁ hC hu₀ ht_le ht_lim).congr' ?_
  filter_upwards [ht_atTop.eventually_ge_atTop ((1 - β) * C)] with T hT
  rw [sfAlpha_min_refinedWeight_eq_sfAlpha_refinedWeight hβ₁ hC hT]

end Papers.arxiv_2507_09846
