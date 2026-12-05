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

public import Papers.arxiv_2507_09846.Defs

/-!
# Momentum Reformulation and Implicit Weight Averaging for Schedule-Free Optimization

Momentum reformulation, implicit weight-averaging recursion, and closed-form unrolled averaging
weights for the Schedule-Free (`SF`) optimization method of `arXiv:2507.09846v4`, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».sfMomentum`, `Papers.«arxiv-2507.09846».sfSeqMomentum`: momentum
  sequence $\mathbf{m}_t = \gamma^{-1}(\mathbf{x}_t - \mathbf{z}_{t+1})$ ($t \ge 1$,
  $\mathbf{m}_0 = 0$).
- `Papers.«arxiv-2507.09846».sfMomentum_recurrence`,
  `Papers.«arxiv-2507.09846».sfY_succ_eq_momentum`,
  `Papers.«arxiv-2507.09846».eq_sfY_and_sfMomentum_of_reformulation`: equivalence between the
  $(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ iteration and the $(\mathbf{y}_t, \mathbf{m}_t)$
  momentum update.
- `Papers.«arxiv-2507.09846».sfWeightDenom`, `Papers.«arxiv-2507.09846».sfWeightDenom_smul_sfX`,
  `Papers.«arxiv-2507.09846».sfX_eq_weighted_avg_sfY`: implicit weight-averaging recursion
  expressing $\mathbf{x}_t$ in terms of $\mathbf{x}_{t-1}$ and $\mathbf{y}_t$.
- `Papers.«arxiv-2507.09846».sfAlpha`,
  `Papers.«arxiv-2507.09846».sfX_eq_prod_add_sum_sfAlpha_sfY`,
  `Papers.«arxiv-2507.09846».sfX_eq_sum_sfAlpha_sfY_of_c_one`,
  `Papers.«arxiv-2507.09846».sfX_vanillaWeight_eq_sum_sfAlpha_sfY`: closed-form unrolled
  averaging weights $\alpha_t$ and expansions of $\mathbf{x}_T$ over $\mathbf{y}_1, \dots,
  \mathbf{y}_T$.
- `Papers.«arxiv-2507.09846».counterexample_sfX_ne_sum_sfAlpha_refinedWeight_one`: boundary
  witness showing the nonzero initial $\mathbf{x}_1$ remainder term when $c_1 \neq 1$.

## Source correspondence

- `main.tex` lines 405–430 (`\label{eq:schefree_y}`,
  `\label{obs:sf_reformulation}`) and `appendix.tex` lines 340–377
  (`\label{appendix:sf_reformulation}`): momentum variable $\mathbf{m}_t$, momentum update on
  $\mathbf{y}_t$, and implicit weight averaging of $\mathbf{x}_t$.
- `main.tex` lines 462–468 (`\label{sec:refined}`) and
  `appendix.tex` lines 497–502 (`\label{appendix:refined}`):
  unrolled averaging weights $\alpha_t$ expressing $\mathbf{x}_T$ over past $\mathbf{y}_t$.
-/

public section

namespace Papers.arxiv_2507_09846

/-! ### Momentum Reformulation of Schedule-Free Dynamics -/

section MomentumReformulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Momentum sequence $\mathbf{m}_t = \gamma^{-1}(\mathbf{x}_t - \mathbf{z}_{t+1})$ for $t \ge 1$,
extended by $\mathbf{m}_0 = 0$, associated with the general Schedule-Free iteration. -/
noncomputable def sfMomentum (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  if t = 0 then 0 else γ⁻¹ • (sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ (t + 1))

theorem sfMomentum_def (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfMomentum stepDir β γ c x₁ t =
      if t = 0 then 0 else γ⁻¹ • (sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ (t + 1)) := by
  rfl

@[simp]
theorem sfMomentum_zero (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfMomentum stepDir β γ c x₁ 0 = 0 := by simp [sfMomentum_def]

/-- For $t \ge 1$, the momentum iterate equals $\gamma^{-1}(\mathbf{x}_t - \mathbf{z}_{t+1})$. -/
theorem sfMomentum_of_one_le (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) :
    sfMomentum stepDir β γ c x₁ t =
      γ⁻¹ • (sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ (t + 1)) := by
  simp [sfMomentum_def, Nat.one_le_iff_ne_zero.mp ht]

private lemma smul_sfMomentum_eq_sub (stepDir : ℕ → E → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    γ • sfMomentum stepDir β γ c x₁ t =
      sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ (t + 1) := by
  rw [sfMomentum_of_one_le stepDir β γ c x₁ ht, smul_smul, mul_inv_cancel₀ hγ, one_smul]

/-- Initial momentum step $\mathbf{m}_1 = \Delta_1$ when $\gamma \neq 0$. -/
theorem sfMomentum_one (stepDir : ℕ → E → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E) (hγ : γ ≠ 0) :
    sfMomentum stepDir β γ c x₁ 1 = stepDir 1 x₁ := by
  rw [sfMomentum_of_one_le stepDir β γ c x₁ le_rfl, sfZ_succ stepDir β γ c x₁ le_rfl,
    sfX_one, sfZ_one, sfY_one, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hγ, one_smul]

/-- Momentum recurrence $\mathbf{m}_t = (1 - c_t)\mathbf{m}_{t-1} + \Delta_t$ ($t \ge 1$,
$\gamma \neq 0$). -/
theorem sfMomentum_recurrence (stepDir : ℕ → E → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    sfMomentum stepDir β γ c x₁ t =
      (1 - c t) • sfMomentum stepDir β γ c x₁ (t - 1) + stepDir t (sfY stepDir β γ c x₁ t) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [sfMomentum_one stepDir β c x₁ hγ, Nat.sub_self, sfMomentum_zero, sfY_one,
      smul_zero, zero_add]
  · rw [sfMomentum_of_one_le stepDir β γ c x₁ ht,
      sfMomentum_of_one_le stepDir β γ c x₁ (by omega : 1 ≤ t - 1),
      show t - 1 + 1 = t by omega, sfZ_succ stepDir β γ c x₁ ht]
    have hsplit : sfZ stepDir β γ c x₁ t =
        (1 - c t) • sfZ stepDir β γ c x₁ t + c t • sfZ stepDir β γ c x₁ t := by
      rw [← add_smul, sub_add_cancel, one_smul]
    have hdiff : sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ t =
        (1 - c t) • (sfX stepDir β γ c x₁ (t - 1) - sfZ stepDir β γ c x₁ t) := by
      calc sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ t
          = ((1 - c t) • sfX stepDir β γ c x₁ (t - 1) + c t • sfZ stepDir β γ c x₁ t) -
              ((1 - c t) • sfZ stepDir β γ c x₁ t + c t • sfZ stepDir β γ c x₁ t) := by
            rw [← sfX_eq_recurrence stepDir β γ c x₁ ht, ← hsplit]
        _ = (1 - c t) • (sfX stepDir β γ c x₁ (t - 1) - sfZ stepDir β γ c x₁ t) := by
            rw [add_sub_add_right_eq_sub, smul_sub]
    have hsub : sfX stepDir β γ c x₁ t -
          (sfZ stepDir β γ c x₁ t - γ • stepDir t (sfY stepDir β γ c x₁ t)) =
        (sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ t) +
          γ • stepDir t (sfY stepDir β γ c x₁ t) := by abel
    rw [hsub, hdiff, smul_add, smul_smul, smul_smul, mul_comm γ⁻¹ (1 - c t), ← smul_smul,
      inv_mul_cancel₀ hγ, one_smul]

/-- Reformulated iterate update $\mathbf{y}_{t+1} = \mathbf{y}_t - \gamma \bigl(\beta c_{t+1}
\mathbf{m}_t + (1 - \beta)\Delta_t\bigr)$ for all $t \ge 1$ when $\gamma \neq 0$. -/
theorem sfY_succ_eq_momentum (stepDir : ℕ → E → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    sfY stepDir β γ c x₁ (t + 1) =
      sfY stepDir β γ c x₁ t -
        γ • ((β * c (t + 1)) • sfMomentum stepDir β γ c x₁ t +
          (1 - β) • stepDir t (sfY stepDir β γ c x₁ t)) := by
  have hx : sfX stepDir β γ c x₁ (t + 1) =
      sfX stepDir β γ c x₁ t - (c (t + 1) * γ) • sfMomentum stepDir β γ c x₁ t := by
    calc sfX stepDir β γ c x₁ (t + 1)
        = (1 - c (t + 1)) • sfX stepDir β γ c x₁ t + c (t + 1) • sfZ stepDir β γ c x₁ (t + 1) :=
          sfX_succ stepDir β γ c x₁ ht
      _ = sfX stepDir β γ c x₁ t -
            c (t + 1) • (sfX stepDir β γ c x₁ t - sfZ stepDir β γ c x₁ (t + 1)) := by
          rw [sub_smul, one_smul, smul_sub]; abel
      _ = sfX stepDir β γ c x₁ t - (c (t + 1) * γ) • sfMomentum stepDir β γ c x₁ t := by
          rw [← smul_sfMomentum_eq_sub stepDir β c x₁ hγ ht, smul_smul]
  rw [sfY_def stepDir β γ c x₁ (t + 1), hx, sfZ_succ stepDir β γ c x₁ ht,
    sfY_def stepDir β γ c x₁ t, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, show (1 - β) * γ = γ * (1 - β) by ring,
    show β * (c (t + 1) * γ) = γ * (β * c (t + 1)) by ring]
  abel

/-- Momentum sequence $\mathbf{m}_t$ driven by an explicit update sequence
$\Delta : \mathbb{N} \to E$. -/
noncomputable def sfSeqMomentum (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  sfMomentum (fun s _ ↦ Δ s) β γ c x₁ t

theorem sfSeqMomentum_def (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfSeqMomentum Δ β γ c x₁ t = sfMomentum (fun s _ ↦ Δ s) β γ c x₁ t := by rfl

@[simp]
theorem sfSeqMomentum_zero (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfSeqMomentum Δ β γ c x₁ 0 = 0 := sfMomentum_zero _ β γ c x₁

/-- Explicit difference formula for `sfSeqMomentum` when $t \ge 1$. -/
theorem sfSeqMomentum_of_one_le (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) :
    sfSeqMomentum Δ β γ c x₁ t = γ⁻¹ • (sfSeqX Δ β γ c x₁ t - sfSeqZ Δ β γ c x₁ (t + 1)) := by
  rw [sfSeqMomentum_def, sfSeqX_def, sfSeqZ_def, sfMomentum_of_one_le _ β γ c x₁ ht]

/-- Momentum recurrence $\mathbf{m}_t = (1 - c_t)\mathbf{m}_{t-1} + \Delta_t$ for explicit update
sequences when $\gamma \neq 0$. -/
theorem sfSeqMomentum_recurrence (Δ : ℕ → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    sfSeqMomentum Δ β γ c x₁ t = (1 - c t) • sfSeqMomentum Δ β γ c x₁ (t - 1) + Δ t := by
  rw [sfSeqMomentum_def, sfSeqMomentum_def]
  exact sfMomentum_recurrence (fun s _ ↦ Δ s) β c x₁ hγ ht

/-- Reformulated $\mathbf{y}_t$ update for explicit update sequences when $\gamma \neq 0$. -/
theorem sfSeqY_succ_eq_momentum (Δ : ℕ → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    sfSeqY Δ β γ c x₁ (t + 1) =
      sfSeqY Δ β γ c x₁ t -
        γ • ((β * c (t + 1)) • sfSeqMomentum Δ β γ c x₁ t + (1 - β) • Δ t) := by
  rw [sfSeqY_def, sfSeqY_def, sfSeqMomentum_def]
  exact sfY_succ_eq_momentum (fun s _ ↦ Δ s) β c x₁ hγ ht

/-- Converse equivalence of the momentum reformulation: any pair of sequences $(\mathbf{y}_t,
\mathbf{m}_t)$ initialized at $\mathbf{m}_0 = 0$, $\mathbf{y}_1 = \mathbf{x}_1$ and obeying the
reformulated momentum recurrences coincides with `(sfY, sfMomentum)` for all $t \ge 1$ when
$\gamma \neq 0$. -/
theorem eq_sfY_and_sfMomentum_of_reformulation
    (stepDir : ℕ → E → E) (β : ℝ) {γ : ℝ} (c : ℕ → ℝ) (x₁ : E)
    {m y : ℕ → E} (hm₀ : m 0 = 0) (hy₁ : y 1 = x₁)
    (hm_rec : ∀ t, 1 ≤ t → m t = (1 - c t) • m (t - 1) + stepDir t (y t))
    (hy_rec : ∀ t, 1 ≤ t →
      y (t + 1) = y t - γ • ((β * c (t + 1)) • m t + (1 - β) • stepDir t (y t)))
    (hγ : γ ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    y t = sfY stepDir β γ c x₁ t ∧ m t = sfMomentum stepDir β γ c x₁ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hy_eq : y 1 = sfY stepDir β γ c x₁ 1 := by rw [hy₁, sfY_one]
    refine ⟨hy_eq, ?_⟩
    rw [hm_rec 1 le_rfl, Nat.sub_self, hm₀, hy_eq, sfY_one, smul_zero, zero_add,
      sfMomentum_one stepDir β c x₁ hγ]
  | succ k hk ih =>
    obtain ⟨hyk, hmk⟩ := ih
    have hy_next : y (k + 1) = sfY stepDir β γ c x₁ (k + 1) := by
      rw [hy_rec k hk, hyk, hmk, ← sfY_succ_eq_momentum stepDir β c x₁ hγ hk]
    have hk1 : 1 ≤ k + 1 := Nat.le_add_right_of_le hk
    refine ⟨hy_next, ?_⟩
    rw [hm_rec (k + 1) hk1, sfMomentum_recurrence stepDir β c x₁ hγ hk1, Nat.add_sub_cancel,
      hmk, hy_next]

end MomentumReformulation

/-! ### Implicit Weight Averaging over Momentum Iterates -/

section ImplicitWeightAveraging

/-- Denominator $(1 - c_t)(1 - \beta) + c_t$ in the implicit weight-averaging formula expressing
$\mathbf{x}_t$ in terms of $\mathbf{x}_{t-1}$ and $\mathbf{y}_t$. -/
def sfWeightDenom (β : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - c t) * (1 - β) + c t

theorem sfWeightDenom_def (β : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    sfWeightDenom β c t = (1 - c t) * (1 - β) + c t := by rfl

private lemma sfWeightDenom_eq_one_sub_add_mul (β : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    sfWeightDenom β c t = (1 - β) + β * c t := by rw [sfWeightDenom_def]; ring

@[simp]
theorem sfWeightDenom_of_eq_one {β : ℝ} {c : ℕ → ℝ} {t : ℕ} (hc : c t = 1) :
    sfWeightDenom β c t = 1 := by rw [sfWeightDenom_def, hc]; ring

@[simp]
theorem sfWeightDenom_beta_zero (c : ℕ → ℝ) (t : ℕ) :
    sfWeightDenom 0 c t = 1 := by rw [sfWeightDenom_def]; ring

/-- `sfWeightDenom β c t` is strictly positive whenever $\beta \in [0, 1)$ and $c_t \ge 0$. -/
theorem sfWeightDenom_pos {β : ℝ} {c : ℕ → ℝ} {t : ℕ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc₀ : 0 ≤ c t) :
    0 < sfWeightDenom β c t := by
  calc (0 : ℝ) < 1 - β := sub_pos.mpr hβ₁
    _ ≤ (1 - β) + β * c t := le_add_of_nonneg_right (mul_nonneg hβ₀ hc₀)
    _ = sfWeightDenom β c t := (sfWeightDenom_eq_one_sub_add_mul β c t).symm

/-- `sfWeightDenom β c t` is strictly positive for any $\beta < 1$ whenever $c_t \in [0, 1]$. -/
theorem sfWeightDenom_pos_of_mem_Icc {β : ℝ} {c : ℕ → ℝ} {t : ℕ}
    (hβ₁ : β < 1) (hc₀ : 0 ≤ c t) (hc₁ : c t ≤ 1) :
    0 < sfWeightDenom β c t := by
  rcases eq_or_lt_of_le hc₀ with h0 | hpos
  · rw [sfWeightDenom_def, ← h0, sub_zero, one_mul, add_zero]; exact sub_pos.mpr hβ₁
  · rw [sfWeightDenom_def]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hβ₁.le)) hpos

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Denominator-cleared implicit weight-averaging identity
$\bigl((1 - c_t)(1 - \beta) + c_t\bigr)\mathbf{x}_t = (1 - c_t)(1 - \beta)\mathbf{x}_{t-1}
+ c_t \mathbf{y}_t$ valid for all $\beta, \gamma \in \mathbb{R}$ and $t \ge 1$. -/
theorem sfWeightDenom_smul_sfX (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) :
    sfWeightDenom β c t • sfX stepDir β γ c x₁ t =
      ((1 - c t) * (1 - β)) • sfX stepDir β γ c x₁ (t - 1) + c t • sfY stepDir β γ c x₁ t := by
  calc sfWeightDenom β c t • sfX stepDir β γ c x₁ t
      = (1 - β) • sfX stepDir β γ c x₁ t + (c t * β) • sfX stepDir β γ c x₁ t := by
        rw [sfWeightDenom_eq_one_sub_add_mul, mul_comm β (c t), add_smul]
    _ = (1 - β) • ((1 - c t) • sfX stepDir β γ c x₁ (t - 1) + c t • sfZ stepDir β γ c x₁ t) +
          (c t * β) • sfX stepDir β γ c x₁ t := by
        rw [← sfX_eq_recurrence stepDir β γ c x₁ ht]
    _ = ((1 - c t) * (1 - β)) • sfX stepDir β γ c x₁ (t - 1) + c t • sfY stepDir β γ c x₁ t := by
        rw [sfY_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_comm (1 - β) (1 - c t), mul_comm (1 - β) (c t)]
        abel

/-- Implicit weight-averaging representation
$\mathbf{x}_t = \frac{(1 - c_t)(1 - \beta)}{(1 - c_t)(1 - \beta) + c_t}\mathbf{x}_{t-1}
+ \frac{c_t}{(1 - c_t)(1 - \beta) + c_t}\mathbf{y}_t$ ($t \ge 1$, nonzero denominator). -/
theorem sfX_eq_weighted_avg_sfY (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) (hdenom : sfWeightDenom β c t ≠ 0) :
    sfX stepDir β γ c x₁ t =
      (((1 - c t) * (1 - β)) / sfWeightDenom β c t) • sfX stepDir β γ c x₁ (t - 1) +
        (c t / sfWeightDenom β c t) • sfY stepDir β γ c x₁ t := by
  calc sfX stepDir β γ c x₁ t
      = (sfWeightDenom β c t)⁻¹ • (sfWeightDenom β c t • sfX stepDir β γ c x₁ t) := by
        rw [smul_smul, inv_mul_cancel₀ hdenom, one_smul]
    _ = (((1 - c t) * (1 - β)) / sfWeightDenom β c t) • sfX stepDir β γ c x₁ (t - 1) +
          (c t / sfWeightDenom β c t) • sfY stepDir β γ c x₁ t := by
        rw [sfWeightDenom_smul_sfX stepDir β γ c x₁ ht, smul_add, smul_smul, smul_smul,
          inv_mul_eq_div, inv_mul_eq_div]

end ImplicitWeightAveraging

/-! ### Closed-Form Unrolled Averaging Weights -/

section UnrolledWeights

/-- Closed-form unrolled averaging weight
$\alpha_t = \frac{c_t}{(1 - c_t)(1 - \beta) + c_t}
\prod_{s = t + 1}^T \frac{(1 - c_s)(1 - \beta)}{(1 - c_s)(1 - \beta) + c_s}$ assigned to
$\mathbf{y}_t$ at horizon $T$. -/
noncomputable def sfAlpha (β : ℝ) (c : ℕ → ℝ) (T t : ℕ) : ℝ :=
  (c t / sfWeightDenom β c t) *
    ∏ s ∈ Finset.Icc (t + 1) T, ((1 - c s) * (1 - β)) / sfWeightDenom β c s

theorem sfAlpha_def (β : ℝ) (c : ℕ → ℝ) (T t : ℕ) :
    sfAlpha β c T t =
      (c t / sfWeightDenom β c t) *
        ∏ s ∈ Finset.Icc (t + 1) T, ((1 - c s) * (1 - β)) / sfWeightDenom β c s := by
  rfl

@[simp]
theorem sfAlpha_self (β : ℝ) (c : ℕ → ℝ) (T : ℕ) :
    sfAlpha β c T T = c T / sfWeightDenom β c T := by
  rw [sfAlpha_def, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]

/-- Advancing the horizon from $T$ to $T + 1$ rescales every weight $\alpha_t$ ($t \le T$) by
$\frac{(1 - c_{T+1})(1 - \beta)}{(1 - c_{T+1})(1 - \beta) + c_{T+1}}$. -/
theorem sfAlpha_succ_top {β : ℝ} {c : ℕ → ℝ} {T t : ℕ} (htT : t ≤ T) :
    sfAlpha β c (T + 1) t =
      (((1 - c (T + 1)) * (1 - β)) / sfWeightDenom β c (T + 1)) * sfAlpha β c T t := by
  rw [sfAlpha_def, sfAlpha_def, Finset.prod_Icc_succ_top (Nat.succ_le_succ htT)]; ring

/-- Each unrolled weight `sfAlpha β c T t` ($t \le T$) is non-negative when $\beta \le 1$ and
$c_s \in [0, 1]$ for all $s \in [t, T]$. -/
theorem sfAlpha_nonneg {β : ℝ} {c : ℕ → ℝ} {T t : ℕ}
    (htT : t ≤ T) (hβ₁ : β ≤ 1) (hc : ∀ s ∈ Finset.Icc t T, 0 ≤ c s ∧ c s ≤ 1) :
    0 ≤ sfAlpha β c T t := by
  have hβ_sub : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  obtain ⟨hct₀, hct₁⟩ := hc t (Finset.mem_Icc.mpr ⟨le_rfl, htT⟩)
  rw [sfAlpha_def]
  refine mul_nonneg (div_nonneg hct₀ ?_) (Finset.prod_nonneg fun s hs ↦ ?_)
  · rw [sfWeightDenom_def]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hct₁) hβ_sub) hct₀
  · rw [Finset.mem_Icc] at hs
    obtain ⟨hcs₀, hcs₁⟩ := hc s (Finset.mem_Icc.mpr ⟨Nat.le_of_succ_le hs.1, hs.2⟩)
    have hnum : 0 ≤ (1 - c s) * (1 - β) := mul_nonneg (sub_nonneg.mpr hcs₁) hβ_sub
    rw [sfWeightDenom_def]
    exact div_nonneg hnum (add_nonneg hnum hcs₀)

/-- Identity $\sum_{t=1}^T \alpha_t = 1 - \prod_{s=1}^T \frac{(1 - c_s)(1 - \beta)}
{(1 - c_s)(1 - \beta) + c_s}$ whenever all denominators on $[1, T]$ are nonzero. -/
theorem sum_sfAlpha_eq_one_sub_prod {β : ℝ} {c : ℕ → ℝ} {T : ℕ}
    (hdenom : ∀ s ∈ Finset.Icc 1 T, sfWeightDenom β c s ≠ 0) :
    ∑ t ∈ Finset.Icc 1 T, sfAlpha β c T t =
      1 - ∏ s ∈ Finset.Icc 1 T, ((1 - c s) * (1 - β)) / sfWeightDenom β c s := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hdenom_k : ∀ s ∈ Finset.Icc 1 k, sfWeightDenom β c s ≠ 0 := fun s hs ↦
      hdenom s (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩)
    have hdk1 : sfWeightDenom β c (k + 1) ≠ 0 :=
      hdenom (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [Finset.sum_Icc_succ_top (by omega), sfAlpha_self, Finset.prod_Icc_succ_top (by omega)]
    have hsum_scale : ∑ t ∈ Finset.Icc 1 k, sfAlpha β c (k + 1) t =
        (((1 - c (k + 1)) * (1 - β)) / sfWeightDenom β c (k + 1)) *
          ∑ t ∈ Finset.Icc 1 k, sfAlpha β c k t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ sfAlpha_succ_top (Finset.mem_Icc.mp ht).2
    have hunit : (((1 - c (k + 1)) * (1 - β)) / sfWeightDenom β c (k + 1)) +
        (c (k + 1) / sfWeightDenom β c (k + 1)) = 1 := by
      rw [← add_div, ← sfWeightDenom_def, div_self hdk1]
    rw [hsum_scale, ih hdenom_k]
    linear_combination hunit

private lemma denom_ne_zero_of_c_one {β : ℝ} {c : ℕ → ℝ} {T : ℕ}
    (hc₁ : c 1 = 1) (hdenom : ∀ s ∈ Finset.Icc 2 T, sfWeightDenom β c s ≠ 0) :
    ∀ s ∈ Finset.Icc 1 T, sfWeightDenom β c s ≠ 0 := by
  intro s hs; rw [Finset.mem_Icc] at hs
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [sfWeightDenom_of_eq_one hc₁]; exact one_ne_zero
  · exact hdenom s (Finset.mem_Icc.mpr ⟨hgt, hs.2⟩)

private lemma prod_eq_zero_of_c_one {β : ℝ} {c : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hc₁ : c 1 = 1) :
    ∏ s ∈ Finset.Icc 1 T, ((1 - c s) * (1 - β)) / sfWeightDenom β c s = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩) ?_
  rw [hc₁, sub_self, zero_mul, zero_div]

/-- When $c_1 = 1$ and $T \ge 1$, the unrolled weights $\alpha_1, \dots, \alpha_T$ sum to $1$. -/
theorem sum_sfAlpha_eq_one_of_c_one {β : ℝ} {c : ℕ → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hc₁ : c 1 = 1) (hdenom : ∀ s ∈ Finset.Icc 2 T, sfWeightDenom β c s ≠ 0) :
    ∑ t ∈ Finset.Icc 1 T, sfAlpha β c T t = 1 := by
  rw [sum_sfAlpha_eq_one_sub_prod (denom_ne_zero_of_c_one hc₁ hdenom),
    prod_eq_zero_of_c_one hT hc₁, sub_zero]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General unrolled representation of $\mathbf{x}_T$ ($T \ge 1$) for an arbitrary schedule
$\{c_t\}$, including the initial $\mathbf{x}_1$ remainder term. -/
theorem sfX_eq_prod_add_sum_sfAlpha_sfY (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {T : ℕ} (hT : 1 ≤ T) (hdenom : ∀ s ∈ Finset.Icc 1 T, sfWeightDenom β c s ≠ 0) :
    sfX stepDir β γ c x₁ T =
      (∏ s ∈ Finset.Icc 1 T, ((1 - c s) * (1 - β)) / sfWeightDenom β c s) • x₁ +
        ∑ t ∈ Finset.Icc 1 T, sfAlpha β c T t • sfY stepDir β γ c x₁ t := by
  induction T, hT using Nat.le_induction with
  | base =>
    have hd1 : sfWeightDenom β c 1 ≠ 0 := hdenom 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [sfX_eq_weighted_avg_sfY stepDir β γ c x₁ le_rfl hd1, Nat.sub_self, sfX_zero]
    simp [Finset.Icc_self]
  | succ k hk ih =>
    have hdenom_k : ∀ s ∈ Finset.Icc 1 k, sfWeightDenom β c s ≠ 0 := fun s hs ↦
      hdenom s (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩)
    have hdk1 : sfWeightDenom β c (k + 1) ≠ 0 :=
      hdenom (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_right_of_le hk, le_rfl⟩)
    rw [sfX_eq_weighted_avg_sfY stepDir β γ c x₁ (Nat.le_add_right_of_le hk) hdk1,
      Nat.add_sub_cancel, ih hdenom_k, smul_add, smul_smul, add_assoc,
      mul_comm (((1 - c (k + 1)) * (1 - β)) / sfWeightDenom β c (k + 1)),
      ← Finset.prod_Icc_succ_top (Nat.le_add_right_of_le hk)]
    congr 1
    rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hk), sfAlpha_self, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [smul_smul, ← sfAlpha_succ_top (Finset.mem_Icc.mp ht).2]

/-- When $c_1 = 1$ and $T \ge 1$, $\mathbf{x}_T = \sum_{t=1}^T \alpha_t \mathbf{y}_t$ holds
exactly with zero initial remainder. -/
theorem sfX_eq_sum_sfAlpha_sfY_of_c_one (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {T : ℕ} (hT : 1 ≤ T) (hc₁ : c 1 = 1)
    (hdenom : ∀ s ∈ Finset.Icc 2 T, sfWeightDenom β c s ≠ 0) :
    sfX stepDir β γ c x₁ T = ∑ t ∈ Finset.Icc 1 T, sfAlpha β c T t • sfY stepDir β γ c x₁ t := by
  rw [sfX_eq_prod_add_sum_sfAlpha_sfY stepDir β γ c x₁ hT (denom_ne_zero_of_c_one hc₁ hdenom),
    prod_eq_zero_of_c_one hT hc₁, zero_smul, zero_add]

/-- Under the standard schedule `vanillaWeight` ($c_t = 1 / t$) with $\beta \in [0, 1)$ and
$T \ge 1$, the weights $\alpha_t$ sum to $1$ and $\mathbf{x}_T = \sum_{t=1}^T \alpha_t
\mathbf{y}_t$. -/
theorem sfX_vanillaWeight_eq_sum_sfAlpha_sfY (stepDir : ℕ → E → E) {β : ℝ} (γ : ℝ) (x₁ : E)
    {T : ℕ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, sfAlpha β vanillaWeight T t = 1) ∧
      sfX stepDir β γ vanillaWeight x₁ T =
        ∑ t ∈ Finset.Icc 1 T,
          sfAlpha β vanillaWeight T t • sfY stepDir β γ vanillaWeight x₁ t := by
  have hdenom : ∀ s ∈ Finset.Icc 2 T, sfWeightDenom β vanillaWeight s ≠ 0 := fun s _ ↦
    (sfWeightDenom_pos hβ₀ hβ₁ (vanillaWeight_nonneg s)).ne'
  exact ⟨sum_sfAlpha_eq_one_of_c_one hT vanillaWeight_one hdenom,
    sfX_eq_sum_sfAlpha_sfY_of_c_one stepDir β γ vanillaWeight x₁ hT vanillaWeight_one hdenom⟩

/-- Concrete boundary counterexample on $\mathbb{R}^2$ showing that when $c_1 \neq 1$ (realized by
`refinedWeight` with $\beta = 1 / 2$, $C = 1$, so $c_1 = 1 / 2 \in [0, 1)$), $\mathbf{x}_1$ does
not equal $\sum_{t=1}^1 \alpha_t \mathbf{y}_t$ without the initial $\mathbf{x}_1$ remainder. -/
theorem counterexample_sfX_ne_sum_sfAlpha_refinedWeight_one :
    let β : ℝ := 1 / 2
    let C : ℝ := 1
    let γ : ℝ := 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    0 < β ∧ β < 1 ∧ 0 < C ∧ 0 ≤ refinedWeight β C 1 ∧ refinedWeight β C 1 < 1 ∧
      sfX (fun _ y ↦ y) β γ (refinedWeight β C) x₁ 1 ≠
        ∑ t ∈ Finset.Icc 1 1,
          sfAlpha β (refinedWeight β C) 1 t •
            sfY (fun _ y ↦ y) β γ (refinedWeight β C) x₁ t := by
  dsimp only
  have hc1 : refinedWeight (1 / 2) 1 1 = 1 / 2 := by rw [refinedWeight_def]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hc1]; norm_num, by rw [hc1]; norm_num, ?_⟩
  intro h
  rw [sfX_one, Finset.Icc_self, Finset.sum_singleton, sfAlpha_self, sfY_one,
    sfWeightDenom_def, hc1] at h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [PiLp.smul_apply, smul_eq_mul] at h0
  change (1 : ℝ) = ((1 / 2 : ℝ) / ((1 - 1 / 2) * (1 - 1 / 2) + 1 / 2)) * 1 at h0
  norm_num at h0

end UnrolledWeights

end Papers.arxiv_2507_09846
