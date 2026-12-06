module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_05744.GammaRatioAux

/-!
# Constituent Priors, Gamma Likelihood, PAC Error Bounds, and Asymptotic Convergence

This module formalizes Section III.D ("Convergence Analysis Under Finite Evidence") of Ahmet Faruk
Saz, Siheng Xiong, and Faramarz Fekri, *"DISCD: Distributed Lossy Semantic Communication for
Logical Deduction of Hypothesis"* (`arXiv:2502.05744v1`), under standard Lean axioms.

## Main declarations

* `constituentGammaWeight`, `constituentGammaPriorDenom`, `constituentGammaPrior`,
  `constituentGammaWeight_ratio_le_pow`, `constituentGammaPrior_ratio_le_pow`,
  `constituentGammaWeight_ratio_le_pow_real`, `constituentGammaPrior_ratio_le_pow_real`:
  Hintikka's Gamma prior (eq. (16)) and its width-ratio upper bound $\le (c / (c + i))^{-\alpha}$
  for all $\alpha \in \mathbb{N}$ and all real $\alpha \in \{0\} \cup [1, \infty)$.
* `constituentPowerWeight`, `constituentPowerPriorDenom`, `constituentPowerPrior`,
  `constituentPowerWeight_ratio`: The power prior proportional to $(w / K)^\alpha$.
* `constituentGammaLikelihood`, `constituentGammaLikelihood_update_succ`,
  `constituentGammaLikelihood_eq_prod_div_prod`,
  `tendsto_constituentGammaLikelihood_atTop_uniformSamplingLikelihood`: The Dirichlet-multinomial
  Gamma likelihood (eq. (17)), its single-observation Carnap recurrence, its rising-factorial
  form, and its exact $\lambda \to +\infty$ limit `uniformSamplingLikelihood`.
* `constituentPosteriorDenom`, `constituentPosterior`, `minimalConstituentPosterior`,
  `posteriorErrorOdds`, `errorOddsTransform`: The constituent posterior (eq. (18)) and exact
  posterior error odds.
* `pacBoundSum`, `pacBoundMax`, `posteriorErrorOdds_eq_pacBoundSum`,
  `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax`,
  `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real`,
  `minimalConstituentPosterior_ge_one_sub_of_pacBoundSum_le`,
  `exists_sampleSize_minimalConstituentPosterior_ge_one_sub`: Hintikka's PAC bound (Theorem 3,
  eq. (19)) proved for both the power prior and the eq. (16) Gamma prior ($\alpha \in \mathbb{N}$
  and real $\alpha \in \{0\} \cup [1, \infty)$), together with sample-complexity existence.
* `tendsto_minimalConstituentPosterior_atTop_one`,
  `tendsto_nonminimalConstituentPosterior_atTop_zero`,
  `tendsto_minimalConstituentPosterior_gamma_linear_atTop_one`: Asymptotic concentration
  $P(C^c \mid e_l^c) \to 1$ under both uniform sampling ($\lambda \to \infty$) and finite-$\lambda$
  eq. (16) Gamma prior + eq. (17) Gamma likelihood.
* `errata_thm3_slack_epsilon_counterexample`: Concrete counterexample on `constituentGammaPrior 1 2`
  showing why tolerance slack in $\epsilon$ reverses eq. (19) (see also
  `ConvergenceCounterexamples.lean` for fractional $\alpha$ and finite $\lambda$ counterexamples).

## Source correspondence

* Section III.D, Equations (15)–(18): `constituentGammaPrior`,
  `constituentPowerPrior`, `constituentGammaLikelihood`, `constituentPosterior`.
* Section III.D, Theorem 3 and Equation (19):
  `pacBoundSum`, `pacBoundMax`, `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax`,
  `exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real`,
  `minimalConstituentPosterior_ge_one_sub_of_pacBoundSum_le`,
  `exists_sampleSize_minimalConstituentPosterior_ge_one_sub`,
  `tendsto_minimalConstituentPosterior_atTop_one`.
-/

public section

namespace Papers.arxiv_2502_05744

open scoped BigOperators

private theorem prod_range_le_prod_range (n : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ k < n, 0 ≤ f k) (hfg : ∀ k < n, f k ≤ g k) :
    ∏ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprev_nonneg : 0 ≤ ∏ k ∈ Finset.range n, f k :=
      Finset.prod_nonneg fun k hk ↦
        hf k (Nat.lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self n))
    have ih' := ih (fun k hk ↦ hf k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      (fun k hk ↦ hfg k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hg_nonneg : 0 ≤ g n := le_trans (hf n (Nat.lt_succ_self n)) (hfg n (Nat.lt_succ_self n))
    exact mul_le_mul ih' (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n))
      (le_trans hprev_nonneg ih')

/-! ### Section 1: Gamma Prior (eq. (16)) and Power Prior -/

/-- The unnormalized Gamma prior weight $\frac{\Gamma(\alpha + w / K)}{\Gamma(w / K)}$ assigned to a
constituent $C^w$ of width $w$ in a language with $K$ attributive constituents. -/
@[nolint defsWithUnderscore]
noncomputable def constituentGammaWeight (α : ℝ) (K w : ℕ) : ℝ :=
  Real.Gamma (α + (w : ℝ) / (K : ℝ)) / Real.Gamma ((w : ℝ) / (K : ℝ))

/-- Definitional expansion of `constituentGammaWeight`. -/
theorem constituentGammaWeight_def (α : ℝ) (K w : ℕ) :
    constituentGammaWeight α K w =
      Real.Gamma (α + (w : ℝ) / (K : ℝ)) / Real.Gamma ((w : ℝ) / (K : ℝ)) := by
  rfl

/-- The normalizing denominator
$\sum_{i=0}^K \binom{K}{i} \frac{\Gamma(\alpha + i / K)}{\Gamma(i / K)}$
for the Gamma prior over all constituents of widths $0 \le i \le K$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentGammaPriorDenom (α : ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * constituentGammaWeight α K i

/-- Definitional expansion of `constituentGammaPriorDenom`. -/
theorem constituentGammaPriorDenom_def (α : ℝ) (K : ℕ) :
    constituentGammaPriorDenom α K =
      ∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * constituentGammaWeight α K i := by
  rfl

/-- The normalized Gamma prior probability $P(C^w) = c(C^w, \emptyset)$ assigned to a constituent
$C^w$ of width $w$ (eq. (16)). -/
@[nolint defsWithUnderscore]
noncomputable def constituentGammaPrior (α : ℝ) (K w : ℕ) : ℝ :=
  constituentGammaWeight α K w / constituentGammaPriorDenom α K

/-- Definitional expansion of `constituentGammaPrior`. -/
theorem constituentGammaPrior_def (α : ℝ) (K w : ℕ) :
    constituentGammaPrior α K w =
      constituentGammaWeight α K w / constituentGammaPriorDenom α K := by
  rfl

/-- At width $w = 0$, the Gamma prior weight vanishes in Lean because $\Gamma(0) = 0$. -/
@[simp]
theorem constituentGammaWeight_zero_width (α : ℝ) (K : ℕ) :
    constituentGammaWeight α K 0 = 0 := by
  simp [constituentGammaWeight, Real.Gamma_zero]

/-- For $\alpha \ge 0$, $K \ge 1$, and $w \ge 1$, the Gamma prior weight is strictly positive. -/
theorem constituentGammaWeight_pos {α : ℝ} {K w : ℕ} (hα : 0 ≤ α) (hK : 1 ≤ K) (hw : 1 ≤ w) :
    0 < constituentGammaWeight α K w := by
  unfold constituentGammaWeight
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hratio : 0 < (w : ℝ) / (K : ℝ) := div_pos hw_pos hK_pos
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hratio)

/-- For $\alpha \ge 0$, the Gamma prior weight is non-negative for every $K$ and $w$. -/
theorem constituentGammaWeight_nonneg {α : ℝ} {K : ℕ} (hα : 0 ≤ α) (w : ℕ) :
    0 ≤ constituentGammaWeight α K w := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [constituentGammaWeight, Real.Gamma_zero]
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · exact le_of_lt (constituentGammaWeight_pos hα hK hw)

/-- Rising-factorial identity for the Gamma ratio: for any `n : ℕ` and `x > 0`,
$\frac{\Gamma(n + x)}{\Gamma(x)} = \prod_{k=0}^{n-1} (k + x)$. -/
theorem gamma_nat_add_div_gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma ((n : ℝ) + x) / Real.Gamma x = ∏ k ∈ Finset.range n, ((k : ℝ) + x) := by
  induction n with
  | zero =>
    simp [div_self (ne_of_gt (Real.Gamma_pos_of_pos hx))]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have harg : ((n + 1 : ℕ) : ℝ) + x = ((n : ℝ) + x) + 1 := by push_cast; ring
    have hpos : 0 < (n : ℝ) + x := by positivity
    rw [harg, Real.Gamma_add_one (ne_of_gt hpos)]
    ring

/-- For natural-number prior parameter $\alpha \in \mathbb{N}$, $K \ge 1$, and $w \ge 1$,
`constituentGammaWeight α K w` equals the rising factorial $\prod_{k=0}^{\alpha - 1} (k + w/K)$. -/
theorem constituentGammaWeight_natCast_eq_prod (α : ℕ) {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) :
    constituentGammaWeight (α : ℝ) K w =
      ∏ k ∈ Finset.range α, ((k : ℝ) + (w : ℝ) / (K : ℝ)) := by
  unfold constituentGammaWeight
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  exact gamma_nat_add_div_gamma α (div_pos hw_pos hK_pos)

/-- When $\alpha = 0$, every positive-width constituent has Gamma weight equal to $1$. -/
theorem constituentGammaWeight_zero_alpha {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) :
    constituentGammaWeight 0 K w = 1 := by
  simpa using constituentGammaWeight_natCast_eq_prod 0 hK hw

/-- When $\alpha = 1$, the Gamma prior weight reduces to the linear width ratio $w / K$. -/
theorem constituentGammaWeight_one_alpha {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) :
    constituentGammaWeight 1 K w = (w : ℝ) / (K : ℝ) := by
  simpa using constituentGammaWeight_natCast_eq_prod 1 hK hw

/-- For any real $\alpha \in \{0\} \cup [1, \infty)$, $K \ge 1$, and $c \ge 1$, the Gamma prior
weight ratio between widths $c + i$ and $c$ is bounded above by
$\left(\frac{c}{c + i}\right)^{-\alpha}$. -/
theorem constituentGammaWeight_ratio_le_pow_real {α : ℝ} (hα : α = 0 ∨ 1 ≤ α)
    {K c : ℕ} (i : ℕ) (hK : 1 ≤ K) (hc : 1 ≤ c) :
    constituentGammaWeight α K (c + i) / constituentGammaWeight α K c ≤
      ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α) := by
  rcases hα with rfl | hα1
  · rw [constituentGammaWeight_zero_alpha hK (Nat.le_add_right_of_le hc),
      constituentGammaWeight_zero_alpha hK hc]
    simp
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by positivity
    have hratio_pos : 0 < (c : ℝ) / ((c : ℝ) + (i : ℝ)) := div_pos hc_pos hci_pos
    let x : ℝ := (c : ℝ) / (K : ℝ)
    let y : ℝ := ((c + i : ℕ) : ℝ) / (K : ℝ)
    have hx_pos : 0 < x := div_pos hc_pos hK_pos
    have hy_pos : 0 < y := div_pos (by positivity) hK_pos
    have hanti := antitoneOn_gamma_add_div_rpow_mul_gamma hα1 hx_pos hy_pos
      (div_le_div_of_nonneg_right (by push_cast; linarith) hK_pos.le)
    have hGx : 0 < Real.Gamma (α + x) / Real.Gamma x :=
      div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hx_pos)
    have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
    have hyp : 0 < y ^ α := Real.rpow_pos_of_pos hy_pos α
    have hle : (Real.Gamma (α + y) / Real.Gamma y) / (Real.Gamma (α + x) / Real.Gamma x) ≤
        y ^ α / x ^ α := by
      rw [div_le_div_iff₀ hGx hxp]
      have h1 := mul_le_mul_of_nonneg_right hanti (mul_pos hyp hxp).le
      have h2 : Real.Gamma (α + y) / (y ^ α * Real.Gamma y) * (y ^ α * x ^ α) =
          (Real.Gamma (α + y) / Real.Gamma y) * x ^ α := by field_simp
      have h3 : Real.Gamma (α + x) / (x ^ α * Real.Gamma x) * (y ^ α * x ^ α) =
          y ^ α * (Real.Gamma (α + x) / Real.Gamma x) := by field_simp
      linarith
    have hyx : y ^ α / x ^ α = ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α) := by
      rw [← Real.div_rpow hy_pos.le hx_pos.le, Real.rpow_neg hratio_pos.le,
        ← Real.inv_rpow hratio_pos.le, inv_div]
      congr 1; simp only [x, y, show ((c + i : ℕ) : ℝ) = (c : ℝ) + (i : ℝ) by push_cast; rfl]
      field_simp
    simpa only [constituentGammaWeight, x, y] using hle.trans_eq hyx

/-- For every natural-number prior parameter $\alpha \in \mathbb{N}$, $K \ge 1$, and $c \ge 1$, the
Gamma prior weight ratio between widths $c + i$ and $c$ is bounded above by
$\left(\frac{c}{c + i}\right)^{-\alpha}$. -/
theorem constituentGammaWeight_ratio_le_pow (α : ℕ) {K c : ℕ} (i : ℕ)
    (hK : 1 ≤ K) (hc : 1 ≤ c) :
    constituentGammaWeight (α : ℝ) K (c + i) / constituentGammaWeight (α : ℝ) K c ≤
      ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-(α : ℝ)) := by
  refine constituentGammaWeight_ratio_le_pow_real ?_ i hK hc
  rcases α with _ | α
  · left; simp
  · right; exact_mod_cast Nat.succ_pos α

/-- For $\alpha \ge 0$ and $K \ge 1$, the normalizing denominator of the Gamma prior is strictly
positive. -/
theorem constituentGammaPriorDenom_pos {α : ℝ} {K : ℕ} (hα : 0 ≤ α) (hK : 1 ≤ K) :
    0 < constituentGammaPriorDenom α K := by
  unfold constituentGammaPriorDenom
  have h1_mem : 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have h1_pos : 0 < (Nat.choose K 1 : ℝ) * constituentGammaWeight α K 1 := by
    have hchoose : (0 : ℝ) < (Nat.choose K 1 : ℝ) := by
      rw [Nat.choose_one_right]; positivity
    exact mul_pos hchoose (constituentGammaWeight_pos hα hK le_rfl)
  have hle :
      (Nat.choose K 1 : ℝ) * constituentGammaWeight α K 1 ≤
        ∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * constituentGammaWeight α K i :=
    Finset.single_le_sum
      (f := fun i => (Nat.choose K i : ℝ) * constituentGammaWeight α K i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (constituentGammaWeight_nonneg hα i))
      h1_mem
  exact lt_of_lt_of_le h1_pos hle

/-- For $\alpha \ge 0$, $K \ge 1$, and $w \ge 1$, the normalized Gamma prior is positive. -/
theorem constituentGammaPrior_pos {α : ℝ} {K w : ℕ} (hα : 0 ≤ α) (hK : 1 ≤ K) (hw : 1 ≤ w) :
    0 < constituentGammaPrior α K w :=
  div_pos (constituentGammaWeight_pos hα hK hw) (constituentGammaPriorDenom_pos hα hK)

/-- For $\alpha \ge 0$ and $K \ge 1$, the normalized Gamma prior is non-negative for all `w`. -/
theorem constituentGammaPrior_nonneg {α : ℝ} {K : ℕ} (hα : 0 ≤ α) (hK : 1 ≤ K) (w : ℕ) :
    0 ≤ constituentGammaPrior α K w :=
  div_nonneg (constituentGammaWeight_nonneg hα w)
    (le_of_lt (constituentGammaPriorDenom_pos hα hK))

/-- The Gamma prior probabilities over all $\binom{K}{i}$ constituents of width $0 \le i \le K$ sum
to $1$. -/
theorem sum_choose_mul_constituentGammaPrior_eq_one {α : ℝ} {K : ℕ} (hα : 0 ≤ α) (hK : 1 ≤ K) :
    ∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * constituentGammaPrior α K i = 1 := by
  unfold constituentGammaPrior
  have hden : constituentGammaPriorDenom α K ≠ 0 :=
    ne_of_gt (constituentGammaPriorDenom_pos hα hK)
  have hsum :
      (∑ i ∈ Finset.range (K + 1),
        (Nat.choose K i : ℝ) * (constituentGammaWeight α K i / constituentGammaPriorDenom α K)) =
      (∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * constituentGammaWeight α K i) /
        constituentGammaPriorDenom α K := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  exact div_self hden

/-- For any real $\alpha \in \{0\} \cup [1, \infty)$, the normalized eq. (16) Gamma prior satisfies
the exact width-ratio bound $\frac{P(C^{c+i})}{P(C^c)} \le \left(\frac{c}{c+i}\right)^{-\alpha}$.
-/
theorem constituentGammaPrior_ratio_le_pow_real {α : ℝ} (hα : α = 0 ∨ 1 ≤ α)
    {K c : ℕ} (i : ℕ) (hK : 1 ≤ K) (hc : 1 ≤ c) :
    constituentGammaPrior α K (c + i) / constituentGammaPrior α K c ≤
      ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α) := by
  have hα_nonneg : 0 ≤ α := by rcases hα with rfl | h <;> linarith
  unfold constituentGammaPrior
  have hden : constituentGammaPriorDenom α K ≠ 0 :=
    ne_of_gt (constituentGammaPriorDenom_pos hα_nonneg hK)
  rw [div_div_div_cancel_right₀ hden]
  exact constituentGammaWeight_ratio_le_pow_real hα i hK hc

/-- For natural-number $\alpha \in \mathbb{N}$, the normalized eq. (16) Gamma prior satisfies the
exact width-ratio bound $\frac{P(C^{c+i})}{P(C^c)} \le \left(\frac{c}{c+i}\right)^{-\alpha}$. -/
theorem constituentGammaPrior_ratio_le_pow (α : ℕ) {K c : ℕ} (i : ℕ)
    (hK : 1 ≤ K) (hc : 1 ≤ c) :
    constituentGammaPrior (α : ℝ) K (c + i) / constituentGammaPrior (α : ℝ) K c ≤
      ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-(α : ℝ)) :=
  constituentGammaPrior_ratio_le_pow_real
    (by cases α with | zero => left; simp | succ n => right; exact_mod_cast Nat.succ_pos n) i hK hc

/-- The power prior weight $(w / K)^\alpha$ reflecting the prior assumption that $\alpha$
individuals are compatible with a constituent of width $w$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentPowerWeight (α : ℝ) (K w : ℕ) : ℝ :=
  ((w : ℝ) / (K : ℝ)) ^ α

/-- The normalizing denominator $\sum_{i=1}^K \binom{K}{i} (i / K)^\alpha$ for the power prior over
positive-width constituents $1 \le i \le K$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentPowerPriorDenom (α : ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 K, (Nat.choose K i : ℝ) * constituentPowerWeight α K i

/-- The normalized power prior probability on constituents of width $1 \le w \le K$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentPowerPrior (α : ℝ) (K w : ℕ) : ℝ :=
  if 1 ≤ w ∧ w ≤ K then constituentPowerWeight α K w / constituentPowerPriorDenom α K else 0

/-- For $K \ge 1$ and $w \ge 1$, the power prior weight $(w / K)^\alpha$ is strictly positive. -/
theorem constituentPowerWeight_pos (α : ℝ) {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) :
    0 < constituentPowerWeight α K w := by
  unfold constituentPowerWeight
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  exact Real.rpow_pos_of_pos (div_pos hw_pos hK_pos) α

/-- The power prior weight is non-negative for all $K$ and $w$. -/
theorem constituentPowerWeight_nonneg (α : ℝ) (K w : ℕ) :
    0 ≤ constituentPowerWeight α K w := by
  unfold constituentPowerWeight
  exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) α

/-- For $K \ge 1$, the normalizing denominator of the power prior is strictly positive. -/
theorem constituentPowerPriorDenom_pos (α : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    0 < constituentPowerPriorDenom α K := by
  unfold constituentPowerPriorDenom
  have h1_mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have h1_pos : 0 < (Nat.choose K 1 : ℝ) * constituentPowerWeight α K 1 := by
    rw [Nat.choose_one_right]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    exact mul_pos hK_pos (constituentPowerWeight_pos α hK le_rfl)
  have hle :
      (Nat.choose K 1 : ℝ) * constituentPowerWeight α K 1 ≤
        ∑ i ∈ Finset.Icc 1 K, (Nat.choose K i : ℝ) * constituentPowerWeight α K i :=
    Finset.single_le_sum
      (f := fun i => (Nat.choose K i : ℝ) * constituentPowerWeight α K i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (constituentPowerWeight_nonneg α K i))
      h1_mem
  exact lt_of_lt_of_le h1_pos hle

/-- The normalized power prior probabilities over all $\binom{K}{i}$ positive-width constituents
$1 \le i \le K$ sum to $1$. -/
theorem sum_choose_mul_constituentPowerPrior_eq_one (α : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ i ∈ Finset.Icc 1 K, (Nat.choose K i : ℝ) * constituentPowerPrior α K i = 1 := by
  unfold constituentPowerPrior
  have hden : constituentPowerPriorDenom α K ≠ 0 :=
    ne_of_gt (constituentPowerPriorDenom_pos α hK)
  have hsum :
      (∑ i ∈ Finset.Icc 1 K,
        (Nat.choose K i : ℝ) *
          (if 1 ≤ i ∧ i ≤ K then
            constituentPowerWeight α K i / constituentPowerPriorDenom α K
          else 0)) =
      (∑ i ∈ Finset.Icc 1 K, (Nat.choose K i : ℝ) * constituentPowerWeight α K i) /
        constituentPowerPriorDenom α K := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : 1 ≤ i ∧ i ≤ K := Finset.mem_Icc.mp hi
    split_ifs
    ring
  rw [hsum]
  exact div_self hden

/-- The ratio of power prior weights between widths $c + i$ and $c$ equals
$\left(\frac{c}{c + i}\right)^{-\alpha}$, canceling the language size $K$. -/
theorem constituentPowerWeight_ratio (α : ℝ) {K c : ℕ} (i : ℕ) (hK : 1 ≤ K) (hc : 1 ≤ c) :
    constituentPowerWeight α K (c + i) / constituentPowerWeight α K c =
      ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α) := by
  unfold constituentPowerWeight
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by positivity
  have h1 : (((c + i : ℕ) : ℝ) / (K : ℝ)) = ((c : ℝ) + (i : ℝ)) / (K : ℝ) := by
    push_cast; rfl
  rw [h1, ← Real.div_rpow (le_of_lt (div_pos hci_pos hK_pos)) (le_of_lt (div_pos hc_pos hK_pos))]
  have h2 : (((c : ℝ) + (i : ℝ)) / (K : ℝ)) / ((c : ℝ) / (K : ℝ)) =
      (((c : ℝ) / ((c : ℝ) + (i : ℝ)))⁻¹) := by
    field_simp
  rw [h2, Real.inv_rpow (le_of_lt (div_pos hc_pos hci_pos)), ← Real.rpow_neg_one,
    ← Real.rpow_mul (le_of_lt (div_pos hc_pos hci_pos))]
  ring_nf

/-! ### Section 2: Gamma Likelihood (eq. (17)) and the $\lambda \to \infty$ Limit -/

/-- The Dirichlet-multinomial Gamma likelihood (eq. (17))
$\frac{\Gamma(\lambda(w))}{\Gamma(l + \lambda(w))}
\prod_{z=1}^c \frac{\Gamma(l_z + \lambda(w)/w)}{\Gamma(\lambda(w)/w)}$
of observing sample counts $(l_z)_{z=1}^c$ given a constituent $C^w$ of width $w$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentGammaLikelihood (lam : ℕ → ℝ) (c : ℕ) (lCounts : Fin c → ℕ)
    (w : ℕ) : ℝ :=
  (Real.Gamma (lam w) / Real.Gamma ((∑ z : Fin c, (lCounts z : ℝ)) + lam w)) *
    ∏ z : Fin c,
      (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))

/-- Definitional expansion of `constituentGammaLikelihood`. -/
theorem constituentGammaLikelihood_def (lam : ℕ → ℝ) (c : ℕ) (lCounts : Fin c → ℕ) (w : ℕ) :
    constituentGammaLikelihood lam c lCounts w =
      (Real.Gamma (lam w) / Real.Gamma ((∑ z : Fin c, (lCounts z : ℝ)) + lam w)) *
        ∏ z : Fin c,
          (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ))) := by
  rfl

/-- Uniform constituent sampling likelihood $(1 / w)^l$ for a sample of size $l$ drawn from a
constituent $C^w$ of width $w$ (the asymptotic regime $\lambda(w) \to +\infty$ of eq. (17)). -/
@[nolint defsWithUnderscore]
noncomputable def uniformSamplingLikelihood (l : ℝ) (w : ℕ) : ℝ :=
  ((w : ℝ)⁻¹) ^ l

/-- Definitional expansion of `uniformSamplingLikelihood`. -/
theorem uniformSamplingLikelihood_def (l : ℝ) (w : ℕ) :
    uniformSamplingLikelihood l w = ((w : ℝ)⁻¹) ^ l := by
  rfl

/-- For $w \ge 1$ and $\lambda(w) > 0$, the Gamma likelihood of any finite observation count vector
is strictly positive. -/
theorem constituentGammaLikelihood_pos {lam : ℕ → ℝ} {c : ℕ} (lCounts : Fin c → ℕ) {w : ℕ}
    (hw : 1 ≤ w) (hlam : 0 < lam w) :
    0 < constituentGammaLikelihood lam c lCounts w := by
  unfold constituentGammaLikelihood
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hsum_nonneg : (0 : ℝ) ≤ ∑ z : Fin c, (lCounts z : ℝ) :=
    Finset.sum_nonneg (fun z _ => Nat.cast_nonneg _)
  have hfirst : 0 < Real.Gamma (lam w) / Real.Gamma ((∑ z : Fin c, (lCounts z : ℝ)) + lam w) :=
    div_pos (Real.Gamma_pos_of_pos hlam) (Real.Gamma_pos_of_pos (by linarith))
  have hprod :
      0 < ∏ z : Fin c,
        (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ))) := by
    refine Finset.prod_pos (fun z _ => ?_)
    have hlw : 0 < lam w / (w : ℝ) := div_pos hlam hw_pos
    have hcz : (0 : ℝ) ≤ (lCounts z : ℝ) := Nat.cast_nonneg _
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hlw)
  exact mul_pos hfirst hprod

/-- With zero observations ($l_z = 0$ for all $z$), the Gamma likelihood equals $1$. -/
theorem constituentGammaLikelihood_zero_counts {lam : ℕ → ℝ} {c : ℕ} {lCounts : Fin c → ℕ} {w : ℕ}
    (hz : ∀ z, lCounts z = 0) (hw : 1 ≤ w) (hlam : 0 < lam w) :
    constituentGammaLikelihood lam c lCounts w = 1 := by
  unfold constituentGammaLikelihood
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hlam_ne : Real.Gamma (lam w) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hlam)
  have hlw_ne : Real.Gamma (lam w / (w : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (div_pos hlam hw_pos))
  have hsum : (∑ z : Fin c, (lCounts z : ℝ)) = 0 :=
    Finset.sum_eq_zero (fun z _ => by simp [hz z])
  have hprod :
      (∏ z : Fin c,
        (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))) = 1 :=
    Finset.prod_eq_one (fun z _ => by simp [hz z, div_self hlw_ne])
  rw [hsum, zero_add, div_self hlam_ne, hprod, mul_one]

/-- Rising-factorial (Pochhammer) closed form of `constituentGammaLikelihood`: for $w \ge 1$ and
$\lambda(w) > 0$,
$P(e \mid C^w) = \frac{\prod_z \prod_{k=0}^{l_z - 1} (k + \lambda(w)/w)}
{\prod_{m=0}^{l - 1} (m + \lambda(w))}$. -/
theorem constituentGammaLikelihood_eq_prod_div_prod {lam : ℕ → ℝ} {c : ℕ}
    (lCounts : Fin c → ℕ) {w : ℕ} (hw : 1 ≤ w) (hlam : 0 < lam w) :
    constituentGammaLikelihood lam c lCounts w =
      (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam w / (w : ℝ))) /
        ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam w) := by
  unfold constituentGammaLikelihood
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hlw_pos : 0 < lam w / (w : ℝ) := div_pos hlam hw_pos
  have hsum_cast : (∑ z : Fin c, (lCounts z : ℝ)) = ((∑ z : Fin c, lCounts z : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum_cast]
  have hden_ratio := gamma_nat_add_div_gamma (∑ z : Fin c, lCounts z) hlam
  have hnum_prod :
      (∏ z : Fin c,
        (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))) =
      ∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam w / (w : ℝ)) := by
    refine Finset.prod_congr rfl fun z _ ↦ gamma_nat_add_div_gamma (lCounts z) hlw_pos
  rw [hnum_prod]
  have hinv :
      Real.Gamma (lam w) / Real.Gamma (((∑ z : Fin c, lCounts z : ℕ) : ℝ) + lam w) =
        (∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam w))⁻¹ := by
    rw [← hden_ratio, inv_div]
  rw [hinv, inv_mul_eq_div]

/-- Incrementing the observation count $l_{z_0}$ by $1$ multiplies the constituent Gamma likelihood
by Carnap's inductive logical probability $\frac{l_{z_0} + \lambda(w) / w}{l + \lambda(w)}$. -/
theorem constituentGammaLikelihood_update_succ {lam : ℕ → ℝ} {c : ℕ} (lCounts : Fin c → ℕ)
    (z₀ : Fin c) {w : ℕ} (hw : 1 ≤ w) (hlam : 0 < lam w) :
    constituentGammaLikelihood lam c (Function.update lCounts z₀ (lCounts z₀ + 1)) w =
      constituentGammaLikelihood lam c lCounts w *
        (((lCounts z₀ : ℝ) + lam w / (w : ℝ)) /
          ((∑ z : Fin c, (lCounts z : ℝ)) + lam w)) := by
  unfold constituentGammaLikelihood
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hsum_nonneg : (0 : ℝ) ≤ ∑ z : Fin c, (lCounts z : ℝ) :=
    Finset.sum_nonneg (fun z _ => Nat.cast_nonneg _)
  have hsum_update :
      (∑ z : Fin c, ((Function.update lCounts z₀ (lCounts z₀ + 1) z : ℕ) : ℝ)) =
        (∑ z : Fin c, (lCounts z : ℝ)) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀),
      ← Finset.add_sum_erase Finset.univ (fun z : Fin c => (lCounts z : ℝ)) (Finset.mem_univ z₀)]
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
    have herase :
        (∑ z ∈ Finset.univ.erase z₀,
          ((Function.update lCounts z₀ (lCounts z₀ + 1) z : ℕ) : ℝ)) =
        ∑ z ∈ Finset.univ.erase z₀, (lCounts z : ℝ) := by
      refine Finset.sum_congr rfl (fun z hz => ?_)
      simp [Function.update_of_ne (Finset.mem_erase.mp hz).1]
    rw [herase]
    ring
  have hprod_update :
      (∏ z : Fin c,
        (Real.Gamma (((Function.update lCounts z₀ (lCounts z₀ + 1) z : ℕ) : ℝ) +
          lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))) =
      (∏ z : Fin c,
        (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))) *
        ((lCounts z₀ : ℝ) + lam w / (w : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun z : Fin c =>
          Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))
        (Finset.mem_univ z₀)]
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
    have herase :
        (∏ z ∈ Finset.univ.erase z₀,
          (Real.Gamma (((Function.update lCounts z₀ (lCounts z₀ + 1) z : ℕ) : ℝ) +
            lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ)))) =
        ∏ z ∈ Finset.univ.erase z₀,
          (Real.Gamma ((lCounts z : ℝ) + lam w / (w : ℝ)) / Real.Gamma (lam w / (w : ℝ))) := by
      refine Finset.prod_congr rfl (fun z hz => ?_)
      simp [Function.update_of_ne (Finset.mem_erase.mp hz).1]
    rw [herase]
    have harg_pos : 0 < (lCounts z₀ : ℝ) + lam w / (w : ℝ) :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hlam hw_pos)
    have hshift :
        (lCounts z₀ : ℝ) + 1 + lam w / (w : ℝ) =
          ((lCounts z₀ : ℝ) + lam w / (w : ℝ)) + 1 := by ring
    rw [hshift, Real.Gamma_add_one (ne_of_gt harg_pos)]
    ring
  rw [hsum_update, hprod_update]
  have hden_arg_pos : 0 < (∑ z : Fin c, (lCounts z : ℝ)) + lam w := by linarith
  have hden_shift :
      (∑ z : Fin c, (lCounts z : ℝ)) + 1 + lam w =
        ((∑ z : Fin c, (lCounts z : ℝ)) + lam w) + 1 := by ring
  rw [hden_shift, Real.Gamma_add_one (ne_of_gt hden_arg_pos), ← div_div]
  ring

private theorem tendsto_prod_finset {ι α : Type*} (s : Finset ι) {l : Filter α}
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact asymptotic bridge from eq. (17) `constituentGammaLikelihood` to
`uniformSamplingLikelihood`: for any fixed observation counts `lCounts : Fin c → ℕ` summing to
$l = \sum_z l_z$ and any width $w \ge 1$, as the prior strength $\lambda \to +\infty$,
`constituentGammaLikelihood (fun _ ↦ λ) c lCounts w` converges to $(1 / w)^l$. -/
theorem tendsto_constituentGammaLikelihood_atTop_uniformSamplingLikelihood
    {c : ℕ} (lCounts : Fin c → ℕ) {w : ℕ} (hw : 1 ≤ w) :
    Filter.Tendsto
      (fun lam : ℝ ↦ constituentGammaLikelihood (fun _ ↦ lam) c lCounts w)
      Filter.atTop
      (nhds (uniformSamplingLikelihood ((∑ z : Fin c, lCounts z : ℕ) : ℝ) w)) := by
  have heq :
      (fun lam : ℝ ↦ constituentGammaLikelihood (fun _ ↦ lam) c lCounts w) =ᶠ[Filter.atTop]
      (fun lam : ℝ ↦
        (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) / lam + (w : ℝ)⁻¹)) /
          ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) / lam + 1)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [constituentGammaLikelihood_eq_prod_div_prod lCounts hw hlam]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hpow_ne : lam ^ (∑ z : Fin c, lCounts z) ≠ 0 := pow_ne_zero _ hlam_ne
    have hnum :
        (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam / (w : ℝ))) =
          lam ^ (∑ z : Fin c, lCounts z) *
            ∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) / lam + (w : ℝ)⁻¹) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ ↦ ?_
      calc
        ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam / (w : ℝ)) =
            ∏ k ∈ Finset.range (lCounts z), (lam * ((k : ℝ) / lam + (w : ℝ)⁻¹)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_; field_simp
        _ = lam ^ lCounts z *
              ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) / lam + (w : ℝ)⁻¹) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hden :
        (∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam)) =
          lam ^ (∑ z : Fin c, lCounts z) *
            ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) / lam + 1) := by
      calc
        ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam) =
            ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), (lam * ((m : ℝ) / lam + 1)) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_; field_simp
        _ = lam ^ (∑ z : Fin c, lCounts z) *
              ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) / lam + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hnum, hden, mul_div_mul_left _ _ hpow_ne]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hnum_tend :
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) / lam + (w : ℝ)⁻¹))
        Filter.atTop
        (nhds (∏ z : Fin c, ∏ _k ∈ Finset.range (lCounts z), (w : ℝ)⁻¹)) := by
    refine tendsto_prod_finset Finset.univ _ _ fun z _ ↦
      tendsto_prod_finset (Finset.range (lCounts z)) _ _ fun k _ ↦ ?_
    have hdiv0 : Filter.Tendsto (fun lam : ℝ ↦ (k : ℝ) / lam) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using hdiv0.add (tendsto_const_nhds (x := (w : ℝ)⁻¹))
  have hden_tend :
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) / lam + 1))
        Filter.atTop
        (nhds (∏ _m ∈ Finset.range (∑ z : Fin c, lCounts z), (1 : ℝ))) := by
    refine tendsto_prod_finset (Finset.range (∑ z : Fin c, lCounts z)) _ _ fun m _ ↦ ?_
    have hdiv0 : Filter.Tendsto (fun lam : ℝ ↦ (m : ℝ) / lam) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using hdiv0.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hden_val : (∏ _m ∈ Finset.range (∑ z : Fin c, lCounts z), (1 : ℝ)) = 1 := by simp
  have hnum_val :
      (∏ z : Fin c, ∏ _k ∈ Finset.range (lCounts z), (w : ℝ)⁻¹) =
        uniformSamplingLikelihood ((∑ z : Fin c, lCounts z : ℕ) : ℝ) w := by
    unfold uniformSamplingLikelihood
    rw [Real.rpow_natCast, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    rw [Finset.prod_const, Finset.card_range]
  rw [hden_val] at hden_tend
  rw [hnum_val] at hnum_tend
  have hquot :
      Filter.Tendsto
        (fun lam : ℝ ↦
          (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) / lam + (w : ℝ)⁻¹)) /
            ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) / lam + 1))
        Filter.atTop
        (nhds (uniformSamplingLikelihood ((∑ z : Fin c, lCounts z : ℕ) : ℝ) w / 1)) :=
    hnum_tend.div hden_tend one_ne_zero
  simpa only [div_one] using hquot

/-- For a constant prior strength $\lambda > 0$, the eq. (17) Gamma likelihood ratio between widths
$c + i$ and $c$ equals the product of factors $\frac{k + \lambda / (c + i)}{k + \lambda / c}$. -/
theorem constituentGammaLikelihood_ratio_const_eq {c : ℕ} (lCounts : Fin c → ℕ) {i : ℕ}
    {lam : ℝ} (hc : 1 ≤ c) (hlam : 0 < lam) :
    constituentGammaLikelihood (fun _ ↦ lam) c lCounts (c + i) /
        constituentGammaLikelihood (fun _ ↦ lam) c lCounts c =
      ∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z),
        (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) := by
  have hci : 1 ≤ c + i := Nat.le_add_right_of_le hc
  rw [constituentGammaLikelihood_eq_prod_div_prod lCounts hci hlam,
    constituentGammaLikelihood_eq_prod_div_prod lCounts hc hlam]
  have hden_ne : (∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun m _ ↦ by positivity)
  rw [div_div_div_cancel_right₀ hden_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  rw [← Finset.prod_div_distrib]

/-- For Hintikka's linear prior strength $\lambda(w) = \lambda_0 w$ ($\lambda_0 > 0$), the eq. (17)
Gamma likelihood ratio between widths $c + i$ and $c$ equals
$\prod_{m=0}^{l - 1} \frac{m + \lambda_0 c}{m + \lambda_0 (c + i)}$. -/
theorem constituentGammaLikelihood_ratio_linear_eq {c : ℕ} (lCounts : Fin c → ℕ) {i : ℕ}
    {lam₀ : ℝ} (hc : 1 ≤ c) (hlam₀ : 0 < lam₀) :
    constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCounts (c + i) /
        constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCounts c =
      ∏ m ∈ Finset.range (∑ z : Fin c, lCounts z),
        (((m : ℝ) + lam₀ * (c : ℝ)) / ((m : ℝ) + lam₀ * ((c + i : ℕ) : ℝ))) := by
  have hci : 1 ≤ c + i := Nat.le_add_right_of_le hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hci_pos : (0 : ℝ) < ((c + i : ℕ) : ℝ) := by positivity
  rw [constituentGammaLikelihood_eq_prod_div_prod lCounts hci (mul_pos hlam₀ hci_pos),
    constituentGammaLikelihood_eq_prod_div_prod lCounts hc (mul_pos hlam₀ hc_pos)]
  have h1 : lam₀ * ((c + i : ℕ) : ℝ) / ((c + i : ℕ) : ℝ) = lam₀ :=
    mul_div_cancel_right₀ lam₀ (ne_of_gt hci_pos)
  have h2 : lam₀ * (c : ℝ) / (c : ℝ) = lam₀ :=
    mul_div_cancel_right₀ lam₀ (ne_of_gt hc_pos)
  rw [h1, h2]
  have hnum_ne :
      (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam₀)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun z _ ↦ Finset.prod_pos fun k _ ↦ by positivity)
  have hden1_ne :
      (∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam₀ * ((c + i : ℕ) : ℝ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun m _ ↦ by positivity)
  have hden2_ne :
      (∏ m ∈ Finset.range (∑ z : Fin c, lCounts z), ((m : ℝ) + lam₀ * (c : ℝ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun m _ ↦ by positivity)
  rw [Finset.prod_div_distrib]
  field_simp

/-! ### Section 3: Constituent Posterior (eq. (18)) and Exact Posterior Error Odds -/

/-- The normalizing denominator
$\sum_{i=0}^{K-c} \binom{K-c}{i} P(C^{c+i}) P(e_{j, l}^c \mid C^{c+i})$
for the posterior distribution over compatible constituents of widths $c \le w \le K$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentPosteriorDenom (prior likelihood : ℕ → ℝ) (K c : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (K - c + 1),
    (Nat.choose (K - c) i : ℝ) * (prior (c + i) * likelihood (c + i))

/-- Definitional expansion of `constituentPosteriorDenom`. -/
theorem constituentPosteriorDenom_def (prior likelihood : ℕ → ℝ) (K c : ℕ) :
    constituentPosteriorDenom prior likelihood K c =
      ∑ i ∈ Finset.range (K - c + 1),
        (Nat.choose (K - c) i : ℝ) * (prior (c + i) * likelihood (c + i)) := by
  rfl

/-- The posterior probability $c(C^w, e_{j, l}^c) = P(C^w \mid e_{j, l}^c)$ (eq. (18)). -/
@[nolint defsWithUnderscore]
noncomputable def constituentPosterior (prior likelihood : ℕ → ℝ) (K c w : ℕ) : ℝ :=
  if c ≤ w ∧ w ≤ K then
    (prior w * likelihood w) / constituentPosteriorDenom prior likelihood K c
  else 0

/-- Definitional expansion of `constituentPosterior`. -/
theorem constituentPosterior_def (prior likelihood : ℕ → ℝ) (K c w : ℕ) :
    constituentPosterior prior likelihood K c w =
      if c ≤ w ∧ w ≤ K then
        (prior w * likelihood w) / constituentPosteriorDenom prior likelihood K c
      else 0 := by
  rfl

/-- The posterior probability $c(C^c, e_{j, l}^c) = P(C^c \mid e_{j, l}^c)$ of the minimal
constituent $C^c$ of width $c$. -/
@[nolint defsWithUnderscore]
noncomputable def minimalConstituentPosterior (prior likelihood : ℕ → ℝ) (K c : ℕ) : ℝ :=
  constituentPosterior prior likelihood K c c

/-- Definitional expansion of `minimalConstituentPosterior`. -/
theorem minimalConstituentPosterior_def (prior likelihood : ℕ → ℝ) (K c : ℕ) :
    minimalConstituentPosterior prior likelihood K c =
      constituentPosterior prior likelihood K c c := by
  rfl

/-- For $c \le K$, the minimal constituent posterior equals
$\frac{P(C^c) P(e \mid C^c)}{\text{constituentPosteriorDenom}}$. -/
theorem minimalConstituentPosterior_eq_div (prior likelihood : ℕ → ℝ) {K c : ℕ} (hc : c ≤ K) :
    minimalConstituentPosterior prior likelihood K c =
      (prior c * likelihood c) / constituentPosteriorDenom prior likelihood K c := by
  unfold minimalConstituentPosterior constituentPosterior
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨le_rfl, hc⟩)

/-- Under non-negative prior and likelihood with strictly positive weight at width $c$, the
posterior normalizing denominator is strictly positive. -/
theorem constituentPosteriorDenom_pos {prior likelihood : ℕ → ℝ} {K c : ℕ}
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w)
    (hprior_c : 0 < prior c) (hlik_c : 0 < likelihood c) :
    0 < constituentPosteriorDenom prior likelihood K c := by
  unfold constituentPosteriorDenom
  have h0_mem : 0 ∈ Finset.range (K - c + 1) := Finset.mem_range.mpr (by omega)
  have h0_pos : 0 < (Nat.choose (K - c) 0 : ℝ) * (prior (c + 0) * likelihood (c + 0)) := by
    simp [mul_pos hprior_c hlik_c]
  have hle :
      (Nat.choose (K - c) 0 : ℝ) * (prior (c + 0) * likelihood (c + 0)) ≤
        ∑ i ∈ Finset.range (K - c + 1),
          (Nat.choose (K - c) i : ℝ) * (prior (c + i) * likelihood (c + i)) :=
    Finset.single_le_sum
      (f := fun i => (Nat.choose (K - c) i : ℝ) * (prior (c + i) * likelihood (c + i)))
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hprior_nonneg _) (hlik_nonneg _)))
      h0_mem
  exact lt_of_lt_of_le h0_pos hle

/-- Under non-negative prior and likelihood, the constituent posterior is non-negative for all
widths $w$. -/
theorem constituentPosterior_nonneg {prior likelihood : ℕ → ℝ} {K c : ℕ}
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w) (w : ℕ) :
    0 ≤ constituentPosterior prior likelihood K c w := by
  unfold constituentPosterior
  split_ifs with h
  · refine div_nonneg (mul_nonneg (hprior_nonneg w) (hlik_nonneg w)) ?_
    unfold constituentPosteriorDenom
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hprior_nonneg _) (hlik_nonneg _))
  · exact le_rfl

/-- For any compatible width $c \le w \le K$ with positive prior and likelihood at $w$ and $c$,
the constituent posterior $P(C^w \mid e_{j, l}^c)$ is strictly positive. -/
theorem constituentPosterior_pos {prior likelihood : ℕ → ℝ} {K c w : ℕ}
    (hcw : c ≤ w) (hwK : w ≤ K)
    (hprior_nonneg : ∀ w', 0 ≤ prior w') (hlik_nonneg : ∀ w', 0 ≤ likelihood w')
    (hprior_c : 0 < prior c) (hlik_c : 0 < likelihood c)
    (hprior_w : 0 < prior w) (hlik_w : 0 < likelihood w) :
    0 < constituentPosterior prior likelihood K c w := by
  unfold constituentPosterior
  split_ifs with h
  · exact div_pos (mul_pos hprior_w hlik_w)
      (constituentPosteriorDenom_pos hprior_nonneg hlik_nonneg hprior_c hlik_c)
  · exact False.elim (h ⟨hcw, hwK⟩)

/-- The posterior probabilities over all $\binom{K-c}{i}$ compatible constituents of width
$w = c + i$ ($0 \le i \le K - c$) sum to $1$. -/
theorem sum_choose_mul_constituentPosterior_eq_one {prior likelihood : ℕ → ℝ} {K c : ℕ}
    (hc : c ≤ K) (hden : constituentPosteriorDenom prior likelihood K c ≠ 0) :
    ∑ i ∈ Finset.range (K - c + 1),
      (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likelihood K c (c + i) = 1 := by
  unfold constituentPosterior
  have hsum :
      (∑ i ∈ Finset.range (K - c + 1),
        (Nat.choose (K - c) i : ℝ) *
          (if c ≤ c + i ∧ c + i ≤ K then
            (prior (c + i) * likelihood (c + i)) /
              constituentPosteriorDenom prior likelihood K c
          else 0)) =
      constituentPosteriorDenom prior likelihood K c /
        constituentPosteriorDenom prior likelihood K c := by
    unfold constituentPosteriorDenom
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt : i < K - c + 1 := Finset.mem_range.mp hi
    have hcond : c ≤ c + i ∧ c + i ≤ K := ⟨Nat.le_add_right c i, by omega⟩
    split_ifs
    ring
  rw [hsum]
  exact div_self hden

/-- The error-to-odds transformation $\epsilon' = \frac{\epsilon}{1 - \epsilon}$. -/
@[nolint defsWithUnderscore]
noncomputable def errorOddsTransform (ε : ℝ) : ℝ :=
  ε / (1 - ε)

/-- Definitional expansion of `errorOddsTransform`. -/
theorem errorOddsTransform_def (ε : ℝ) : errorOddsTransform ε = ε / (1 - ε) := by rfl

/-- The posterior error odds
$\sum_{i=1}^{K-c} \binom{K-c}{i} \frac{P(C^{c+i}) P(e \mid C^{c+i})}{P(C^c) P(e \mid C^c)}$. -/
@[nolint defsWithUnderscore]
noncomputable def posteriorErrorOdds (prior likelihood : ℕ → ℝ) (K c : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (K - c),
    (Nat.choose (K - c) i : ℝ) *
      ((prior (c + i) * likelihood (c + i)) / (prior c * likelihood c))

/-- Definitional expansion of `posteriorErrorOdds`. -/
theorem posteriorErrorOdds_def (prior likelihood : ℕ → ℝ) (K c : ℕ) :
    posteriorErrorOdds prior likelihood K c =
      ∑ i ∈ Finset.Icc 1 (K - c),
        (Nat.choose (K - c) i : ℝ) *
          ((prior (c + i) * likelihood (c + i)) / (prior c * likelihood c)) := by
  rfl

/-- Under non-negative prior and likelihood, the posterior error odds are non-negative. -/
theorem posteriorErrorOdds_nonneg {prior likelihood : ℕ → ℝ} (K c : ℕ)
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w) :
    0 ≤ posteriorErrorOdds prior likelihood K c := by
  unfold posteriorErrorOdds
  refine Finset.sum_nonneg (fun i _ => ?_)
  exact mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg (hprior_nonneg _) (hlik_nonneg _))
      (mul_nonneg (hprior_nonneg _) (hlik_nonneg _)))

/-- The posterior normalizing denominator factors into $P(C^c) P(e \mid C^c) (1 + \epsilon')$. -/
theorem constituentPosteriorDenom_eq_mul_one_add_posteriorErrorOdds
    {prior likelihood : ℕ → ℝ} {K c : ℕ}
    (hprior_c : prior c ≠ 0) (hlik_c : likelihood c ≠ 0) :
    constituentPosteriorDenom prior likelihood K c =
      (prior c * likelihood c) * (1 + posteriorErrorOdds prior likelihood K c) := by
  unfold constituentPosteriorDenom posteriorErrorOdds
  have hrange : Finset.range (K - c + 1) = insert 0 (Finset.Icc 1 (K - c)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hpc_ne : prior c * likelihood c ≠ 0 := mul_ne_zero hprior_c hlik_c
  calc
    (Nat.choose (K - c) i : ℝ) * (prior (c + i) * likelihood (c + i)) =
        (Nat.choose (K - c) i : ℝ) *
          ((prior c * likelihood c) *
            ((prior (c + i) * likelihood (c + i)) / (prior c * likelihood c))) := by
      rw [mul_div_cancel₀ _ hpc_ne]
    _ = prior c * likelihood c *
        ((Nat.choose (K - c) i : ℝ) *
          (prior (c + i) * likelihood (c + i) / (prior c * likelihood c))) := by ring

/-- The minimal constituent posterior equals $\frac{1}{1 + \text{posteriorErrorOdds}}$. -/
theorem minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds
    {prior likelihood : ℕ → ℝ} {K c : ℕ} (hc : c ≤ K)
    (hprior_c : prior c ≠ 0) (hlik_c : likelihood c ≠ 0) :
    minimalConstituentPosterior prior likelihood K c =
      1 / (1 + posteriorErrorOdds prior likelihood K c) := by
  rw [minimalConstituentPosterior_eq_div prior likelihood hc,
    constituentPosteriorDenom_eq_mul_one_add_posteriorErrorOdds hprior_c hlik_c]
  have hpc_ne : prior c * likelihood c ≠ 0 := mul_ne_zero hprior_c hlik_c
  calc
    (prior c * likelihood c) /
        ((prior c * likelihood c) * (1 + posteriorErrorOdds prior likelihood K c)) =
      ((prior c * likelihood c) * 1) /
        ((prior c * likelihood c) * (1 + posteriorErrorOdds prior likelihood K c)) := by
      rw [mul_one]
    _ = 1 / (1 + posteriorErrorOdds prior likelihood K c) :=
      mul_div_mul_left 1 (1 + posteriorErrorOdds prior likelihood K c) hpc_ne

/-- Evaluating `errorOddsTransform` on the exact posterior error
$\epsilon = 1 - P(C^c \mid e_l^c)$ yields `posteriorErrorOdds`. -/
theorem errorOddsTransform_one_sub_minimalConstituentPosterior
    {prior likelihood : ℕ → ℝ} {K c : ℕ} (hc : c ≤ K)
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w)
    (hprior_c : 0 < prior c) (hlik_c : 0 < likelihood c) :
    errorOddsTransform (1 - minimalConstituentPosterior prior likelihood K c) =
      posteriorErrorOdds prior likelihood K c := by
  unfold errorOddsTransform
  rw [sub_sub_cancel, minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hc
    (ne_of_gt hprior_c) (ne_of_gt hlik_c)]
  have hE_nonneg : 0 ≤ posteriorErrorOdds prior likelihood K c :=
    posteriorErrorOdds_nonneg K c hprior_nonneg hlik_nonneg
  have h1E_pos : 0 < 1 + posteriorErrorOdds prior likelihood K c := by linarith
  field_simp
  ring

/-! ### Section 4: Theorem 3 (PAC-Bound for Constituents, eq. (19)) and Asymptotic Convergence -/

/-- Hintikka's PAC bound sum
$\sum_{i=1}^{K-c} \binom{K-c}{i} \left(\frac{c}{c + i}\right)^{l - \alpha}$. -/
@[nolint defsWithUnderscore]
noncomputable def pacBoundSum (K c : ℕ) (l α : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (K - c),
    (Nat.choose (K - c) i : ℝ) * ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (l - α)

/-- Definitional expansion of `pacBoundSum`. -/
theorem pacBoundSum_def (K c : ℕ) (l α : ℝ) :
    pacBoundSum K c l α =
      ∑ i ∈ Finset.Icc 1 (K - c),
        (Nat.choose (K - c) i : ℝ) * ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (l - α) := by
  rfl

/-- The worst-case Hintikka PAC bound $\max_{0 \le c \le K - 1} \text{pacBoundSum}(K, c, l, \alpha)$
appearing on the RHS of Theorem 3 (eq. (19)) for $K \ge 1$ (and $0$ when $K = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def pacBoundMax (K : ℕ) (l α : ℝ) : ℝ :=
  if hK : 0 < K then
    (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK))
      (fun c ↦ pacBoundSum K c l α)
  else 0

/-- Definitional expansion of `pacBoundMax`. -/
theorem pacBoundMax_def (K : ℕ) (l α : ℝ) :
    pacBoundMax K l α =
      if hK : 0 < K then
        (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK))
          (fun c ↦ pacBoundSum K c l α)
      else 0 := by
  rfl

/-- For every $c < K$, `pacBoundSum K c l α ≤ pacBoundMax K l α`. -/
theorem pacBoundSum_le_pacBoundMax {K c : ℕ} (hc : c < K) (l α : ℝ) :
    pacBoundSum K c l α ≤ pacBoundMax K l α := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  unfold pacBoundMax
  simp only [hK, ↓reduceDIte]
  exact Finset.le_sup' (f := fun c' ↦ pacBoundSum K c' l α) (Finset.mem_range.mpr hc)

/-- Under the power prior and uniform constituent sampling likelihood $P(e_l^c \mid C^w) = w^{-l}$,
the posterior error odds equal `pacBoundSum K c l α`. -/
theorem posteriorErrorOdds_eq_pacBoundSum {K c : ℕ} (l α : ℝ) (hK : 1 ≤ K) (hc : 1 ≤ c) :
    posteriorErrorOdds (constituentPowerWeight α K) (uniformSamplingLikelihood l) K c =
      pacBoundSum K c l α := by
  unfold posteriorErrorOdds pacBoundSum
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by positivity
  have hratio_pos : 0 < (c : ℝ) / ((c : ℝ) + (i : ℝ)) := div_pos hc_pos hci_pos
  rw [mul_div_mul_comm, constituentPowerWeight_ratio α i hK hc]
  have hlik_ratio :
      uniformSamplingLikelihood l (c + i) / uniformSamplingLikelihood l c =
        ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ l := by
    unfold uniformSamplingLikelihood
    have hci_cast : ((c + i : ℕ) : ℝ) = (c : ℝ) + (i : ℝ) := by push_cast; rfl
    rw [hci_cast, ← Real.div_rpow (inv_nonneg.mpr (le_of_lt hci_pos))
      (inv_nonneg.mpr (le_of_lt hc_pos))]
    have hinv : ((c : ℝ) + (i : ℝ))⁻¹ / (c : ℝ)⁻¹ = (c : ℝ) / ((c : ℝ) + (i : ℝ)) := by
      field_simp
    rw [hinv]
  rw [hlik_ratio, ← Real.rpow_add hratio_pos]
  ring_nf

/-- Whenever the posterior odds ratios are bounded by $(c / (c + i))^{l - \alpha}$, the posterior
error odds are bounded above by `pacBoundSum K c l α`. -/
theorem posteriorErrorOdds_le_pacBoundSum {prior likelihood : ℕ → ℝ} {K c : ℕ} {l α : ℝ}
    (hratio : ∀ i ∈ Finset.Icc 1 (K - c),
      (prior (c + i) * likelihood (c + i)) / (prior c * likelihood c) ≤
        ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (l - α)) :
    posteriorErrorOdds prior likelihood K c ≤ pacBoundSum K c l α := by
  unfold posteriorErrorOdds pacBoundSum
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hratio i hi) (Nat.cast_nonneg _)

/-- **Theorem 3 (Exact Posterior Error Odds Bound, eq. (19))** under the paper's actual eq. (16)
Gamma prior (`constituentGammaPrior α K`, for any real $\alpha \in \{0\} \cup [1, \infty)$) and
uniform sampling likelihood ($\lambda \to \infty$ limit of eq. (17)): for $1 \le c < K$, the exact
posterior error odds satisfy
$\epsilon' \le \mathrm{pacBoundSum}(K, c, l, \alpha) \le \mathrm{pacBoundMax}(K, l, \alpha)$. -/
theorem exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real {α : ℝ} (hα : α = 0 ∨ 1 ≤ α)
    {K c : ℕ} (l : ℝ) (hc : 1 ≤ c) (hcK : c < K) :
    errorOddsTransform
        (1 - minimalConstituentPosterior
          (constituentGammaPrior α K) (uniformSamplingLikelihood l) K c) ≤
      pacBoundMax K l α := by
  have hα_nonneg : 0 ≤ α := by rcases hα with rfl | h <;> linarith
  have hK : 1 ≤ K := Nat.le_of_lt (Nat.lt_of_le_of_lt hc hcK)
  have hprior_nonneg := constituentGammaPrior_nonneg hα_nonneg hK
  have hlik_nonneg : ∀ w, 0 ≤ uniformSamplingLikelihood l w :=
    fun w ↦ Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) l
  have hprior_c := constituentGammaPrior_pos hα_nonneg hK hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hlik_c : 0 < uniformSamplingLikelihood l c :=
    Real.rpow_pos_of_pos (inv_pos.mpr hc_pos) l
  rw [errorOddsTransform_one_sub_minimalConstituentPosterior (Nat.le_of_lt hcK)
    hprior_nonneg hlik_nonneg hprior_c hlik_c]
  refine le_trans (posteriorErrorOdds_le_pacBoundSum fun i _ ↦ ?_)
    (pacBoundSum_le_pacBoundMax hcK l α)
  have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by positivity
  have hratio_pos : 0 < (c : ℝ) / ((c : ℝ) + (i : ℝ)) := div_pos hc_pos hci_pos
  have hlik_ratio :
      uniformSamplingLikelihood l (c + i) / uniformSamplingLikelihood l c =
        ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ l := by
    unfold uniformSamplingLikelihood
    rw [show ((c + i : ℕ) : ℝ) = (c : ℝ) + (i : ℝ) by push_cast; rfl,
      ← Real.div_rpow (inv_nonneg.mpr hci_pos.le) (inv_nonneg.mpr hc_pos.le)]
    congr 1; field_simp
  rw [mul_div_mul_comm, hlik_ratio]
  have hmul := mul_le_mul_of_nonneg_right (constituentGammaPrior_ratio_le_pow_real hα i hK hc)
    (Real.rpow_pos_of_pos hratio_pos l).le
  refine le_trans hmul ?_
  rw [← Real.rpow_add hratio_pos]
  exact le_of_eq (congrArg _ (by ring))

/-- **Theorem 3 (Exact Posterior Error Odds Bound, eq. (19))** under the paper's actual eq. (16)
Gamma prior (`constituentGammaPrior α K`, for any $\alpha \in \mathbb{N}$) and uniform sampling
likelihood ($\lambda \to \infty$ limit of eq. (17)): for $1 \le c < K$, the exact posterior error
odds satisfy
$\epsilon' \le \mathrm{pacBoundSum}(K, c, l, \alpha) \le \mathrm{pacBoundMax}(K, l, \alpha)$. -/
theorem exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax (α : ℕ) {K c : ℕ} (l : ℝ)
    (hc : 1 ≤ c) (hcK : c < K) :
    errorOddsTransform
        (1 - minimalConstituentPosterior
          (constituentGammaPrior (α : ℝ) K) (uniformSamplingLikelihood l) K c) ≤
      pacBoundMax K l (α : ℝ) :=
  exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax_real
    (by cases α with | zero => left; simp | succ n => right; exact_mod_cast Nat.succ_pos n) l hc hcK

/-- Equivalence between $P(C^c \mid e_l^c) \ge 1 - \epsilon$ and
`posteriorErrorOdds ≤ errorOddsTransform ε` for any target tolerance $\epsilon < 1$. -/
theorem minimalConstituentPosterior_ge_one_sub_of_posteriorErrorOdds_le
    {prior likelihood : ℕ → ℝ} {K c : ℕ} {ε : ℝ} (hc : c ≤ K)
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w)
    (hprior_c : 0 < prior c) (hlik_c : 0 < likelihood c)
    (hε_lt : ε < 1) :
    1 - ε ≤ minimalConstituentPosterior prior likelihood K c ↔
      posteriorErrorOdds prior likelihood K c ≤ errorOddsTransform ε := by
  rw [minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hc
    (ne_of_gt hprior_c) (ne_of_gt hlik_c)]
  unfold errorOddsTransform
  have hE_nonneg : 0 ≤ posteriorErrorOdds prior likelihood K c :=
    posteriorErrorOdds_nonneg K c hprior_nonneg hlik_nonneg
  have h1E_pos : 0 < 1 + posteriorErrorOdds prior likelihood K c := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ h1E_pos, le_div_iff₀' h1ε_pos]
  constructor <;> intro h <;> linarith

/-- Sufficient PAC sample condition: if `pacBoundSum K c l α ≤ errorOddsTransform ε` for a target
tolerance $\epsilon < 1$, then $P(C^c \mid e_l^c) \ge 1 - \epsilon$. -/
theorem minimalConstituentPosterior_ge_one_sub_of_pacBoundSum_le
    {prior likelihood : ℕ → ℝ} {K c : ℕ} {l α ε : ℝ} (hc : c ≤ K)
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w)
    (hprior_c : 0 < prior c) (hlik_c : 0 < likelihood c)
    (hε_lt : ε < 1)
    (hratio : ∀ i ∈ Finset.Icc 1 (K - c),
      (prior (c + i) * likelihood (c + i)) / (prior c * likelihood c) ≤
        ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (l - α))
    (hpac : pacBoundSum K c l α ≤ errorOddsTransform ε) :
    1 - ε ≤ minimalConstituentPosterior prior likelihood K c := by
  rw [minimalConstituentPosterior_ge_one_sub_of_posteriorErrorOdds_le hc
    hprior_nonneg hlik_nonneg hprior_c hlik_c hε_lt]
  exact le_trans (posteriorErrorOdds_le_pacBoundSum hratio) hpac

/-- For $c \ge 1$, `pacBoundSum K c l α` is antitone in the sample size $l$. -/
theorem pacBoundSum_anti_l {K c : ℕ} {l₁ l₂ α : ℝ} (hc : 1 ≤ c) (hl : l₁ ≤ l₂) :
    pacBoundSum K c l₂ α ≤ pacBoundSum K c l₁ α := by
  unfold pacBoundSum
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by linarith
  have hratio_pos : 0 < (c : ℝ) / ((c : ℝ) + (i : ℝ)) := div_pos hc_pos hci_pos
  have hratio_le_one : (c : ℝ) / ((c : ℝ) + (i : ℝ)) ≤ 1 :=
    (div_le_one hci_pos).mpr (by linarith)
  exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le_one (by linarith)

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun l : ℕ => ∑ i ∈ s, f i l) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun :
        (fun l : ℕ => ∑ i ∈ insert a s, f i l) =
          fun l : ℕ => f a l + ∑ i ∈ s, f i l := by
      ext l; exact Finset.sum_insert ha
    rw [hfun]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For $c \ge 1$, Hintikka's PAC bound sum `pacBoundSum K c (l : ℝ) α` converges to $0$ as
$l \to \infty$. -/
theorem tendsto_pacBoundSum_atTop_zero (K c : ℕ) (α : ℝ) (hc : 1 ≤ c) :
    Filter.Tendsto (fun l : ℕ => pacBoundSum K c (l : ℝ) α) Filter.atTop (nhds 0) := by
  unfold pacBoundSum
  refine tendsto_sum_zero (Finset.Icc 1 (K - c)) _ (fun i hi => ?_)
  have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by linarith
  have hratio_pos : 0 < (c : ℝ) / ((c : ℝ) + (i : ℝ)) := div_pos hc_pos hci_pos
  have hratio_lt_one : (c : ℝ) / ((c : ℝ) + (i : ℝ)) < 1 :=
    (div_lt_one hci_pos).mpr (by linarith)
  have hpow :
      (fun l : ℕ =>
        (Nat.choose (K - c) i : ℝ) * ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ ((l : ℝ) - α)) =
      fun l : ℕ =>
        ((Nat.choose (K - c) i : ℝ) * ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α)) *
          (((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ l) := by
    ext l
    have hsub : (l : ℝ) - α = -α + (l : ℝ) := by ring
    rw [hsub, Real.rpow_add hratio_pos, Real.rpow_natCast]
    ring
  rw [hpow]
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hratio_pos) hratio_lt_one).const_mul
      ((Nat.choose (K - c) i : ℝ) * ((c : ℝ) / ((c : ℝ) + (i : ℝ))) ^ (-α))

/-- As the sample size $l \to \infty$, the posterior probability of the minimal constituent $C^c$
converges to $1$. -/
theorem tendsto_minimalConstituentPosterior_atTop_one {K c : ℕ} (α : ℝ)
    (hc_pos : 1 ≤ c) (hcK : c ≤ K) :
    Filter.Tendsto
      (fun l : ℕ =>
        minimalConstituentPosterior
          (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c)
      Filter.atTop (nhds 1) := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hfun :
      (fun l : ℕ =>
        minimalConstituentPosterior
          (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c) =
      fun l : ℕ => (1 + pacBoundSum K c (l : ℝ) α)⁻¹ := by
    ext l
    have hprior_c : constituentPowerWeight α K c ≠ 0 :=
      ne_of_gt (constituentPowerWeight_pos α hK hc_pos)
    have hlik_c : uniformSamplingLikelihood (l : ℝ) c ≠ 0 := by
      unfold uniformSamplingLikelihood
      have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
      exact ne_of_gt (Real.rpow_pos_of_pos (inv_pos.mpr hc_real) (l : ℝ))
    rw [minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hcK hprior_c hlik_c,
      posteriorErrorOdds_eq_pacBoundSum (l : ℝ) α hK hc_pos, one_div]
  rw [hfun]
  have hden :
      Filter.Tendsto (fun l : ℕ => 1 + pacBoundSum K c (l : ℝ) α) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_pacBoundSum_atTop_zero K c α hc_pos)
  simpa using hden.inv₀ one_ne_zero

/-- PAC sample-size existence: for every $1 \le c \le K$, $\alpha \in \mathbb{R}$, and target error
$\epsilon \in (0, 1)$, there exists a finite threshold $l_0 \in \mathbb{N}$ such that
$P(C^c \mid e_l^c) \ge 1 - \epsilon$ for all $l \ge l_0$. -/
theorem exists_sampleSize_minimalConstituentPosterior_ge_one_sub {K c : ℕ} (α : ℝ)
    {ε : ℝ} (hc_pos : 1 ≤ c) (hcK : c ≤ K) (hε_pos : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
      1 - ε ≤ minimalConstituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c := by
  have htend := tendsto_minimalConstituentPosterior_atTop_one α hc_pos hcK
  have hev := htend.eventually (Ici_mem_nhds (by linarith : 1 - ε < 1))
  exact Filter.eventually_atTop.mp hev

/-- As $l \to \infty$, the posterior probability of every non-minimal constituent $C^w$ ($w \ne c$)
converges to $0$. -/
theorem tendsto_nonminimalConstituentPosterior_atTop_zero {K c w : ℕ} (α : ℝ)
    (hc_pos : 1 ≤ c) (hcK : c ≤ K) (hw : w ≠ c) :
    Filter.Tendsto
      (fun l : ℕ =>
        constituentPosterior
          (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c w)
      Filter.atTop (nhds 0) := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_nonneg := constituentPowerWeight_nonneg α K
  have hlik_nonneg (l : ℕ) (w' : ℕ) : 0 ≤ uniformSamplingLikelihood (l : ℝ) w' :=
    Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w')) (l : ℝ)
  have hlow (l : ℕ) :=
    constituentPosterior_nonneg (K := K) (c := c) hprior_nonneg (hlik_nonneg l) w
  have hhigh (l : ℕ) :
      constituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c w ≤
      1 - minimalConstituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c := by
    have hprior_c := constituentPowerWeight_pos α hK hc_pos
    have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
    have hlik_c : 0 < uniformSamplingLikelihood (l : ℝ) c :=
      Real.rpow_pos_of_pos (inv_pos.mpr hc_real) (l : ℝ)
    have hden_pos :=
      constituentPosteriorDenom_pos (K := K) hprior_nonneg (hlik_nonneg l) hprior_c hlik_c
    have hsum := sum_choose_mul_constituentPosterior_eq_one hcK (ne_of_gt hden_pos)
    have hrange : Finset.range (K - c + 1) = insert 0 (Finset.Icc 1 (K - c)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hsum
    simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul] at hsum
    by_cases hcond : c ≤ w ∧ w ≤ K
    · have hi_mem : w - c ∈ Finset.Icc 1 (K - c) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcw : c + (w - c) = w := Nat.add_sub_of_le hcond.1
      have hchoose_ge : (1 : ℝ) ≤ (Nat.choose (K - c) (w - c) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : w - c ≤ K - c)
      have hle_term := mul_le_mul_of_nonneg_right hchoose_ge (hlow l)
      rw [one_mul] at hle_term
      have hle_sum := Finset.single_le_sum
        (f := fun i => (Nat.choose (K - c) i : ℝ) *
          constituentPosterior (constituentPowerWeight α K)
            (uniformSamplingLikelihood (l : ℝ)) K c (c + i))
        (fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (constituentPosterior_nonneg hprior_nonneg (hlik_nonneg l) (c + i))) hi_mem
      rw [hcw] at hle_sum
      unfold minimalConstituentPosterior; linarith
    · have hw_zero :
          constituentPosterior
            (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c w = 0 := by
        unfold constituentPosterior; split_ifs; rfl
      have hnonmin_nonneg :
          0 ≤ ∑ i ∈ Finset.Icc 1 (K - c), (Nat.choose (K - c) i : ℝ) *
            constituentPosterior (constituentPowerWeight α K)
              (uniformSamplingLikelihood (l : ℝ)) K c (c + i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (constituentPosterior_nonneg hprior_nonneg (hlik_nonneg l) (c + i)))
      unfold minimalConstituentPosterior; linarith
  have hsub :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_minimalConstituentPosterior_atTop_one α hc_pos hcK)
  rw [sub_self] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub hlow hhigh

/-! ### Section 5: Finite-$\lambda$ Asymptotic Convergence Directly for Eqs. (16) and (17) -/

private theorem log_sub_log_le_sum_inv (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Real.log ((n : ℝ) + b) - Real.log b ≤ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hnb : 0 < (n : ℝ) + b := by positivity
    have hstep :
        Real.log (((n + 1 : ℕ) : ℝ) + b) - Real.log ((n : ℝ) + b) ≤ 1 / ((n : ℝ) + b) := by
      have hcast : ((n + 1 : ℕ) : ℝ) + b = ((n : ℝ) + b) + 1 := by push_cast; ring
      rw [hcast, ← Real.log_div (by positivity) (ne_of_gt hnb)]
      have hdiv_pos : 0 < (((n : ℝ) + b) + 1) / ((n : ℝ) + b) := by positivity
      have hle := Real.log_le_sub_one_of_pos hdiv_pos
      have hsimp : (((n : ℝ) + b) + 1) / ((n : ℝ) + b) - 1 = 1 / ((n : ℝ) + b) := by
        field_simp; ring
      linarith
    linarith

private theorem prod_shifted_ratio_le_rpow (n : ℕ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hdb : d < b) :
    (∏ k ∈ Finset.range n, (((k : ℝ) + (b - d)) / ((k : ℝ) + b))) ≤
      (b / ((n : ℝ) + b)) ^ d := by
  have hprod_le :
      (∏ k ∈ Finset.range n, (((k : ℝ) + (b - d)) / ((k : ℝ) + b))) ≤
        ∏ k ∈ Finset.range n, Real.exp (-(d / ((k : ℝ) + b))) := by
    refine prod_range_le_prod_range n (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have h1 : 0 ≤ (k : ℝ) + (b - d) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : 0 < (k : ℝ) + b := by positivity
      exact div_nonneg h1 (le_of_lt h2)
    · have h2 : 0 < (k : ℝ) + b := by positivity
      have heq : ((k : ℝ) + (b - d)) / ((k : ℝ) + b) = -(d / ((k : ℝ) + b)) + 1 := by
        field_simp; ring
      rw [heq]
      exact Real.add_one_le_exp _
  refine le_trans hprod_le ?_
  rw [← Real.exp_sum]
  have hsum_eq :
      (∑ k ∈ Finset.range n, -(d / ((k : ℝ) + b))) =
        -d * ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  have hlog := log_sub_log_le_sum_inv n hb
  have hexp_le :
      Real.exp (-d * ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + b)) ≤
        Real.exp (-d * (Real.log ((n : ℝ) + b) - Real.log b)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine le_trans hexp_le ?_
  have hnb : 0 < (n : ℝ) + b := by positivity
  have harg :
      -d * (Real.log ((n : ℝ) + b) - Real.log b) = Real.log (b / ((n : ℝ) + b)) * d := by
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt hnb)]; ring
  rw [harg, ← Real.rpow_def_of_pos (div_pos hb hnb)]

private theorem tendsto_div_add_rpow_atTop_zero {b d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun n : ℕ ↦ (b / ((n : ℝ) + b)) ^ d) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ b / ((n : ℝ) + b)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.tendsto_atTop_add_const_right Filter.atTop b tendsto_natCast_atTop_atTop
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ d) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow (ne_of_gt hd)] using
      (Real.continuousAt_rpow_const 0 d (Or.inr (le_of_lt hd))).tendsto
  exact hrpow.comp hbase

/-- Finite-$\lambda$ asymptotic convergence directly for eq. (16) `constituentGammaPrior` and
eq. (17) `constituentGammaLikelihood` under Hintikka's linear strength $\lambda(w) = \lambda_0 w$
($\lambda_0 > 0$): whenever the total sample size $\sum_z l_z(n) \to \infty$, the minimal
constituent posterior $P(C^c \mid e_n)$ converges to $1$. -/
theorem tendsto_minimalConstituentPosterior_gamma_linear_atTop_one
    {K c : ℕ} {α lam₀ : ℝ} (lSeq : ℕ → Fin c → ℕ)
    (hα : 0 ≤ α) (hlam₀ : 0 < lam₀) (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hgrow : Filter.Tendsto (fun n ↦ ∑ z : Fin c, lSeq n z) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦
        minimalConstituentPosterior
          (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c)
      Filter.atTop (nhds 1) := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_c : 0 < constituentGammaPrior α K c := constituentGammaPrior_pos hα hK hc_pos
  have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
  have hfun :
      (fun n : ℕ ↦
        minimalConstituentPosterior
          (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c) =
      fun n : ℕ ↦
        (1 + posteriorErrorOdds (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c)⁻¹ := by
    ext n
    have hlik_c : 0 < constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n) c :=
      constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ))
        (lSeq n) hc_pos (mul_pos hlam₀ hc_real)
    rw [minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hcK
      (ne_of_gt hprior_c) (ne_of_gt hlik_c), one_div]
  rw [hfun]
  have hodds :
      Filter.Tendsto
        (fun n : ℕ ↦ posteriorErrorOdds (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c)
        Filter.atTop (nhds 0) := by
    unfold posteriorErrorOdds
    refine tendsto_sum_zero (Finset.Icc 1 (K - c)) _ fun i hi ↦ ?_
    have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hci_pos : (0 : ℝ) < ((c + i : ℕ) : ℝ) := by positivity
    let C_i : ℝ := (Nat.choose (K - c) i : ℝ) *
      (constituentGammaPrior α K (c + i) / constituentGammaPrior α K c)
    have hCi_nonneg : 0 ≤ C_i :=
      mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (constituentGammaPrior_nonneg hα hK (c + i)) (le_of_lt hprior_c))
    have hlow : ∀ n, 0 ≤ (Nat.choose (K - c) i : ℝ) *
        ((constituentGammaPrior α K (c + i) *
          constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n) (c + i)) /
          (constituentGammaPrior α K c *
            constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n) c)) := fun n ↦ by
      have h1 := le_of_lt (constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ))
        (lSeq n) (Nat.le_add_right_of_le hc_pos) (mul_pos hlam₀ hci_pos))
      have h2 := le_of_lt (constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ))
        (lSeq n) hc_pos (mul_pos hlam₀ hc_real))
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (constituentGammaPrior_nonneg hα hK _) h1)
          (mul_nonneg (le_of_lt hprior_c) h2))
    let b : ℝ := lam₀ * ((c + i : ℕ) : ℝ)
    let d : ℝ := lam₀ * (i : ℝ)
    have hb : 0 < b := mul_pos hlam₀ hci_pos
    have hd : 0 < d := mul_pos hlam₀ (by positivity)
    have hdb : d < b := by
      dsimp only [b, d]
      have hcast : ((c + i : ℕ) : ℝ) = (c : ℝ) + (i : ℝ) := by push_cast; rfl
      rw [hcast]; nlinarith
    have hhigh : ∀ n,
        (Nat.choose (K - c) i : ℝ) *
          ((constituentGammaPrior α K (c + i) *
            constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n) (c + i)) /
            (constituentGammaPrior α K c *
              constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n) c)) ≤
        C_i * (b / (((∑ z : Fin c, lSeq n z : ℕ) : ℝ) + b)) ^ d := fun n ↦ by
      rw [mul_div_mul_comm, constituentGammaLikelihood_ratio_linear_eq (lSeq n) hc_pos hlam₀,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCi_nonneg
      have hsub : b - d = lam₀ * (c : ℝ) := by
        dsimp only [b, d]; push_cast; ring
      have hprod_eq :
          (∏ m ∈ Finset.range (∑ z : Fin c, lSeq n z),
            (((m : ℝ) + lam₀ * (c : ℝ)) / ((m : ℝ) + lam₀ * ((c + i : ℕ) : ℝ)))) =
          ∏ m ∈ Finset.range (∑ z : Fin c, lSeq n z),
            (((m : ℝ) + (b - d)) / ((m : ℝ) + b)) := by
        rw [hsub]
      rw [hprod_eq]
      exact prod_shifted_ratio_le_rpow (∑ z : Fin c, lSeq n z) hb hd hdb
    have hupper :
        Filter.Tendsto
          (fun n : ℕ ↦ C_i * (b / (((∑ z : Fin c, lSeq n z : ℕ) : ℝ) + b)) ^ d)
          Filter.atTop (nhds 0) := by
      simpa using ((tendsto_div_add_rpow_atTop_zero (b := b) hd).comp hgrow).const_mul C_i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
  have hden :
      Filter.Tendsto
        (fun n : ℕ ↦ 1 + posteriorErrorOdds (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c)
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hodds
  simpa using hden.inv₀ one_ne_zero

/-- Counterexample for Theorem 3 (eq. (19)) on the exact eq. (16) Gamma prior
`constituentGammaPrior 1 2` (`= constituentPowerPrior 1 2`): at $K = 2, c = 1, \alpha = 1, l_0 = 2$
and target tolerance $\epsilon = 3/4 \in (0, 1)$, we have $P(C^1 \mid e_l^1) \ge 1 - \epsilon$ for
**all** $l \ge 2$, yet `pacBoundMax 2 2 1 = 1 / 2 < 3 = errorOddsTransform ε`. -/
theorem errata_thm3_slack_epsilon_counterexample :
    let K := 2
    let c := 1
    let α : ℝ := 1
    let ε : ℝ := 3 / 4
    0 < ε ∧ ε < 1 ∧
      (∀ l : ℝ, 2 ≤ l →
        1 - ε ≤ minimalConstituentPosterior
          (constituentGammaPrior α K) (uniformSamplingLikelihood l) K c) ∧
      pacBoundSum K 0 2 α = 0 ∧
      pacBoundSum K 1 2 α = 1 / 2 ∧
      pacBoundMax K 2 α < errorOddsTransform ε := by
  dsimp only
  have hpac0 : pacBoundSum 2 0 2 1 = 0 := by
    unfold pacBoundSum
    have hIcc : Finset.Icc 1 (2 - 0) = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]; norm_num
  have hpac1 : pacBoundSum 2 1 2 1 = 1 / 2 := by
    unfold pacBoundSum
    have hIcc : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
    rw [hIcc]; norm_num
  have hmax : pacBoundMax 2 2 1 = 1 / 2 := by
    unfold pacBoundMax
    simp only [Nat.zero_lt_two, ↓reduceDIte]
    have hrange : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    simp only [hrange]
    rw [Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton,
      hpac0, hpac1]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, hpac0, hpac1, ?_⟩
  · intro l hl
    have hprior_nn := constituentGammaPrior_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by decide : 1 ≤ 2)
    have hlik_nn : ∀ w, 0 ≤ uniformSamplingLikelihood l w :=
      fun w ↦ Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) l
    have hprior_c : 0 < constituentGammaPrior 1 2 1 :=
      constituentGammaPrior_pos (by norm_num) (by decide) (by decide)
    have hlik_c : 0 < uniformSamplingLikelihood l 1 := by
      unfold uniformSamplingLikelihood; norm_num
    rw [minimalConstituentPosterior_ge_one_sub_of_posteriorErrorOdds_le (by decide)
      hprior_nn hlik_nn hprior_c hlik_c (by norm_num),
      ← errorOddsTransform_one_sub_minimalConstituentPosterior (by decide)
        hprior_nn hlik_nn hprior_c hlik_c]
    have hle := exactPosteriorErrorOdds_gammaPrior_le_pacBoundMax 1 (K := 2) (c := 1) l
      (by decide) (by decide)
    have hpac0_l : pacBoundSum 2 0 l 1 = 0 := by
      unfold pacBoundSum
      rw [show Finset.Icc 1 (2 - 0) = ({1, 2} : Finset ℕ) by decide]
      simp [Real.zero_rpow (show l - 1 ≠ 0 by linarith)]
    have hmax_l : pacBoundMax 2 l 1 ≤ 1 / 2 := by
      unfold pacBoundMax
      simp only [Nat.zero_lt_two, ↓reduceDIte, show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
      rw [Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton, hpac0_l]
      have h1 := pacBoundSum_anti_l (K := 2) (c := 1) (α := 1) (by decide) hl
      exact max_le (by norm_num) (by linarith)
    have herr : errorOddsTransform (3 / 4 : ℝ) = 3 := by unfold errorOddsTransform; norm_num
    simp only [Nat.cast_one] at hle
    linarith
  · rw [hmax]; unfold errorOddsTransform; norm_num

end Papers.arxiv_2502_05744
