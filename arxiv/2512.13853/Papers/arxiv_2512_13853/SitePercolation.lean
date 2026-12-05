module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.LayeredPercolation
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Site Percolation for Dropout Neural Networks

This module formalizes Section 3.1 and the auxiliary limit lemmas of
Appendix A (`\label{lemma:3:proofs:np0}`, and the
depth-dependent scaling remark at `remaining_proofs.tex:39-42`) of Finley Devlin and Jaron
Sanders, *Dropout Neural Network Training Viewed from a Percolation Perspective*
(`arXiv:2512.13853v3`).

## Main declarations

- `Papers.arxiv_2512_13853.thetaSite_eq`: Proposition 3.1, proving the
  exact closed-form expression $\theta^{\mathrm{site}}(p, W, L) = (1 - p^W)^L$ for $W > 0$.
- `tendsto_one_sub_pow_pow_one_of_tendsto_mul_pow_zero`: Lemma A.1, proving that if $n p^{W(n)}
  \to 0$ as $n \to \infty$, then
  $(1 - p^{W(n)})^n \to 1$.
- `tendsto_one_sub_pow_pow_zero_of_tendsto_mul_pow_atTop`: Lemma A.2, proving that for $p \in
  (0, 1)$, if $n p^{W(n)} \to \infty$
  as $n \to \infty$, then $(1 - p^{W(n)})^n \to 0$.
- `Papers.arxiv_2512_13853.tendsto_one_sub_pow_scaled_one`,
  `Papers.arxiv_2512_13853.tendsto_one_sub_pow_scaled_zero`: Appendix A scaling remark
  (`remaining_proofs.tex` lines 39–42), extending Lemmas A.1 and A.2 to depth-dependent dropout
  parameters $p = p(n)$.
- `Papers.arxiv_2512_13853.tendsto_div_log_atTop_of_isLittleO`,
  `Papers.arxiv_2512_13853.tendsto_div_log_zero_of_isLittleO`,
  `Papers.arxiv_2512_13853.tendsto_thetaSite_one_of_omega_log`,
  `Papers.arxiv_2512_13853.siteCritThreshold_eq_one_of_omega_log`,
  `Papers.arxiv_2512_13853.tendsto_thetaSite_zero_of_isLittleO_log`,
  `siteCritThreshold_eq_zero_of_isLittleO_log`: Proposition 3.2, establishing the noncritical
  scalings
  $W(n) = \omega(\log n)$ ($p_c = 1$) and $W(n) = o(\log n)$ ($p_c = 0$).
- `Papers.arxiv_2512_13853.tendsto_thetaSite_one_of_tendsto_div_log_lt`,
  `Papers.arxiv_2512_13853.tendsto_thetaSite_zero_of_tendsto_div_log_gt`,
  `Papers.arxiv_2512_13853.siteCritThreshold_eq_exp_neg_inv_of_tendsto_div_log`,
  `Papers.arxiv_2512_13853.tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero`:
  Proposition 3.3, establishing critical logarithmic scaling
  $W(n)/\log n \to c > 0$ with $p_c = \exp(-1/c)$ and the real-width boundary limit $e^{-1}$.
- `Papers.arxiv_2512_13853.siteScaledWidth` and its specialization corollaries
  (`tendsto_thetaSite_one_of_one_lt_tau`, `siteCritThreshold_eq_one_of_one_lt_tau`,
  `tendsto_thetaSite_zero_of_tau_lt_one`, `siteCritThreshold_eq_zero_of_tau_lt_one`,
  `tendsto_thetaSite_one_of_tau_eq_one_of_lt`, `tendsto_thetaSite_zero_of_tau_eq_one_of_gt`,
  `siteCritThreshold_eq_exp_neg_inv_of_tau_eq_one`, and
  `tendsto_sInf_abs_thetaSite_sub_Icc_zero_of_tau_eq_one_of_eq`): polynomial-logarithmic width
  scalings $\lfloor (C_1 \log n)^\tau \rfloor + C_2$.
- `Papers.arxiv_2512_13853.exists_prob_tendsto_thetaSite_zero_of_isBigO_log`,
  `Papers.arxiv_2512_13853.tendsto_width_div_depth_zero_of_isBigO_log`: Remark
  (`percolation_theory.tex` lines 62–63), establishing non-percolation and asymptotic
  depth-dominance whenever $W(n) = O(\log L(n))$ with $L(n) \to \infty$.

## Source correspondence

- `percolation_theory.tex` (lines 10–64):
  `\label{sec:3:site}`, and lines 62–63.
- `remaining_proofs.tex` (lines 5–116):
  `\label{lemma:3:proofs:np0}`, Remark (lines 39–42), and
  proofs of `\label{prop:3:site:1}` (lines 46–52), `\label{prop:3:site:2:trivial}`
  (lines 54–83), and `\label{prop:3:site:2:critical}` (lines 85–116).

## Formalization notes

- **`percolation_theory.tex:41` (`\label{prop:3:site:2:critical}`, Proposition 3.3(iii))**:
  For integer-valued widths $W : \mathbb{N} \to \mathbb{N}$ and $c > 0$, the condition
  $W(n) = c \log n + o(1)$ is uninhabited (`Errata.lean`), whereas for real-valued widths
  $w : \mathbb{N} \to \mathbb{R}$ satisfying $w(n) - c \log n \to 0$, the limit
  $(1 - \exp(-1/c)^{w(n)})^n \to e^{-1}$ holds
  (`tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open Filter Asymptotics

/-! ### Section 3.1: Closed-Form Site Percolation Function (Proposition 3.1) -/

private lemma prod_ite_eq_ite_forall {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] [Decidable (∀ i : α, P i)] (g : α → ℝ) :
    (∏ i : α, if P i then g i else 0) = if (∀ i : α, P i) then (∏ i : α, g i) else 0 := by
  split_ifs with h
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : P i := h i
    simp [hi]
  · push Not at h
    rcases h with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- The probability under a single hidden layer of site percolation with removal probability $p$
that all $W$ vertices in the layer are deleted is $p^W$. -/
lemma sum_siteLayerProbWeight_all_false (p : ℝ) (W : ℕ) :
    (∑ layer : Fin W → Bool,
      if (∀ i : Fin W, layer i = false) then siteLayerProbWeight p W layer else 0) = p ^ W := by
  have hRewrite :
      (∑ layer : Fin W → Bool,
        if (∀ i : Fin W, layer i = false) then siteLayerProbWeight p W layer else 0) =
      ∑ layer : Fin W → Bool,
        ∏ i : Fin W, if layer i = false then (if layer i then (1 - p) else p) else 0 := by
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    rw [siteLayerProbWeight_def]
    exact (prod_ite_eq_ite_forall (fun i : Fin W ↦ layer i = false)
      (fun i : Fin W ↦ if layer i then (1 - p) else p)).symm
  rw [hRewrite, ← Fintype.prod_sum (fun (_ : Fin W) (b : Bool) ↦
    if b = false then (if b then (1 - p) else p) else 0)]
  simp

/-- The probability under a single hidden layer of site percolation with removal probability $p$
that at least one of the $W$ vertices in the layer is retained is $1 - p^W$. -/
lemma sum_siteLayerProbWeight_exists_true (p : ℝ) (W : ℕ) :
    (∑ layer : Fin W → Bool,
      if (∃ i : Fin W, layer i = true) then siteLayerProbWeight p W layer else 0) =
      1 - p ^ W := by
  have hPart :
      (∑ layer : Fin W → Bool,
        if (∃ i : Fin W, layer i = true) then siteLayerProbWeight p W layer else 0) +
      (∑ layer : Fin W → Bool,
        if (∀ i : Fin W, layer i = false) then siteLayerProbWeight p W layer else 0) =
      ∑ layer : Fin W → Bool, siteLayerProbWeight p W layer := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    by_cases hEx : ∃ i : Fin W, layer i = true
    · have hNotAll : ¬ ∀ i : Fin W, layer i = false := by
        rcases hEx with ⟨i, hi⟩
        intro hAll
        have := hAll i
        rw [hi] at this
        contradiction
      simp [hEx, hNotAll]
    · have hAll : ∀ i : Fin W, layer i = false := by
        intro i
        by_contra hNe
        apply hEx
        exact ⟨i, Bool.eq_true_of_not_eq_false hNe⟩
      simp [hAll]
  rw [sum_siteLayerProbWeight_all_false, sum_siteLayerProbWeight] at hPart
  linarith

/-- For any $W > 0$, $L \in \mathbb{N}$, and $p \in \mathbb{R}$, the site percolation function
is given by $\theta^{\mathrm{site}}(p, W, L) = (1 - p^W)^L$. -/
theorem thetaSite_eq (p : ℝ) {W : ℕ} (hW : 0 < W) (L : ℕ) :
    thetaSite p W L = (1 - p ^ W) ^ L := by
  rw [thetaSite_def]
  have hRewrite :
      (∑ cfg : SiteConfig W L,
        if (siteConnectedOutputs cfg).Nonempty then siteProbWeight p W L cfg else 0) =
      ∑ cfg : SiteConfig W L,
        ∏ ℓ : Fin L,
          if (∃ i : Fin W, cfg ℓ i = true) then siteLayerProbWeight p W (cfg ℓ) else 0 := by
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    have hIff := siteConnectedOutputs_nonempty_iff hW cfg
    have hIte :
        (if (siteConnectedOutputs cfg).Nonempty then siteProbWeight p W L cfg else 0) =
          (if (∀ ℓ : Fin L, ∃ i : Fin W, cfg ℓ i = true) then siteProbWeight p W L cfg else 0) :=
      if_ctx_congr hIff (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hIte, siteProbWeight_def]
    exact (prod_ite_eq_ite_forall (fun ℓ : Fin L ↦ ∃ i : Fin W, cfg ℓ i = true)
      (fun ℓ : Fin L ↦ siteLayerProbWeight p W (cfg ℓ))).symm
  rw [hRewrite, ← Fintype.prod_sum (fun (_ : Fin L) (layer : Fin W → Bool) ↦
    if (∃ i : Fin W, layer i = true) then siteLayerProbWeight p W layer else 0)]
  simp [sum_siteLayerProbWeight_exists_true]

@[simp]
lemma thetaSite_zero_width (p : ℝ) (L : ℕ) :
    thetaSite p 0 L = 0 := by
  rw [thetaSite_def]
  refine Finset.sum_eq_zero fun cfg _ ↦ ?_
  have hEmpty : ¬ (siteConnectedOutputs cfg).Nonempty := by
    rintro ⟨j, _⟩
    exact Fin.elim0 j
  simp [hEmpty]

@[simp]
lemma thetaSite_zero_prob {W : ℕ} (hW : 0 < W) (L : ℕ) :
    thetaSite 0 W L = 1 := by
  rw [thetaSite_eq 0 hW L, zero_pow (Nat.ne_of_gt hW), sub_zero, one_pow]

@[simp]
lemma thetaSite_one_prob (W : ℕ) {L : ℕ} (hL : 0 < L) :
    thetaSite 1 W L = 0 := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · exact thetaSite_zero_width 1 L
  · rw [thetaSite_eq 1 hW L, one_pow, sub_self, zero_pow (Nat.ne_of_gt hL)]

/-! ### Appendix A: Auxiliary Asymptotic Lemmas (Lemmas A.1, A.2, Remark A.3) -/

/-- If $n p^{W(n)} \to 0$ as $n \to \infty$, then $(1 - p^{W(n)})^n \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_pow_pow_one_of_tendsto_mul_pow_zero {p : ℝ}
    {W : ℕ → ℕ} (hW : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (1 - p ^ W n) ^ n) atTop (nhds 1) := by
  have hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-p ^ W n)) atTop (nhds 0) := by
    simpa only [mul_neg, neg_zero] using hW.neg
  simpa only [sub_eq_add_neg, Real.exp_zero] using Real.tendsto_one_add_pow_exp_of_tendsto hg

/-- For $p \in (0, 1)$, if $n p^{W(n)} \to \infty$ as $n \to \infty$, then
$(1 - p^{W(n)})^n \to 0$ as $n \to \infty$. -/
theorem tendsto_one_sub_pow_pow_zero_of_tendsto_mul_pow_atTop {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W : ℕ → ℕ} (hW : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (1 - p ^ W n) ^ n) atTop (nhds 0) := by
  have hUpper : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * p ^ W n))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hW)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun n ↦ ?_)
    (fun n ↦ ?_)
  · refine pow_nonneg ?_ n
    have hle : p ^ W n ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
    linarith
  · have hle : 1 - p ^ W n ≤ Real.exp (-p ^ W n) := by
      linarith [Real.add_one_le_exp (-p ^ W n)]
    have hnn : 0 ≤ 1 - p ^ W n := by
      have : p ^ W n ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
      linarith
    calc
      (1 - p ^ W n) ^ n ≤ (Real.exp (-p ^ W n)) ^ n := pow_le_pow_left₀ hnn hle n
      _ = Real.exp (-((n : ℝ) * p ^ W n)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- Depth-dependent dropout parameter extension (`remaining_proofs.tex` lines 39–42): for
$p : \mathbb{N} \to \mathbb{R}$, if $n p(n)^{W(n)} \to 0$ as $n \to \infty$, then
$(1 - p(n)^{W(n)})^n \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_pow_scaled_one {p : ℕ → ℝ} {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ W n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (1 - (p n) ^ W n) ^ n) atTop (nhds 1) := by
  have hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-(p n) ^ W n)) atTop (nhds 0) := by
    simpa only [mul_neg, neg_zero] using hW.neg
  simpa only [sub_eq_add_neg, Real.exp_zero] using Real.tendsto_one_add_pow_exp_of_tendsto hg

/-- Depth-dependent dropout parameter extension (`remaining_proofs.tex` lines 39–42): for
$p(n) \in [0, 1]$, if $n p(n)^{W(n)} \to \infty$ as $n \to \infty$, then
$(1 - p(n)^{W(n)})^n \to 0$ as $n \to \infty$. -/
theorem tendsto_one_sub_pow_scaled_zero {p : ℕ → ℝ} (hp₀ : ∀ n, 0 ≤ p n) (hp₁ : ∀ n, p n ≤ 1)
    {W : ℕ → ℕ} (hW : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (1 - (p n) ^ W n) ^ n) atTop (nhds 0) := by
  have hUpper : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (p n) ^ W n))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hW)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun n ↦ ?_)
    (fun n ↦ ?_)
  · refine pow_nonneg ?_ n
    have : (p n) ^ W n ≤ 1 := pow_le_one₀ (hp₀ n) (hp₁ n)
    linarith
  · have hle : 1 - (p n) ^ W n ≤ Real.exp (-(p n) ^ W n) := by
      linarith [Real.add_one_le_exp (-(p n) ^ W n)]
    have hnn : 0 ≤ 1 - (p n) ^ W n := by
      have : (p n) ^ W n ≤ 1 := pow_le_one₀ (hp₀ n) (hp₁ n)
      linarith
    calc
      (1 - (p n) ^ W n) ^ n ≤ (Real.exp (-(p n) ^ W n)) ^ n := pow_le_pow_left₀ hnn hle n
      _ = Real.exp (-((n : ℝ) * (p n) ^ W n)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-! ### Shared Asymptotic Helpers for Site Percolation -/

private lemma mul_pow_eq_exp_log_add {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (w : ℕ) :
    x * p ^ w = Real.exp (Real.log x + (w : ℝ) * Real.log p) := by
  rw [Real.exp_add, Real.exp_log hx, ← Real.rpow_natCast p, Real.rpow_def_of_pos hp,
    mul_comm (Real.log p)]

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma thetaSite_eq_one_sub_pow_of_pos_depth (p : ℝ) (W : ℕ) {L : ℕ} (hL : 0 < L) :
    thetaSite p W L = (1 - p ^ W) ^ L := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · rw [thetaSite_zero_width, pow_zero, sub_self, zero_pow (Nat.ne_of_gt hL)]
  · exact thetaSite_eq p hW L

private lemma eventuallyEq_mul_pow_exp_factor {p : ℝ} (hp : 0 < p) (W : ℕ → ℕ) :
    (fun n : ℕ ↦ (n : ℝ) * p ^ W n) =ᶠ[atTop]
      (fun n : ℕ ↦
        Real.exp (Real.log (n : ℝ) * (1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p))) := by
  filter_upwards [eventually_gt_atTop 1] with n hn1
  have hnPos : 0 < (n : ℝ) := by positivity
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  rw [mul_pow_eq_exp_log_add hnPos hp]
  congr 1
  field_simp [hLogPos.ne']

private lemma one_mem_siteCritSet (W : ℕ → ℕ) :
    (1 : ℝ) ∈
      { p ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) } := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (thetaSite_one_prob (W n) hn).symm

private lemma zero_not_mem_siteCritSet_of_eventually_pos {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, 0 < W n) :
    (0 : ℝ) ∉
      { p ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) } := by
  intro h0
  have h1 : Tendsto (fun n : ℕ ↦ thetaSite 0 (W n) n) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW] with n hn
    exact (thetaSite_zero_prob hn n).symm
  have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0.2
  norm_num at hEq

/-! ### Section 3.1: Noncritical Scalings (Proposition 3.2) -/

/-- If $\log n = o(W(n))$ for $W : \mathbb{N} \to \mathbb{N}$, then $W(n) / \log n \to \infty$
as $n \to \infty$. -/
lemma tendsto_div_log_atTop_of_isLittleO {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hW.bound (inv_pos.mpr hM'), eventually_gt_atTop 1] with n hn hn1
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hBound : Real.log (n : ℝ) ≤ M'⁻¹ * (W n : ℝ) := by
    simpa [Real.norm_of_nonneg hLogPos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  have hDiv : M' ≤ (W n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hLogPos]
    calc
      M' * Real.log (n : ℝ) ≤ M' * (M'⁻¹ * (W n : ℝ)) := by gcongr
      _ = (W n : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hM'.ne', one_mul]
  exact (le_max_left M 1).trans hDiv

/-- If $W(n) = o(\log n)$, then $W(n) / \log n \to 0$ as $n \to \infty$. -/
lemma tendsto_div_log_zero_of_isLittleO {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
  hW.tendsto_div_nhds_zero

private lemma eventually_pos_of_tendsto_div_log_atTop {W : ℕ → ℕ}
    (hDiv : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 0 < W n := by
  filter_upwards [hDiv.eventually_gt_atTop 0, eventually_gt_atTop 1] with n hPos hn1
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hWPos : 0 < (W n : ℝ) := by
    by_contra hLe
    push Not at hLe
    have : (W n : ℝ) / Real.log (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hLe hLogPos.le
    linarith
  exact Nat.cast_pos.mp hWPos

/-- If $p \in (0, 1)$ and $W(n) = \omega(\log n)$, then $\theta_n^{\mathrm{site}}(p) \to 1$ as
$n \to \infty$. -/
theorem tendsto_thetaSite_one_of_omega_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 1) := by
  have hDiv := tendsto_div_log_atTop_of_isLittleO hW
  have hLogp : Real.log p < 0 := Real.log_neg hp₀ hp₁
  have hFactor :
      Tendsto (fun n : ℕ ↦ 1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p) atTop atBot :=
    tendsto_const_nhds.add_atBot (hDiv.atTop_mul_const_of_neg hLogp)
  have hProd :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p))
        atTop atBot := by
    simpa only [Function.comp_def, mul_neg, neg_neg] using
      tendsto_neg_atTop_atBot.comp
        (tendsto_log_natCast_atTop.atTop_mul_atTop₀ (tendsto_neg_atBot_atTop.comp hFactor))
  have hMulZero : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp hProd).congr' (eventuallyEq_mul_pow_exp_factor hp₀ W).symm
  have hPow := tendsto_one_sub_pow_pow_one_of_tendsto_mul_pow_zero hMulZero
  refine hPow.congr' ?_
  filter_upwards [eventually_pos_of_tendsto_div_log_atTop hDiv] with n hn
  exact (thetaSite_eq p hn n).symm

/-- If $W(n) = \omega(\log n)$, then the critical percolation threshold for site percolation is
$p_c = 1$. -/
theorem siteCritThreshold_eq_one_of_omega_log {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (W n : ℝ))) :
    siteCritThreshold W id = 1 := by
  rw [siteCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) }
  have hWPos := eventually_pos_of_tendsto_div_log_atTop (tendsto_div_log_atTop_of_isLittleO hW)
  have hS1 : S = {1} := by
    ext p
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ one_mem_siteCritSet W⟩
    rcases eq_or_lt_of_le hp.1.1 with rfl | hpPos
    · exact False.elim (zero_not_mem_siteCritSet_of_eventually_pos hWPos hp)
    · rcases eq_or_lt_of_le hp.1.2 with rfl | hpLt1
      · rfl
      · have h1 := tendsto_thetaSite_one_of_omega_log hpPos hpLt1 hW
        have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hp.2
        norm_num at hEq
  rw [hS1, csInf_singleton]

/-- If $p \in (0, 1)$ and $W(n) = o(\log n)$, then $\theta_n^{\mathrm{site}}(p) \to 0$ as
$n \to \infty$. -/
theorem tendsto_thetaSite_zero_of_isLittleO_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) := by
  have hDiv := tendsto_div_log_zero_of_isLittleO hW
  have hFactor :
      Tendsto (fun n : ℕ ↦ 1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p) atTop (nhds 1) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hDiv.mul_const (Real.log p))
  have hProd :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p))
        atTop atTop :=
    tendsto_log_natCast_atTop.atTop_mul_pos zero_lt_one hFactor
  have hMulAtTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hProd).congr' (eventuallyEq_mul_pow_exp_factor hp₀ W).symm
  have hPow := tendsto_one_sub_pow_pow_zero_of_tendsto_mul_pow_atTop hp₀ hp₁ hMulAtTop
  refine hPow.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (thetaSite_eq_one_sub_pow_of_pos_depth p (W n) hn).symm

/-- If $W(n) = o(\log n)$, then the critical percolation threshold for site percolation is
$p_c = 0$. -/
theorem siteCritThreshold_eq_zero_of_isLittleO_log {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    siteCritThreshold W id = 0 := by
  rw [siteCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) }
  have hNonempty : S.Nonempty := ⟨1, one_mem_siteCritSet W⟩
  have hBdd : BddBelow S := bddBelow_critThreshold_set thetaSite W id
  apply le_antisymm
  · by_contra hPos
    push Not at hPos
    set p₀ := min (1 / 2 : ℝ) (sInf S / 2)
    have hp₀Pos : 0 < p₀ := lt_min (by norm_num) (by linarith)
    have hp₀Lt1 : p₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hp₀Mem : p₀ ∈ S :=
      ⟨⟨hp₀Pos.le, hp₀Lt1.le⟩, tendsto_thetaSite_zero_of_isLittleO_log hp₀Pos hp₀Lt1 hW⟩
    have hInfLe : sInf S ≤ p₀ := csInf_le hBdd hp₀Mem
    have hp₀Lt : p₀ < sInf S := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith
  · exact le_csInf hNonempty fun p hp ↦ hp.1.1

/-! ### Section 3.1: Critical Logarithmic Scaling (Proposition 3.3) -/

private lemma eventually_pos_of_tendsto_div_log {c : ℝ} (hc : 0 < c) {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop (nhds c)) :
    ∀ᶠ n : ℕ in atTop, 0 < W n := by
  filter_upwards [hW.eventually (lt_mem_nhds hc),
    eventually_gt_atTop 1] with n hPos hn1
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hWPos : 0 < (W n : ℝ) := by
    by_contra hLe
    push Not at hLe
    have : (W n : ℝ) / Real.log (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hLe hLogPos.le
    linarith
  exact Nat.cast_pos.mp hWPos

/-- Under critical logarithmic scaling $W(n) / \log n \to c$ with $c > 0$, if
$0 < p < \exp(-1 / c)$, then $\theta_n^{\mathrm{site}}(p) \to 1$ as $n \to \infty$. -/
theorem tendsto_thetaSite_one_of_tendsto_div_log_lt {p c : ℝ} (hp₀ : 0 < p) (hc : 0 < c)
    {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop (nhds c))
    (hp : p < Real.exp (-1 / c)) :
    Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 1) := by
  have hLogp : Real.log p < -1 / c := by
    rw [← Real.log_exp (-1 / c)]
    exact Real.log_lt_log hp₀ hp
  have hCoeffNeg : 1 + c * Real.log p < 0 := by
    have : c * Real.log p < c * (-1 / c) := mul_lt_mul_of_pos_left hLogp hc
    rw [mul_div_cancel₀ (-1) hc.ne'] at this
    linarith
  have hFactor :
      Tendsto (fun n : ℕ ↦ 1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p) atTop
        (nhds (1 + c * Real.log p)) :=
    tendsto_const_nhds.add (hW.mul_const (Real.log p))
  have hProd :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p))
        atTop atBot :=
    tendsto_log_natCast_atTop.atTop_mul_neg hCoeffNeg hFactor
  have hMulZero : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp hProd).congr' (eventuallyEq_mul_pow_exp_factor hp₀ W).symm
  have hPow := tendsto_one_sub_pow_pow_one_of_tendsto_mul_pow_zero hMulZero
  refine hPow.congr' ?_
  filter_upwards [eventually_pos_of_tendsto_div_log hc hW] with n hn
  exact (thetaSite_eq p hn n).symm

/-- Under critical logarithmic scaling $W(n) / \log n \to c$ with $c > 0$, if
$\exp(-1 / c) < p < 1$, then $\theta_n^{\mathrm{site}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaSite_zero_of_tendsto_div_log_gt {p c : ℝ} (hp₁ : p < 1) (hc : 0 < c)
    {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop (nhds c))
    (hp : Real.exp (-1 / c) < p) :
    Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) := by
  have hp₀ : 0 < p := (Real.exp_pos _).trans hp
  have hLogp : -1 / c < Real.log p := by
    rw [← Real.log_exp (-1 / c)]
    exact Real.log_lt_log (Real.exp_pos _) hp
  have hCoeffPos : 0 < 1 + c * Real.log p := by
    have : c * (-1 / c) < c * Real.log p := mul_lt_mul_of_pos_left hLogp hc
    rw [mul_div_cancel₀ (-1) hc.ne'] at this
    linarith
  have hFactor :
      Tendsto (fun n : ℕ ↦ 1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p) atTop
        (nhds (1 + c * Real.log p)) :=
    tendsto_const_nhds.add (hW.mul_const (Real.log p))
  have hProd :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (1 + (W n : ℝ) / Real.log (n : ℝ) * Real.log p))
        atTop atTop :=
    tendsto_log_natCast_atTop.atTop_mul_pos hCoeffPos hFactor
  have hMulAtTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hProd).congr' (eventuallyEq_mul_pow_exp_factor hp₀ W).symm
  have hPow := tendsto_one_sub_pow_pow_zero_of_tendsto_mul_pow_atTop hp₀ hp₁ hMulAtTop
  refine hPow.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (thetaSite_eq_one_sub_pow_of_pos_depth p (W n) hn).symm

/-- If $c > 0$ and $W(n) / \log n \to c$, then the critical percolation threshold for site
percolation is $p_c = \exp(-1 / c)$. -/
theorem siteCritThreshold_eq_exp_neg_inv_of_tendsto_div_log {c : ℝ} (hc : 0 < c) {W : ℕ → ℕ}
    (hW : Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.log (n : ℝ)) atTop (nhds c)) :
    siteCritThreshold W id = Real.exp (-1 / c) := by
  rw [siteCritThreshold_def, critThreshold_def]
  dsimp only [id]
  set S :=
    { p ∈ Set.Icc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) }
  set pStar := Real.exp (-1 / c)
  have hpStarPos : 0 < pStar := Real.exp_pos _
  have hpStarLt1 : pStar < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
  have hNonempty : S.Nonempty := ⟨1, one_mem_siteCritSet W⟩
  have hBdd : BddBelow S := bddBelow_critThreshold_set thetaSite W id
  have hWPos := eventually_pos_of_tendsto_div_log hc hW
  apply le_antisymm
  · by_contra hGt
    push Not at hGt
    set p₀ := min ((pStar + 1) / 2) ((pStar + sInf S) / 2)
    have hp₀Gt : pStar < p₀ := lt_min (by linarith) (by linarith)
    have hp₀Lt1 : p₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hp₀Pos : 0 < p₀ := hpStarPos.trans hp₀Gt
    have hp₀Mem : p₀ ∈ S :=
      ⟨⟨hp₀Pos.le, hp₀Lt1.le⟩, tendsto_thetaSite_zero_of_tendsto_div_log_gt hp₀Lt1 hc hW hp₀Gt⟩
    have hInfLe : sInf S ≤ p₀ := csInf_le hBdd hp₀Mem
    have hp₀LtInf : p₀ < sInf S := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith
  · refine le_csInf hNonempty fun p hp ↦ ?_
    by_contra hLt
    push Not at hLt
    rcases eq_or_lt_of_le hp.1.1 with rfl | hpPos
    · exact zero_not_mem_siteCritSet_of_eventually_pos hWPos hp
    · have h1 := tendsto_thetaSite_one_of_tendsto_div_log_lt hpPos hc hW hLt
      have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hp.2
      norm_num at hEq

/-- For real-valued width sequences $w : \mathbb{N} \to \mathbb{R}$ satisfying
$w(n) - c \log n \to 0$ with $c > 0$, $(1 - \exp(-1/c)^{w(n)})^n \to e^{-1}$ as $n \to \infty$.
For integer-valued widths $W : \mathbb{N} \to \mathbb{N}$,
the condition $W(n) = c \log n + o(1)$ is uninhabited when $c > 0$ (see
`Papers/arxiv_2512_13853/Errata.lean`). -/
theorem tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ ↦ w n - c * Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (1 - (Real.exp (-1 / c)) ^ (w n)) ^ n) atTop (nhds (Real.exp (-1))) := by
  have hArg : Tendsto (fun n : ℕ ↦ (-1 / c) * (w n - c * Real.log (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hw.const_mul (-1 / c)
  have hMulExp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-1 / c)) ^ (w n)) atTop (nhds 1) := by
    have hExp :
        Tendsto (fun n : ℕ ↦ Real.exp ((-1 / c) * (w n - c * Real.log (n : ℝ))))
          atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hArg
    refine hExp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnPos : 0 < (n : ℝ) := by positivity
    have hArgEq :
        (-1 / c) * (w n - c * Real.log (n : ℝ)) = Real.log (n : ℝ) + (-1 / c) * w n := by
      field_simp [hc.ne']
      ring
    rw [hArgEq, Real.exp_add, Real.exp_log hnPos, Real.exp_mul]
  have hg :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (-((Real.exp (-1 / c)) ^ (w n)))) atTop (nhds (-1)) := by
    simpa only [mul_neg] using hMulExp.neg
  simpa only [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hg

/-! ### Polynomial-Logarithmic Width Specializations (`siteScaledWidth`) -/

/-- Scaled network width $W(n) = \max(0, \lfloor (C_1 \log n)^\tau \rfloor + C_2)$ for
polynomial-logarithmic scaling regimes. -/
noncomputable def siteScaledWidth (C₁ : ℝ) (C₂ : ℤ) (τ : ℝ) (n : ℕ) : ℕ :=
  (⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂).toNat

lemma siteScaledWidth_def (C₁ : ℝ) (C₂ : ℤ) (τ : ℝ) (n : ℕ) :
    siteScaledWidth C₁ C₂ τ n = (⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂).toNat := by
  rfl

private lemma tendsto_const_mul_log_rpow_atTop {C₁ τ : ℝ} (hC₁ : 0 < C₁) (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (C₁ * Real.log (n : ℝ)) ^ τ) atTop atTop :=
  (tendsto_rpow_atTop hτ).comp (Tendsto.const_mul_atTop hC₁ tendsto_log_natCast_atTop)

private lemma eventually_siteScaledWidth_pos {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, 0 < siteScaledWidth C₁ C₂ τ n ∧
      (siteScaledWidth C₁ C₂ τ n : ℝ) = (⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ : ℝ) + (C₂ : ℝ) := by
  have hLim := tendsto_const_mul_log_rpow_atTop hC₁ hτ
  filter_upwards [hLim.eventually_gt_atTop (1 - (C₂ : ℝ))] with n hn
  have hFloor : (1 : ℤ) - C₂ ≤ ⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ := by
    have : (1 : ℝ) - (C₂ : ℝ) < (⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ : ℝ) + 1 := by
      linarith [Int.lt_floor_add_one ((C₁ * Real.log (n : ℝ)) ^ τ)]
    exact_mod_cast Int.le_of_lt_add_one (by exact_mod_cast this)
  have hPosInt : 1 ≤ ⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂ := by omega
  unfold siteScaledWidth
  refine ⟨by omega, ?_⟩
  have hNonneg : 0 ≤ ⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂ := by omega
  have hCast : ((⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂).toNat : ℤ) =
      ⌊(C₁ * Real.log (n : ℝ)) ^ τ⌋ + C₂ := Int.toNat_of_nonneg hNonneg
  exact_mod_cast hCast

private lemma isLittleO_log_siteScaledWidth_of_one_lt_tau {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ)
    {τ : ℝ} (hτ : 1 < τ) :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (siteScaledWidth C₁ C₂ τ n : ℝ)) := by
  have hτ0 : 0 < τ := by linarith
  have hLim := tendsto_const_mul_log_rpow_atTop hC₁ hτ0
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ hτ0] with n hn h0
    exact False.elim (hn.1.ne' (Nat.cast_eq_zero.mp h0))
  · have hUpper :
        Tendsto (fun n : ℕ ↦ (2 / C₁ ^ τ) * (Real.log (n : ℝ)) ^ (-(τ - 1))) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < τ - 1)).comp
          tendsto_log_natCast_atTop).const_mul (2 / C₁ ^ τ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n ↦ div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ hτ0, eventually_gt_atTop 1,
      hLim.eventually_ge_atTop (2 * (1 - (C₂ : ℝ)))] with n hnW hn1 hnBig
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hWge : (1 / 2 : ℝ) * (C₁ * Real.log (n : ℝ)) ^ τ ≤ (siteScaledWidth C₁ C₂ τ n : ℝ) := by
      have : (C₁ * Real.log (n : ℝ)) ^ τ - 1 + (C₂ : ℝ) ≤ (siteScaledWidth C₁ C₂ τ n : ℝ) := by
        rw [hnW.2]
        linarith [Int.sub_one_lt_floor ((C₁ * Real.log (n : ℝ)) ^ τ)]
      linarith
    have hWPos : 0 < (siteScaledWidth C₁ C₂ τ n : ℝ) := Nat.cast_pos.mpr hnW.1
    have hRpowPos : 0 < (C₁ * Real.log (n : ℝ)) ^ τ := by positivity
    have hDivEq :
        Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ τ = (Real.log (n : ℝ)) ^ (-(τ - 1)) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLogPos τ).ne', ← Real.rpow_add hLogPos]
      have hExp : -(τ - 1) + τ = 1 := by ring
      rw [hExp, Real.rpow_one]
    calc
      Real.log (n : ℝ) / (siteScaledWidth C₁ C₂ τ n : ℝ)
        ≤ Real.log (n : ℝ) / ((1 / 2 : ℝ) * (C₁ * Real.log (n : ℝ)) ^ τ) := by gcongr
      _ = (2 / C₁ ^ τ) * (Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ τ) := by
          rw [Real.mul_rpow hC₁.le hLogPos.le]
          ring
      _ = (2 / C₁ ^ τ) * (Real.log (n : ℝ)) ^ (-(τ - 1)) := by rw [hDivEq]

private lemma isLittleO_siteScaledWidth_log_of_tau_lt_one {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    (fun n : ℕ ↦ (siteScaledWidth C₁ C₂ τ n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn1 h0
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    linarith
  · rcases eq_or_lt_of_le hτ₀ with rfl | hτPos
    · have hConst : ∀ n : ℕ, siteScaledWidth C₁ C₂ 0 n = (1 + C₂).toNat := by
        intro n
        simp [siteScaledWidth]
      simp_rw [hConst]
      exact tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    · have hUpper :
          Tendsto
            (fun n : ℕ ↦
              C₁ ^ τ * (Real.log (n : ℝ)) ^ (-(1 - τ)) + (C₂ : ℝ) / Real.log (n : ℝ))
            atTop (nhds 0) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - τ)).comp
            tendsto_log_natCast_atTop).const_mul (C₁ ^ τ)).add
            (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Eventually.of_forall fun n ↦
          div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)) ?_
      filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ hτPos,
        eventually_gt_atTop 1] with n hnW hn1
      have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
      have hWle : (siteScaledWidth C₁ C₂ τ n : ℝ) ≤ (C₁ * Real.log (n : ℝ)) ^ τ + (C₂ : ℝ) := by
        rw [hnW.2]
        linarith [Int.floor_le ((C₁ * Real.log (n : ℝ)) ^ τ)]
      have hDivEq :
          (Real.log (n : ℝ)) ^ τ / Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (-(1 - τ)) := by
        rw [div_eq_iff hLogPos.ne', ← Real.rpow_add_one hLogPos.ne']
        have hExp : -(1 - τ) + 1 = τ := by ring
        rw [hExp]
      calc
        (siteScaledWidth C₁ C₂ τ n : ℝ) / Real.log (n : ℝ)
          ≤ ((C₁ * Real.log (n : ℝ)) ^ τ + (C₂ : ℝ)) / Real.log (n : ℝ) := by gcongr
        _ = C₁ ^ τ * ((Real.log (n : ℝ)) ^ τ / Real.log (n : ℝ)) +
              (C₂ : ℝ) / Real.log (n : ℝ) := by
            rw [Real.mul_rpow hC₁.le hLogPos.le]
            ring
        _ = C₁ ^ τ * (Real.log (n : ℝ)) ^ (-(1 - τ)) + (C₂ : ℝ) / Real.log (n : ℝ) := by
            rw [hDivEq]

private lemma tendsto_siteScaledWidth_div_log_of_tau_eq_one {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ) :
    Tendsto (fun n : ℕ ↦ (siteScaledWidth C₁ C₂ 1 n : ℝ) / Real.log (n : ℝ)) atTop (nhds C₁) := by
  have hLowLim : Tendsto (fun n : ℕ ↦ C₁ + ((C₂ : ℝ) - 1) / Real.log (n : ℝ)) atTop (nhds C₁) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := C₁)).add (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop)
  have hHighLim : Tendsto (fun n : ℕ ↦ C₁ + (C₂ : ℝ) / Real.log (n : ℝ)) atTop (nhds C₁) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := C₁)).add (tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hHighLim ?_ ?_
  · filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ zero_lt_one,
      eventually_gt_atTop 1] with n hnW hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hWge : C₁ * Real.log (n : ℝ) - 1 + (C₂ : ℝ) ≤ (siteScaledWidth C₁ C₂ 1 n : ℝ) := by
      rw [hnW.2, Real.rpow_one]
      linarith [Int.sub_one_lt_floor (C₁ * Real.log (n : ℝ))]
    calc
      C₁ + ((C₂ : ℝ) - 1) / Real.log (n : ℝ)
        = (C₁ * Real.log (n : ℝ) - 1 + (C₂ : ℝ)) / Real.log (n : ℝ) := by
          field_simp [hLogPos.ne']
          ring
      _ ≤ (siteScaledWidth C₁ C₂ 1 n : ℝ) / Real.log (n : ℝ) := by gcongr
  · filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ zero_lt_one,
      eventually_gt_atTop 1] with n hnW hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hWle : (siteScaledWidth C₁ C₂ 1 n : ℝ) ≤ C₁ * Real.log (n : ℝ) + (C₂ : ℝ) := by
      rw [hnW.2, Real.rpow_one]
      linarith [Int.floor_le (C₁ * Real.log (n : ℝ))]
    calc
      (siteScaledWidth C₁ C₂ 1 n : ℝ) / Real.log (n : ℝ)
        ≤ (C₁ * Real.log (n : ℝ) + (C₂ : ℝ)) / Real.log (n : ℝ) := by gcongr
      _ = C₁ + (C₂ : ℝ) / Real.log (n : ℝ) := by field_simp [hLogPos.ne']

/-- For the polynomial-logarithmic width `siteScaledWidth C₁ C₂ τ`, if $\tau > 1$, then for
every $p \in (0, 1)$, $C_1 > 0$, and $C_2 \in \mathbb{Z}$, $\theta_n^{\mathrm{site}}(p) \to 1$
as $n \to \infty$. -/
theorem tendsto_thetaSite_one_of_one_lt_tau {p C₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hC₁ : 0 < C₁) (C₂ : ℤ) {τ : ℝ} (hτ : 1 < τ) :
    Tendsto (fun n : ℕ ↦ thetaSite p (siteScaledWidth C₁ C₂ τ n) n) atTop (nhds 1) :=
  tendsto_thetaSite_one_of_omega_log hp₀ hp₁ (isLittleO_log_siteScaledWidth_of_one_lt_tau hC₁ C₂ hτ)

/-- For the polynomial-logarithmic width `siteScaledWidth C₁ C₂ τ`, if $0 \le \tau < 1$, then
for every $p \in (0, 1)$, $C_1 > 0$, and $C_2 \in \mathbb{Z}$,
$\theta_n^{\mathrm{site}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaSite_zero_of_tau_lt_one {p C₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hC₁ : 0 < C₁) (C₂ : ℤ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto (fun n : ℕ ↦ thetaSite p (siteScaledWidth C₁ C₂ τ n) n) atTop (nhds 0) :=
  tendsto_thetaSite_zero_of_isLittleO_log hp₀ hp₁
    (isLittleO_siteScaledWidth_log_of_tau_lt_one hC₁ C₂ hτ₀ hτ₁)

/-- For the rounded-logarithmic width `siteScaledWidth C₁ C₂ 1` with $C_1 > 0$, if
$0 < p < \exp(-1 / C_1)$, then $\theta_n^{\mathrm{site}}(p) \to 1$ as $n \to \infty$. -/
theorem tendsto_thetaSite_one_of_tau_eq_one_of_lt {p C₁ : ℝ} (hp₀ : 0 < p)
    (hC₁ : 0 < C₁) (C₂ : ℤ) (hp : p < Real.exp (-1 / C₁)) :
    Tendsto (fun n : ℕ ↦ thetaSite p (siteScaledWidth C₁ C₂ 1 n) n) atTop (nhds 1) :=
  tendsto_thetaSite_one_of_tendsto_div_log_lt hp₀ hC₁
    (tendsto_siteScaledWidth_div_log_of_tau_eq_one hC₁ C₂) hp

/-- For the rounded-logarithmic width `siteScaledWidth C₁ C₂ 1` with $C_1 > 0$, if
$\exp(-1 / C_1) < p < 1$, then $\theta_n^{\mathrm{site}}(p) \to 0$ as $n \to \infty$. -/
theorem tendsto_thetaSite_zero_of_tau_eq_one_of_gt {p C₁ : ℝ} (hp₁ : p < 1)
    (hC₁ : 0 < C₁) (C₂ : ℤ) (hp : Real.exp (-1 / C₁) < p) :
    Tendsto (fun n : ℕ ↦ thetaSite p (siteScaledWidth C₁ C₂ 1 n) n) atTop (nhds 0) :=
  tendsto_thetaSite_zero_of_tendsto_div_log_gt hp₁ hC₁
    (tendsto_siteScaledWidth_div_log_of_tau_eq_one hC₁ C₂) hp

/-- For the rounded-logarithmic integer width `siteScaledWidth C₁ C₂ 1` with $C_1 > 0$ and
critical probability $p = \exp(-1 / C_1)$,
$\inf_{x \in [a, b]} \lvert \theta_n^{\mathrm{site}}(p) - x \rvert \to 0$ as $n \to \infty$,
where $a = \exp(-\exp(\frac{1 - C_2}{C_1}))$ and $b = \exp(-\exp(-\frac{C_2}{C_1}))$. -/
theorem tendsto_sInf_abs_thetaSite_sub_Icc_zero_of_tau_eq_one_of_eq {p C₁ : ℝ}
    (hC₁ : 0 < C₁) (C₂ : ℤ) (hp : p = Real.exp (-1 / C₁)) :
    let a := Real.exp (-Real.exp ((1 - (C₂ : ℝ)) / C₁))
    let b := Real.exp (-Real.exp (-(C₂ : ℝ) / C₁))
    Tendsto
      (fun n : ℕ ↦
        sInf ((fun x : ℝ ↦ |thetaSite p (siteScaledWidth C₁ C₂ 1 n) n - x|) '' Set.Icc a b))
      atTop (nhds 0) := by
  intro a b
  set A := Real.exp ((1 - (C₂ : ℝ)) / C₁)
  set B := Real.exp (-(C₂ : ℝ) / C₁)
  have hBA : B ≤ A := by
    apply Real.exp_le_exp.mpr
    have : -(C₂ : ℝ) ≤ 1 - (C₂ : ℝ) := by linarith
    exact div_le_div_of_nonneg_right this hC₁.le
  have hab : a ≤ b := Real.exp_le_exp.mpr (neg_le_neg hBA)
  have hp₀ : 0 < p := by rw [hp]; exact Real.exp_pos _
  have hp₁ : p < 1 := by
    rw [hp]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hC₁)
  have hLogp : Real.log p = -1 / C₁ := by rw [hp, Real.log_exp]
  have hLogpNeg : Real.log p < 0 := Real.log_neg hp₀ hp₁
  have hAnLim : Tendsto (fun n : ℕ ↦ (1 + (-A) / (n : ℝ)) ^ n) atTop (nhds a) :=
    Real.tendsto_one_add_div_pow_exp (-A)
  have hBounds : ∀ᶠ n : ℕ in atTop,
      (1 + (-A) / (n : ℝ)) ^ n ≤ thetaSite p (siteScaledWidth C₁ C₂ 1 n) n ∧
        thetaSite p (siteScaledWidth C₁ C₂ 1 n) n ≤ b := by
    filter_upwards [eventually_siteScaledWidth_pos hC₁ C₂ zero_lt_one,
      eventually_gt_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).eventually_gt_atTop
        A] with n hnW hn1 hnA
    have hnPos : 0 < (n : ℝ) := by positivity
    rw [thetaSite_eq p hnW.1 n]
    have hWge : C₁ * Real.log (n : ℝ) - 1 + (C₂ : ℝ) ≤ (siteScaledWidth C₁ C₂ 1 n : ℝ) := by
      rw [hnW.2, Real.rpow_one]
      linarith [Int.sub_one_lt_floor (C₁ * Real.log (n : ℝ))]
    have hWle : (siteScaledWidth C₁ C₂ 1 n : ℝ) ≤ C₁ * Real.log (n : ℝ) + (C₂ : ℝ) := by
      rw [hnW.2, Real.rpow_one]
      linarith [Int.floor_le (C₁ * Real.log (n : ℝ))]
    have hnpBounds : B ≤ (n : ℝ) * p ^ siteScaledWidth C₁ C₂ 1 n ∧
        (n : ℝ) * p ^ siteScaledWidth C₁ C₂ 1 n ≤ A := by
      rw [mul_pow_eq_exp_log_add hnPos hp₀]
      constructor
      · apply Real.exp_le_exp.mpr
        have h1 : (C₁ * Real.log (n : ℝ) + (C₂ : ℝ)) * Real.log p ≤
            (siteScaledWidth C₁ C₂ 1 n : ℝ) * Real.log p :=
          mul_le_mul_of_nonpos_right hWle hLogpNeg.le
        have h2 : Real.log (n : ℝ) + (C₁ * Real.log (n : ℝ) + (C₂ : ℝ)) * Real.log p =
            -(C₂ : ℝ) / C₁ := by
          rw [hLogp]
          field_simp [hC₁.ne']
          ring
        linarith
      · apply Real.exp_le_exp.mpr
        have h1 : (siteScaledWidth C₁ C₂ 1 n : ℝ) * Real.log p ≤
            (C₁ * Real.log (n : ℝ) - 1 + (C₂ : ℝ)) * Real.log p :=
          mul_le_mul_of_nonpos_right hWge hLogpNeg.le
        have h2 : Real.log (n : ℝ) + (C₁ * Real.log (n : ℝ) - 1 + (C₂ : ℝ)) * Real.log p =
            (1 - (C₂ : ℝ)) / C₁ := by
          rw [hLogp]
          field_simp [hC₁.ne']
          ring
        linarith
    constructor
    · have hpLe : p ^ siteScaledWidth C₁ C₂ 1 n ≤ A / (n : ℝ) := by
        rw [le_div_iff₀ hnPos, mul_comm]
        exact hnpBounds.2
      have hBaseNonneg : 0 ≤ 1 + (-A) / (n : ℝ) := by
        have : A / (n : ℝ) < 1 := (div_lt_one hnPos).mpr hnA
        rw [neg_div]
        linarith
      have hBaseLe : 1 + (-A) / (n : ℝ) ≤ 1 - p ^ siteScaledWidth C₁ C₂ 1 n := by
        rw [neg_div]
        linarith
      exact pow_le_pow_left₀ hBaseNonneg hBaseLe n
    · have hle : 1 - p ^ siteScaledWidth C₁ C₂ 1 n ≤
          Real.exp (-p ^ siteScaledWidth C₁ C₂ 1 n) := by
        linarith [Real.add_one_le_exp (-p ^ siteScaledWidth C₁ C₂ 1 n)]
      have hnn : 0 ≤ 1 - p ^ siteScaledWidth C₁ C₂ 1 n := by
        have : p ^ siteScaledWidth C₁ C₂ 1 n ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
        linarith
      calc
        (1 - p ^ siteScaledWidth C₁ C₂ 1 n) ^ n ≤
            (Real.exp (-p ^ siteScaledWidth C₁ C₂ 1 n)) ^ n :=
          pow_le_pow_left₀ hnn hle n
        _ = Real.exp (-((n : ℝ) * p ^ siteScaledWidth C₁ C₂ 1 n)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
        _ ≤ b := Real.exp_le_exp.mpr (neg_le_neg hnpBounds.1)
  have hDiffZero : Tendsto (fun n : ℕ ↦ |a - (1 + (-A) / (n : ℝ)) ^ n|) atTop (nhds 0) := by
    have hSub := (tendsto_const_nhds (x := a)).sub hAnLim
    rw [sub_self] at hSub
    simpa only [abs_zero] using hSub.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDiffZero
    (Eventually.of_forall fun n ↦ ?_) ?_
  · apply Real.sInf_nonneg
    rintro _ ⟨x, _, rfl⟩
    exact abs_nonneg _
  · filter_upwards [hBounds] with n ⟨hLow, hHigh⟩
    set u := thetaSite p (siteScaledWidth C₁ C₂ 1 n) n
    set x₀ := max a u
    have hx₀Mem : x₀ ∈ Set.Icc a b := ⟨le_max_left a u, max_le hab hHigh⟩
    have hInfLe :
        sInf ((fun x : ℝ ↦ |u - x|) '' Set.Icc a b) ≤ |u - x₀| := by
      refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀Mem, rfl⟩
      rintro _ ⟨x, _, rfl⟩
      exact abs_nonneg _
    refine hInfLe.trans ?_
    by_cases hau : a ≤ u
    · have hx₀ : x₀ = u := max_eq_right hau
      rw [hx₀, sub_self, abs_zero]
      exact abs_nonneg _
    · push Not at hau
      have hx₀ : x₀ = a := max_eq_left hau.le
      rw [hx₀, abs_sub_comm, abs_of_pos (sub_pos.mpr hau),
        abs_of_nonneg (sub_nonneg.mpr (hLow.trans hau.le))]
      linarith

/-- For the polynomial-logarithmic width `siteScaledWidth C₁ C₂ τ` with $C_1 > 0$ and
$\tau > 1$, the critical percolation threshold for site percolation is $p_c = 1$. -/
theorem siteCritThreshold_eq_one_of_one_lt_tau {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ)
    {τ : ℝ} (hτ : 1 < τ) :
    siteCritThreshold (siteScaledWidth C₁ C₂ τ) id = 1 :=
  siteCritThreshold_eq_one_of_omega_log (isLittleO_log_siteScaledWidth_of_one_lt_tau hC₁ C₂ hτ)

/-- For the polynomial-logarithmic width `siteScaledWidth C₁ C₂ τ` with $C_1 > 0$ and
$0 \le \tau < 1$, the critical percolation threshold for site percolation is $p_c = 0$. -/
theorem siteCritThreshold_eq_zero_of_tau_lt_one {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    siteCritThreshold (siteScaledWidth C₁ C₂ τ) id = 0 :=
  siteCritThreshold_eq_zero_of_isLittleO_log
    (isLittleO_siteScaledWidth_log_of_tau_lt_one hC₁ C₂ hτ₀ hτ₁)

/-- For the rounded-logarithmic width `siteScaledWidth C₁ C₂ 1` with $C_1 > 0$, the critical
percolation threshold for site percolation is $p_c = \exp(-1 / C_1)$. -/
theorem siteCritThreshold_eq_exp_neg_inv_of_tau_eq_one {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℤ) :
    siteCritThreshold (siteScaledWidth C₁ C₂ 1) id = Real.exp (-1 / C₁) :=
  siteCritThreshold_eq_exp_neg_inv_of_tendsto_div_log hC₁
    (tendsto_siteScaledWidth_div_log_of_tau_eq_one hC₁ C₂)

/-- Whenever $L(n) \to \infty$ and $W(n) = O(\log L(n))$, there exists a nontrivial dropout
probability $p \in (0, 1)$ (in fact every $p \in (\exp(-1 / C), 1)$ for an asymptotic constant
$C > 0$) such that $\theta^{\mathrm{site}}(p, W(n), L(n)) \to 0$ as $n \to \infty$
(`percolation_theory.tex` lines 62–63). -/
theorem exists_prob_tendsto_thetaSite_zero_of_isBigO_log {W L : ℕ → ℕ}
    (hL : Tendsto L atTop atTop)
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (L n : ℝ))) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ thetaSite p (W n) (L n)) atTop (nhds 0) := by
  rcases hW.exists_pos with ⟨C, hC, hBound⟩
  rw [isBigOWith_iff] at hBound
  let p := Real.exp (-1 / (2 * C))
  have hp₀ : 0 < p := Real.exp_pos _
  have hp₁ : p < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  refine ⟨p, ⟨hp₀, hp₁⟩, ?_⟩
  have hLogp : Real.log p = -1 / (2 * C) := Real.log_exp _
  have hLogL : Tendsto (fun n : ℕ ↦ Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)
  have hExpZero :
      Tendsto (fun n : ℕ ↦ Real.exp (-Real.exp ((1 / 2 : ℝ) * Real.log (L n : ℝ))))
        atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num) hLogL)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExpZero
    (Eventually.of_forall fun n ↦ thetaSite_nonneg hp₀.le hp₁.le (W n) (L n)) ?_
  filter_upwards [hBound, hL.eventually_gt_atTop 1] with n hnW hnL
  rcases Nat.eq_zero_or_pos (W n) with hW0 | hWPos
  · rw [hW0, thetaSite_zero_width]
    exact (Real.exp_pos _).le
  · rw [thetaSite_eq p hWPos (L n)]
    have hLPos : 0 < (L n : ℝ) := by positivity
    have hLogLPos : 0 < Real.log (L n : ℝ) := Real.log_pos (by exact_mod_cast hnL)
    have hWLe : (W n : ℝ) ≤ C * Real.log (L n : ℝ) := by
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hLogLPos.le] using hnW
    have hMulGe : Real.exp ((1 / 2 : ℝ) * Real.log (L n : ℝ)) ≤ (L n : ℝ) * p ^ W n := by
      rw [mul_pow_eq_exp_log_add hLPos hp₀]
      apply Real.exp_le_exp.mpr
      have hProdGe : -(1 / 2 : ℝ) * Real.log (L n : ℝ) ≤ (W n : ℝ) * Real.log p := by
        rw [hLogp]
        have hNeg : -1 / (2 * C) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
        have hStep := mul_le_mul_of_nonpos_right hWLe hNeg.le
        have hEq : C * Real.log (L n : ℝ) * (-1 / (2 * C)) =
            -(1 / 2 : ℝ) * Real.log (L n : ℝ) := by
          field_simp [hC.ne']
        linarith
      linarith
    have hOneSubLe : 1 - p ^ W n ≤ Real.exp (-p ^ W n) := by
      linarith [Real.add_one_le_exp (-p ^ W n)]
    have hOneSubNonneg : 0 ≤ 1 - p ^ W n := sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)
    calc
      (1 - p ^ W n) ^ L n ≤ (Real.exp (-p ^ W n)) ^ L n :=
        pow_le_pow_left₀ hOneSubNonneg hOneSubLe (L n)
      _ = Real.exp (-((L n : ℝ) * p ^ W n)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      _ ≤ Real.exp (-Real.exp ((1 / 2 : ℝ) * Real.log (L n : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hMulGe)

/-- Whenever $L(n) \to \infty$ and $W(n) = O(\log L(n))$, the networks are asymptotically deeper
than they are wide: $W(n) / L(n) \to 0$ as $n \to \infty$ (`percolation_theory.tex` lines
62–63). -/
theorem tendsto_width_div_depth_zero_of_isBigO_log {W L : ℕ → ℕ}
    (hL : Tendsto L atTop atTop)
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (L n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (W n : ℝ) / (L n : ℝ)) atTop (nhds 0) := by
  have hLogLittleO :
      (fun n : ℕ ↦ Real.log (L n : ℝ)) =o[atTop] (fun n : ℕ ↦ (L n : ℝ)) := by
    have hBase : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x) := by
      simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop zero_lt_one
    exact hBase.comp_tendsto (tendsto_natCast_atTop_atTop.comp hL)
  exact (hW.trans_isLittleO hLogLittleO).tendsto_div_nhds_zero

end Papers.arxiv_2512_13853
