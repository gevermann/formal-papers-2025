module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Appell's Hypergeometric Series of the First Kind $F_1$

This module defines Appell's bivariate hypergeometric series of the first kind
$F_1(\alpha; \beta_1, \beta_2; \gamma; x, y)$ from Section 2 (`sec:preparation`) of Sato, Suzuki,
and Takeuchi (`arXiv:2510.11443`), together with its one-variable specialization at $y = 0$ and
its Euler-type integral representation on $[0, x]$ (Erdélyi 1953, 5.8.2 (5)) used in Section 4.

## Main declarations

* `Papers.arxiv_2510_11443.appellF1Coeff`: the $(m, n)$-th series coefficient of Appell's $F_1$.
* `Papers.arxiv_2510_11443.appellF1`: Appell's bivariate hypergeometric series $F_1$.
* `Papers.arxiv_2510_11443.appellF1_zero_right`: reduction
  $F_1(\alpha; \beta_1, \beta_2; \gamma; x, 0) = F(\alpha, \beta_1; \gamma; x)$.
* `Papers.arxiv_2510_11443.integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1`:
  Euler-type integral representation of $F_1$ on $[0, x]$.

## Source correspondence

* `arxiv_2024jacobi3para.tex`:
  - Section 2 (`\label{sec:preparation}`, lines 364–375): `appellF1Coeff`, `appellF1`.
  - Section 4 (`\label{thm:intformula}`, lines 552–563, 608–611):
    `integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1`, `appellF1_zero_right`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat Real Topology

/-- The $(m, n)$-th series coefficient of Appell's hypergeometric series of the first kind
$F_1(\alpha; \beta_1, \beta_2; \gamma; x, y)$. -/
def appellF1Coeff (a b₁ b₂ c : ℝ) (m n : ℕ) : ℝ :=
  ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b₁ *
      (ascPochhammer ℝ n).eval b₂) /
    ((ascPochhammer ℝ (m + n)).eval c * (m ! : ℝ) * (n ! : ℝ))

/-- Definitional expansion of `appellF1Coeff`. -/
theorem appellF1Coeff_def (a b₁ b₂ c : ℝ) (m n : ℕ) :
    appellF1Coeff a b₁ b₂ c m n =
      ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b₁ *
          (ascPochhammer ℝ n).eval b₂) /
        ((ascPochhammer ℝ (m + n)).eval c * (m ! : ℝ) * (n ! : ℝ)) := rfl

/-- Appell's hypergeometric series of the first kind
$F_1(\alpha; \beta_1, \beta_2; \gamma; x, y) =
\sum_{m, n = 0}^\infty
\frac{(\alpha)_{m+n} (\beta_1)_m (\beta_2)_n}{(\gamma)_{m+n} m! n!} x^m y^n$. -/
def appellF1 (a b₁ b₂ c x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, appellF1Coeff a b₁ b₂ c p.1 p.2 * x ^ p.1 * y ^ p.2

/-- Definitional expansion of `appellF1`. -/
theorem appellF1_def (a b₁ b₂ c x y : ℝ) :
    appellF1 a b₁ b₂ c x y =
      ∑' p : ℕ × ℕ, appellF1Coeff a b₁ b₂ c p.1 p.2 * x ^ p.1 * y ^ p.2 := rfl

/-- Specialization $F_1(\alpha; \beta_1, \beta_2; \gamma; x, 0) = F(\alpha, \beta_1; \gamma; x)$. -/
theorem appellF1_zero_right (a b₁ b₂ c x : ℝ) :
    appellF1 a b₁ b₂ c x 0 = ordinaryHypergeometric a b₁ c x := by
  rw [appellF1_def, ordinaryHypergeometric_eq_tsum]
  refine tsum_eq_tsum_of_ne_zero_bij
    (f := fun p : ℕ × ℕ ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * x ^ p.1 * (0 : ℝ) ^ p.2)
    (g := fun m : ℕ ↦ ordinaryHypergeometricCoefficient a b₁ c m * x ^ m)
    (i := fun m ↦ (m.1, 0))
    (fun m₁ m₂ h ↦ Subtype.ext (Prod.mk.inj h).1) (fun ⟨m, n⟩ hp ↦ ?_) (fun m ↦ ?_)
  · rw [Function.mem_support] at hp
    rcases eq_or_ne n 0 with rfl | hn
    · have hm : m ∈ Function.support
          (fun k : ℕ ↦ ordinaryHypergeometricCoefficient a b₁ c k * x ^ k) := by
        rw [Function.mem_support]
        intro h0
        apply hp
        simp only [appellF1Coeff_def, ordinaryHypergeometricCoefficient, div_eq_mul_inv,
          add_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
          mul_one, pow_zero] at h0 ⊢
        convert h0 using 1
        ring
      exact ⟨⟨m, hm⟩, rfl⟩
    · simp [hn] at hp
  · simp only [appellF1Coeff_def, ordinaryHypergeometricCoefficient, div_eq_mul_inv,
      add_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_zero]
    ring

private lemma hasSum_one_sub_rpow_neg' (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * z ^ n) ((1 - z) ^ (-b)) := by
  have h1z : 0 ≤ 1 - z := by linarith [(abs_lt.mp hz).2]
  have hz' : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hz'
  rw [one_div, ← Real.rpow_neg h1z] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hmc, mul_div_cancel_left₀ _ hn_ne]

private lemma abs_ascPochhammer_eval_le (b : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval b| ≤ (ascPochhammer ℝ n).eval (|b| + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have h1 : 0 ≤ (ascPochhammer ℝ n).eval (|b| + 1) :=
      le_trans (abs_nonneg _) ih
    have h2 : |b + (n : ℝ)| ≤ |b| + 1 + (n : ℝ) := by
      calc |b + (n : ℝ)| ≤ |b| + |(n : ℝ)| := abs_add_le b (n : ℝ)
        _ = |b| + (n : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        _ ≤ |b| + 1 + (n : ℝ) := by linarith
    exact mul_le_mul ih h2 (abs_nonneg _) h1

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow' (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * z ^ n‖) := by
  have hz' : ‖|z|‖ < 1 := by simp [hz]
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := |b| + 1) (x := |z|) hz'
  have hpos : ∀ n : ℕ, 0 ≤ Ring.multichoose (|b| + 1) n := by
    intro n
    have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (|b| + 1) n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
    have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    have hp_nonneg : 0 ≤ (ascPochhammer ℝ n).eval (|b| + 1) :=
      le_trans (abs_nonneg _) (abs_ascPochhammer_eval_le b n)
    nlinarith
  refine hs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hmc1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (|b| + 1) n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc1
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have habs_le : |(ascPochhammer ℝ n).eval b| ≤ (ascPochhammer ℝ n).eval (|b| + 1) :=
    abs_ascPochhammer_eval_le b n
  have hdiv : |(ascPochhammer ℝ n).eval b| / (n ! : ℝ) ≤ Ring.multichoose (|b| + 1) n := by
    calc |(ascPochhammer ℝ n).eval b| / (n ! : ℝ)
        ≤ (ascPochhammer ℝ n).eval (|b| + 1) / (n ! : ℝ) :=
          div_le_div_of_nonneg_right habs_le hn_pos.le
      _ = ((n ! : ℝ) * Ring.multichoose (|b| + 1) n) / (n ! : ℝ) := by rw [hmc1]
      _ = Ring.multichoose (|b| + 1) n := mul_div_cancel_left₀ _ hn_pos.ne'
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn_pos, abs_pow]
  exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg z) n)

private lemma ascPochhammer_succ_div_eq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (ascPochhammer ℝ k).eval α / ((ascPochhammer ℝ k).eval (α + 1) * α) =
      1 / (α + k) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  have hshift : α * (ascPochhammer ℝ k).eval (α + 1) =
      (ascPochhammer ℝ k).eval α * (α + k) := by
    calc α * (ascPochhammer ℝ k).eval (α + 1)
        = (ascPochhammer ℝ (k + 1)).eval α := by
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
            ascPochhammer_eval_comp]; simp
      _ = (ascPochhammer ℝ k).eval α * (α + k) := ascPochhammer_succ_eval k α
  have hne : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hαk : α + k ≠ 0 := by positivity
  field_simp [hα.ne', hne, hαk]
  linarith [hshift]

/-- Euler-type integral representation of Appell's $F_1$ function (Erdélyi 1953, 5.8.2 (5)):
for $\alpha > 0$, $\beta, \gamma \in \mathbb{R}$, $0 \le x < 1$, and $|y| < 1$,
$$\int_0^x s^{\alpha - 1} (1 - s)^\beta (1 - y s)^\gamma \, ds =
\frac{x^\alpha}{\alpha} F_1(\alpha; -\beta, -\gamma; \alpha + 1; x, y x).$$ -/
theorem integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1
    {α β γ x y : ℝ} (hα : 0 < α) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : |y| < 1) :
    ∫ s in (0 : ℝ)..x, s ^ (α - 1) * (1 - s) ^ β * (1 - y * s) ^ γ =
      (x ^ α / α) * appellF1 α (-β) (-γ) (α + 1) x (y * x) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [Real.zero_rpow hα.ne']
  have hyx : |y * x| < 1 := by
    rw [abs_mul, abs_of_pos hx_pos]
    calc |y| * x ≤ 1 * x := mul_le_mul_of_nonneg_right hy.le hx_pos.le
      _ = x := one_mul x
      _ < 1 := hx1
  have hsub : (∫ s in (0 : ℝ)..x, s ^ (α - 1) * (1 - s) ^ β * (1 - y * s) ^ γ) =
      x ^ α * ∫ t in (0 : ℝ)..1, t ^ (α - 1) * (1 - x * t) ^ β * (1 - y * x * t) ^ γ := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ β * (1 - y * s) ^ γ) hx_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcomp' : (∫ s in (0 : ℝ)..x, s ^ (α - 1) * (1 - s) ^ β * (1 - y * s) ^ γ) =
        x * ∫ t in (0 : ℝ)..1, (x * t) ^ (α - 1) * (1 - x * t) ^ β * (1 - y * (x * t)) ^ γ := by
      rw [hcomp, mul_inv_cancel_left₀ hx_pos.ne']
    rw [hcomp', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (E := ℝ) fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hx_pow : x * x ^ (α - 1) = x ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hx_pos.ne']; congr 1; ring
    rw [Real.mul_rpow hx_pos.le ht.1]
    calc x * ((x ^ (α - 1) * t ^ (α - 1)) * (1 - x * t) ^ β * (1 - y * (x * t)) ^ γ)
        = (x * x ^ (α - 1)) * (t ^ (α - 1) * (1 - x * t) ^ β * (1 - y * x * t) ^ γ) := by ring
      _ = x ^ α * (t ^ (α - 1) * (1 - x * t) ^ β * (1 - y * x * t) ^ γ) := by rw [hx_pow]
  let f₁ : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ m).eval (-β) / (m ! : ℝ) * x ^ m
  let f₂ : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval (-γ) / (n ! : ℝ) * (y * x) ^ n
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx1
  have hf₁_norm : Summable (fun m ↦ ‖f₁ m‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow' (-β) hx_abs
  have hf₂_norm : Summable (fun n ↦ ‖f₂ n‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow' (-γ) hyx
  let g : ℕ × ℕ → ℝ → ℝ := fun p t ↦
    f₁ p.1 * f₂ p.2 * t ^ (α + (p.1 + p.2 : ℕ) - 1)
  have hg_int : ∀ p : ℕ × ℕ, IntegrableOn (g p) (Set.Ioo 0 1) := by
    intro p
    have hexp : 0 < α + (p.1 + p.2 : ℕ) := by positivity
    have h1 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α + (p.1 + p.2 : ℕ))
      (b := 1)).mpr ⟨hexp, zero_lt_one⟩
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (α + (p.1 + p.2 : ℕ) - 1)) (Set.Ioo 0 1) := by
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      simp
    exact h2.const_mul (f₁ p.1 * f₂ p.2)
  have hg_lint : ∑' p : ℕ × ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖g p t‖ₑ ≠ ⊤ := by
    have hbound : ∀ p : ℕ × ℕ,
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖g p t‖ₑ) ≤
          ENNReal.ofReal ((1 / α) * (‖f₁ p.1‖ * ‖f₂ p.2‖)) := by
      intro p
      have hexp : 0 < α + (p.1 + p.2 : ℕ) := by positivity
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ ‖g p t‖ :=
        ae_of_all _ fun _ ↦ norm_nonneg _
      have hint_norm : IntegrableOn (fun t ↦ ‖g p t‖) (Set.Ioo 0 1) := (hg_int p).norm
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_norm hnn]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (∫ t in Set.Ioo (0 : ℝ) 1, ‖g p t‖) =
          (‖f₁ p.1‖ * ‖f₂ p.2‖) * ∫ t in (0 : ℝ)..1, t ^ (α + (p.1 + p.2 : ℕ) - 1) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        simp only [g, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      have hval : (∫ t in (0 : ℝ)..1, t ^ (α + (p.1 + p.2 : ℕ) - 1)) =
          1 / (α + (p.1 + p.2 : ℕ)) := by
        have hb := TauCeti.integral_rpow_mul_one_sub_rpow hexp zero_lt_one
        simp only [sub_self, Real.rpow_zero, mul_one,
          ProbabilityTheory.beta_one_right hexp] at hb
        exact hb
      rw [heq, hval]
      have hdiv_le : 1 / (α + (p.1 + p.2 : ℕ)) ≤ 1 / α :=
        one_div_le_one_div_of_le hα (by linarith [Nat.cast_nonneg (α := ℝ) (p.1 + p.2)])
      calc (‖f₁ p.1‖ * ‖f₂ p.2‖) * (1 / (α + (p.1 + p.2 : ℕ)))
          ≤ (‖f₁ p.1‖ * ‖f₂ p.2‖) * (1 / α) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (1 / α) * (‖f₁ p.1‖ * ‖f₂ p.2‖) := by ring
    have hsum_prod : Summable (fun p : ℕ × ℕ ↦ (1 / α) * (‖f₁ p.1‖ * ‖f₂ p.2‖)) :=
      (hf₁_norm.mul_of_nonneg hf₂_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left _
    have htop : (∑' p : ℕ × ℕ, ENNReal.ofReal ((1 / α) * (‖f₁ p.1‖ * ‖f₂ p.2‖))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_prod]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (tsum_le_tsum hbound)
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun p : ℕ × ℕ ↦ g p t)
        (t ^ (α - 1) * (1 - x * t) ^ β * (1 - y * x * t) ^ γ) := by
    intro t ht
    have hxt : |x * t| < 1 := by
      rw [abs_mul, abs_of_pos hx_pos, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right hx_pos.le ht.2.le).trans_lt hx1
    have hyxt : |y * x * t| < 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans_lt hyx
    have hs1 := hasSum_one_sub_rpow_neg' (-β) hxt
    have hs2 := hasSum_one_sub_rpow_neg' (-γ) hyxt
    rw [neg_neg] at hs1 hs2
    have hn1 : Summable (fun m ↦ ‖f₁ m * t ^ m‖) := by
      refine hf₁_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs t, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
    have hn2 : Summable (fun n ↦ ‖f₂ n * t ^ n‖) := by
      refine hf₂_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs t, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
    have hn_prod : Summable (fun p : ℕ × ℕ ↦ ‖(f₁ p.1 * t ^ p.1) * (f₂ p.2 * t ^ p.2)‖) := by
      simpa only [norm_mul] using
        hn1.mul_of_nonneg hn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hs1' : HasSum (fun m ↦ f₁ m * t ^ m) ((1 - x * t) ^ β) :=
      hs1.congr_fun fun m ↦ by simp only [f₁, mul_pow]; ring
    have hs2' : HasSum (fun n ↦ f₂ n * t ^ n) ((1 - y * x * t) ^ γ) :=
      hs2.congr_fun fun n ↦ by simp only [f₂, mul_pow]; ring
    have hprod := (hs1'.mul hs2' (Summable.of_norm hn_prod)).mul_left (t ^ (α - 1))
    rw [mul_assoc (t ^ (α - 1))]
    refine hprod.congr_fun fun p ↦ ?_
    have hpow : t ^ (α - 1) * (t ^ p.1 * t ^ p.2) = t ^ (α + (p.1 + p.2 : ℝ) - 1) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add ht.1]
      congr 1; push_cast; ring
    calc g p t = f₁ p.1 * f₂ p.2 * (t ^ (α - 1) * (t ^ p.1 * t ^ p.2)) := by
          simp only [g, Nat.cast_add, hpow]
      _ = t ^ (α - 1) * ((f₁ p.1 * t ^ p.1) * (f₂ p.2 * t ^ p.2)) := by ring
  have hint_tsum := MeasureTheory.integral_tsum
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (fun p ↦ (hg_int p).aestronglyMeasurable) hg_lint
  have hae : (fun t : ℝ ↦ ∑' p : ℕ × ℕ, g p t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (α - 1) * (1 - x * t) ^ β * (1 - y * x * t) ^ γ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hpoint t ht).tsum_eq
  rw [MeasureTheory.integral_congr_ae hae] at hint_tsum
  rw [hsub, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    hint_tsum, appellF1_def, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by
    have hexp : 0 < α + (p.1 + p.2 : ℕ) := by positivity
    have hval : (∫ t in Set.Ioo (0 : ℝ) 1, g p t) =
        f₁ p.1 * f₂ p.2 * (1 / (α + (p.1 + p.2 : ℕ))) := by
      rw [MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hb := TauCeti.integral_rpow_mul_one_sub_rpow hexp zero_lt_one
      simp only [sub_self, Real.rpow_zero, mul_one,
        ProbabilityTheory.beta_one_right hexp] at hb
      rw [hb]
    rw [hval, ← ascPochhammer_succ_div_eq hα (p.1 + p.2)]
    simp only [f₁, f₂, appellF1Coeff_def, div_eq_mul_inv]
    ring

end Papers.arxiv_2510_11443
