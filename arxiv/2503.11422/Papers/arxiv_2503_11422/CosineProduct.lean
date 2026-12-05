module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "Just another method for
   generating series of even powers of number Pi", arXiv:2503.11422 (v1),
   https://arxiv.org/abs/2503.11422v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Papers.arxiv_2503_11422.NestedSymmetricSums

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

/-! # Euler's Infinite Product Representation of Cosine

This module formalizes the infinite-product limit in Section 2 of Alois Schiessl,
*Just another method for generating series of even powers of number Pi* (`arXiv:2503.11422v1`):

$$\cos(\pi z) = \prod_{k=1}^{\infty} \left(1 - \frac{z^2}{(k - 1/2)^2}\right)$$

for all $z \in \mathbb{C}$ (and $x \in \mathbb{R}$), derived from Euler's sine product via the
duplication identity $\sin(2\pi z) = 2 \sin(\pi z) \cos(\pi z)$ and locally uniform convergence
on $\mathbb{C}$.

## Main declarations

- `Papers.arxiv_2503_11422.cosPartialProd`: finite partial product
  $\prod_{k=1}^{M} (1 - z^2 / (k - 1/2)^2)$.
- `Papers.arxiv_2503_11422.oddRecipSq_nonneg`: nonnegativity of `(2 * l - 1)⁻¹ ^ 2`.
- `Papers.arxiv_2503_11422.summable_oddRecipSq_shift`: summability of `l ↦ oddRecipSq (l + 1)`.
- `Papers.arxiv_2503_11422.complex_tendsto_euler_cos_prod`: convergence of `cosPartialProd M z`
  to `Complex.cos (Real.pi * z)` for all $z \in \mathbb{C}$.
- `Papers.arxiv_2503_11422.tendstoLocallyUniformlyOn_cosPartialProd`: locally uniform
  convergence of `cosPartialProd M` to `fun z ↦ Complex.cos (Real.pi * z)` on $\mathbb{C}$.
- `Papers.arxiv_2503_11422.real_tendsto_euler_cos_prod`: real specialization of Euler's
  infinite cosine product.

## Source correspondence

- `main.tex` lines 295–310 (Section 2 infinite product for cosine;
  German lines 1094–1109).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11422

open Filter Topology

section CosineProduct

/-- Finite partial product $\prod_{k=1}^{M} (1 - z^2 / (k - 1/2)^2)$ approximating
$\cos(\pi z)$. -/
noncomputable def cosPartialProd (M : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2)

theorem cosPartialProd_def (M : ℕ) (z : ℂ) :
    cosPartialProd M z = ∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2) := by
  simp [cosPartialProd]

/-- Nonnegativity of `oddRecipSq l`. -/
theorem oddRecipSq_nonneg (l : ℕ) : 0 ≤ oddRecipSq l := by
  rw [oddRecipSq_def]
  positivity

/-- Summability of the shifted odd reciprocal squares `k ↦ 1 / (2 * (k + 1) - 1)^2`. -/
theorem summable_oddRecipSq_shift :
    Summable (fun k : ℕ => oddRecipSq (k + 1)) := by
  have h_le : ∀ k : ℕ, oddRecipSq (k + 1) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    intro k
    rw [oddRecipSq_def]
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    exact one_div_le_one_div_of_le hpos hden
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (fun _ _ h => Nat.succ.inj h)
  exact Summable.of_nonneg_of_le (fun k => oddRecipSq_nonneg (k + 1)) h_le hsum

private lemma sin_prod_two_mul_split (M : ℕ) (z : ℂ) :
    (Real.pi : ℂ) * (2 * z) *
        ∏ j ∈ Finset.range (2 * M), (1 - (2 * z) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      2 * ((Real.pi : ℂ) * z *
        ∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2)) *
        cosPartialProd M z := by
  rw [cosPartialProd_def]
  induction M with
  | zero =>
      simp only [Nat.mul_zero, Finset.range_zero, Finset.prod_empty,
        Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, mul_one]
      ring
  | succ M ih =>
      have hrange : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [hrange, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le M))]
      have h_odd :
          (1 - (2 * z) ^ 2 / (((2 * M : ℕ) : ℂ) + 1) ^ 2) =
            1 - z ^ 2 / (((M + 1 : ℕ) : ℂ) - 1 / 2) ^ 2 := by
        push_cast
        have hhalf : (M : ℂ) + 1 - 1 / 2 = (2 * (M : ℂ) + 1) / 2 := by ring
        rw [hhalf, div_pow, div_div_eq_mul_div]
        ring
      have h_even :
          (1 - (2 * z) ^ 2 / (((2 * M + 1 : ℕ) : ℂ) + 1) ^ 2) =
            1 - z ^ 2 / ((M : ℂ) + 1) ^ 2 := by
        push_cast
        have hdouble : 2 * (M : ℂ) + 1 + 1 = 2 * ((M : ℂ) + 1) := by ring
        rw [hdouble, mul_pow, mul_pow]
        have h2 : (2 : ℂ) ^ 2 ≠ 0 := by norm_num
        rw [mul_div_mul_left _ _ h2]
      calc
        (Real.pi : ℂ) * (2 * z) *
            ((∏ j ∈ Finset.range (2 * M), (1 - (2 * z) ^ 2 / ((j : ℂ) + 1) ^ 2)) *
              (1 - (2 * z) ^ 2 / (((2 * M : ℕ) : ℂ) + 1) ^ 2) *
              (1 - (2 * z) ^ 2 / (((2 * M + 1 : ℕ) : ℂ) + 1) ^ 2))
          = ((Real.pi : ℂ) * (2 * z) *
              ∏ j ∈ Finset.range (2 * M), (1 - (2 * z) ^ 2 / ((j : ℂ) + 1) ^ 2)) *
              (1 - (2 * z) ^ 2 / (((2 * M : ℕ) : ℂ) + 1) ^ 2) *
              (1 - (2 * z) ^ 2 / (((2 * M + 1 : ℕ) : ℂ) + 1) ^ 2) := by ring
        _ = (2 * ((Real.pi : ℂ) * z *
              ∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2)) *
              ∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2)) *
              (1 - z ^ 2 / (((M + 1 : ℕ) : ℂ) - 1 / 2) ^ 2) *
              (1 - z ^ 2 / ((M : ℂ) + 1) ^ 2) := by rw [ih, h_odd, h_even]
        _ = 2 * ((Real.pi : ℂ) * z *
              ((∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2)) *
                (1 - z ^ 2 / ((M : ℂ) + 1) ^ 2))) *
              ((∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2)) *
                (1 - z ^ 2 / (((M + 1 : ℕ) : ℂ) - 1 / 2) ^ 2)) := by ring

private lemma tendsto_cosPartialProd_of_sin_ne_zero {z : ℂ}
    (hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0) :
    Tendsto (fun M : ℕ => cosPartialProd M z) atTop (𝓝 (Complex.cos ((Real.pi : ℂ) * z))) := by
  have h1 :
      Tendsto
        (fun M : ℕ =>
          (Real.pi : ℂ) * (2 * z) *
            ∏ j ∈ Finset.range (2 * M), (1 - (2 * z) ^ 2 / ((j : ℂ) + 1) ^ 2))
        atTop (𝓝 (Complex.sin ((Real.pi : ℂ) * (2 * z)))) :=
    (Complex.tendsto_euler_sin_prod (2 * z)).comp (tendsto_id.const_mul_atTop' zero_lt_two)
  have hsin2 :
      Complex.sin ((Real.pi : ℂ) * (2 * z)) =
        2 * Complex.sin ((Real.pi : ℂ) * z) * Complex.cos ((Real.pi : ℂ) * z) := by
    have : (Real.pi : ℂ) * (2 * z) = 2 * ((Real.pi : ℂ) * z) := by ring
    rw [this, Complex.sin_two_mul]
  rw [hsin2] at h1
  have h2 :
      Tendsto
        (fun M : ℕ =>
          2 * ((Real.pi : ℂ) * z *
            ∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2)))
        atTop (𝓝 (2 * Complex.sin ((Real.pi : ℂ) * z))) :=
    (Complex.tendsto_euler_sin_prod z).const_mul 2
  have hne : 2 * Complex.sin ((Real.pi : ℂ) * z) ≠ 0 :=
    mul_ne_zero two_ne_zero hsin
  have hdiv := h1.div h2 hne
  have hlim :
      2 * Complex.sin ((Real.pi : ℂ) * z) * Complex.cos ((Real.pi : ℂ) * z) /
        (2 * Complex.sin ((Real.pi : ℂ) * z)) = Complex.cos ((Real.pi : ℂ) * z) :=
    mul_div_cancel_left₀ _ hne
  rw [hlim] at hdiv
  refine hdiv.congr fun M => ?_
  simp only [Pi.div_apply]
  rw [sin_prod_two_mul_split]
  by_cases hM :
      2 * ((Real.pi : ℂ) * z *
        ∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2)) = 0
  · exfalso
    have hprod_ne :
        ∀ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2) ≠ 0 := by
      intro k _ hzero
      apply hsin
      have hzk : z ^ 2 = ((k : ℂ) + 1) ^ 2 := by
        have hk1 : ((k : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_add_one_ne_zero k)
        rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hk1] at hzero
        exact hzero
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzk with rfl | rfl
      · have : (Real.pi : ℂ) * ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) * Real.pi := by
          push_cast; ring
        rw [this, Complex.sin_nat_mul_pi]
      · have : (Real.pi : ℂ) * -((k : ℂ) + 1) = -(((k + 1 : ℕ) : ℂ) * Real.pi) := by
          push_cast; ring
        rw [this, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
    have hz_ne : z ≠ 0 := by
      rintro rfl
      simp at hsin
    have hprod0 : ∏ k ∈ Finset.range M, (1 - z ^ 2 / ((k : ℂ) + 1) ^ 2) = 0 := by
      simpa [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hz_ne] using hM
    obtain ⟨a, ha, hzero⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact hprod_ne a ha hzero
  · exact mul_div_cancel_left₀ _ hM

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ‖∏ i ∈ s, (1 + w i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖w i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h_norm_prod : ‖∏ i ∈ s, (1 + w i)‖ ≤ ∏ i ∈ s, (1 + ‖w i‖) := by
        rw [norm_prod]
        exact prod_le_prod_of_nonneg s (fun _ _ => norm_nonneg _)
          (fun i _ => (norm_one (α := ℂ)) ▸ norm_add_le 1 (w i))
      calc
        ‖(1 + w a) * ∏ i ∈ s, (1 + w i) - 1‖
          = ‖w a * ∏ i ∈ s, (1 + w i) + (∏ i ∈ s, (1 + w i) - 1)‖ := by
              congr 1; ring
        _ ≤ ‖w a * ∏ i ∈ s, (1 + w i)‖ + ‖∏ i ∈ s, (1 + w i) - 1‖ := norm_add_le _ _
        _ ≤ ‖w a‖ * (∏ i ∈ s, (1 + ‖w i‖)) + (∏ i ∈ s, (1 + ‖w i‖) - 1) := by
              rw [norm_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left h_norm_prod (norm_nonneg _)) ih
        _ = (1 + ‖w a‖) * ∏ i ∈ s, (1 + ‖w i‖) - 1 := by ring

private lemma cosPartialProd_eq_prod_range (M : ℕ) (z : ℂ) :
    cosPartialProd M z =
      ∏ k ∈ Finset.range M, (1 + (-z ^ 2 / (((k + 1 : ℕ) : ℂ) - 1 / 2) ^ 2)) := by
  rw [cosPartialProd_def]
  have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← hico, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk : ((1 + k : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hk]
  ring

private lemma uniformCauchySeqOn_cosPartialProd_ball (R : ℝ) :
    UniformCauchySeqOn cosPartialProd atTop (Metric.ball 0 R) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set K : ℝ := 4 * R ^ 2
  set B : ℝ := Real.exp (K * ∑' k : ℕ, oddRecipSq (k + 1))
  have hB_pos : 0 < B := Real.exp_pos _
  have h_tail :
      Tendsto
        (fun N : ℕ => B * (Real.exp (K * ∑' k : ℕ, oddRecipSq (k + N + 1)) - 1))
        atTop (𝓝 0) := by
    have h0 :
        Tendsto (fun N : ℕ => ∑' k : ℕ, oddRecipSq (k + N + 1)) atTop (𝓝 0) := by
      have h1 :
          Tendsto (fun N : ℕ => (∑' k : ℕ, oddRecipSq (k + 1)) -
            ∑ k ∈ Finset.range N, oddRecipSq (k + 1)) atTop
            (𝓝 ((∑' k : ℕ, oddRecipSq (k + 1)) - ∑' k : ℕ, oddRecipSq (k + 1))) :=
        tendsto_const_nhds.sub summable_oddRecipSq_shift.hasSum.tendsto_sum_nat
      rw [sub_self] at h1
      refine h1.congr fun N => ?_
      have hsplit := summable_oddRecipSq_shift.sum_add_tsum_nat_add N
      have htsum :
          (∑' k : ℕ, oddRecipSq (k + N + 1)) = ∑' k : ℕ, oddRecipSq ((k + N) + 1) :=
        tsum_congr fun k => by ring_nf
      linarith
    have hK0 : Tendsto (fun N : ℕ => K * ∑' k : ℕ, oddRecipSq (k + N + 1)) atTop (𝓝 0) := by
      simpa using h0.const_mul K
    have h1 :=
      (((Real.continuous_exp.tendsto 0).comp hK0).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul B
    simpa using h1
  obtain ⟨N, hN⟩ := Eventually.exists (h_tail.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn z hz => ?_⟩
  rw [dist_eq_norm]
  have hzR : ‖z‖ ≤ R := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  have hR_nonneg : 0 ≤ R := (norm_nonneg z).trans hzR
  let w : ℕ → ℂ := fun k => -z ^ 2 / (((k + 1 : ℕ) : ℂ) - 1 / 2) ^ 2
  have hw_bound : ∀ k : ℕ, ‖w k‖ ≤ K * oddRecipSq (k + 1) := by
    intro k
    dsimp only [w, K]
    rw [norm_div, norm_neg, norm_pow, norm_pow]
    have hcast :
        (((k + 1 : ℕ) : ℂ) - 1 / 2) = Complex.ofReal (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
      push_cast; ring
    have hinv :
        ((((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2)⁻¹ =
          1 / (((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 := (one_div _).symm
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, hinv,
      one_div_sub_half_sq]
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    have hpos : 0 ≤ 4 * oddRecipSq (k + 1) := by have := oddRecipSq_nonneg (k + 1); positivity
    calc
      ‖z‖ ^ 2 * ((2 : ℝ) ^ 2 * oddRecipSq (k + 1))
        = ‖z‖ ^ 2 * (4 * oddRecipSq (k + 1)) := by ring
      _ ≤ R ^ 2 * (4 * oddRecipSq (k + 1)) := mul_le_mul_of_nonneg_right hsq hpos
      _ = 4 * R ^ 2 * oddRecipSq (k + 1) := by ring
  have h_le_case : ∀ a b : ℕ, N ≤ a → a ≤ b →
      ‖cosPartialProd b z - cosPartialProd a z‖ < ε := by
    intro a b ha hab
    rw [cosPartialProd_eq_prod_range b, cosPartialProd_eq_prod_range a,
      ← Finset.prod_range_mul_prod_Ico _ hab]
    have h_fac :
        (∏ k ∈ Finset.range a, (1 + w k)) * (∏ k ∈ Finset.Ico a b, (1 + w k)) -
            ∏ k ∈ Finset.range a, (1 + w k) =
          (∏ k ∈ Finset.range a, (1 + w k)) *
            (∏ k ∈ Finset.Ico a b, (1 + w k) - 1) := by ring
    rw [h_fac, norm_mul]
    have h_prefix : ‖∏ k ∈ Finset.range a, (1 + w k)‖ ≤ B := by
      calc
        ‖∏ k ∈ Finset.range a, (1 + w k)‖
          ≤ ∏ k ∈ Finset.range a, (1 + ‖w k‖) := by
              rw [norm_prod]
              exact prod_le_prod_of_nonneg (Finset.range a)
                (fun _ _ => norm_nonneg _)
                (fun k _ => (norm_one (α := ℂ)) ▸ norm_add_le 1 (w k))
        _ ≤ Real.exp (∑ k ∈ Finset.range a, ‖w k‖) :=
              Real.prod_one_add_le_exp_sum _ (fun _ => norm_nonneg _)
        _ ≤ B := by
              apply Real.exp_le_exp.mpr
              calc
                ∑ k ∈ Finset.range a, ‖w k‖
                  ≤ ∑ k ∈ Finset.range a, K * oddRecipSq (k + 1) :=
                      Finset.sum_le_sum fun k _ => hw_bound k
                _ = K * ∑ k ∈ Finset.range a, oddRecipSq (k + 1) := by rw [← Finset.mul_sum]
                _ ≤ K * ∑' k : ℕ, oddRecipSq (k + 1) := by
                      apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
                      exact Summable.sum_le_tsum (Finset.range a)
                        (fun k _ => oddRecipSq_nonneg (k + 1)) summable_oddRecipSq_shift
    have h_ico_sum :
        ∑ k ∈ Finset.Ico a b, ‖w k‖ ≤ K * ∑' k : ℕ, oddRecipSq (k + N + 1) := by
      have hsub : Finset.Ico a b ⊆ Finset.Ico N b := Finset.Ico_subset_Ico_left ha
      have h1 :
          ∑ k ∈ Finset.Ico a b, ‖w k‖ ≤ ∑ k ∈ Finset.Ico N b, K * oddRecipSq (k + 1) := by
        calc
          ∑ k ∈ Finset.Ico a b, ‖w k‖
            ≤ ∑ k ∈ Finset.Ico N b, ‖w k‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
          _ ≤ ∑ k ∈ Finset.Ico N b, K * oddRecipSq (k + 1) :=
                Finset.sum_le_sum fun k _ => hw_bound k
      have hshift :
          ∑ k ∈ Finset.Ico N b, oddRecipSq (k + 1) =
            ∑ j ∈ Finset.range (b - N), oddRecipSq (j + N + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring_nf
      rw [← Finset.mul_sum, hshift] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [K]; positivity))
      have hsum_shift : Summable (fun j : ℕ => oddRecipSq (j + N + 1)) := by
        have h := summable_oddRecipSq_shift.comp_injective
          (fun _ _ (h : _ + N = _ + N) => Nat.add_right_cancel h)
        simpa [Function.comp_def, add_right_comm] using h
      exact Summable.sum_le_tsum (Finset.range (b - N))
        (fun j _ => oddRecipSq_nonneg (j + N + 1)) hsum_shift
    have h_suffix :
        ‖∏ k ∈ Finset.Ico a b, (1 + w k) - 1‖ ≤
          Real.exp (K * ∑' k : ℕ, oddRecipSq (k + N + 1)) - 1 := by
      calc
        ‖∏ k ∈ Finset.Ico a b, (1 + w k) - 1‖
          ≤ ∏ k ∈ Finset.Ico a b, (1 + ‖w k‖) - 1 := norm_prod_one_add_sub_one_le _ _
        _ ≤ Real.exp (∑ k ∈ Finset.Ico a b, ‖w k‖) - 1 :=
              sub_le_sub_right (Real.prod_one_add_le_exp_sum _ (fun _ => norm_nonneg _)) 1
        _ ≤ Real.exp (K * ∑' k : ℕ, oddRecipSq (k + N + 1)) - 1 :=
              sub_le_sub_right (Real.exp_le_exp.mpr h_ico_sum) 1
    have h_suf_nonneg : 0 ≤ ‖∏ k ∈ Finset.Ico a b, (1 + w k) - 1‖ := norm_nonneg _
    calc
      ‖∏ k ∈ Finset.range a, (1 + w k)‖ * ‖∏ k ∈ Finset.Ico a b, (1 + w k) - 1‖
        ≤ B * (Real.exp (K * ∑' k : ℕ, oddRecipSq (k + N + 1)) - 1) :=
            mul_le_mul h_prefix h_suffix h_suf_nonneg hB_pos.le
      _ < ε := hN
  rcases le_total n m with hnm | hmn
  · exact h_le_case n m hn hnm
  · rw [norm_sub_rev]
    exact h_le_case m n hm hmn

private noncomputable def cosProdLimit (z : ℂ) : ℂ :=
  limUnder atTop (fun M : ℕ => cosPartialProd M z)

private lemma tendsto_cosPartialProd_cosProdLimit (z : ℂ) :
    Tendsto (fun M : ℕ => cosPartialProd M z) atTop (𝓝 (cosProdLimit z)) := by
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcauchy : CauchySeq (fun M : ℕ => cosPartialProd M z) :=
    (uniformCauchySeqOn_cosPartialProd_ball (‖z‖ + 1)).cauchySeq hz
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [cosProdLimit, hL.limUnder_eq]
  exact hL

private lemma tendstoUniformlyOn_cosPartialProd_ball (R : ℝ) :
    TendstoUniformlyOn cosPartialProd cosProdLimit atTop (Metric.ball 0 R) :=
  (uniformCauchySeqOn_cosPartialProd_ball R).tendstoUniformlyOn_of_tendsto
    (fun z _ => tendsto_cosPartialProd_cosProdLimit z)

private lemma contDiff_cosPartialProd (M : ℕ) :
    ContDiff ℂ ⊤ (cosPartialProd M) := by
  have heq :
      cosPartialProd M = fun z : ℂ =>
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
            Complex.ofReal (nestedSum M k oddRecipSq) * z ^ (2 * k) := by
    ext z
    rw [cosPartialProd_def, complex_prod_one_sub_sq_div_sub_half_sq_eq_sum]
  rw [heq]
  fun_prop

private lemma continuous_cosProdLimit : Continuous cosProdLimit := by
  rw [continuous_iff_continuousAt]
  intro z
  have hcontOn : ContinuousOn cosProdLimit (Metric.ball (0 : ℂ) (‖z‖ + 1)) :=
    (tendstoUniformlyOn_cosPartialProd_ball (‖z‖ + 1)).continuousOn
      (Eventually.of_forall fun M => (contDiff_cosPartialProd M).continuous.continuousOn).frequently
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)

private lemma complex_sin_add_int_mul_pi (w : ℂ) (k : ℤ) :
    Complex.sin (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.sin w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      push_cast at ih ⊢
      have harg : w + ((k : ℂ) + 1) * Real.pi = (w + (k : ℂ) * Real.pi) + Real.pi := by ring
      rw [harg, Complex.sin_add_pi, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
      ring
  | pred k ih =>
      push_cast at ih ⊢
      have harg :
          w + (-(k : ℂ) - 1) * Real.pi = (w + -(k : ℂ) * Real.pi) - Real.pi := by ring
      rw [harg, Complex.sin_sub_pi, ih, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
      ring

private lemma cosProdLimit_eq_cos_pi_mul (z : ℂ) :
    cosProdLimit z = Complex.cos ((Real.pi : ℂ) * z) := by
  by_cases hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0
  · exact tendsto_nhds_unique (tendsto_cosPartialProd_cosProdLimit z)
      (tendsto_cosPartialProd_of_sin_ne_zero hsin)
  · push Not at hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hzk : z = (k : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply mul_left_cancel₀ hpi
      rw [hk, mul_comm]
    let seq : ℕ → ℂ := fun j => z + 1 / ((j + 2 : ℕ) : ℂ)
    have hseq_lim : Tendsto seq atTop (𝓝 z) := by
      have h0 : Tendsto (fun j : ℕ => (1 : ℂ) / ((j + 2 : ℕ) : ℂ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm :
            (fun j : ℕ => ‖(1 : ℂ) / ((j + 2 : ℕ) : ℂ)‖) =
              fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) + 1) := by
          ext j
          rw [norm_div, norm_one, Complex.norm_natCast]
          push_cast
          ring
        rw [hnorm]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [seq] using tendsto_const_nhds.add h0
    have hseq_eq : ∀ j : ℕ, cosProdLimit (seq j) = Complex.cos ((Real.pi : ℂ) * seq j) := by
      intro j
      apply tendsto_nhds_unique (tendsto_cosPartialProd_cosProdLimit (seq j))
      apply tendsto_cosPartialProd_of_sin_ne_zero
      have harg :
          (Real.pi : ℂ) * seq j =
            Complex.ofReal (Real.pi / ((j + 2 : ℕ) : ℝ)) + (k : ℂ) * Real.pi := by
        dsimp only [seq]
        rw [hzk]
        push_cast
        ring
      rw [harg, complex_sin_add_int_mul_pi]
      intro hzero
      rcases mul_eq_zero.mp hzero with hsign | hsin0
      · exact zpow_ne_zero k (by norm_num) hsign
      · have hreal : Real.sin (Real.pi / ((j + 2 : ℕ) : ℝ)) = 0 := by
          have h1 : Complex.ofReal (Real.sin (Real.pi / ((j + 2 : ℕ) : ℝ))) = 0 := by
            simpa [Complex.ofReal_sin] using hsin0
          exact Complex.ofReal_eq_zero.mp h1
        have hpos : 0 < Real.sin (Real.pi / ((j + 2 : ℕ) : ℝ)) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < j + 2))
        linarith
    have hlim1 : Tendsto (fun j : ℕ => cosProdLimit (seq j)) atTop (𝓝 (cosProdLimit z)) :=
      (continuous_cosProdLimit.tendsto z).comp hseq_lim
    have hlim2 :
        Tendsto (fun j : ℕ => Complex.cos ((Real.pi : ℂ) * seq j)) atTop
          (𝓝 (Complex.cos ((Real.pi : ℂ) * z))) :=
      ((Complex.continuous_cos.comp (continuous_const.mul continuous_id)).tendsto z).comp hseq_lim
    exact tendsto_nhds_unique (hlim1.congr hseq_eq) hlim2

/-- Euler's infinite product representation of the complex cosine function:
$\lim_{M \to \infty} \prod_{k=1}^{M} (1 - z^2 / (k - 1/2)^2) = \cos(\pi z)$
for all $z \in \mathbb{C}$. -/
theorem complex_tendsto_euler_cos_prod (z : ℂ) :
    Tendsto (fun M : ℕ => cosPartialProd M z) atTop (𝓝 (Complex.cos ((Real.pi : ℂ) * z))) := by
  simpa [cosProdLimit_eq_cos_pi_mul z] using tendsto_cosPartialProd_cosProdLimit z

/-- Locally uniform convergence of the finite cosine partial products to $\cos(\pi z)$
on $\mathbb{C}$. -/
theorem tendstoLocallyUniformlyOn_cosPartialProd :
    TendstoLocallyUniformlyOn cosPartialProd
      (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z)) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  have hunif :
      TendstoUniformlyOn cosPartialProd (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z))
        atTop (Metric.ball 0 R) := by
    have h := tendstoUniformlyOn_cosPartialProd_ball R
    simpa [funext cosProdLimit_eq_cos_pi_mul] using h
  exact hunif.mono hR

/-- Euler's infinite product representation of the real cosine function:
$\lim_{M \to \infty} \prod_{k=1}^{M} (1 - x^2 / (k - 1/2)^2) = \cos(\pi x)$
for all $x \in \mathbb{R}$. -/
theorem real_tendsto_euler_cos_prod (x : ℝ) :
    Tendsto
      (fun M : ℕ => ∏ k ∈ Finset.Icc 1 M, (1 - x ^ 2 / ((k : ℝ) - 1 / 2) ^ 2))
      atTop (𝓝 (Real.cos (Real.pi * x))) := by
  convert (Complex.continuous_re.tendsto _).comp (complex_tendsto_euler_cos_prod (x : ℂ)) using 1
  · ext M
    simp only [Function.comp_apply, cosPartialProd_def]
    have hprod :
        ∏ k ∈ Finset.Icc 1 M, (1 - (x : ℂ) ^ 2 / ((k : ℂ) - 1 / 2) ^ 2) =
          Complex.ofReal (∏ k ∈ Finset.Icc 1 M, (1 - x ^ 2 / ((k : ℝ) - 1 / 2) ^ 2)) := by
      push_cast
      rfl
    rw [hprod, Complex.ofReal_re]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]

end CosineProduct

end Papers.arxiv_2503_11422
