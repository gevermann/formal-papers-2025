module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.AvalancheEstimates
public import Papers.arxiv_2501_15940.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Step Avalanche Induction, Erratum 4 Counterexample, and Quantitative Log-Norm Bound

This module formalizes the multi-step inductive singular-value and singular-direction estimates
of Section 5 of `main.tex` (`arXiv:2501.15940`, L1137–1298)
together with the two core ingredients of Theorem `\label{t:APSingular}` (L208–220):

1. **Repaired multi-step norm and direction control (`norm_direction_control_n`,
   `cp1Dist_uSeq_u1_le`, `cp1Dist_sSeq_s1_le`, `cp1Dist_s1_uSeq_gt`, `cp1Dist_sSeq_u1_gt`)**:
   for $\mu \ge 2^{24}$ and a sequence $B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$ satisfying
   `\eqref{condition-AP3}` and `\eqref{condition-AP4}`, proves by induction on $n \ge 1$ that
   $B_n(j)$ is nonzero and non-degenerate,
   $\sigma_2(B_n(j)) / \sigma_1(B_n(j)) \le \mu^{-(n + 3) / 4}$,
   $d(s_n(j), s_{n - 1}(j)) \le 20 \mu^{-(n + 1) / 4}$, and
   $d(u_n(j), u_{n - 1}(j)) \le 20 \mu^{-(n + 1) / 4}$, together with the telescoped separation
   bounds `\eqref{eq:AngleControl0}`, `\eqref{eq:AngleControl}`, and `\eqref{eq:AngleControl2}`.
2. **Erratum 4 counterexample (`erratum4_norm_control_counterexample`)**: constructs, for every
   $\mu > 16$, an explicit constant $\mathrm{GL}(2, \mathbb{C})$-sequence satisfying all hypotheses
   of Theorem `\label{t:APSingular}` whose singular-value ratio violates the claimed exponent
   $\mu^{-(n + 1) / 2}$ in `\eqref{eq:NormControl}` for every constant $C \in \mathbb{R}$.
3. **Core results for Theorem `\label{t:APSingular}` (`avalanche_principle_svg_fi`,
   `avalanche_principle_log_bound`)**: proves `(SVG)` and `(FI)` for bounded sequences under the
   Avalanche Principle hypotheses, and proves the quantitative log-norm expansion `\eqref{eq:AP}`
   with explicit constant $48$ for all $j \in \mathbb{Z}$ and $n \ge 3$.

## Main declarations

* `Papers.«arxiv-2501.15940».norm_direction_control_n` (repaired `\label{l:NormDirectionControln}`).
* `Papers.«arxiv-2501.15940».cp1Dist_uSeq_u1_le`,
  `Papers.«arxiv-2501.15940».cp1Dist_sSeq_s1_le` (`\eqref{eq:AngleControl0}`).
* `Papers.«arxiv-2501.15940».cp1Dist_s1_uSeq_gt`,
  `Papers.«arxiv-2501.15940».cp1Dist_sSeq_u1_gt` (`\eqref{eq:AngleControl}`,
  `\eqref{eq:AngleControl2}`).
* `Papers.«arxiv-2501.15940».erratum4_norm_control_counterexample`.
* `Papers.«arxiv-2501.15940».avalanche_principle_svg_fi`.
* `Papers.«arxiv-2501.15940».avalanche_principle_log_bound` (`\eqref{eq:AP}`).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 5):
* `\label{l:NormDirectionControln}` (`\eqref{eq:NormControl}`–`\eqref{eq:AngleControl2}`,
  L1138–1201): `norm_direction_control_n`, `cp1Dist_uSeq_u1_le`, `cp1Dist_sSeq_s1_le`,
  `cp1Dist_s1_uSeq_gt`, `cp1Dist_sSeq_u1_gt`.
* Theorem `\label{t:APSingular}` (L208–220; proof L1204–1298):
  `avalanche_principle_svg_fi` (`\eqref{eq:svg1}`–`\eqref{eq:fi2}`),
  `avalanche_principle_log_bound` (`\eqref{eq:AP}`).

-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Repaired multi-step norm and direction control (`\label{l:NormDirectionControln}`) -/

section AvalancheInduction

private theorem sixty_four_le_rpow_quarter {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ) :
    (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := by
  have h64 : (64 : ℝ) = ((2 : ℝ) ^ 24) ^ ((1 : ℝ) / 4) := by
    rw [show (2 : ℝ) ^ (24 : ℕ) = (2 : ℝ) ^ (24 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h64]
  exact Real.rpow_le_rpow (by positivity) hμ (by norm_num)

private theorem rpow_quarter_zpow {μ : ℝ} (hμ : 0 < μ) (r : ℤ) :
    (μ ^ ((1 : ℝ) / 4)) ^ r = μ ^ ((r : ℝ) / 4) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hμ.le]
  congr 1
  ring

private theorem rpow_quarter_zpow_neg_four {μ : ℝ} (hμ : 0 < μ) :
    (μ ^ ((1 : ℝ) / 4)) ^ (-4 : ℤ) = μ⁻¹ := by
  rw [rpow_quarter_zpow hμ (-4)]
  norm_num
  exact Real.rpow_neg_one μ

private theorem rpow_quarter_zpow_neg_one {μ : ℝ} (hμ : 0 < μ) :
    (μ ^ ((1 : ℝ) / 4))⁻¹ = μ ^ (-(1 : ℝ) / 4) := by
  rw [← _root_.zpow_neg_one, rpow_quarter_zpow hμ (-1)]
  norm_num

private theorem rpow_quarter_zpow_neg_three {μ : ℝ} (hμ : 0 < μ) :
    (μ ^ ((1 : ℝ) / 4)) ^ (-3 : ℤ) = μ ^ (-(3 : ℝ) / 4) := by
  rw [rpow_quarter_zpow hμ (-3)]
  norm_num

private theorem rpow_quarter_zpow_neg_two {μ : ℝ} (hμ : 0 < μ) :
    (μ ^ ((1 : ℝ) / 4)) ^ (-2 : ℤ) = μ ^ (-(1 : ℝ) / 2) := by
  rw [rpow_quarter_zpow hμ (-2)]
  norm_num

private theorem thirty_two_le_rpow_three_quarters {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ) :
    16 / (1 / 2 : ℝ) ≤ μ ^ ((3 : ℝ) / 4) := by
  have hμ_pos : 0 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  have ht : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := sixty_four_le_rpow_quarter hμ
  have hpow : (μ ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) = μ ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le]
    norm_num
  rw [← hpow]
  have hcube : (64 : ℝ) ^ 3 ≤ (μ ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) ht 3
  linarith [show (16 / (1 / 2 : ℝ) : ℝ) ≤ (64 : ℝ) ^ 3 by norm_num]

private theorem forty_mul_zpow_neg_three_le_half_inv {t : ℝ} (ht : 64 ≤ t) :
    40 * t ^ (-3 : ℤ) ≤ (1 / 2 : ℝ) * t⁻¹ := by
  have ht_pos : 0 < t := by linarith
  have hsplit : t ^ (-3 : ℤ) = (t ^ (2 : ℕ))⁻¹ * t⁻¹ := by
    rw [show (-3 : ℤ) = (-((2 : ℕ) : ℤ)) + (-1 : ℤ) by rfl,
      zpow_add₀ ht_pos.ne', _root_.zpow_neg, zpow_natCast, _root_.zpow_neg_one]
  have hsq : (80 : ℝ) ≤ t ^ (2 : ℕ) := by nlinarith
  have hinv_sq : (t ^ (2 : ℕ))⁻¹ ≤ (80 : ℝ)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos ht_pos) (by norm_num)).2 hsq
  have h40 : 40 * (t ^ (2 : ℕ))⁻¹ ≤ (1 / 2 : ℝ) := by linarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h40 (inv_pos.2 ht_pos).le

private theorem cp1Dist_telescope_le {f : ℕ → CP1} {t : ℝ} (ht : 2 ≤ t) {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ l : ℕ, 1 ≤ l → l < k → cp1Dist (f (l + 1)) (f l) ≤ 20 * t ^ (-((l + 2 : ℕ) : ℤ))) :
    cp1Dist (f k) (f 1) ≤ 40 * t ^ (-3 : ℤ) := by
  have ht_pos : 0 < t := by linarith
  have hpartial : ∀ n : ℕ, 1 ≤ n → n ≤ k →
      cp1Dist (f n) (f 1) ≤ 40 * t ^ (-3 : ℤ) - 40 * t ^ (-((n + 2 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ l ih =>
      intro hl hlk
      rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
      · simp
      · have hih := ih hl_pos (by omega)
        have hst := hstep l hl_pos (by omega)
        have htri := cp1Dist_triangle (f (l + 1)) (f l) (f 1)
        have hratio : 40 * t ^ (-((l + 3 : ℕ) : ℤ)) ≤ 20 * t ^ (-((l + 2 : ℕ) : ℤ)) := by
          have hexp : (-((l + 3 : ℕ) : ℤ)) = (-1 : ℤ) + (-((l + 2 : ℕ) : ℤ)) := by
            push_cast; ring
          rw [hexp, zpow_add₀ ht_pos.ne', _root_.zpow_neg_one, ← mul_assoc]
          have ht_inv : t⁻¹ ≤ (1 / 2 : ℝ) := by
            have h := (inv_le_inv₀ ht_pos (by norm_num : (0 : ℝ) < 2)).2 ht
            linarith
          have hz_nn : 0 ≤ t ^ (-((l + 2 : ℕ) : ℤ)) := zpow_nonneg ht_pos.le _
          have h40 : 40 * t⁻¹ ≤ 20 := by linarith
          exact mul_le_mul_of_nonneg_right h40 hz_nn
        linarith
  have hnn : 0 ≤ 40 * t ^ (-((k + 2 : ℕ) : ℤ)) :=
    mul_nonneg (by norm_num) (zpow_nonneg ht_pos.le _)
  linarith [hpartial k hk le_rfl]

private theorem cp1Dist_sSeq_one_uSeq_one_gt {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : 16 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    (p : ℤ) :
    μ ^ (-(1 : ℝ) / 4) < cp1Dist (sSeq B 1 p) (uSeq B 1 p) := by
  have hp := hpair (p - 1)
  have hadd : p - 1 + 1 = p := sub_add_cancel p 1
  rw [hadd] at hp
  have hprod : sigma1 (B (p - 1)) * sigma1 (B p) / sigma1 (B p * B (p - 1)) ≤
      μ ^ ((1 : ℝ) / 4) := by
    rw [mul_comm (sigma1 (B (p - 1))) (sigma1 (B p))]
    exact hp.2
  have hcor := cor_norm_to_angle hμ (hB_ne (p - 1)) (hB_ne p) hp.1 hprod
    (hgap (p - 1)) (hgap p)
  simpa only [sSeq_def, uSeq_def, seqProd_one, Nat.cast_one] using hcor.2.2

private theorem avalanche_induction_core {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4)) :
    ∀ (m : ℕ) (j : ℤ),
      seqProd B (m + 1) j ≠ 0 ∧
      ¬ IsDegenerate (seqProd B (m + 1) j) ∧
      sigma2 (seqProd B (m + 1) j) / sigma1 (seqProd B (m + 1) j) ≤
        (μ ^ ((1 : ℝ) / 4)) ^ (-((m + 4 : ℕ) : ℤ)) ∧
      (∀ l : ℕ, 1 ≤ l → l < m + 1 →
        cp1Dist (sSeq B (l + 1) j) (sSeq B l j) ≤
          20 * (μ ^ ((1 : ℝ) / 4)) ^ (-((l + 2 : ℕ) : ℤ))) ∧
      (∀ l : ℕ, 1 ≤ l → l < m + 1 →
        cp1Dist (uSeq B (l + 1) j) (uSeq B l j) ≤
          20 * (μ ^ ((1 : ℝ) / 4)) ^ (-((l + 2 : ℕ) : ℤ))) := by
  have h16 : (16 : ℝ) ≤ μ := le_trans (by norm_num) hμ
  have hμ_gt_one : 1 < μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  let t : ℝ := μ ^ ((1 : ℝ) / 4)
  have ht64 : 64 ≤ t := sixty_four_le_rpow_quarter hμ
  have ht_pos : 0 < t := by linarith
  have ht_one : 1 ≤ t := by linarith
  have ht_neg4 : t ^ (-4 : ℤ) = μ⁻¹ := rpow_quarter_zpow_neg_four hμ_pos
  have ht_inv : t⁻¹ = μ ^ (-(1 : ℝ) / 4) := rpow_quarter_zpow_neg_one hμ_pos
  have hμc : 16 / (1 / 2 : ℝ) ≤ μ ^ ((3 : ℝ) / 4) := thirty_two_le_rpow_three_quarters hμ
  intro m
  induction m with
  | zero =>
    intro j
    have hne : B j ≠ 0 := hB_ne j
    have hnd : ¬ IsDegenerate (B j) := by
      rw [not_isDegenerate_iff]
      have hs1 : 0 < sigma1 (B j) := sigma1_pos_iff.2 hne
      have hlt : sigma2 (B j) / sigma1 (B j) < 1 :=
        lt_of_le_of_lt (hgap j) (inv_lt_one_of_one_lt₀ hμ_gt_one)
      exact (div_lt_one hs1).1 hlt
    refine ⟨?_, ?_, ?_, fun l hl1 hlt ↦ by omega, fun l hl1 hlt ↦ by omega⟩
    · rw [zero_add, seqProd_one]; exact hne
    · rw [zero_add, seqProd_one]; exact hnd
    · rw [zero_add, seqProd_one, show (-((0 + 4 : ℕ) : ℤ)) = (-4 : ℤ) by rfl]
      exact (hgap j).trans_eq ht_neg4.symm
  | succ m ih =>
    let k : ℕ := m + 1
    have hsep_u (p : ℤ) : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sSeq B 1 p) (uSeq B k p) := by
      have htel : cp1Dist (uSeq B k p) (uSeq B 1 p) ≤ 40 * t ^ (-3 : ℤ) :=
        cp1Dist_telescope_le (f := fun n ↦ uSeq B n p) (by linarith) (by omega)
          (fun l hl1 hlk ↦ (ih p).2.2.2.2 l hl1 hlk)
      have hbase := cp1Dist_sSeq_one_uSeq_one_gt h16 hB_ne hgap hpair p
      have htri := cp1Dist_triangle (sSeq B 1 p) (uSeq B k p) (uSeq B 1 p)
      have h40 := forty_mul_zpow_neg_three_le_half_inv ht64
      rw [← ht_inv] at hbase ⊢
      linarith
    have hsep_s (p : ℤ) : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sSeq B k p) (uSeq B 1 p) := by
      have htel : cp1Dist (sSeq B k p) (sSeq B 1 p) ≤ 40 * t ^ (-3 : ℤ) :=
        cp1Dist_telescope_le (f := fun n ↦ sSeq B n p) (by linarith) (by omega)
          (fun l hl1 hlk ↦ (ih p).2.2.2.1 l hl1 hlk)
      have hbase := cp1Dist_sSeq_one_uSeq_one_gt h16 hB_ne hgap hpair p
      have htri := cp1Dist_triangle (sSeq B 1 p) (sSeq B k p) (uSeq B 1 p)
      have hcomm : cp1Dist (sSeq B 1 p) (sSeq B k p) = cp1Dist (sSeq B k p) (sSeq B 1 p) :=
        cp1Dist_comm _ _
      have h40 := forty_mul_zpow_neg_three_le_half_inv ht64
      rw [← ht_inv] at hbase ⊢
      linarith
    have hgap_le_inv (p : ℤ) :
        sigma2 (seqProd B k p) / sigma1 (seqProd B k p) ≤ μ⁻¹ := by
      have hk_gap := (ih p).2.2.1
      have hexp : (-((m + 4 : ℕ) : ℤ)) ≤ (-4 : ℤ) := by omega
      exact hk_gap.trans ((zpow_le_zpow_right₀ ht_one hexp).trans_eq ht_neg4)
    intro j
    -- Forward step: E₁ = B_k(j), E₂ = B(j + k), E₂ * E₁ = B_{k + 1}(j)
    have hdist_fwd : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) <
        cp1Dist (sDir (B (j + (k : ℤ)))) (uDir (seqProd B k j)) := by
      have hs : sDir (B (j + (k : ℤ))) = sSeq B 1 (j + (k : ℤ)) := by
        simp [sSeq_def]
      have hu : uDir (seqProd B k j) = uSeq B k (j + (k : ℤ)) := by
        simp [uSeq_def]
      rw [hs, hu]
      exact hsep_u (j + (k : ℤ))
    have hctrl_fwd := norm_direction_control_one (by norm_num : (0 : ℝ) < 1 / 2) hμ_gt_one
      (ih j).1 (hB_ne (j + (k : ℤ))) (hgap_le_inv j) (hgap (j + (k : ℤ))) hdist_fwd hμc
    have hprod_fwd : B (j + (k : ℤ)) * seqProd B k j = seqProd B (k + 1) j :=
      (seqProd_succ B k j).symm
    have hne_succ : seqProd B (k + 1) j ≠ 0 := hprod_fwd ▸ hctrl_fwd.1
    have hnd_succ : ¬ IsDegenerate (seqProd B (k + 1) j) := hprod_fwd ▸ hctrl_fwd.2.1
    let d₁ : ℝ := cp1Dist (sDir (B (j + (k : ℤ)))) (uDir (seqProd B k j))
    have hd₁_pos : 0 < d₁ := lt_trans (by positivity) hdist_fwd
    have hd₁_inv : d₁⁻¹ ≤ 2 * t := by
      have hlow : (1 / 2 : ℝ) * t⁻¹ < d₁ := by rwa [ht_inv]
      have hinv := (inv_lt_inv₀ hd₁_pos (by positivity)).2 hlow
      have heq : ((1 / 2 : ℝ) * t⁻¹)⁻¹ = 2 * t := by field_simp [ht_pos.ne']
      linarith
    have hgap_succ : sigma2 (seqProd B (k + 1) j) / sigma1 (seqProd B (k + 1) j) ≤
        t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := by
      have h1 := hctrl_fwd.2.2.1.1
      rw [hprod_fwd] at h1
      have hrat1 : sigma2 (seqProd B k j) / sigma1 (seqProd B k j) ≤
          t ^ (-((m + 4 : ℕ) : ℤ)) := (ih j).2.2.1
      have hrat2 : sigma2 (B (j + (k : ℤ))) / sigma1 (B (j + (k : ℤ))) ≤ t ^ (-4 : ℤ) :=
        (hgap (j + (k : ℤ))).trans_eq ht_neg4.symm
      have hrat_mul : sigma2 (seqProd B k j) * sigma2 (B (j + (k : ℤ))) /
          (sigma1 (seqProd B k j) * sigma1 (B (j + (k : ℤ)))) ≤
            t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ) := by
        rw [mul_div_mul_comm]
        exact mul_le_mul hrat1 hrat2
          (div_nonneg (sigma2_nonneg _) (sigma1_nonneg _)) (zpow_nonneg ht_pos.le _)
      have hd₁_sq : d₁ ^ (-2 : ℤ) ≤ 4 * t ^ (2 : ℕ) := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow]
        have hsq := pow_le_pow_left₀ (inv_pos.2 hd₁_pos).le hd₁_inv 2
        linarith [show (2 * t) ^ 2 = 4 * t ^ (2 : ℕ) by ring]
      have hmul_le :
          16 * (sigma2 (seqProd B k j) * sigma2 (B (j + (k : ℤ))) /
            (sigma1 (seqProd B k j) * sigma1 (B (j + (k : ℤ))))) * d₁ ^ (-2 : ℤ) ≤
              16 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ)) * (4 * t ^ (2 : ℕ)) := by
        have h16 := mul_le_mul_of_nonneg_left hrat_mul (by norm_num : (0 : ℝ) ≤ 16)
        have hnn : 0 ≤ 16 * (sigma2 (seqProd B k j) * sigma2 (B (j + (k : ℤ))) /
            (sigma1 (seqProd B k j) * sigma1 (B (j + (k : ℤ))))) := by
          refine mul_nonneg (by norm_num) (div_nonneg ?_ ?_)
          · exact mul_nonneg (sigma2_nonneg _) (sigma2_nonneg _)
          · exact mul_nonneg (sigma1_nonneg _) (sigma1_nonneg _)
        exact mul_le_mul h16 hd₁_sq (zpow_nonneg hd₁_pos.le _) (by positivity)
      have hsimp :
          16 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ)) * (4 * t ^ (2 : ℕ)) =
            (64 * t⁻¹) * t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := by
        rw [← zpow_natCast t 2, ← _root_.zpow_neg_one t]
        have heq1 : t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ) * t ^ ((2 : ℕ) : ℤ) =
            t ^ (-1 : ℤ) * t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ ht_pos.ne', ← zpow_add₀ ht_pos.ne', ← zpow_add₀ ht_pos.ne']
          congr 1; push_cast; ring
        calc 16 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ)) * (4 * t ^ ((2 : ℕ) : ℤ))
            = 64 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (-4 : ℤ) * t ^ ((2 : ℕ) : ℤ)) := by ring
          _ = 64 * (t ^ (-1 : ℤ) * t ^ (-((m + 1 + 4 : ℕ) : ℤ))) := by rw [heq1]
          _ = (64 * t ^ (-1 : ℤ)) * t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := by ring
      have h64_le : 64 * t⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one ht_pos).2 ht64
      have hfin : (64 * t⁻¹) * t ^ (-((m + 1 + 4 : ℕ) : ℤ)) ≤ t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := by
        calc (64 * t⁻¹) * t ^ (-((m + 1 + 4 : ℕ) : ℤ))
            ≤ 1 * t ^ (-((m + 1 + 4 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right h64_le (zpow_nonneg ht_pos.le _)
          _ = t ^ (-((m + 1 + 4 : ℕ) : ℤ)) := one_mul _
      exact (h1.trans hmul_le).trans (hsimp.trans_le hfin)
    have hs_step : cp1Dist (sSeq B (k + 1) j) (sSeq B k j) ≤
        20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by
      have h1 := hctrl_fwd.2.2.2.1.1
      rw [hprod_fwd, cp1Dist_comm] at h1
      have hrat1 : sigma2 (seqProd B k j) / sigma1 (seqProd B k j) ≤
          t ^ (-((m + 4 : ℕ) : ℤ)) := (ih j).2.2.1
      have hmul : 10 * (sigma2 (seqProd B k j) / sigma1 (seqProd B k j)) * d₁⁻¹ ≤
          10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t) := by
        have h10 := mul_le_mul_of_nonneg_left hrat1 (by norm_num : (0 : ℝ) ≤ 10)
        exact mul_le_mul h10 hd₁_inv (inv_pos.2 hd₁_pos).le (by positivity)
      have hsimp : 10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t) = 20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by
        have hexp : t ^ (-((m + 4 : ℕ) : ℤ)) * t = t ^ (-((k + 2 : ℕ) : ℤ)) := by
          calc t ^ (-((m + 4 : ℕ) : ℤ)) * t
              = t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (1 : ℤ) := by rw [zpow_one]
            _ = t ^ ((-((m + 4 : ℕ) : ℤ)) + 1) := (zpow_add₀ ht_pos.ne' _ _).symm
            _ = t ^ (-((k + 2 : ℕ) : ℤ)) := by congr 1
        calc 10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t)
            = 20 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t) := by ring
          _ = 20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by rw [hexp]
      simpa only [sSeq_def] using h1.trans (hmul.trans_eq hsimp)
    -- Backward step: E₁ = B(j - k - 1), E₂ = B_k(j - k), E₂ * E₁ = B_{k + 1}(j - (k + 1))
    have hdist_bwd : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) <
        cp1Dist (sDir (seqProd B k (j - (k : ℤ)))) (uDir (B (j - (k : ℤ) - 1))) := by
      have hs : sDir (seqProd B k (j - (k : ℤ))) = sSeq B k (j - (k : ℤ)) := by
        simp [sSeq_def]
      have hu : uDir (B (j - (k : ℤ) - 1)) = uSeq B 1 (j - (k : ℤ)) := by
        simp [uSeq_def]
      rw [hs, hu]
      exact hsep_s (j - (k : ℤ))
    have hctrl_bwd := norm_direction_control_one (by norm_num : (0 : ℝ) < 1 / 2) hμ_gt_one
      (hB_ne (j - (k : ℤ) - 1)) (ih (j - (k : ℤ))).1
      (hgap (j - (k : ℤ) - 1)) (hgap_le_inv (j - (k : ℤ))) hdist_bwd hμc
    have hprod_bwd : seqProd B k (j - (k : ℤ)) * B (j - (k : ℤ) - 1) =
        seqProd B (k + 1) (j - ((k + 1 : ℕ) : ℤ)) := by
      have heq1 : j - ((k + 1 : ℕ) : ℤ) = j - (k : ℤ) - 1 := by push_cast; ring
      have heq2 : j - (k : ℤ) - 1 + 1 = j - (k : ℤ) := by ring
      symm
      rw [heq1, seqProd_succ_right, heq2]
    have hu_step : cp1Dist (uSeq B (k + 1) j) (uSeq B k j) ≤
        20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by
      let d₂ : ℝ := cp1Dist (sDir (seqProd B k (j - (k : ℤ)))) (uDir (B (j - (k : ℤ) - 1)))
      have hd₂_pos : 0 < d₂ := lt_trans (by positivity) hdist_bwd
      have hd₂_inv : d₂⁻¹ ≤ 2 * t := by
        have hlow : (1 / 2 : ℝ) * t⁻¹ < d₂ := by rwa [ht_inv]
        have hinv := (inv_lt_inv₀ hd₂_pos (by positivity)).2 hlow
        have heq : ((1 / 2 : ℝ) * t⁻¹)⁻¹ = 2 * t := by field_simp [ht_pos.ne']
        linarith
      have h1 := hctrl_bwd.2.2.2.2.1
      rw [hprod_bwd, cp1Dist_comm] at h1
      have hrat2 : sigma2 (seqProd B k (j - (k : ℤ))) / sigma1 (seqProd B k (j - (k : ℤ))) ≤
          t ^ (-((m + 4 : ℕ) : ℤ)) := (ih (j - (k : ℤ))).2.2.1
      have hmul : 10 * (sigma2 (seqProd B k (j - (k : ℤ))) / sigma1 (seqProd B k (j - (k : ℤ)))) *
          d₂⁻¹ ≤ 10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t) := by
        have h10 := mul_le_mul_of_nonneg_left hrat2 (by norm_num : (0 : ℝ) ≤ 10)
        exact mul_le_mul h10 hd₂_inv (inv_pos.2 hd₂_pos).le (by positivity)
      have hsimp : 10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t) = 20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by
        have hexp : t ^ (-((m + 4 : ℕ) : ℤ)) * t = t ^ (-((k + 2 : ℕ) : ℤ)) := by
          calc t ^ (-((m + 4 : ℕ) : ℤ)) * t
              = t ^ (-((m + 4 : ℕ) : ℤ)) * t ^ (1 : ℤ) := by rw [zpow_one]
            _ = t ^ ((-((m + 4 : ℕ) : ℤ)) + 1) := (zpow_add₀ ht_pos.ne' _ _).symm
            _ = t ^ (-((k + 2 : ℕ) : ℤ)) := by congr 1
        calc 10 * t ^ (-((m + 4 : ℕ) : ℤ)) * (2 * t)
            = 20 * (t ^ (-((m + 4 : ℕ) : ℤ)) * t) := by ring
          _ = 20 * t ^ (-((k + 2 : ℕ) : ℤ)) := by rw [hexp]
      simpa only [uSeq_def] using h1.trans (hmul.trans_eq hsimp)
    refine ⟨hne_succ, hnd_succ, hgap_succ, fun l hl1 hlt ↦ ?_, fun l hl1 hlt ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hl_lt
      · exact hs_step
      · exact (ih j).2.2.2.1 l hl1 hl_lt
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hl_lt
      · exact hu_step
      · exact (ih j).2.2.2.2 l hl1 hl_lt

/-- Repaired Lemma `\label{l:NormDirectionControln}` (Section 5, L1138–1201): under
$\mu \ge 2^{24}$ and the hypotheses `\eqref{condition-AP3}`–`\eqref{condition-AP4}`,
every product $B_n(j)$ ($n \ge 2$, $j \in \mathbb{Z}$) is nonzero and non-degenerate and satisfies
$$\frac{\sigma_2(B_n(j))}{\sigma_1(B_n(j))} \le \mu^{-(n + 3) / 4}, \qquad
  d(s_n(j), s_{n - 1}(j)) \le 20 \mu^{-(n + 1) / 4}, \qquad
  d(u_n(j), u_{n - 1}(j)) \le 20 \mu^{-(n + 1) / 4}.$$ -/
theorem norm_direction_control_n {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    seqProd B n j ≠ 0 ∧ ¬ IsDegenerate (seqProd B n j) ∧
      sigma2 (seqProd B n j) / sigma1 (seqProd B n j) ≤ μ ^ (-((n + 3 : ℝ) / 4)) ∧
      cp1Dist (sSeq B n j) (sSeq B (n - 1) j) ≤ 20 * μ ^ (-((n + 1 : ℝ) / 4)) ∧
      cp1Dist (uSeq B n j) (uSeq B (n - 1) j) ≤ 20 * μ ^ (-((n + 1 : ℝ) / 4)) := by
  have hμ_pos : 0 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcore := avalanche_induction_core hμ hB_ne hgap hpair (m + 1) j
  have hexp_norm : (μ ^ ((1 : ℝ) / 4)) ^ (-((m + 1 + 4 : ℕ) : ℤ)) =
      μ ^ (-((((m + 2 : ℕ) : ℝ) + 3) / 4)) := by
    rw [rpow_quarter_zpow hμ_pos]
    congr 1; push_cast; ring
  have hexp_dir : (μ ^ ((1 : ℝ) / 4)) ^ (-(((m + 1) + 2 : ℕ) : ℤ)) =
      μ ^ (-((((m + 2 : ℕ) : ℝ) + 1) / 4)) := by
    rw [rpow_quarter_zpow hμ_pos]
    congr 1; push_cast; ring
  refine ⟨hcore.1, hcore.2.1, ?_, ?_, ?_⟩
  · simpa only [hexp_norm] using hcore.2.2.1
  · have hs := hcore.2.2.2.1 (m + 1) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 = m + 1 + 1 by omega, ← hexp_dir]
    exact hs
  · have hu := hcore.2.2.2.2 (m + 1) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 = m + 1 + 1 by omega, ← hexp_dir]
    exact hu

/-- Telescoped unstable-direction proximity bound (`\eqref{eq:AngleControl0}`, L1151–1154):
$d(u_k(j), u_1(j)) \le 40 \mu^{-3/4}$ for all $k \ge 1$ and $j \in \mathbb{Z}$. -/
theorem cp1Dist_uSeq_u1_le {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    cp1Dist (uSeq B k j) (uSeq B 1 j) ≤ 40 * μ ^ (-(3 : ℝ) / 4) := by
  have hμ_pos : 0 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  have ht64 : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := sixty_four_le_rpow_quarter hμ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcore := avalanche_induction_core hμ hB_ne hgap hpair m j
  have htel := cp1Dist_telescope_le (f := fun n ↦ uSeq B n j) (by linarith : (2 : ℝ) ≤ _)
    (by omega : 1 ≤ m + 1) hcore.2.2.2.2
  rwa [rpow_quarter_zpow_neg_three hμ_pos] at htel

/-- Telescoped stable-direction proximity bound (dual of `\eqref{eq:AngleControl0}`, L1186):
$d(s_k(j), s_1(j)) \le 40 \mu^{-3/4}$ for all $k \ge 1$ and $j \in \mathbb{Z}$. -/
theorem cp1Dist_sSeq_s1_le {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    cp1Dist (sSeq B k j) (sSeq B 1 j) ≤ 40 * μ ^ (-(3 : ℝ) / 4) := by
  have hμ_pos : 0 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  have ht64 : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := sixty_four_le_rpow_quarter hμ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcore := avalanche_induction_core hμ hB_ne hgap hpair m j
  have htel := cp1Dist_telescope_le (f := fun n ↦ sSeq B n j) (by linarith : (2 : ℝ) ≤ _)
    (by omega : 1 ≤ m + 1) hcore.2.2.2.1
  rwa [rpow_quarter_zpow_neg_three hμ_pos] at htel

/-- Forward singular-direction separation (`\eqref{eq:AngleControl}`, L1161–1165):
$d(s_1(j), u_k(j)) > \frac{1}{2} \mu^{-1/4}$ for all $k \ge 1$ and $j \in \mathbb{Z}$. -/
theorem cp1Dist_s1_uSeq_gt {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sSeq B 1 j) (uSeq B k j) := by
  have h16 : (16 : ℝ) ≤ μ := le_trans (by norm_num) hμ
  have hμ_pos : 0 < μ := by linarith
  have ht64 : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := sixty_four_le_rpow_quarter hμ
  have hbase := cp1Dist_sSeq_one_uSeq_one_gt h16 hB_ne hgap hpair j
  have htel := cp1Dist_uSeq_u1_le hμ hB_ne hgap hpair hk j
  have htri := cp1Dist_triangle (sSeq B 1 j) (uSeq B k j) (uSeq B 1 j)
  have h40 := forty_mul_zpow_neg_three_le_half_inv ht64
  rw [rpow_quarter_zpow_neg_three hμ_pos, rpow_quarter_zpow_neg_one hμ_pos] at h40
  linarith

/-- Backward singular-direction separation (`\eqref{eq:AngleControl2}`, L1188–1192):
$d(s_k(j), u_1(j)) > \frac{1}{2} \mu^{-1/4}$ for all $k \ge 1$ and $j \in \mathbb{Z}$. -/
theorem cp1Dist_sSeq_u1_gt {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sSeq B k j) (uSeq B 1 j) := by
  have h16 : (16 : ℝ) ≤ μ := le_trans (by norm_num) hμ
  have hμ_pos : 0 < μ := by linarith
  have ht64 : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := sixty_four_le_rpow_quarter hμ
  have hbase := cp1Dist_sSeq_one_uSeq_one_gt h16 hB_ne hgap hpair j
  have htel := cp1Dist_sSeq_s1_le hμ hB_ne hgap hpair hk j
  have htri := cp1Dist_triangle (sSeq B 1 j) (sSeq B k j) (uSeq B 1 j)
  have hcomm : cp1Dist (sSeq B 1 j) (sSeq B k j) = cp1Dist (sSeq B k j) (sSeq B 1 j) :=
    cp1Dist_comm _ _
  have h40 := forty_mul_zpow_neg_three_le_half_inv ht64
  rw [rpow_quarter_zpow_neg_three hμ_pos, rpow_quarter_zpow_neg_one hμ_pos] at h40
  linarith

end AvalancheInduction

/-! ### 2. Erratum 4 counterexample (`\label{l:NormDirectionControln}`) -/

section Erratum4

private theorem diagonal_fin2_pow (a b : ℂ) (n : ℕ) :
    (Matrix.diagonal ![a, b]) ^ n = Matrix.diagonal ![a ^ n, b ^ n] := by
  induction n with
  | zero =>
    rw [pow_zero, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [pow_succ]

private theorem pow_mul_of_mul_eq {A P Λ : Mat2ℂ} (h : A * P = P * Λ) (n : ℕ) :
    A ^ n * P = P * Λ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- Erratum 4 counterexample (`arXiv:2501.15940`, Section 5, `\label{l:NormDirectionControln}`,
`\eqref{eq:NormControl}` L1141): for every $\mu > 16$, there exists a constant
$\mathrm{GL}(2, \mathbb{C})$-sequence $B(j) \equiv R_\theta \mathrm{diag}(1, \mu^{-1})$
($\cos \theta = \mu^{-1/4}$) satisfying all hypotheses of Theorem `\label{t:APSingular}` for which
the claimed bound $\sigma_2(B_n(0)) / \sigma_1(B_n(0)) \le C \mu^{-(n + 1) / 2}$ fails for every
$C \in \mathbb{R}$ and sufficiently large $n \ge 2$. -/
theorem erratum4_norm_control_counterexample :
    ∀ μ : ℝ, 16 < μ →
      ∃ B : ℤ → Mat2ℂ,
        (∀ j : ℤ, (1 / 2 : ℝ) < ‖B j‖ ∧ ‖B j‖ < 2) ∧
        (∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹) ∧
        (∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
          sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4)) ∧
        ∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧
          C * μ ^ (-((n + 1 : ℝ) / 2)) < sigma2 (seqProd B n 0) / sigma1 (seqProd B n 0) := by
  intro μ hμ
  have hμ_pos : 0 < μ := by linarith
  have hμ_inv_pos : 0 < μ⁻¹ := inv_pos.2 hμ_pos
  have hμ_inv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let cθ : ℝ := μ ^ (-(1 : ℝ) / 4)
  have hcθ_pos : 0 < cθ := Real.rpow_pos_of_pos hμ_pos _
  have hcθ_sq : cθ ^ 2 = μ ^ (-(1 : ℝ) / 2) := by
    rw [sq, ← Real.rpow_add hμ_pos]; norm_num
  have hμ_sqrt_gt : (4 : ℝ) < μ ^ ((1 : ℝ) / 2) := by
    have h16 : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h16]
    exact Real.rpow_lt_rpow (by norm_num) hμ (by norm_num)
  have hcθ_sq_lt : cθ ^ 2 < 1 / 4 := by
    rw [hcθ_sq, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hμ_pos.le]
    have h := (inv_lt_inv₀ (Real.rpow_pos_of_pos hμ_pos _) (by norm_num : (0 : ℝ) < 4)).2 hμ_sqrt_gt
    linarith
  have h1_sub_pos : 0 < 1 - cθ ^ 2 := by linarith
  let sθ : ℝ := Real.sqrt (1 - cθ ^ 2)
  have hsθ_pos : 0 < sθ := Real.sqrt_pos.2 h1_sub_pos
  have hsθ_sq : sθ ^ 2 = 1 - cθ ^ 2 := Real.sq_sqrt h1_sub_pos.le
  have hcs_sq : cθ ^ 2 + sθ ^ 2 = 1 := by linarith
  let R : Mat2ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (cθ : ℂ)
    | 0, 1 => (-sθ : ℂ)
    | 1, 0 => (sθ : ℂ)
    | 1, 1 => (cθ : ℂ)
  have hR_unit : R ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hcsC : (cθ : ℂ) * (cθ : ℂ) + (sθ : ℂ) * (sθ : ℂ) = 1 := by
      exact_mod_cast (by linarith [sq cθ, sq sθ] : cθ * cθ + sθ * sθ = 1)
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using hcsC
    · simp [R, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [R, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two, add_comm] using hcsC
  let Ru : unitaryGroup (Fin 2) ℂ := ⟨R, hR_unit⟩
  let D : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), (μ⁻¹ : ℂ)]
  let A : Mat2ℂ := (Ru : Mat2ℂ) * D
  let B : ℤ → Mat2ℂ := fun _ ↦ A
  have hs1D : sigma1 D = 1 := by
    simpa [D] using sigma1_diagonal_of_ge hμ_inv_pos.le hμ_inv_lt.le
  have hs2D : sigma2 D = μ⁻¹ := by
    simpa [D] using sigma2_diagonal_of_ge hμ_inv_pos.le hμ_inv_lt.le
  have hs1A : sigma1 A = 1 := by rw [sigma1_unitary_mul, hs1D]
  have hs2A : sigma2 A = μ⁻¹ := by rw [sigma2_unitary_mul, hs2D]
  have hnormA : ‖A‖ = 1 := by rw [← sigma1_def, hs1A]
  have hAA_ge : cθ ≤ sigma1 (A * A) := by
    have hprod : sigma1 (A * A) = sigma1 (D * (Ru : Mat2ℂ) * D) := by
      calc sigma1 (A * A)
          = sigma1 ((Ru : Mat2ℂ) * (D * (Ru : Mat2ℂ) * D)) := by simp only [A, Matrix.mul_assoc]
        _ = sigma1 (D * (Ru : Mat2ℂ) * D) := sigma1_unitary_mul Ru _
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hcoord : ((D * (Ru : Mat2ℂ) * D).toEuclideanLin e₀) 0 = (cθ : ℂ) := by
      simp [e₀, D, Ru, R, toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle1 : cθ ≤ ‖(D * (Ru : Mat2ℂ) * D).toEuclideanLin e₀‖ := by
      calc cθ = ‖(cθ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hcθ_pos.le]
        _ = ‖((D * (Ru : Mat2ℂ) * D).toEuclideanLin e₀) 0‖ := by rw [hcoord]
        _ ≤ ‖(D * (Ru : Mat2ℂ) * D).toEuclideanLin e₀‖ := PiLp.norm_apply_le _ 0
    have hle2 := norm_toEuclideanLin_le_sigma1 (D * (Ru : Mat2ℂ) * D) e₀
    rw [he₀, mul_one, ← hprod] at hle2
    exact hle1.trans hle2
  have hAA_ne : A * A ≠ 0 := sigma1_pos_iff.1 (lt_of_lt_of_le hcθ_pos hAA_ge)
  have hAA_ratio : sigma1 A * sigma1 A / sigma1 (A * A) ≤ μ ^ ((1 : ℝ) / 4) := by
    rw [hs1A, mul_one, one_div]
    have hinv := (inv_le_inv₀ (lt_of_lt_of_le hcθ_pos hAA_ge) hcθ_pos).2 hAA_ge
    have hcθ_inv : cθ⁻¹ = μ ^ ((1 : ℝ) / 4) := by
      simp only [cθ, show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hμ_pos.le, inv_inv]
    rwa [hcθ_inv] at hinv
  -- Explicit diagonalization of A over ℝ lifted to ℂ
  let Δ : ℝ := ((1 + μ⁻¹) * cθ) ^ 2 - 4 * μ⁻¹
  have h4inv_lt : 4 * μ⁻¹ < cθ ^ 2 := by
    have heq : μ ^ ((1 : ℝ) / 2) * μ⁻¹ = cθ ^ 2 := by
      rw [hcθ_sq, ← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos]; norm_num
    rw [← heq]
    exact mul_lt_mul_of_pos_right hμ_sqrt_gt hμ_inv_pos
  have hΔ_pos : 0 < Δ := by
    have hge : cθ ^ 2 ≤ ((1 + μ⁻¹) * cθ) ^ 2 := by
      have h1 : cθ ≤ (1 + μ⁻¹) * cθ := by nlinarith
      exact pow_le_pow_left₀ hcθ_pos.le h1 2
    linarith
  let lam₁ : ℝ := ((1 + μ⁻¹) * cθ + Real.sqrt Δ) / 2
  let lam₂ : ℝ := ((1 + μ⁻¹) * cθ - Real.sqrt Δ) / 2
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔ_pos
  have hlam_sum : lam₁ + lam₂ = (1 + μ⁻¹) * cθ := by simp only [lam₁, lam₂]; ring
  have hlam_prod : lam₁ * lam₂ = μ⁻¹ := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have h1 : lam₁ * lam₂ = (((1 + μ⁻¹) * cθ) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by
      simp only [lam₁, lam₂]; ring
    rw [h1, hsq]
    simp only [Δ]; ring
  have hlam_lt : lam₂ < lam₁ := by simp only [lam₁, lam₂]; linarith
  have hlam₂_pos : 0 < lam₂ := by
    have hsum_pos : 0 < lam₁ + lam₂ := by rw [hlam_sum]; positivity
    by_contra hle
    push Not at hle
    have hnonpos : lam₁ * lam₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith
  have hlam₁_pos : 0 < lam₁ := lt_trans hlam₂_pos hlam_lt
  have hlam₁_lt_cθ : lam₁ < cθ := by
    have hdiff_pos : 0 < (1 - μ⁻¹) * cθ := mul_pos (by linarith) hcθ_pos
    have hsq_lt : Δ < ((1 - μ⁻¹) * cθ) ^ 2 := by
      have hrew : ((1 - μ⁻¹) * cθ) ^ 2 - Δ = 4 * μ⁻¹ * (1 - cθ ^ 2) := by
        simp only [Δ]; ring
      have hprod_pos : 0 < 4 * μ⁻¹ * (1 - cθ ^ 2) := by positivity
      linarith
    have hsqrt_lt : Real.sqrt Δ < (1 - μ⁻¹) * cθ := by
      have h1 := Real.sqrt_lt_sqrt hΔ_pos.le hsq_lt
      rwa [Real.sqrt_sq hdiff_pos.le] at h1
    simp only [lam₁]
    linarith
  have hchar₁ : lam₁ ^ 2 - (1 + μ⁻¹) * cθ * lam₁ + μ⁻¹ = 0 := by
    rw [← hlam_sum, ← hlam_prod]; ring
  have hchar₂ : lam₂ ^ 2 - (1 + μ⁻¹) * cθ * lam₂ + μ⁻¹ = 0 := by
    rw [← hlam_sum, ← hlam_prod]; ring
  let P : Mat2ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ((lam₁ - μ⁻¹ * cθ : ℝ) : ℂ)
    | 0, 1 => ((lam₂ - μ⁻¹ * cθ : ℝ) : ℂ)
    | 1, 0 => (sθ : ℂ)
    | 1, 1 => (sθ : ℂ)
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hdet_eq : P 0 0 * P 1 1 - P 0 1 * P 1 0 = (((lam₁ - lam₂) * sθ : ℝ) : ℂ) := by
      simp only [P, Matrix.of_apply]
      push_cast; ring
    rw [hdet_eq]
    exact Complex.ofReal_ne_zero.2 (mul_pos (by linarith) hsθ_pos).ne'
  have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP_det)
  let Λ : Mat2ℂ := Matrix.diagonal ![(lam₁ : ℂ), (lam₂ : ℂ)]
  have hAP : A * P = P * Λ := by
    have hA00 : A 0 0 = (cθ : ℂ) := by
      simp [A, Ru, R, D, Matrix.mul_apply, Fin.sum_univ_two]
    have hA01 : A 0 1 = -(sθ : ℂ) * (μ⁻¹ : ℂ) := by
      simp [A, Ru, R, D, Matrix.mul_apply, Fin.sum_univ_two]
    have hA10 : A 1 0 = (sθ : ℂ) := by
      simp [A, Ru, R, D, Matrix.mul_apply, Fin.sum_univ_two]
    have hA11 : A 1 1 = (cθ : ℂ) * (μ⁻¹ : ℂ) := by
      simp [A, Ru, R, D, Matrix.mul_apply, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, P, Λ, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, mul_zero, add_zero, ↓reduceIte,
        Fin.zero_eta, one_ne_zero]
      have hreal : cθ * (lam₁ - μ⁻¹ * cθ) + -sθ * μ⁻¹ * sθ = (lam₁ - μ⁻¹ * cθ) * lam₁ := by
        linear_combination -hchar₁ - μ⁻¹ * hcs_sq
      exact_mod_cast hreal
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hA00, hA01, P, Λ,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, ↓reduceIte, zero_ne_one]
      have hreal : cθ * (lam₂ - μ⁻¹ * cθ) + -sθ * μ⁻¹ * sθ = (lam₂ - μ⁻¹ * cθ) * lam₂ := by
        linear_combination -hchar₂ - μ⁻¹ * hcs_sq
      exact_mod_cast hreal
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hA10, hA11, P, Λ,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, mul_zero,
        add_zero, ↓reduceIte, one_ne_zero]
      exact_mod_cast (by ring : sθ * (lam₁ - μ⁻¹ * cθ) + cθ * μ⁻¹ * sθ = sθ * lam₁)
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA11, P, Λ, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_add, ↓reduceIte, Fin.mk_one, zero_ne_one]
      exact_mod_cast (by ring : sθ * (lam₂ - μ⁻¹ * cθ) + cθ * μ⁻¹ * sθ = sθ * lam₂)
  let K : ℝ := sigma1 P * sigma1 P⁻¹
  have hP_ne : P ≠ 0 := fun h0 ↦ hP_det (by simp [h0])
  have hPinv_ne : P⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mul_zero] at hP_inv
    exact zero_ne_one hP_inv
  have hK_pos : 0 < K := mul_pos (sigma1_pos_iff.2 hP_ne) (sigma1_pos_iff.2 hPinv_ne)
  have hAn_bound (n : ℕ) : sigma1 (A ^ n) ≤ K * lam₁ ^ n := by
    have hconj : A ^ n = P * Λ ^ n * P⁻¹ := by
      calc A ^ n = A ^ n * (P * P⁻¹) := by rw [hP_inv, Matrix.mul_one]
        _ = (A ^ n * P) * P⁻¹ := by rw [Matrix.mul_assoc]
        _ = (P * Λ ^ n) * P⁻¹ := by rw [pow_mul_of_mul_eq hAP n]
    have hs1Λ : sigma1 (Λ ^ n) = lam₁ ^ n := by
      have hpow : Λ ^ n = Matrix.diagonal ![((lam₁ ^ n : ℝ) : ℂ), ((lam₂ ^ n : ℝ) : ℂ)] := by
        rw [diagonal_fin2_pow]
        congr 1; ext i; fin_cases i <;> simp
      rw [hpow]
      exact sigma1_diagonal_of_ge (pow_nonneg hlam₂_pos.le n)
        (pow_le_pow_left₀ hlam₂_pos.le hlam_lt.le n)
    calc sigma1 (A ^ n)
        = sigma1 (P * Λ ^ n * P⁻¹) := by rw [hconj]
      _ ≤ sigma1 (P * Λ ^ n) * sigma1 P⁻¹ := sigma1_mul_le _ _
      _ ≤ (sigma1 P * sigma1 (Λ ^ n)) * sigma1 P⁻¹ :=
          mul_le_mul_of_nonneg_right (sigma1_mul_le _ _) (sigma1_nonneg _)
      _ = K * lam₁ ^ n := by rw [hs1Λ]; ring
  have hdetA : ‖A.det‖ = μ⁻¹ := by
    rw [← sigma1_mul_sigma2 A, hs1A, hs2A, one_mul]
  refine ⟨B, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ⟨hAA_ne, hAA_ratio⟩, fun C ↦ ?_⟩
  · change (1 / 2 : ℝ) < ‖A‖ ∧ ‖A‖ < 2
    rw [hnormA]; norm_num
  · change sigma2 A / sigma1 A ≤ μ⁻¹
    rw [hs1A, hs2A, div_one]
  · let r : ℝ := μ ^ (-(1 : ℝ) / 2) / lam₁ ^ 2
    have hr_gt_one : 1 < r := by
      rw [one_lt_div (sq_pos_of_pos hlam₁_pos), ← hcθ_sq]
      exact pow_lt_pow_left₀ hlam₁_lt_cθ hlam₁_pos.le (by norm_num)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * K ^ 2 * μ ^ (-(1 : ℝ) / 2)) hr_gt_one
    let n : ℕ := m + 2
    refine ⟨n, by omega, ?_⟩
    have hr_n : C * K ^ 2 * μ ^ (-(1 : ℝ) / 2) < r ^ n :=
      lt_of_lt_of_le hm (pow_le_pow_right₀ hr_gt_one.le (by omega))
    have hseq : seqProd B n 0 = A ^ n := seqProd_const A n 0
    rw [hseq]
    have hdetAn : ‖(A ^ n).det‖ = (μ⁻¹) ^ n := by
      rw [Matrix.det_pow, norm_pow, hdetA]
    have hAn_pos : 0 < sigma1 (A ^ n) := by
      apply sigma1_pos_iff.2
      intro h0
      have hzero : ‖(A ^ n).det‖ = 0 := by rw [h0, Matrix.det_zero, norm_zero]
      rw [hdetAn] at hzero
      exact (pow_pos hμ_inv_pos n).ne' hzero
    have hratio_ge : (μ⁻¹) ^ n / (K * lam₁ ^ n) ^ 2 ≤ sigma2 (A ^ n) / sigma1 (A ^ n) := by
      have hrew : sigma2 (A ^ n) / sigma1 (A ^ n) = (μ⁻¹) ^ n / (sigma1 (A ^ n)) ^ 2 := by
        rw [sigma2_def, ← sigma1_def, hdetAn, div_div, sq]
      rw [hrew]
      exact div_le_div_of_nonneg_left (pow_nonneg hμ_inv_pos.le n)
        (sq_pos_of_pos hAn_pos) (pow_le_pow_left₀ hAn_pos.le (hAn_bound n) 2)
    have hmul_pow : (μ⁻¹) ^ n = (μ ^ (-(1 : ℝ) / 2)) ^ n * (μ ^ (-(1 : ℝ) / 2)) ^ n := by
      rw [← mul_pow, ← Real.rpow_add hμ_pos, show (-(1 : ℝ) / 2) + (-(1 : ℝ) / 2) = -1 by ring,
        Real.rpow_neg_one]
    have hexp_n1 : μ ^ (-((n + 1 : ℝ) / 2)) = μ ^ (-(1 : ℝ) / 2) * (μ ^ (-(1 : ℝ) / 2)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le, ← Real.rpow_add hμ_pos]
      congr 1; ring
    have hrhs_eq : (μ⁻¹) ^ n / (K * lam₁ ^ n) ^ 2 =
        (r ^ n / (K ^ 2 * μ ^ (-(1 : ℝ) / 2))) * μ ^ (-((n + 1 : ℝ) / 2)) := by
      rw [hmul_pow, hexp_n1]
      have hrn : r ^ n = (μ ^ (-(1 : ℝ) / 2)) ^ n / (lam₁ ^ n) ^ 2 := by
        simp only [r, div_pow, ← pow_mul, mul_comm 2 n]
      rw [hrn]
      have hK_ne : K ≠ 0 := hK_pos.ne'
      have hlam_ne : lam₁ ^ n ≠ 0 := (pow_pos hlam₁_pos n).ne'
      have hμh_ne : μ ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hμ_pos _).ne'
      field_simp [hK_ne, hlam_ne, hμh_ne]
    have hC_lt : C < r ^ n / (K ^ 2 * μ ^ (-(1 : ℝ) / 2)) := by
      rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos hK_pos) (Real.rpow_pos_of_pos hμ_pos _))]
      linarith
    have hstrict : C * μ ^ (-((n + 1 : ℝ) / 2)) < (μ⁻¹) ^ n / (K * lam₁ ^ n) ^ 2 := by
      rw [hrhs_eq]
      exact mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hμ_pos _)
    exact lt_of_lt_of_le hstrict hratio_ge

end Erratum4

/-! ### 3. Core results for Theorem `\label{t:APSingular}`: `(SVG)` + `(FI)` and `\eqref{eq:AP}` -/

section AvalanchePrincipleCore

private theorem abs_log_sub_log_le {a b : ℝ} (hb : 0 < b) (hab : |a - b| ≤ b / 2) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| / b := by
  have ha_ge : b / 2 ≤ a := by linarith [(abs_le.1 hab).1]
  have ha_pos : 0 < a := by linarith
  have hdiff : Real.log a - Real.log b = Real.log (a / b) :=
    (Real.log_div ha_pos.ne' hb.ne').symm
  rw [hdiff, abs_le]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← inv_div, Real.log_inv]
    rw [hinv] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
    have h3 : (b - a) / a ≤ |a - b| / a :=
      div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) ha_pos.le
    have h4 : |a - b| / a ≤ |a - b| / (b / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ha_ge
    have h5 : |a - b| / (b / 2) = 2 * |a - b| / b := by field_simp [hb.ne']
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb)
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    have h3 : (a - b) / b ≤ |a - b| / b :=
      div_le_div_of_nonneg_right (le_abs_self _) hb.le
    have h4 : |a - b| / b ≤ 2 * |a - b| / b := by
      have hnn : 0 ≤ |a - b| / b := div_nonneg (abs_nonneg _) hb.le
      rw [mul_div_assoc]
      linarith
    linarith

private theorem log_sigma1_seqProd_expand {B : ℤ → Mat2ℂ}
    (hne : ∀ (k : ℕ) (j : ℤ), 1 ≤ k → seqProd B k j ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    Real.log (sigma1 (seqProd B n j)) =
      ∑ k ∈ Finset.range n, Real.log (sigma1 (B (j + k))) +
        ∑ k ∈ Finset.Ico 1 n,
          Real.log (sigma1 (B (j + k) * seqProd B k j) /
            (sigma1 (B (j + k)) * sigma1 (seqProd B k j))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hBk : 0 < sigma1 (B (j + ((m + 1 : ℕ) : ℤ))) :=
      sigma1_pos_iff.2 (by simpa only [seqProd_one] using hne 1 (j + ((m + 1 : ℕ) : ℤ)) le_rfl)
    have hBn : 0 < sigma1 (seqProd B (m + 1) j) :=
      sigma1_pos_iff.2 (hne (m + 1) j (by omega))
    have hBsucc : 0 < sigma1 (B (j + ((m + 1 : ℕ) : ℤ)) * seqProd B (m + 1) j) := by
      rw [← seqProd_succ]
      exact sigma1_pos_iff.2 (hne (m + 2) j (by omega))
    have hstep :
        Real.log (sigma1 (B (j + ((m + 1 : ℕ) : ℤ)) * seqProd B (m + 1) j) /
            (sigma1 (B (j + ((m + 1 : ℕ) : ℤ))) * sigma1 (seqProd B (m + 1) j))) =
          Real.log (sigma1 (seqProd B (m + 1 + 1) j)) -
            Real.log (sigma1 (B (j + ((m + 1 : ℕ) : ℤ)))) -
              Real.log (sigma1 (seqProd B (m + 1) j)) := by
      rw [Real.log_div hBsucc.ne' (mul_pos hBk hBn).ne', Real.log_mul hBk.ne' hBn.ne',
        ← seqProd_succ]
      ring
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), hstep]
    linarith [ih]

/-- First half of Theorem `\label{t:APSingular}` (`\eqref{eq:svg1}`–`\eqref{eq:fi2}`, L1205–1235):
a uniformly bounded sequence with uniform lower norm bound satisfying `\eqref{condition-AP3}` and
`\eqref{condition-AP4}` for $\mu \ge 2^{24}$ satisfies `IsBoundedSeq B ∧ HasSVGAndFI B`. -/
theorem avalanche_principle_svg_fi {B : ℤ → Mat2ℂ} {c_min M μ : ℝ} (hc : 0 < c_min)
    (hB : ∀ j : ℤ, c_min < ‖B j‖ ∧ ‖B j‖ < M) (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4)) :
    IsBoundedSeq B ∧ HasSVGAndFI B := by
  have hM_pos : 0 < M := lt_trans (lt_trans hc (hB 0).1) (hB 0).2
  have hB_ne : ∀ j : ℤ, B j ≠ 0 := fun j ↦ norm_pos_iff.1 (lt_trans hc (hB j).1)
  have hμ_gt_one : 1 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  have hμ_pos : 0 < μ := by linarith
  let t : ℝ := μ ^ ((1 : ℝ) / 4)
  have ht64 : 64 ≤ t := sixty_four_le_rpow_quarter hμ
  have ht_gt_one : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  have ht_inv : t⁻¹ = μ ^ (-(1 : ℝ) / 4) := rpow_quarter_zpow_neg_one hμ_pos
  have ht_neg4 : t ^ (-4 : ℤ) = μ⁻¹ := rpow_quarter_zpow_neg_four hμ_pos
  have hμc : 16 / (1 / 2 : ℝ) ≤ μ ^ ((3 : ℝ) / 4) := thirty_two_le_rpow_three_quarters hμ
  have hcore := avalanche_induction_core hμ hB_ne hgap hpair
  have hne_all : ∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0 := fun n j ↦ (hcore n j).1
  have hgap_k (n : ℕ) (hn : 1 ≤ n) (j : ℤ) :
      sigma2 (seqProd B n j) / sigma1 (seqProd B n j) ≤ t ^ (-((n + 3 : ℕ) : ℤ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 1 + 3 = m + 4 by omega]
    exact (hcore m j).2.2.1
  have hgap_inv (n : ℕ) (hn : 1 ≤ n) (j : ℤ) :
      sigma2 (seqProd B n j) / sigma1 (seqProd B n j) ≤ μ⁻¹ := by
    have h1 := hgap_k n hn j
    have hexp : (-((n + 3 : ℕ) : ℤ)) ≤ (-4 : ℤ) := by omega
    exact h1.trans ((zpow_le_zpow_right₀ ht_gt_one.le hexp).trans_eq ht_neg4)
  have hfi_bounds (n : ℕ) (j : ℤ) (hn : 1 ≤ n) :
      sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ 8 * t / c_min ∧
      sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ 8 * t / c_min := by
    have hBn_ne : seqProd B n j ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hne_all m j
    have hBnj1_ne : seqProd B n (j + 1) ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hne_all m (j + 1)
    have hBsucc_pos : 0 < sigma1 (seqProd B (n + 1) j) := sigma1_pos_iff.2 (hne_all n j)
    constructor
    · -- Forward: B_{n+1}(j) = B(j + n) * B_n(j)
      have hdist : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) <
          cp1Dist (sDir (B (j + (n : ℤ)))) (uDir (seqProd B n j)) := by
        have hs : sDir (B (j + (n : ℤ))) = sSeq B 1 (j + (n : ℤ)) := by simp [sSeq_def]
        have hu : uDir (seqProd B n j) = uSeq B n (j + (n : ℤ)) := by simp [uSeq_def]
        rw [hs, hu]
        exact cp1Dist_s1_uSeq_gt hμ hB_ne hgap hpair hn (j + (n : ℤ))
      have hlow := sigma1_mul_ge_quarter_cp1Dist (by norm_num : (0 : ℝ) < 1 / 2) hμ_gt_one
        hBn_ne (hB_ne (j + (n : ℤ))) (hgap_inv n hn j) (hgap (j + (n : ℤ))) hdist hμc
      rw [← seqProd_succ] at hlow
      have hBj : c_min ≤ sigma1 (B (j + (n : ℤ))) := by
        rw [sigma1_def]; exact (hB (j + (n : ℤ))).1.le
      have hprod_ge : ((1 / 2 : ℝ) * t⁻¹ / 4) * sigma1 (seqProd B n j) * c_min ≤
          sigma1 (seqProd B (n + 1) j) := by
        have hd_ge : (1 / 2 : ℝ) * t⁻¹ / 4 ≤
            cp1Dist (sDir (B (j + (n : ℤ)))) (uDir (seqProd B n j)) / 4 := by
          rw [ht_inv]; linarith
        have h1 : ((1 / 2 : ℝ) * t⁻¹ / 4) * sigma1 (seqProd B n j) ≤
            (cp1Dist (sDir (B (j + (n : ℤ)))) (uDir (seqProd B n j)) / 4) *
              sigma1 (seqProd B n j) :=
          mul_le_mul_of_nonneg_right hd_ge (sigma1_nonneg _)
        have hnn1 : 0 ≤ (cp1Dist (sDir (B (j + (n : ℤ)))) (uDir (seqProd B n j)) / 4) *
            sigma1 (seqProd B n j) :=
          mul_nonneg (div_nonneg (cp1Dist_nonneg _ _) (by norm_num)) (sigma1_nonneg _)
        have h2 := mul_le_mul h1 hBj hc.le hnn1
        exact h2.trans hlow
      rw [div_le_iff₀ hBsucc_pos]
      have heq : 8 * t / c_min * (((1 / 2 : ℝ) * t⁻¹ / 4) * sigma1 (seqProd B n j) * c_min) =
          sigma1 (seqProd B n j) := by
        field_simp [hc.ne', ht_pos.ne']
        ring
      calc sigma1 (seqProd B n j)
          = 8 * t / c_min * (((1 / 2 : ℝ) * t⁻¹ / 4) * sigma1 (seqProd B n j) * c_min) :=
            heq.symm
        _ ≤ 8 * t / c_min * sigma1 (seqProd B (n + 1) j) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    · -- Backward: B_{n+1}(j) = B_n(j + 1) * B(j)
      have hdist : (1 / 2 : ℝ) * μ ^ (-(1 : ℝ) / 4) <
          cp1Dist (sDir (seqProd B n (j + 1))) (uDir (B j)) := by
        have hs : sDir (seqProd B n (j + 1)) = sSeq B n (j + 1) := by simp [sSeq_def]
        have hu : uDir (B j) = uSeq B 1 (j + 1) := by simp [uSeq_def]
        rw [hs, hu]
        exact cp1Dist_sSeq_u1_gt hμ hB_ne hgap hpair hn (j + 1)
      have hlow := sigma1_mul_ge_quarter_cp1Dist (by norm_num : (0 : ℝ) < 1 / 2) hμ_gt_one
        (hB_ne j) hBnj1_ne (hgap j) (hgap_inv n hn (j + 1)) hdist hμc
      rw [← seqProd_succ_right] at hlow
      have hBj : c_min ≤ sigma1 (B j) := by rw [sigma1_def]; exact (hB j).1.le
      have hprod_ge : ((1 / 2 : ℝ) * t⁻¹ / 4) * c_min * sigma1 (seqProd B n (j + 1)) ≤
          sigma1 (seqProd B (n + 1) j) := by
        have hd_ge : (1 / 2 : ℝ) * t⁻¹ / 4 ≤
            cp1Dist (sDir (seqProd B n (j + 1))) (uDir (B j)) / 4 := by
          rw [ht_inv]; linarith
        have hnn1 : 0 ≤ cp1Dist (sDir (seqProd B n (j + 1))) (uDir (B j)) / 4 :=
          div_nonneg (cp1Dist_nonneg _ _) (by norm_num)
        have h1 : ((1 / 2 : ℝ) * t⁻¹ / 4) * c_min ≤
            (cp1Dist (sDir (seqProd B n (j + 1))) (uDir (B j)) / 4) * sigma1 (B j) :=
          mul_le_mul hd_ge hBj hc.le hnn1
        have h2 := mul_le_mul_of_nonneg_right h1 (sigma1_nonneg (seqProd B n (j + 1)))
        exact h2.trans hlow
      rw [div_le_iff₀ hBsucc_pos]
      have heq : 8 * t / c_min * (((1 / 2 : ℝ) * t⁻¹ / 4) * c_min * sigma1 (seqProd B n (j + 1))) =
          sigma1 (seqProd B n (j + 1)) := by
        field_simp [hc.ne', ht_pos.ne']
        ring
      calc sigma1 (seqProd B n (j + 1))
          = 8 * t / c_min * (((1 / 2 : ℝ) * t⁻¹ / 4) * c_min * sigma1 (seqProd B n (j + 1))) :=
            heq.symm
        _ ≤ 8 * t / c_min * sigma1 (seqProd B (n + 1) j) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  have hstrong : HasStrongFI B := by
    rw [hasStrongFI_def]
    exact ⟨8 * t / c_min, by positivity, hne_all, hfi_bounds⟩
  obtain ⟨C₁, hfi⟩ := hstrong.hasFIWith ht_gt_one
  have hsvg : HasSVGWith B (2 * c_min⁻¹) t := by
    rw [hasSVGWith_def]
    refine ⟨by positivity, ht_gt_one, hne_all, fun n ↦ ⟨c_min⁻¹ * t ^ (-(n : ℤ)), ?_, fun j ↦ ?_⟩⟩
    · have hpos : 0 < c_min⁻¹ * t ^ (-(n : ℤ)) :=
        mul_pos (inv_pos.2 hc) (zpow_pos ht_pos _)
      linarith
    · cases n with
      | zero =>
        simp only [zero_add, seqProd_zero, sigma2_one, seqProd_one, Nat.cast_zero, neg_zero,
          zpow_zero, mul_one, max_self]
        have hBj : c_min < sigma1 (B j) := by rw [sigma1_def]; exact (hB j).1
        rw [one_div]
        exact (inv_le_inv₀ (lt_trans hc hBj) hc).2 hBj.le
      | succ m =>
        have hfactor : t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * (8 * t / c_min) ≤
            c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ)) := by
          have hrew : t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * (8 * t / c_min) =
              (8 * t ^ (-2 : ℤ)) * (c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ))) := by
            have hexp : t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * t =
                t ^ (-2 : ℤ) * t ^ (-((m + 1 : ℕ) : ℤ)) := by
              calc t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * t
                  = t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * t ^ (1 : ℤ) := by rw [zpow_one]
                _ = t ^ ((-(((m + 1) + 3 : ℕ) : ℤ)) + 1) := (zpow_add₀ ht_pos.ne' _ _).symm
                _ = t ^ ((-2 : ℤ) + (-((m + 1 : ℕ) : ℤ))) := by congr 1; push_cast; ring
                _ = t ^ (-2 : ℤ) * t ^ (-((m + 1 : ℕ) : ℤ)) := zpow_add₀ ht_pos.ne' _ _
            calc t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * (8 * t / c_min)
                = (8 * c_min⁻¹) * (t ^ (-(((m + 1) + 3 : ℕ) : ℤ)) * t) := by ring
              _ = (8 * c_min⁻¹) * (t ^ (-2 : ℤ) * t ^ (-((m + 1 : ℕ) : ℤ))) := by rw [hexp]
              _ = (8 * t ^ (-2 : ℤ)) * (c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ))) := by ring
          rw [hrew]
          have h8 : 8 * t ^ (-2 : ℤ) ≤ 1 := by
            rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
              ← div_eq_mul_inv]
            exact (div_le_one (sq_pos_of_pos ht_pos)).2 (by nlinarith)
          calc (8 * t ^ (-2 : ℤ)) * (c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ)))
              ≤ 1 * (c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ))) :=
                mul_le_mul_of_nonneg_right h8 (by positivity)
            _ = c_min⁻¹ * t ^ (-((m + 1 : ℕ) : ℤ)) := one_mul _
        have hfi_m := hfi_bounds (m + 1) j (by omega)
        refine max_le ?_ ?_
        · have hs1_pos : 0 < sigma1 (seqProd B (m + 1) j) := sigma1_pos_iff.2 (hne_all m j)
          have hrew : sigma2 (seqProd B (m + 1) j) / sigma1 (seqProd B (m + 2) j) =
              (sigma2 (seqProd B (m + 1) j) / sigma1 (seqProd B (m + 1) j)) *
                (sigma1 (seqProd B (m + 1) j) / sigma1 (seqProd B (m + 2) j)) := by
            field_simp [hs1_pos.ne']
          rw [hrew]
          exact (mul_le_mul (hgap_k (m + 1) (by omega) j) hfi_m.1
            (div_nonneg (sigma1_nonneg _) (sigma1_nonneg _))
            (zpow_nonneg ht_pos.le _)).trans hfactor
        · have hs1_pos : 0 < sigma1 (seqProd B (m + 1) (j + 1)) :=
            sigma1_pos_iff.2 (hne_all m (j + 1))
          have hrew : sigma2 (seqProd B (m + 1) (j + 1)) / sigma1 (seqProd B (m + 2) j) =
              (sigma2 (seqProd B (m + 1) (j + 1)) / sigma1 (seqProd B (m + 1) (j + 1))) *
                (sigma1 (seqProd B (m + 1) (j + 1)) / sigma1 (seqProd B (m + 2) j)) := by
            field_simp [hs1_pos.ne']
          rw [hrew]
          exact (mul_le_mul (hgap_k (m + 1) (by omega) (j + 1)) hfi_m.2
            (div_nonneg (sigma1_nonneg _) (sigma1_nonneg _))
            (zpow_nonneg ht_pos.le _)).trans hfactor
  rw [isBoundedSeq_def, hasSVGAndFI_def]
  exact ⟨⟨M, hM_pos, fun j ↦ (hB j).2⟩, max C₁ (2 * c_min⁻¹), t, 1 / 2,
    hsvg.mono_C (le_max_right _ _), hfi.mono_C (le_max_left _ _)⟩

/-- Second half of Theorem `\label{t:APSingular}` (quantitative Avalanche Principle log-norm
expansion `\eqref{eq:AP}`, L218 and proof L1238–1298): for $\mu \ge 2^{24}$ and any sequence
$B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$ of nonzero matrices satisfying
`\eqref{condition-AP3}` and `\eqref{condition-AP4}`, every $n \ge 3$ and $j \in \mathbb{Z}$ satisfy
$$\left\lvert \log \|B_n(j)\| + \sum_{k = 1}^{n - 2} \log \|B(j + k)\| -
  \sum_{k = 0}^{n - 2} \log \|B(j + k + 1) B(j + k)\| \right\rvert \le 48 n \mu^{-1/2}.$$ -/
theorem avalanche_principle_log_bound {B : ℤ → Mat2ℂ} {μ : ℝ} (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hB_ne : ∀ j : ℤ, B j ≠ 0)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4))
    {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    |Real.log ‖seqProd B n j‖ + ∑ k ∈ Finset.Ico 1 (n - 1), Real.log ‖B (j + k)‖ -
        ∑ k ∈ Finset.range (n - 1), Real.log ‖B (j + k + 1) * B (j + k)‖| ≤
      48 * (n : ℝ) * μ ^ (-(1 : ℝ) / 2) := by
  have hμ_pos : 0 < μ := by linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 24 by norm_num]
  let t : ℝ := μ ^ ((1 : ℝ) / 4)
  have ht64 : 64 ≤ t := sixty_four_le_rpow_quarter hμ
  have ht_pos : 0 < t := by linarith
  have ht_gt_one : 1 < t := by linarith
  have ht_inv : t⁻¹ = μ ^ (-(1 : ℝ) / 4) := rpow_quarter_zpow_neg_one hμ_pos
  have ht_neg2 : t ^ (-2 : ℤ) = μ ^ (-(1 : ℝ) / 2) := rpow_quarter_zpow_neg_two hμ_pos
  have ht_neg3 : t ^ (-3 : ℤ) = μ ^ (-(3 : ℝ) / 4) := rpow_quarter_zpow_neg_three hμ_pos
  have ht_neg4 : t ^ (-4 : ℤ) = μ⁻¹ := rpow_quarter_zpow_neg_four hμ_pos
  have hcore := avalanche_induction_core hμ hB_ne hgap hpair
  have hne_all : ∀ (k : ℕ) (p : ℤ), 1 ≤ k → seqProd B k p ≠ 0 := by
    intro k p hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (hcore m p).1
  have hnd_all : ∀ (k : ℕ) (p : ℤ), 1 ≤ k → ¬ IsDegenerate (seqProd B k p) := by
    intro k p hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (hcore m p).2.1
  have hgap_all : ∀ (k : ℕ) (p : ℤ), 1 ≤ k →
      sigma2 (seqProd B k p) / sigma1 (seqProd B k p) ≤ μ⁻¹ := by
    intro k p hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hexp : (-((m + 4 : ℕ) : ℤ)) ≤ (-4 : ℤ) := by omega
    exact (hcore m p).2.2.1.trans ((zpow_le_zpow_right₀ ht_gt_one.le hexp).trans_eq ht_neg4)
  let a : ℕ → ℝ := fun k ↦
    sigma1 (B (j + k) * seqProd B k j) / (sigma1 (B (j + k)) * sigma1 (seqProd B k j))
  let b : ℕ → ℝ := fun k ↦
    sigma1 (B (j + k) * B (j + k - 1)) / (sigma1 (B (j + k)) * sigma1 (B (j + k - 1)))
  -- Step 1: exact algebraic cancellation identity
  have hsum_id :
      Real.log ‖seqProd B n j‖ + ∑ k ∈ Finset.Ico 1 (n - 1), Real.log ‖B (j + k)‖ -
          ∑ k ∈ Finset.range (n - 1), Real.log ‖B (j + k + 1) * B (j + k)‖ =
        ∑ k ∈ Finset.Ico 1 n, (Real.log (a k) - Real.log (b k)) := by
    have hexp := log_sigma1_seqProd_expand hne_all (by omega : 1 ≤ n) j
    have hb_sum :
        ∑ k ∈ Finset.Ico 1 n, Real.log (b k) =
          ∑ m ∈ Finset.range (n - 1), Real.log (sigma1 (B (j + m + 1) * B (j + m))) -
            ∑ m ∈ Finset.range (n - 1), Real.log (sigma1 (B (j + ((m + 1 : ℕ) : ℤ)))) -
              ∑ m ∈ Finset.range (n - 1), Real.log (sigma1 (B (j + m))) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hterm (m : ℕ) :
          Real.log (b (1 + m)) =
            Real.log (sigma1 (B (j + m + 1) * B (j + m))) -
              Real.log (sigma1 (B (j + ((m + 1 : ℕ) : ℤ)))) -
                Real.log (sigma1 (B (j + m))) := by
        have hidx1 : j + ((1 + m : ℕ) : ℤ) = j + (m : ℤ) + 1 := by push_cast; ring
        have hidx3 : j + ((m + 1 : ℕ) : ℤ) = j + (m : ℤ) + 1 := by push_cast; ring
        have h1 : 0 < sigma1 (B (j + m + 1)) := sigma1_pos_iff.2 (hB_ne _)
        have h2 : 0 < sigma1 (B (j + m)) := sigma1_pos_iff.2 (hB_ne _)
        have h12 : 0 < sigma1 (B (j + m + 1) * B (j + m)) :=
          sigma1_pos_iff.2 (hpair (j + m)).1
        simp only [b, hidx1, hidx3, add_sub_cancel_right]
        rw [Real.log_div h12.ne' (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne']
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    have hrange_n :
        ∑ k ∈ Finset.range n, Real.log (sigma1 (B (j + k))) =
          ∑ m ∈ Finset.range (n - 1), Real.log (sigma1 (B (j + ((m + 1 : ℕ) : ℤ)))) +
            Real.log (sigma1 (B j)) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_succ']
      simp
    have hrange_nm1 :
        ∑ m ∈ Finset.range (n - 1), Real.log (sigma1 (B (j + m))) =
          Real.log (sigma1 (B j)) +
            ∑ m ∈ Finset.Ico 1 (n - 1), Real.log (sigma1 (B (j + m))) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n - 1)]
      simp
    rw [Finset.sum_sub_distrib]
    simp only [← sigma1_def]
    linarith [hexp, hb_sum, hrange_n, hrange_nm1]
  -- Step 2: per-index log approximation bound for each k ∈ Ico 1 n
  have hterm_le : ∀ k ∈ Finset.Ico 1 n,
      |Real.log (a k) - Real.log (b k)| ≤ 48 * μ ^ (-(1 : ℝ) / 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
    have hE₁_nd : ¬ IsDegenerate (seqProd B k j) := hnd_all k j hk1
    have hE₂_nd : ¬ IsDegenerate (B (j + k)) := by
      simpa only [seqProd_one] using hnd_all 1 (j + k) le_rfl
    have hE₁'_nd : ¬ IsDegenerate (B (j + k - 1)) := by
      simpa only [seqProd_one] using hnd_all 1 (j + k - 1) le_rfl
    have hs1_E₁ : 0 < sigma1 (seqProd B k j) := sigma1_pos_iff.2 (hne_all k j hk1)
    have hs1_E₂ : 0 < sigma1 (B (j + k)) := sigma1_pos_iff.2 (hB_ne _)
    have hs1_E₁' : 0 < sigma1 (B (j + k - 1)) := sigma1_pos_iff.2 (hB_ne _)
    have ha_approx :
        |a k - cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2| ≤ 2 * t ^ (-4 : ℤ) := by
      have habs := abs_sigma1_mul_sub_half_cp1Dist_le hE₁_nd hE₂_nd
      have hden : 0 < sigma1 (B (j + k)) * sigma1 (seqProd B k j) := mul_pos hs1_E₂ hs1_E₁
      have hmax : max (sigma1 (B (j + k)) * sigma2 (seqProd B k j))
          (sigma2 (B (j + k)) * sigma1 (seqProd B k j)) ≤
            t ^ (-4 : ℤ) * (sigma1 (B (j + k)) * sigma1 (seqProd B k j)) := by
        rw [ht_neg4]
        refine max_le ?_ ?_
        · have h1 := (div_le_iff₀ hs1_E₁).1 (hgap_all k j hk1)
          nlinarith
        · have h2 := (div_le_iff₀ hs1_E₂).1 (hgap (j + k))
          nlinarith
      have hrew :
          a k - cp1Dist (sDir (B (j + k))) (uDir (seqProd B k j)) / 2 =
            (sigma1 (B (j + k) * seqProd B k j) -
              (cp1Dist (sDir (B (j + k))) (uDir (seqProd B k j)) / 2) *
                sigma1 (B (j + k)) * sigma1 (seqProd B k j)) /
              (sigma1 (B (j + k)) * sigma1 (seqProd B k j)) := by
        simp only [a]; field_simp [hs1_E₁.ne', hs1_E₂.ne']
      have hs : sDir (B (j + k)) = sSeq B 1 (j + k) := by simp [sSeq_def]
      have hu : uDir (seqProd B k j) = uSeq B k (j + k) := by simp [uSeq_def]
      rw [← hs, ← hu, hrew, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      linarith
    have hb_approx :
        |b k - cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2| ≤ 2 * t ^ (-4 : ℤ) := by
      have habs := abs_sigma1_mul_sub_half_cp1Dist_le hE₁'_nd hE₂_nd
      have hden : 0 < sigma1 (B (j + k)) * sigma1 (B (j + k - 1)) := mul_pos hs1_E₂ hs1_E₁'
      have hmax : max (sigma1 (B (j + k)) * sigma2 (B (j + k - 1)))
          (sigma2 (B (j + k)) * sigma1 (B (j + k - 1))) ≤
            t ^ (-4 : ℤ) * (sigma1 (B (j + k)) * sigma1 (B (j + k - 1))) := by
        rw [ht_neg4]
        refine max_le ?_ ?_
        · have h1 := (div_le_iff₀ hs1_E₁').1 (hgap (j + k - 1))
          nlinarith
        · have h2 := (div_le_iff₀ hs1_E₂).1 (hgap (j + k))
          nlinarith
      have hrew :
          b k - cp1Dist (sDir (B (j + k))) (uDir (B (j + k - 1))) / 2 =
            (sigma1 (B (j + k) * B (j + k - 1)) -
              (cp1Dist (sDir (B (j + k))) (uDir (B (j + k - 1))) / 2) *
                sigma1 (B (j + k)) * sigma1 (B (j + k - 1))) /
              (sigma1 (B (j + k)) * sigma1 (B (j + k - 1))) := by
        simp only [b]; field_simp [hs1_E₁'.ne', hs1_E₂.ne']
      have hs : sDir (B (j + k)) = sSeq B 1 (j + k) := by simp [sSeq_def]
      have hu : uDir (B (j + k - 1)) = uSeq B 1 (j + k) := by simp [uSeq_def]
      rw [← hs, ← hu, hrew, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      linarith
    have hdist_diff :
        |cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 -
            cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2| ≤ 20 * t ^ (-3 : ℤ) := by
      have hrev := abs_cp1Dist_sub_le (uSeq B k (j + k)) (uSeq B 1 (j + k)) (sSeq B 1 (j + k))
      rw [cp1Dist_comm (uSeq B k (j + k)), cp1Dist_comm (uSeq B 1 (j + k))] at hrev
      have htel := cp1Dist_uSeq_u1_le hμ hB_ne hgap hpair hk1 (j + k)
      rw [← ht_neg3] at htel
      have hhalf :
          |cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 -
              cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2| =
            |cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) -
              cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k))| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hhalf]
      linarith
    have hab_diff : |a k - b k| ≤ 24 * t ^ (-3 : ℤ) := by
      have htri : |a k - b k| ≤
          |a k - cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2| +
            |cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 -
              cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2| +
            |b k - cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2| := by
        have h1 := abs_add_le
          (a k - cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2)
          (cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 - b k)
        have h2 := abs_add_le
          (cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 -
            cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2)
          (cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2 - b k)
        rw [abs_sub_comm (cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2) (b k)] at h2
        have hsum1 :
            (a k - cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2) +
              (cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 - b k) = a k - b k := by ring
        have hsum2 :
            (cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 -
              cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2) +
              (cp1Dist (sSeq B 1 (j + k)) (uSeq B 1 (j + k)) / 2 - b k) =
                cp1Dist (sSeq B 1 (j + k)) (uSeq B k (j + k)) / 2 - b k := by ring
        rw [hsum1] at h1
        rw [hsum2] at h2
        linarith
      have h4_le : 4 * t ^ (-4 : ℤ) ≤ 4 * t ^ (-3 : ℤ) :=
        mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ ht_gt_one.le (by omega : (-4 : ℤ) ≤ -3)) (by norm_num)
      linarith
    have hb_ge : t⁻¹ ≤ b k := by
      have hp := hpair (j + k - 1)
      have hadd : j + (k : ℤ) - 1 + 1 = j + (k : ℤ) := sub_add_cancel _ 1
      rw [hadd] at hp
      have hprod_pos : 0 < sigma1 (B (j + k) * B (j + k - 1)) := sigma1_pos_iff.2 hp.1
      have hmul : sigma1 (B (j + k)) * sigma1 (B (j + k - 1)) ≤
          t * sigma1 (B (j + k) * B (j + k - 1)) := (div_le_iff₀ hprod_pos).1 hp.2
      have hden_pos : 0 < sigma1 (B (j + k)) * sigma1 (B (j + k - 1)) := mul_pos hs1_E₂ hs1_E₁'
      rw [le_div_iff₀ hden_pos]
      calc t⁻¹ * (sigma1 (B (j + k)) * sigma1 (B (j + k - 1)))
          ≤ t⁻¹ * (t * sigma1 (B (j + k) * B (j + k - 1))) :=
            mul_le_mul_of_nonneg_left hmul (inv_pos.2 ht_pos).le
        _ = (t⁻¹ * t) * sigma1 (B (j + k) * B (j + k - 1)) := by ring
        _ = sigma1 (B (j + k) * B (j + k - 1)) := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]
    have hb_pos : 0 < b k := lt_of_lt_of_le (inv_pos.2 ht_pos) hb_ge
    have h40 := forty_mul_zpow_neg_three_le_half_inv ht64
    have hab_half : |a k - b k| ≤ b k / 2 := by
      have hnn : 0 ≤ t ^ (-3 : ℤ) := zpow_nonneg ht_pos.le _
      linarith
    have hlog := abs_log_sub_log_le hb_pos hab_half
    have hdiv_le : 2 * |a k - b k| / b k ≤ 2 * (24 * t ^ (-3 : ℤ)) / t⁻¹ :=
      div_le_div₀ (by positivity) (by linarith) (inv_pos.2 ht_pos) hb_ge
    have hsimp : 2 * (24 * t ^ (-3 : ℤ)) / t⁻¹ = 48 * μ ^ (-(1 : ℝ) / 2) := by
      have hexp : t ^ (-3 : ℤ) * t = t ^ (-2 : ℤ) := by
        calc t ^ (-3 : ℤ) * t = t ^ (-3 : ℤ) * t ^ (1 : ℤ) := by rw [zpow_one]
          _ = t ^ ((-3 : ℤ) + 1) := (zpow_add₀ ht_pos.ne' _ _).symm
          _ = t ^ (-2 : ℤ) := by norm_num
      calc 2 * (24 * t ^ (-3 : ℤ)) / t⁻¹
          = 48 * (t ^ (-3 : ℤ) * t) := by rw [div_inv_eq_mul]; ring
        _ = 48 * t ^ (-2 : ℤ) := by rw [hexp]
        _ = 48 * μ ^ (-(1 : ℝ) / 2) := by rw [ht_neg2]
    exact hlog.trans (hdiv_le.trans_eq hsimp)
  -- Step 3: sum over k ∈ Ico 1 n
  rw [hsum_id]
  have hsum_le : |∑ k ∈ Finset.Ico 1 n, (Real.log (a k) - Real.log (b k))| ≤
      ∑ k ∈ Finset.Ico 1 n, (48 * μ ^ (-(1 : ℝ) / 2)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
  have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hconst_nn : 0 ≤ 48 * μ ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hμ_pos.le _)
  calc |∑ k ∈ Finset.Ico 1 n, (Real.log (a k) - Real.log (b k))|
      ≤ ((n - 1 : ℕ) : ℝ) * (48 * μ ^ (-(1 : ℝ) / 2)) := hsum_le
    _ ≤ (n : ℝ) * (48 * μ ^ (-(1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right hcard hconst_nn
    _ = 48 * (n : ℝ) * μ ^ (-(1 : ℝ) / 2) := by ring

end AvalanchePrincipleCore

end Papers.arxiv_2501_15940
