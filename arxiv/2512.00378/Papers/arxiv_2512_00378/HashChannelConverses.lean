module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikit Phadke, "The Information Theory of
   Similarity", arXiv:2512.00378 (v1), https://arxiv.org/abs/2512.00378. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00378.HashChannelCapacity
public import Papers.arxiv_2512_00378.WitnessSpace
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Unconditional Hash-Channel Converses and Theorem 5.2 Finite-Sample Erratum

This module formalizes unconditional information-theoretic lower bounds for Random Encoded
Witness Aggregation (REWA) over the noisy hash channel (`Papers.arxiv_2512_00378.hashChannel`)
parameterized by integer witness-set cardinality $L \in \mathbb{N}$, an end-to-end witness-space
and REWA-code converse connecting `HasOverlapGap` and `IsREWAEncoding` directly to the $m$-bit
hash-channel converses, concrete finite-sample counterexamples for the unadjusted constant-$1$
inequality in Theorem 5.2, and joint standing-hypothesis non-vacuity witnesses, from:
Nikit Phadke, *"The Information Theory of Similarity"*, `arXiv:2512.00378v1`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For the hash-channel model, expected similarity gap, effective KL capacity, and
Pinsker sufficiency bounds, see `Papers.arxiv_2512_00378.HashChannelCapacity`.

## Main declarations

- **Unconditional KL Data-Processing Converses (Section 5.2)**:
  - `Papers.arxiv_2512_00378.hashChannel_test_bit_lower_bound`,
    `Papers.arxiv_2512_00378.hashChannel_test_quadratic_lower_bound`: unconditional KL
    data-processing converses for any measurable $m$-bit hash-channel test with witness-set
    cardinality $L \in \mathbb{N}$, false-negative rate $\le \delta$, and false-positive rate
    $\le \delta / N$, proving
    $(1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta) \le m \cdot C(\Delta / L)$ and the
    corresponding $(L / \Delta)^2$ lower bound.
- **Unconditional $N$-Item Identification, Le Cam, Block-Coding, and End-to-End Converses
  (Sections 5.2 & 8)**:
  - `Papers.arxiv_2512_00378.hashChannelHypothesisMeasure`,
    `Papers.arxiv_2512_00378.hashChannelNullMeasure`,
    `Papers.arxiv_2512_00378.klDiv_hashChannelHypothesisMeasure`: planted-neighbor $N$-item,
    $m$-bit product hypothesis measures $P_i$, null measure $P_0$, and exact KL divergence
    $D_{\mathrm{KL}}(P_i \Vert P_0) = m \cdot D_{\mathrm{KL}}(p_{\mathrm{neighbor}} \Vert p_0)$.
  - `Papers.arxiv_2512_00378.hashChannel_nary_fano_bit_lower_bound`: unconditional $N$-item
    planted-neighbor identification converse over the $m$-bit hash channel proving
    $m \ge C(\Delta / L)^{-1}(\log N - H_b(\delta) - \delta \log(N - 1))$ and the corresponding
    quadratic $(L / \Delta)^2$ lower bound for witness-set cardinality $L \in \mathbb{N}$.
  - `Papers.arxiv_2512_00378.rewa_le_cam_testing_lower_bound`: unconditional Le Cam two-point
    hypothesis-testing converse proving
    $m \ge \frac{p_0}{1 - p_0}\frac{L^2}{\Delta^2}\log\frac{1}{2\delta}$.
  - `Papers.arxiv_2512_00378.rewa_fano_block_coding_converse`: unconditional Fano block-coding
    converse $(1 - \delta)\log_2 N - 1 \le m \cdot C_{\mathrm{info}}(\mathrm{hashChannel}\,p_0)$.
  - `Papers.arxiv_2512_00378.hashChannel_rewa_end_to_end_converse`: end-to-end converse from a
    genuine finite uniform-$L$ witness space `(W : V → Finset Ω)` with `Fintype.card V = N`,
    `HasOverlapGap W q Nk Δ`, zero-overlap non-neighbor `w₀ ∉ Nk`, and `IsREWAEncoding W B α β`,
    deriving the witness-overlap ratio lower bound, REWA expected-similarity gap, and exact $m$-bit
    hash-channel hypothesis-testing and $N$-item identification converses in `(N, L, Δ)`.
- **Theorem 5.2 Finite-Sample Counterexamples and Non-Vacuity Witnesses**:
  - `Papers.arxiv_2512_00378.erratum_thm5_2_constant_one_counterexample`: concrete finite-sample
    counterexamples showing that the unadjusted constant-$1$ inequality
    $m \ge C(\rho)^{-1}(\log N + \log(1 / \delta))$ fails without the $(1 - \delta)$ and binary
    entropy corrections.
  - `Papers.arxiv_2512_00378.exists_hashChannel_converse_nonvacuity`,
    `Papers.arxiv_2512_00378.exists_hashChannel_rewa_end_to_end_converse_nonvacuity`: joint
    standing-hypothesis non-vacuity witnesses instantiating all hypotheses of
    `hashChannel_test_bit_lower_bound`, `hashChannel_nary_fano_bit_lower_bound`, and
    `hashChannel_rewa_end_to_end_converse`.

## Source correspondence

- Section 5, Theorem 5.2 (`\label{thm:capacity}`, lines 341–404 — converse bounds and erratum):
  `hashChannel_test_bit_lower_bound`, `hashChannel_test_quadratic_lower_bound`,
  `hashChannel_rewa_end_to_end_converse`, `erratum_thm5_2_constant_one_counterexample`.
- Section 8, Theorem 8.1 (`\label{thm:optimality}`, lines 507–530) and Corollary 8.2
  (lines 532–544) — hash-channel-restricted unconditional converses:
  `hashChannelHypothesisMeasure`, `hashChannelNullMeasure`, `klDiv_hashChannelHypothesisMeasure`,
  `hashChannel_nary_fano_bit_lower_bound`, `rewa_le_cam_testing_lower_bound`,
  `rewa_fano_block_coding_converse`, `hashChannel_rewa_end_to_end_converse`,
  `exists_hashChannel_converse_nonvacuity`,
  `exists_hashChannel_rewa_end_to_end_converse_nonvacuity`.

## Formalization Notes

- Theorem 5.2 (`main.tex:345`, `arXiv:2512.00378v1`): the unadjusted constant-$1$ inequality
  $m \ge C(\Delta)^{-1}(\log N + \log(1 / \delta))$ omits the $(1 - \delta)$ prefactor and
  $-H_b(\delta)$ entropy term required by KL data processing and fails in finite samples
  (`erratum_thm5_2_constant_one_counterexample`); the sharp unconditional bounds are proved in
  `hashChannel_test_bit_lower_bound`, `hashChannel_test_quadratic_lower_bound`,
  `hashChannel_nary_fano_bit_lower_bound`, and `hashChannel_rewa_end_to_end_converse`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2512_00378

private theorem binaryKL_expr_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, one_mul, one_div, Real.log_inv, zero_add, Left.nonneg_neg_iff]
    exact Real.log_nonpos h1q.le (by linarith)
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · simp only [one_mul, sub_self, zero_mul, add_zero, one_div, Real.log_inv,
        Left.nonneg_neg_iff]
      exact Real.log_nonpos hq0.le hq1.le
    · have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
      have h1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)) hp_pos.le
      have h2 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h1q h1p)) h1p.le
      have hr1 : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      have hr2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by field_simp [h1p.ne']; ring
      have hl1 : Real.log (q / p) = -Real.log (p / q) := by
        rw [← Real.log_inv, inv_div]
      have hl2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
        rw [← Real.log_inv, inv_div]
      rw [hl1, hr1] at h1
      rw [hl2, hr2] at h2
      linarith

private theorem binaryKL_le_binaryKL_of_le {a b a₀ b₀ : unitInterval}
    (hb : (b : ℝ) ≤ (b₀ : ℝ)) (hb₀a₀ : (b₀ : ℝ) ≤ (a₀ : ℝ)) (ha₀a : (a₀ : ℝ) ≤ (a : ℝ))
    (hb₀0 : 0 < (b₀ : ℝ)) (hb₀1 : (b₀ : ℝ) < 1) :
    InformationTheory.binaryKL a₀ b₀ ≤ InformationTheory.binaryKL a b := by
  rcases eq_or_lt_of_le b.2.1 with hb0 | hb_pos
  · have hb_eq : b = 0 := Subtype.ext hb0.symm
    have ha_ne : a ≠ 0 := by
      intro ha0
      have : (a : ℝ) = 0 := congrArg Subtype.val ha0
      linarith
    rw [hb_eq, InformationTheory.binaryKL_zero_right, ite_eq_right_iff.mpr (fun h ↦ (ha_ne h).elim)]
    exact le_top
  · have hb_lt1 : (b : ℝ) < 1 := hb.trans_lt hb₀1
    rw [InformationTheory.binaryKL_of_pos_of_lt_one a₀ hb₀0 hb₀1,
      InformationTheory.binaryKL_of_pos_of_lt_one a hb_pos hb_lt1]
    apply ENNReal.ofReal_le_ofReal
    have h1b₀ : 0 < 1 - (b₀ : ℝ) := sub_pos.mpr hb₀1
    have h1b : 0 < 1 - (b : ℝ) := sub_pos.mpr hb_lt1
    have hstep1 :
        (a₀ : ℝ) * Real.log ((a₀ : ℝ) / (b₀ : ℝ)) +
          (1 - (a₀ : ℝ)) * Real.log ((1 - (a₀ : ℝ)) / (1 - (b₀ : ℝ))) ≤
        (a : ℝ) * Real.log ((a : ℝ) / (b₀ : ℝ)) +
          (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b₀ : ℝ))) := by
      rcases eq_or_lt_of_le a₀.2.2 with ha₀1 | ha₀_lt1
      · have ha1 : (a : ℝ) = 1 := le_antisymm a.2.2 (ha₀1 ▸ ha₀a)
        rw [ha₀1, ha1]
      · have ha₀_pos : 0 < (a₀ : ℝ) := hb₀0.trans_le hb₀a₀
        have ha_pos : 0 < (a : ℝ) := ha₀_pos.trans_le ha₀a
        have h1a₀ : 0 < 1 - (a₀ : ℝ) := sub_pos.mpr ha₀_lt1
        have hkl_nn := binaryKL_expr_nonneg a.2.1 a.2.2 ha₀_pos ha₀_lt1
        have hratio_ge : 1 ≤ ((a₀ : ℝ) * (1 - (b₀ : ℝ))) / ((b₀ : ℝ) * (1 - (a₀ : ℝ))) := by
          rw [one_le_div (mul_pos hb₀0 h1a₀)]
          nlinarith
        have hlog_nn :
            0 ≤ ((a : ℝ) - (a₀ : ℝ)) *
              Real.log (((a₀ : ℝ) * (1 - (b₀ : ℝ))) / ((b₀ : ℝ) * (1 - (a₀ : ℝ)))) :=
          mul_nonneg (sub_nonneg.mpr ha₀a) (Real.log_nonneg hratio_ge)
        have hlog_split :
            Real.log (((a₀ : ℝ) * (1 - (b₀ : ℝ))) / ((b₀ : ℝ) * (1 - (a₀ : ℝ)))) =
              Real.log ((a₀ : ℝ) / (b₀ : ℝ)) - Real.log ((1 - (a₀ : ℝ)) / (1 - (b₀ : ℝ))) := by
          rw [Real.log_div (mul_pos ha₀_pos h1b₀).ne' (mul_pos hb₀0 h1a₀).ne',
            Real.log_mul ha₀_pos.ne' h1b₀.ne', Real.log_mul hb₀0.ne' h1a₀.ne',
            Real.log_div ha₀_pos.ne' hb₀0.ne', Real.log_div h1a₀.ne' h1b₀.ne']
          ring
        have hterm_a :
            (a : ℝ) * Real.log ((a : ℝ) / (b₀ : ℝ)) - (a : ℝ) * Real.log ((a₀ : ℝ) / (b₀ : ℝ)) =
              (a : ℝ) * Real.log ((a : ℝ) / (a₀ : ℝ)) := by
          rw [Real.log_div ha_pos.ne' hb₀0.ne', Real.log_div ha₀_pos.ne' hb₀0.ne',
            Real.log_div ha_pos.ne' ha₀_pos.ne']
          ring
        have hterm_1a :
            (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b₀ : ℝ))) -
              (1 - (a : ℝ)) * Real.log ((1 - (a₀ : ℝ)) / (1 - (b₀ : ℝ))) =
              (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (a₀ : ℝ))) := by
          rcases eq_or_lt_of_le (sub_nonneg.mpr a.2.2) with h1a0 | h1a_pos
          · rw [← h1a0]; simp
          · rw [Real.log_div h1a_pos.ne' h1b₀.ne', Real.log_div h1a₀.ne' h1b₀.ne',
              Real.log_div h1a_pos.ne' h1a₀.ne']
            ring
        rw [hlog_split] at hlog_nn
        linarith
    have hstep2 :
        (a : ℝ) * Real.log ((a : ℝ) / (b₀ : ℝ)) +
          (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b₀ : ℝ))) ≤
        (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) +
          (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b : ℝ))) := by
      have ha_pos : 0 < (a : ℝ) := hb₀0.trans_le (hb₀a₀.trans ha₀a)
      have h1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hb_pos hb₀0)) a.2.1
      have h2 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h1b h1b₀)) (sub_nonneg.mpr a.2.2)
      have hdiff1 :
          (a : ℝ) * Real.log ((a : ℝ) / (b₀ : ℝ)) - (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) =
            (a : ℝ) * Real.log ((b : ℝ) / (b₀ : ℝ)) := by
        rw [Real.log_div ha_pos.ne' hb₀0.ne', Real.log_div ha_pos.ne' hb_pos.ne',
          Real.log_div hb_pos.ne' hb₀0.ne']
        ring
      have hdiff2 :
          (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b₀ : ℝ))) -
            (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b : ℝ))) =
            (1 - (a : ℝ)) * Real.log ((1 - (b : ℝ)) / (1 - (b₀ : ℝ))) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr a.2.2) with h1a0 | h1a_pos
        · rw [← h1a0]; simp
        · rw [Real.log_div h1a_pos.ne' h1b₀.ne', Real.log_div h1a_pos.ne' h1b.ne',
            Real.log_div h1b.ne' h1b₀.ne']
          ring
      have hsum_nonpos :
          (a : ℝ) * ((b : ℝ) / (b₀ : ℝ) - 1) +
            (1 - (a : ℝ)) * ((1 - (b : ℝ)) / (1 - (b₀ : ℝ)) - 1) ≤ 0 := by
        have hEq :
            (a : ℝ) * ((b : ℝ) / (b₀ : ℝ) - 1) +
              (1 - (a : ℝ)) * ((1 - (b : ℝ)) / (1 - (b₀ : ℝ)) - 1) =
              ((b₀ : ℝ) - (b : ℝ)) * ((b₀ : ℝ) - (a : ℝ)) / ((b₀ : ℝ) * (1 - (b₀ : ℝ))) := by
          field_simp [hb₀0.ne', h1b₀.ne']
          ring
        rw [hEq]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr (hb₀a₀.trans ha₀a)))
          (mul_pos hb₀0 h1b₀).le
      linarith
    exact hstep1.trans hstep2

private theorem quadratic_mul_le_of_le_mul_capacity {p₀ : unitInterval} {m L : ℕ} {Δ c : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hc : 0 ≤ c)
    (hbound : c ≤
      (m : ℝ) *
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩) :
    ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) * c ≤ (m : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ρ : unitInterval :=
    ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L), (div_le_one hL_pos).mpr hΔL⟩
  have hC_pos : 0 < effectiveHashCapacity p₀ ρ :=
    effectiveHashCapacity_pos hp₀0 hp₀1 (div_pos hΔ hL_pos)
  have hinv : c / effectiveHashCapacity p₀ ρ ≤ (m : ℝ) := (div_le_iff₀ hC_pos).mpr hbound
  have h1p₀ : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀1
  have hcap_le := effectiveHashCapacity_le_one_sub_div_mul_div_sq hp₀0 hp₀1 hL hΔ.le hΔL
  have hinv_le :
      ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) ≤ 1 / effectiveHashCapacity p₀ ρ := by
    have heq :
        ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) =
          1 / (((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (Δ / (L : ℝ)) ^ 2) := by
      field_simp [hp₀0.ne', h1p₀.ne', hL_pos.ne', hΔ.ne']
    rw [heq]
    exact one_div_le_one_div_of_le hC_pos hcap_le
  calc ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) * c
      ≤ (1 / effectiveHashCapacity p₀ ρ) * c := mul_le_mul_of_nonneg_right hinv_le hc
    _ = c / effectiveHashCapacity p₀ ρ := one_div_mul_eq_div _ _
    _ ≤ (m : ℝ) := hinv

/-- **Unconditional REWA Hash-Channel Hypothesis-Testing Converse (via KL Data Processing)**:
for $0 < p_0 < 1$, integer witness-set size $L \in \mathbb{N}$ with $0 < L$, $0 < \Delta \le L$,
$N \ge 1$, and $\delta \in (0, 1/2]$, any measurable $m$-bit decision region
`A : Set (Fin m → Bool)` achieving false-negative probability at most $\delta$ under the $m$-fold
neighbor collision law and false-positive probability at most $\delta / N$ under the $m$-fold
non-neighbor collision law satisfies unconditionally
$(1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta) \le m \cdot C(\Delta / L)$ and
$\frac{(1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta)}{C(\Delta / L)} \le m$. -/
theorem hashChannel_test_bit_lower_bound {p₀ : unitInterval} {m N L : ℕ} {Δ δ : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {A : Set (Fin m → Bool)} (hA : MeasurableSet A)
    (hfn :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ ≤ δ)
    (hfp :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ / (N : ℝ)) :
    (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ ≤
      (m : ℝ) *
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ∧
      ((1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ) /
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ≤
        (m : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ρ : unitInterval :=
    ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L), (div_le_one hL_pos).mpr hΔL⟩
  let P_near : Measure (Fin m → Bool) :=
    MeasureTheory.Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ)
  let P_far : Measure (Fin m → Bool) :=
    MeasureTheory.Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.bernoulliMeasure true false p₀
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN_ge1
  have hb₀_pos : 0 < δ / (N : ℝ) := div_pos hδ0 hN_pos
  have hb₀_le_δ : δ / (N : ℝ) ≤ δ := div_le_self hδ0.le hN_ge1
  have hb₀_lt1 : δ / (N : ℝ) < 1 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  let a₀ : unitInterval := ⟨1 - δ, h1δ_pos.le, by linarith⟩
  let b₀ : unitInterval := ⟨δ / (N : ℝ), hb₀_pos.le, hb₀_lt1.le⟩
  have ha_ge : (a₀ : ℝ) ≤ P_near.real A := by
    have hcompl : P_near.real Aᶜ = 1 - P_near.real A :=
      MeasureTheory.probReal_compl_eq_one_sub hA
    change 1 - δ ≤ P_near.real A
    linarith [hfn]
  have hkl_le : InformationTheory.binaryKL a₀ b₀ ≤ InformationTheory.klDiv P_near P_far :=
    (binaryKL_le_binaryKL_of_le hfp (by change δ / (N : ℝ) ≤ 1 - δ; linarith) ha_ge
      hb₀_pos hb₀_lt1).trans
      (InformationTheory.binaryKL_measureReal_le_klDiv P_near P_far hA)
  have hfin : InformationTheory.klDiv P_near P_far ≠ ∞ := by
    dsimp [P_near, P_far]
    rw [klDiv_pi_hashChannel]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
      (InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hp₀0 hp₀1)
  have htoReal_le : (InformationTheory.binaryKL a₀ b₀).toReal ≤
      (m : ℝ) * effectiveHashCapacity p₀ ρ := by
    rw [← toReal_klDiv_pi_hashChannel m p₀ ρ]
    exact ENNReal.toReal_mono hfin hkl_le
  have hkl_expand :
      InformationTheory.binaryKL a₀ b₀ =
        ENNReal.ofReal ((1 - δ) * Real.log ((1 - δ) / (δ / (N : ℝ))) +
          δ * Real.log (δ / (1 - δ / (N : ℝ)))) := by
    rw [InformationTheory.binaryKL_of_pos_of_lt_one a₀ hb₀_pos hb₀_lt1]
    simp [a₀, b₀]
  have h1b₀_pos : 0 < 1 - δ / (N : ℝ) := sub_pos.mpr hb₀_lt1
  have hlog_neg_term : 0 ≤ -δ * Real.log (1 - δ / (N : ℝ)) := by
    have hlog_np : Real.log (1 - δ / (N : ℝ)) ≤ 0 := Real.log_nonpos h1b₀_pos.le (by linarith)
    nlinarith
  have halg :
      (1 - δ) * Real.log ((1 - δ) / (δ / (N : ℝ))) + δ * Real.log (δ / (1 - δ / (N : ℝ))) =
        (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ +
          (-δ * Real.log (1 - δ / (N : ℝ))) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      Real.log_div h1δ_pos.ne' hb₀_pos.ne', Real.log_div hδ0.ne' hN_pos.ne',
      Real.log_div hδ0.ne' h1b₀_pos.ne', one_div, Real.log_inv]
    dsimp only
    ring
  have hmain :
      (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ ≤
        (m : ℝ) * effectiveHashCapacity p₀ ρ := by
    have hkl_nn :
        0 ≤ (1 - δ) * Real.log ((1 - δ) / (δ / (N : ℝ))) +
          δ * Real.log (δ / (1 - δ / (N : ℝ))) := by
      simpa [a₀, sub_sub_cancel] using binaryKL_expr_nonneg a₀.2.1 a₀.2.2 hb₀_pos hb₀_lt1
    have hle_expr :
        (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ ≤
          (1 - δ) * Real.log ((1 - δ) / (δ / (N : ℝ))) +
            δ * Real.log (δ / (1 - δ / (N : ℝ))) := by
      linarith [halg, hlog_neg_term]
    rw [hkl_expand, ENNReal.toReal_ofReal hkl_nn] at htoReal_le
    exact hle_expr.trans htoReal_le
  have hC_pos : 0 < effectiveHashCapacity p₀ ρ :=
    effectiveHashCapacity_pos hp₀0 hp₀1 (div_pos hΔ hL_pos)
  exact ⟨hmain, (div_le_iff₀ hC_pos).mpr hmain⟩

/-- **Unconditional REWA Hash-Channel Quadratic Bit-Complexity Converse**: under the hypotheses of
`hashChannel_test_bit_lower_bound`, whenever
$(1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta) \ge 0$, one has unconditionally
$\frac{p_0}{1 - p_0} \frac{L^2}{\Delta^2}
  ((1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta)) \le m$. -/
theorem hashChannel_test_quadratic_lower_bound {p₀ : unitInterval} {m N L : ℕ} {Δ δ : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hnonneg : 0 ≤ (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ)
    {A : Set (Fin m → Bool)} (hA : MeasurableSet A)
    (hfn :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ ≤ δ)
    (hfp :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ / (N : ℝ)) :
    ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) *
      ((1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ) ≤ (m : ℝ) :=
  quadratic_mul_le_of_le_mul_capacity hp₀0 hp₀1 hL hΔ hΔL hnonneg
    (hashChannel_test_bit_lower_bound hp₀0 hp₀1 hL hΔ hΔL hN hδ0 hδ_half hA hfn hfp).1

/-! ### Unconditional Hash-Channel Identification & Coding Converses -/

/-- Joint $N$-item, $m$-bit hash-channel hypothesis measure $P_i$ in which item `i : Fin N` is
the unique planted neighbor (collision parameter `neighborCollisionParam p₀ ρ`) and every other
item `j ≠ i` is a non-neighbor (collision parameter `p₀`). -/
def hashChannelHypothesisMeasure (N m : ℕ) (p₀ ρ : unitInterval) (i : Fin N) :
    Measure (Fin N → Fin m → Bool) :=
  Measure.pi fun j : Fin N ↦ Measure.pi fun _ : Fin m ↦
    ProbabilityTheory.bernoulliMeasure true false
      (if j = i then neighborCollisionParam p₀ ρ else p₀)

/-- Definitional unfolding of `hashChannelHypothesisMeasure`. -/
theorem hashChannelHypothesisMeasure_def (N m : ℕ) (p₀ ρ : unitInterval) (i : Fin N) :
    hashChannelHypothesisMeasure N m p₀ ρ i =
      Measure.pi fun j : Fin N ↦ Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (if j = i then neighborCollisionParam p₀ ρ else p₀) := by rfl

/-- Null $N$-item, $m$-bit hash-channel product measure $P_0$ in which every item is a
non-neighbor (collision parameter `p₀`). -/
def hashChannelNullMeasure (N m : ℕ) (p₀ : unitInterval) : Measure (Fin N → Fin m → Bool) :=
  Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦
    ProbabilityTheory.bernoulliMeasure true false p₀

/-- Definitional unfolding of `hashChannelNullMeasure`. -/
theorem hashChannelNullMeasure_def (N m : ℕ) (p₀ : unitInterval) :
    hashChannelNullMeasure N m p₀ =
      Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀ := by rfl

/-- Exact Kullback–Leibler divergence between the planted-neighbor hypothesis measure
`hashChannelHypothesisMeasure N m p₀ ρ i` and the all-non-neighbor null measure
`hashChannelNullMeasure N m p₀`: all non-neighbor coordinates cancel, leaving
$m \cdot D_{\mathrm{KL}}(p_{\mathrm{neighbor}} \Vert p_0)$. -/
theorem klDiv_hashChannelHypothesisMeasure (N m : ℕ) (p₀ ρ : unitInterval) (i : Fin N) :
    InformationTheory.klDiv
      (hashChannelHypothesisMeasure N m p₀ ρ i) (hashChannelNullMeasure N m p₀) =
      (m : ℝ≥0∞) * InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ := by
  rw [hashChannelHypothesisMeasure_def, hashChannelNullMeasure_def,
    InformationTheory.klDiv_pi_eq_sum]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    exact klDiv_pi_hashChannel m p₀ ρ
  · intro j _ hji
    simp only [hji, ↓reduceIte, InformationTheory.klDiv_self]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Unconditional $N$-Item Hash-Channel Identification Converse**: for $N \ge 2$,
$0 < p_0 < 1$, integer witness-set size $L \in \mathbb{N}$ with $0 < L$, $0 < \Delta \le L$, and
$0 \le \delta \le 1 - N^{-1}$, any measurable estimator `dec : (Fin N → Fin m → Bool) → Fin N`
achieving worst-case identification error probability at most $\delta$ under every planted-neighbor
hypothesis `hashChannelHypothesisMeasure N m p₀ ρ i` must satisfy unconditionally:
1. $\log N - H_b(\delta) - \delta \log(N - 1) \le m \cdot C(\Delta / L)$,
2. $\frac{\log N - H_b(\delta) - \delta \log(N - 1)}{C(\Delta / L)} \le m$, and
3. $\frac{p_0}{1 - p_0} \frac{L^2}{\Delta^2}
   (\log N - H_b(\delta) - \delta \log(N - 1)) \le m$. -/
theorem hashChannel_nary_fano_bit_lower_bound {p₀ : unitInterval} {m N L : ℕ} {Δ δ : ℝ}
    (hN : 2 ≤ N) (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1)
    (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hδ0 : 0 ≤ δ) (hδ_max : δ ≤ 1 - (N : ℝ)⁻¹)
    {dec : (Fin N → Fin m → Bool) → Fin N} (hdec : Measurable dec)
    (herr : ∀ i : Fin N,
      (hashChannelHypothesisMeasure N m p₀
        ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
          (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ i).real
          {z | dec z ≠ i} ≤ δ) :
    Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1) ≤
      (m : ℝ) *
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ∧
      (Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1)) /
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ≤
        (m : ℝ) ∧
      ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) *
        (Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1)) ≤ (m : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ρ : unitInterval :=
    ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L), (div_le_one hL_pos).mpr hΔL⟩
  let P₀ : Measure (Fin N → Fin m → Bool) := hashChannelNullMeasure N m p₀
  have : IsProbabilityMeasure P₀ := by
    dsimp [P₀]; rw [hashChannelNullMeasure_def]; infer_instance
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_sub1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hinv_lt1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hS_meas : ∀ i : Fin N, MeasurableSet {z | dec z = i} := fun i ↦
    hdec (measurableSet_singleton i)
  have hS_sum : ∑ i : Fin N, P₀.real {z | dec z = i} = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin N ↦ {z | dec z = i}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      exact hij (hzi.symm.trans hzj)
    have hunion : (⋃ i : Fin N, {z | dec z = i}) = Set.univ := by
      ext z; simp
    rw [← MeasureTheory.measureReal_iUnion_fintype hdisj hS_meas, hunion, probReal_univ]
  have hex_i₀ : ∃ i₀ : Fin N, P₀.real {z | dec z = i₀} ≤ (N : ℝ)⁻¹ := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ h i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_pos.ne'] at hlt
    linarith
  rcases hex_i₀ with ⟨i₀, hi₀⟩
  let P_i : Measure (Fin N → Fin m → Bool) := hashChannelHypothesisMeasure N m p₀ ρ i₀
  have : IsProbabilityMeasure P_i := by
    dsimp [P_i]; rw [hashChannelHypothesisMeasure_def]; infer_instance
  have h1δ_pos : 0 < 1 - δ := by linarith
  let a₀ : unitInterval := ⟨1 - δ, h1δ_pos.le, by linarith⟩
  let b₀ : unitInterval := ⟨(N : ℝ)⁻¹, hinv_pos.le, hinv_lt1.le⟩
  have ha_ge : (a₀ : ℝ) ≤ P_i.real {z | dec z = i₀} := by
    have hcompl_set : ({z | dec z = i₀} : Set (Fin N → Fin m → Bool))ᶜ = {z | dec z ≠ i₀} := by
      ext z; simp
    have hcompl : P_i.real {z | dec z ≠ i₀} = 1 - P_i.real {z | dec z = i₀} := by
      rw [← hcompl_set, MeasureTheory.probReal_compl_eq_one_sub (hS_meas i₀)]
    change 1 - δ ≤ P_i.real {z | dec z = i₀}
    linarith [herr i₀]
  have hkl_le : InformationTheory.binaryKL a₀ b₀ ≤ InformationTheory.klDiv P_i P₀ :=
    (binaryKL_le_binaryKL_of_le hi₀ (by change (N : ℝ)⁻¹ ≤ 1 - δ; linarith) ha_ge
      hinv_pos hinv_lt1).trans
      (InformationTheory.binaryKL_measureReal_le_klDiv P_i P₀ (hS_meas i₀))
  have hfin : InformationTheory.klDiv P_i P₀ ≠ ∞ := by
    dsimp [P_i, P₀]
    rw [klDiv_hashChannelHypothesisMeasure]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
      (InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hp₀0 hp₀1)
  have htoReal_le : (InformationTheory.binaryKL a₀ b₀).toReal ≤
      (m : ℝ) * effectiveHashCapacity p₀ ρ := by
    have hkl_eq : (InformationTheory.klDiv P_i P₀).toReal =
        (m : ℝ) * effectiveHashCapacity p₀ ρ := by
      dsimp [P_i, P₀]
      rw [klDiv_hashChannelHypothesisMeasure, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        effectiveHashCapacity_def]
    rw [← hkl_eq]
    exact ENNReal.toReal_mono hfin hkl_le
  have hkl_expand :
      InformationTheory.binaryKL a₀ b₀ =
        ENNReal.ofReal ((1 - δ) * Real.log ((1 - δ) / (N : ℝ)⁻¹) +
          δ * Real.log (δ / (1 - (N : ℝ)⁻¹))) := by
    rw [InformationTheory.binaryKL_of_pos_of_lt_one a₀ hinv_pos hinv_lt1]
    simp [a₀, b₀]
  have hfano_eq :
      (1 - δ) * Real.log ((1 - δ) / (N : ℝ)⁻¹) + δ * Real.log (δ / (1 - (N : ℝ)⁻¹)) =
        Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1) := by
    have h1inv : 1 - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simp [Real.binEntropy_zero]
    · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, h1inv,
        Real.log_div h1δ_pos.ne' hinv_pos.ne', Real.log_inv,
        Real.log_div hδ_pos.ne' (div_pos hN_sub1_pos hN_pos).ne',
        Real.log_div hN_sub1_pos.ne' hN_pos.ne']
      dsimp only
      ring
  have hfano_nn : 0 ≤ Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1) := by
    rw [← hfano_eq]
    simpa [a₀, sub_sub_cancel] using binaryKL_expr_nonneg a₀.2.1 a₀.2.2 hinv_pos hinv_lt1
  have hmain :
      Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1) ≤
        (m : ℝ) * effectiveHashCapacity p₀ ρ := by
    rw [hfano_eq] at hkl_expand
    rw [hkl_expand, ENNReal.toReal_ofReal hfano_nn] at htoReal_le
    exact htoReal_le
  have hC_pos : 0 < effectiveHashCapacity p₀ ρ :=
    effectiveHashCapacity_pos hp₀0 hp₀1 (div_pos hΔ hL_pos)
  exact ⟨hmain, (div_le_iff₀ hC_pos).mpr hmain,
    quadratic_mul_le_of_le_mul_capacity hp₀0 hp₀1 hL hΔ hΔL hfano_nn hmain⟩

/-- **Unconditional Le Cam Two-Point Hypothesis-Testing Converse for the $m$-Bit Hash Channel**:
for integer witness-set size $L \in \mathbb{N}$ ($0 < L$), $0 < \Delta \le L$, and any measurable
decision region `A : Set (Fin m → Bool)` testing the $m$-fold neighbor collision measure against
the $m$-fold non-neighbor collision measure with sum of Type-I and Type-II error probabilities at
most $\delta \in (0, 1/2]$, one has unconditionally
$\log(1 / (2 \delta)) \le m \cdot C(\Delta / L)$ and
$\frac{p_0}{1 - p_0} \frac{L^2}{\Delta^2} \log\frac{1}{2 \delta} \le m$. -/
theorem rewa_le_cam_testing_lower_bound {p₀ : unitInterval} {m L : ℕ} {Δ δ : ℝ}
    (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1) (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {A : Set (Fin m → Bool)} (hA : MeasurableSet A)
    (herr :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ +
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ) :
    Real.log (1 / (2 * δ)) ≤
      (m : ℝ) *
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ∧
      ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) * Real.log (1 / (2 * δ)) ≤ (m : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ρ : unitInterval :=
    ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L), (div_le_one hL_pos).mpr hΔL⟩
  let P_near : Measure (Fin m → Bool) :=
    MeasureTheory.Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ)
  let P_far : Measure (Fin m → Bool) :=
    MeasureTheory.Measure.pi fun _ : Fin m ↦
      ProbabilityTheory.bernoulliMeasure true false p₀
  have hfin_single : InformationTheory.binaryKL (neighborCollisionParam p₀ ρ) p₀ ≠ ∞ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hp₀0 hp₀1
  have hfin : InformationTheory.klDiv P_near P_far ≠ ∞ := by
    dsimp [P_near, P_far]
    rw [klDiv_pi_hashChannel]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hfin_single
  have hle_cam :=
    (InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
      (μ := P_near) (ν := P_far) hfin hA).trans herr
  have hkl_toReal : (InformationTheory.klDiv P_near P_far).toReal =
      (m : ℝ) * effectiveHashCapacity p₀ ρ :=
    toReal_klDiv_pi_hashChannel m p₀ ρ
  rw [hkl_toReal] at hle_cam
  have hexp_le : Real.exp (-((m : ℝ) * effectiveHashCapacity p₀ ρ)) ≤ 2 * δ := by
    linarith
  have h2δ_pos : 0 < 2 * δ := by linarith
  have hlog_le : -((m : ℝ) * effectiveHashCapacity p₀ ρ) ≤ Real.log (2 * δ) :=
    (Real.le_log_iff_exp_le h2δ_pos).mpr hexp_le
  have hkl_bound : Real.log (1 / (2 * δ)) ≤ (m : ℝ) * effectiveHashCapacity p₀ ρ := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / (2 * δ)) :=
    Real.log_nonneg ((one_le_div h2δ_pos).mpr (by linarith))
  exact ⟨hkl_bound,
    quadratic_mul_le_of_le_mul_capacity hp₀0 hp₀1 hL hΔ hΔL hlog_nn hkl_bound⟩

/-- **Unconditional Fano Block-Coding Converse over the Hash Channel**: for any $m$-use block code
`C : InformationTheory.ChannelBlockCode Bool Bool m N` ($1 \le N$) over `hashChannel p₀` achieving
average block decoding error `InformationTheory.avgBlockError (hashChannel p₀) C ≤ δ`, one has
$(1 - \delta) \log_2 N - 1 \le m \cdot C_{\mathrm{info}}(\mathrm{hashChannel}\,p_0)$. -/
theorem rewa_fano_block_coding_converse (p₀ : unitInterval) {m N : ℕ} (hN : 1 ≤ N)
    (C : InformationTheory.ChannelBlockCode Bool Bool m N) {δ : ℝ}
    (herr : InformationTheory.avgBlockError (hashChannel p₀) C ≤ δ) :
    (1 - δ) * Real.logb 2 N - 1 ≤ (m : ℝ) * InformationTheory.infoCapacity (hashChannel p₀) := by
  have hN_pos : 0 < N := hN
  have hfano := InformationTheory.one_sub_avgBlockError_mul_logb_le hN_pos (hashChannel p₀) C
  have hlog_nonneg : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  have hmul :
      (1 - δ) * Real.logb 2 (N : ℝ) ≤
        (1 - InformationTheory.avgBlockError (hashChannel p₀) C) * Real.logb 2 (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  linarith

/-- **End-to-End Witness-Space and REWA-Code Hash-Channel Converse**: given a genuine finite
witness space `(W : V → Finset Ω)` with `Fintype.card V = N` concepts and uniform witness-set size
`(W v).card = L` (`0 < L`), a query `q : V` with nonempty true neighborhood `Nk : Finset V`, a
zero-overlap non-neighbor `w₀ ∉ Nk` (`witnessOverlap W q w₀ = 0`), overlap gap
`HasOverlapGap W q Nk Δ` (`Δ ≤ L`), and an $m$-bit REWA encoding `IsREWAEncoding W B α β`, any
measurable $m$-bit hash-channel hypothesis test `A` and $N$-item planted-neighbor estimator `dec`
at error level $\delta \in (0, 1/2]$ satisfy unconditionally in the witness space's own parameters
`(N, L, Δ)`:
1. every true neighbor `u ∈ Nk` has normalized overlap ratio
   $\Delta / L \le \Delta(q, u) / |W(q)|$;
2. every true neighbor `u ∈ Nk` separates from `w₀` in expected REWA similarity by at least
   $\alpha \Delta$;
3. the quadratic hypothesis-testing converse
   $\frac{p_0}{1 - p_0} \frac{L^2}{\Delta^2}
     ((1 - \delta)(\log N + \log(1 / \delta)) - H_b(\delta)) \le m$; and
4. the full $N$-item Fano identification converses
   $\log N - H_b(\delta) - \delta \log(N - 1) \le m \cdot C(\Delta / L)$,
   $\frac{\log N - H_b(\delta) - \delta \log(N - 1)}{C(\Delta / L)} \le m$, and
   $\frac{p_0}{1 - p_0} \frac{L^2}{\Delta^2}
     (\log N - H_b(\delta) - \delta \log(N - 1)) \le m$. -/
theorem hashChannel_rewa_end_to_end_converse {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (W : V → Finset Ω) {N L m : ℕ} (hcardV : Fintype.card V = N)
    (huniform : ∀ v : V, (W v).card = L) (hL : 0 < L)
    {q : V} {Nk : Finset V} (hNk : Nk.Nonempty)
    {w₀ : V} (hw₀ : w₀ ∉ Nk) (hw₀_ov : witnessOverlap W q w₀ = 0)
    {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) (hΔL : Δ ≤ (L : ℝ))
    {B : PMF (V → Fin m → Bool)} {α β : ℝ} (hB : IsREWAEncoding W B α β)
    {p₀ : unitInterval} (hp₀0 : 0 < (p₀ : ℝ)) (hp₀1 : (p₀ : ℝ) < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {A : Set (Fin m → Bool)} (hA : MeasurableSet A)
    (hfn :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ ≤ δ)
    (hfp :
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ / (N : ℝ))
    {dec : (Fin N → Fin m → Bool) → Fin N} (hdec : Measurable dec)
    (herr : ∀ i : Fin N,
      (hashChannelHypothesisMeasure N m p₀
        ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
          (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ i).real
          {z | dec z ≠ i} ≤ δ) :
    (∀ u ∈ Nk, Δ / (L : ℝ) ≤ witnessOverlapReal W q u / ((W q).card : ℝ)) ∧
      (∀ u ∈ Nk, α * Δ ≤ expectedBinarySimilarity B q u - expectedBinarySimilarity B q w₀) ∧
      ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) *
        ((1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ) ≤ (m : ℝ) ∧
      Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1) ≤
        (m : ℝ) *
          effectiveHashCapacity p₀
            ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ∧
      (Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1)) /
        effectiveHashCapacity p₀
          ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ ≤
        (m : ℝ) ∧
      ((p₀ : ℝ) / (1 - (p₀ : ℝ))) * ((L : ℝ) ^ 2 / Δ ^ 2) *
        (Real.log (N : ℝ) - Real.binEntropy δ - δ * Real.log ((N : ℝ) - 1)) ≤ (m : ℝ) := by
  obtain ⟨u₀, hu₀⟩ := hNk
  have hu₀w₀ : u₀ ≠ w₀ := fun h ↦ hw₀ (h ▸ hu₀)
  have hN : 2 ≤ N := by
    classical
    rw [← hcardV]
    have hpair : ({u₀, w₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_pair hu₀w₀] at hpair
  have hbin_le : Real.binEntropy δ ≤ Real.log 2 := by
    have hkl := binaryKL_expr_nonneg hδ0.le (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hkl
    have h1δ : 0 < 1 - δ := by linarith
    have halg :
        δ * Real.log (δ / (1 / 2 : ℝ)) + (1 - δ) * Real.log ((1 - δ) / (1 / 2 : ℝ)) =
          Real.log 2 - Real.binEntropy δ := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
        Real.log_div hδ0.ne' (by norm_num), Real.log_div h1δ.ne' (by norm_num),
        one_div, Real.log_inv]
      dsimp only
      ring
    linarith
  have hnonneg :
      0 ≤ (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) - Real.binEntropy δ := by
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hN)
    have hlogδ : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by linarith))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hprod : Real.log 2 ≤ (1 - δ) * (Real.log (N : ℝ) + Real.log (1 / δ)) := by
      nlinarith
    linarith
  have hδ_max : δ ≤ 1 - (N : ℝ)⁻¹ := by
    have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two (by exact_mod_cast hN)
    linarith
  have hov_ratio :
      ∀ u ∈ Nk, Δ / (L : ℝ) ≤ witnessOverlapReal W q u / ((W q).card : ℝ) := by
    intro u hu
    have hsub := hgap.le_sub hu hw₀
    have hw₀_real : witnessOverlapReal W q w₀ = 0 := by
      rw [witnessOverlapReal_eq_natCast, hw₀_ov, Nat.cast_zero]
    rw [hw₀_real, sub_zero] at hsub
    rw [huniform q]
    exact div_le_div_of_nonneg_right hsub (Nat.cast_nonneg L)
  have hrewa_gap :
      ∀ u ∈ Nk, α * Δ ≤ expectedBinarySimilarity B q u - expectedBinarySimilarity B q w₀ :=
    fun u hu ↦ hB.mul_gap_le_expectedBinarySimilarity_sub hgap hu hw₀
  have htest :=
    hashChannel_test_quadratic_lower_bound hp₀0 hp₀1 hL hgap.pos hΔL (by omega) hδ0 hδ_half
      hnonneg hA hfn hfp
  have hfano :=
    hashChannel_nary_fano_bit_lower_bound hN hp₀0 hp₀1 hL hgap.pos hΔL hδ0.le hδ_max hdec herr
  exact ⟨hov_ratio, hrewa_gap, htest, hfano.1, hfano.2.1, hfano.2.2⟩

/-- Concrete finite-sample counterexamples showing that the unadjusted constant-$1$ inequality
$m \ge C(\rho)^{-1}(\log N + \log(1 / \delta))$ fails without the $(1 - \delta)$ and binary
entropy corrections:
1. For $N = 2$, $\delta = 1/2$, $m = 1$, $p_0 = 1/2$, $\rho = 1/2$, the single-bit threshold
   estimator `fun z ↦ if z 1 0 = true then 1 else 0` achieves worst-case identification error
   $\max_{i \in \{0, 1\}} P_i(\mathrm{dec}(z) \ne i) = 1/2 \le \delta$ while
   $(\log 2 + \log(1 / \delta)) / C(\rho) \ge 8 \log 2 > 1 = m$.
2. For $N = 1$, $\delta = 1/2$, $m = 1$, $p_0 = 1/2$, $\rho = 1/2$, the single-bit threshold test
   $A = \{z \mid z(0) = \mathrm{true}\}$ achieves false-negative rate $1/4 \le \delta$ and
   false-positive rate $1/2 \le \delta / 1$ while
   $(\log 1 + \log(1 / \delta)) / C(\rho) > 1 = m$. -/
theorem erratum_thm5_2_constant_one_counterexample :
    (∃ (p₀ ρ : unitInterval) (dec : (Fin 2 → Fin 1 → Bool) → Fin 2),
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
      Measurable dec ∧
      (∀ i : Fin 2,
        (hashChannelHypothesisMeasure 2 1 p₀ ρ i).real {z | dec z ≠ i} ≤ (1 / 2 : ℝ)) ∧
      ((1 : ℕ) : ℝ) <
        (Real.log (2 : ℝ) + Real.log (1 / (1 / 2 : ℝ))) / effectiveHashCapacity p₀ ρ) ∧
    (∃ (p₀ ρ : unitInterval) (A : Set (Fin 1 → Bool)),
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
      MeasurableSet A ∧
      (Measure.pi fun _ : Fin 1 ↦
        ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ)).real Aᶜ ≤
        (1 / 2 : ℝ) ∧
      (Measure.pi fun _ : Fin 1 ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ (1 / 2 : ℝ) / (1 : ℝ) ∧
      ((1 : ℕ) : ℝ) <
        (Real.log (1 : ℝ) + Real.log (1 / (1 / 2 : ℝ))) / effectiveHashCapacity p₀ ρ) := by
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  constructor
  · let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ρ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let S : Set (Fin 2 → Fin 1 → Bool) := {z | z 1 0 = true}
    let dec : (Fin 2 → Fin 1 → Bool) → Fin 2 := fun z ↦ if z ∈ S then 1 else 0
    have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
    have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
    have hρ0 : 0 < (ρ : ℝ) := by norm_num [ρ]
    have hρ1 : (ρ : ℝ) < 1 := by norm_num [ρ]
    have hS_meas : MeasurableSet S := by
      change MeasurableSet ((fun z : Fin 2 → Fin 1 → Bool ↦ z 1 0) ⁻¹' {true})
      exact ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : Fin 2)))
        (measurableSet_singleton true)
    have hdec_meas : Measurable dec := Measurable.ite hS_meas measurable_const measurable_const
    refine ⟨p₀, ρ, dec, hp₀0, hp₀1, hρ0, hρ1, hdec_meas, ?_, ?_⟩
    · intro i
      fin_cases i <;> dsimp
      · have hset0 : ({z | dec z ≠ (0 : Fin 2)} : Set (Fin 2 → Fin 1 → Bool)) = S := by
          ext z; by_cases hz : z ∈ S <;> simp [dec, hz]
        have hpi0 : S = Set.univ.pi (fun j : Fin 2 ↦
            Set.univ.pi fun _ : Fin 1 ↦ if j = 1 then ({true} : Set Bool) else Set.univ) := by
          ext z
          simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
            Fin.forall_fin_one, Fin.isValue, ↓reduceIte, Set.mem_singleton_iff]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp [h01]
        have : IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure true false p₀) := by
          infer_instance
        rw [hset0, hpi0, hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi,
          Fin.prod_univ_two]
        simp only [Measure.pi_pi, Fin.prod_univ_one]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [h10, h01, ↓reduceIte, measure_univ, one_mul]
        rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
        change (p₀ : ℝ) ≤ 1 / 2
        norm_num [p₀]
      · have hset1 : ({z | dec z ≠ (1 : Fin 2)} : Set (Fin 2 → Fin 1 → Bool)) = Sᶜ := by
          ext z; by_cases hz : z ∈ S <;> simp [dec, hz]
        have hpi1 : Sᶜ = Set.univ.pi (fun j : Fin 2 ↦
            Set.univ.pi fun _ : Fin 1 ↦ if j = 1 then ({false} : Set Bool) else Set.univ) := by
          ext z
          simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
            Fin.forall_fin_one, Fin.isValue, ↓reduceIte, Set.mem_singleton_iff, Bool.eq_false_iff]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simp [h01]
        have : IsProbabilityMeasure
            (ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ)) := by
          infer_instance
        rw [hset1, hpi1, hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi,
          Fin.prod_univ_two]
        simp only [Measure.pi_pi, Fin.prod_univ_one]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [h01, ↓reduceIte, measure_univ, one_mul]
        rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
        change 1 - (neighborCollisionParam p₀ ρ : ℝ) ≤ 1 / 2
        rw [coe_neighborCollisionParam]
        norm_num [p₀, ρ]
    · have hC_pos : 0 < effectiveHashCapacity p₀ ρ := effectiveHashCapacity_pos hp₀0 hp₀1 hρ0
      have hC_le : effectiveHashCapacity p₀ ρ ≤ 1 / 4 := by
        have h := effectiveHashCapacity_le_one_sub_div_mul_sq ρ hp₀0 hp₀1
        have hval : ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 = 1 / 4 := by norm_num [p₀, ρ]
        linarith
      rw [Nat.cast_one, lt_div_iff₀ hC_pos, one_mul]
      have hnum : Real.log (2 : ℝ) + Real.log (1 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
        rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
        ring
      linarith
  · let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ρ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let A : Set (Fin 1 → Bool) := {z | z 0 = true}
    have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
    have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
    have hρ0 : 0 < (ρ : ℝ) := by norm_num [ρ]
    have hρ1 : (ρ : ℝ) < 1 := by norm_num [ρ]
    have hA_meas : MeasurableSet A := by
      change MeasurableSet ((fun z : Fin 1 → Bool ↦ z 0) ⁻¹' {true})
      exact (measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton true)
    refine ⟨p₀, ρ, A, hp₀0, hp₀1, hρ0, hρ1, hA_meas, ?_, ?_, ?_⟩
    · have hAc_eq : Aᶜ = Set.univ.pi (fun _ : Fin 1 ↦ ({false} : Set Bool)) := by
        ext z
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ_pi,
          Set.mem_singleton_iff, Fin.forall_fin_one, Bool.eq_false_iff]
      rw [hAc_eq, Measure.real_def, Measure.pi_pi, Fin.prod_univ_one,
        bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
      change (1 - (neighborCollisionParam p₀ ρ : ℝ)) ≤ 1 / 2
      rw [coe_neighborCollisionParam]
      norm_num [p₀, ρ]
    · have hA_eq : A = Set.univ.pi (fun _ : Fin 1 ↦ ({true} : Set Bool)) := by
        ext z
        simp only [A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff, Fin.forall_fin_one]
      rw [hA_eq, Measure.real_def, Measure.pi_pi, Fin.prod_univ_one,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      change (p₀ : ℝ) ≤ (1 / 2 : ℝ) / 1
      norm_num [p₀]
    · have hC_pos : 0 < effectiveHashCapacity p₀ ρ := effectiveHashCapacity_pos hp₀0 hp₀1 hρ0
      have hC_le : effectiveHashCapacity p₀ ρ ≤ 1 / 4 := by
        have h := effectiveHashCapacity_le_one_sub_div_mul_sq ρ hp₀0 hp₀1
        have hval : ((1 - (p₀ : ℝ)) / (p₀ : ℝ)) * (ρ : ℝ) ^ 2 = 1 / 4 := by norm_num [p₀, ρ]
        linarith
      rw [Nat.cast_one, lt_div_iff₀ hC_pos, one_mul]
      have hnum : Real.log (1 : ℝ) + Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
      linarith

/-- Concrete standing-hypothesis non-vacuity witness instantiating all hypotheses of both
`hashChannel_test_bit_lower_bound` (with $N = 2$, $m = 2$, $p_0 = 1/2$, $L = 1 \in \mathbb{N}$,
$\Delta = 1$, $\delta = 1/2$, and $A = \{z \mid z(0) = \mathrm{true} \wedge z(1) = \mathrm{true}\}$,
where $P_{\mathrm{near}}(A^c) = 0 \le 1/2$ and $P_{\mathrm{far}}(A) = 1/4 \le (1/2)/2$) and
`hashChannel_nary_fano_bit_lower_bound` (with $N = 2$, $m = 1$, $p_0 = 1/2$, $L = 1 \in \mathbb{N}$,
$\Delta = 1$, $\delta = 1/2$, and $\mathrm{dec}(z) = \mathbf{1}[z(1)(0) = \mathrm{true} \wedge
z(0)(0) = \mathrm{false}]$, where $P_0(\{\mathrm{dec} \ne 0\}) = 0 \le 1/2$ and
$P_1(\{\mathrm{dec} \ne 1\}) = 1/2 \le 1/2$). -/
theorem exists_hashChannel_converse_nonvacuity :
    (∃ (p₀ : unitInterval) (m N L : ℕ) (Δ δ : ℝ)
        (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ)) (A : Set (Fin m → Bool)),
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 1 ≤ N ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      MeasurableSet A ∧
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ ≤ δ ∧
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ / (N : ℝ)) ∧
    (∃ (p₀ : unitInterval) (m N L : ℕ) (Δ δ : ℝ)
        (hL : 0 < L) (hΔ : 0 < Δ) (hΔL : Δ ≤ (L : ℝ))
        (dec : (Fin N → Fin m → Bool) → Fin N),
      2 ≤ N ∧ 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 ≤ δ ∧ δ ≤ 1 - (N : ℝ)⁻¹ ∧
      Measurable dec ∧
      ∀ i : Fin N,
        (hashChannelHypothesisMeasure N m p₀
          ⟨Δ / (L : ℝ), div_nonneg hΔ.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ i).real
            {z | dec z ≠ i} ≤ δ) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
  have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
  have hL1 : 0 < (1 : ℕ) := Nat.zero_lt_one
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h11 : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) := by norm_num
  have hρ1 :
      (⟨(1 : ℝ) / ((1 : ℕ) : ℝ), div_nonneg h1.le (Nat.cast_nonneg 1),
        (div_le_one (Nat.cast_pos.mpr hL1)).mpr h11⟩ : unitInterval) = 1 := by
    ext; norm_num
  constructor
  · let A : Set (Fin 2 → Bool) := {z | z 0 = true ∧ z 1 = true}
    have hA : MeasurableSet A := by
      change MeasurableSet
        (((fun z : Fin 2 → Bool ↦ z 0) ⁻¹' {true}) ∩
          ((fun z : Fin 2 → Bool ↦ z 1) ⁻¹' {true}))
      exact ((measurable_pi_apply (0 : Fin 2)) (measurableSet_singleton true)).inter
        ((measurable_pi_apply (1 : Fin 2)) (measurableSet_singleton true))
    have hA_pi : A = Set.univ.pi (fun _ : Fin 2 ↦ ({true} : Set Bool)) := by
      ext z
      simp only [A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff, Fin.forall_fin_two]
    refine ⟨p₀, 2, 2, 1, 1, 1 / 2, hL1, h1, h11, A, hp₀0, hp₀1, by norm_num, by norm_num,
      by norm_num, hA, ?_, ?_⟩
    · rw [hρ1, neighborCollisionParam_one_right]
      let P_near : Measure (Fin 2 → Bool) :=
        MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.bernoulliMeasure true false 1
      have : IsProbabilityMeasure P_near := by dsimp [P_near]; infer_instance
      have hP_near_A : P_near.real A = 1 := by
        rw [hA_pi, Measure.real_def, Measure.pi_pi, Fin.prod_univ_two,
          bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
        simp
      change P_near.real Aᶜ ≤ 1 / 2
      rw [MeasureTheory.probReal_compl_eq_one_sub hA, hP_near_A]
      norm_num
    · rw [hA_pi, Measure.real_def, Measure.pi_pi, Fin.prod_univ_two,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      norm_num [p₀]
  · let S : Set (Fin 2 → Fin 1 → Bool) := {z | z 1 0 = true ∧ z 0 0 = false}
    let dec : (Fin 2 → Fin 1 → Bool) → Fin 2 := fun z ↦ if z ∈ S then 1 else 0
    have hS : MeasurableSet S := by
      change MeasurableSet
        (((fun z : Fin 2 → Fin 1 → Bool ↦ z 1 0) ⁻¹' {true}) ∩
          ((fun z : Fin 2 → Fin 1 → Bool ↦ z 0 0) ⁻¹' {false}))
      exact (((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : Fin 2)))
        (measurableSet_singleton true)).inter
        (((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (0 : Fin 2)))
          (measurableSet_singleton false))
    have hdec : Measurable dec := Measurable.ite hS measurable_const measurable_const
    let rect : Fin 2 → Set (Fin 1 → Bool) := fun j ↦
      Set.univ.pi fun _ : Fin 1 ↦ if j = 0 then ({false} : Set Bool) else ({true} : Set Bool)
    have hS_pi : S = Set.univ.pi rect := by
      ext z
      simp only [S, rect, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
        Fin.forall_fin_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Set.mem_singleton_iff]
      tauto
    refine ⟨p₀, 1, 2, 1, 1, 1 / 2, hL1, h1, h11, dec, by norm_num, hp₀0, hp₀1, by norm_num,
      by norm_num, hdec, ?_⟩
    rw [hρ1]
    intro i
    fin_cases i <;> dsimp
    · have hne0 : ({z | dec z ≠ (0 : Fin 2)} : Set (Fin 2 → Fin 1 → Bool)) = S := by
        ext z
        by_cases hz : z ∈ S <;> simp [dec, hz]
      rw [hne0, hS_pi, hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi,
        Fin.prod_univ_two]
      simp only [rect, Measure.pi_pi, Fin.prod_univ_one]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, neighborCollisionParam_one_right]
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      norm_num
    · have hne1 : ({z | dec z ≠ (1 : Fin 2)} : Set (Fin 2 → Fin 1 → Bool)) = Sᶜ := by
        ext z
        by_cases hz : z ∈ S <;> simp [dec, hz]
      have : IsProbabilityMeasure (hashChannelHypothesisMeasure 2 1 p₀ 1 1) := by
        rw [hashChannelHypothesisMeasure_def]; infer_instance
      rw [hne1, MeasureTheory.probReal_compl_eq_one_sub hS, hS_pi,
        hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi, Fin.prod_univ_two]
      simp only [rect, Measure.pi_pi, Fin.prod_univ_one]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h01, h10, ↓reduceIte, neighborCollisionParam_one_right]
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      norm_num [p₀]

/-- Concrete standing-hypothesis non-vacuity witness instantiating every hypothesis of
`hashChannel_rewa_end_to_end_converse` simultaneously on a non-degenerate uniform witness space
(`V = Fin 2`, `Ω = Fin 4`, `N = 2`, `L = 2`, `m = 4`, `Δ = 1`, `p₀ = 1 / 2`, `δ = 1 / 2`,
injective `W = ![{0, 1}, {2, 3}]`, `B = indicatorREWAEncoder W`). -/
theorem exists_hashChannel_rewa_end_to_end_converse_nonvacuity :
    ∃ (W : Fin 2 → Finset (Fin 4)) (N L m : ℕ) (q : Fin 2) (Nk : Finset (Fin 2)) (w₀ : Fin 2)
      (Δ : ℝ) (hL : 0 < L) (hgap : HasOverlapGap W q Nk Δ) (hΔL : Δ ≤ (L : ℝ))
      (B : PMF (Fin 2 → Fin m → Bool)) (α β : ℝ) (p₀ : unitInterval) (δ : ℝ)
      (A : Set (Fin m → Bool)) (dec : (Fin N → Fin m → Bool) → Fin N),
      Function.Injective W ∧ Fintype.card (Fin 2) = N ∧ (∀ v : Fin 2, (W v).card = L) ∧
      Nk.Nonempty ∧ w₀ ∉ Nk ∧ witnessOverlap W q w₀ = 0 ∧
      IsREWAEncoding W B α β ∧
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      MeasurableSet A ∧
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false
          (neighborCollisionParam p₀
            ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
              (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩)).real Aᶜ ≤ δ ∧
      (MeasureTheory.Measure.pi fun _ : Fin m ↦
        ProbabilityTheory.bernoulliMeasure true false p₀).real A ≤ δ / (N : ℝ) ∧
      Measurable dec ∧
      ∀ i : Fin N,
        (hashChannelHypothesisMeasure N m p₀
          ⟨Δ / (L : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg L),
            (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩ i).real
            {z | dec z ≠ i} ≤ δ := by
  let W : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hinj : Function.Injective W := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have huniform : ∀ v : Fin 2, (W v).card = 2 := fun v ↦ by fin_cases v <;> decide
  have hL : 0 < (2 : ℕ) := by decide
  have hw₀ : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hw₀_ov : witnessOverlap W 0 1 = 0 := by rw [witnessOverlap_def]; decide
  have hgap : HasOverlapGap W 0 ({0} : Finset (Fin 2)) 1 := by
    rw [hasOverlapGap_iff]
    refine ⟨zero_lt_one, fun u hu w hw ↦ ?_⟩
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    have hw1 : w = 1 := by
      fin_cases w
      · exact (hw (Finset.mem_singleton_self 0)).elim
      · rfl
    subst hu0; subst hw1
    rw [witnessOverlapReal_def, witnessOverlapReal_def,
      show (W 0 ∩ W 0).card = 2 by decide, show (W 0 ∩ W 1).card = 0 by decide]
    norm_num
  have hΔL : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp₀0 : 0 < (p₀ : ℝ) := by norm_num [p₀]
  have hp₀1 : (p₀ : ℝ) < 1 := by norm_num [p₀]
  let ρ : unitInterval :=
    ⟨(1 : ℝ) / ((2 : ℕ) : ℝ), div_nonneg hgap.pos.le (Nat.cast_nonneg 2),
      (div_le_one (Nat.cast_pos.mpr hL)).mpr hΔL⟩
  let A : Set (Fin 4 → Bool) := {z | z 0 = true ∧ z 1 = true}
  have hA : MeasurableSet A := by
    change MeasurableSet
      (((fun z : Fin 4 → Bool ↦ z 0) ⁻¹' {true}) ∩
        ((fun z : Fin 4 → Bool ↦ z 1) ⁻¹' {true}))
    exact ((measurable_pi_apply (0 : Fin 4)) (measurableSet_singleton true)).inter
      ((measurable_pi_apply (1 : Fin 4)) (measurableSet_singleton true))
  let A_coord : Fin 4 → Set Bool := fun k ↦ if k = 0 ∨ k = 1 then ({true} : Set Bool) else Set.univ
  have hA_pi : A = Set.univ.pi A_coord := by
    ext z
    simp only [A, A_coord, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ k
      fin_cases k <;> simp [h0, h1]
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
  let S : Set (Fin 2 → Fin 4 → Bool) := {z | z 1 0 = true}
  let dec : (Fin 2 → Fin 4 → Bool) → Fin 2 := fun z ↦ if z ∈ S then 1 else 0
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun z : Fin 2 → Fin 4 → Bool ↦ z 1 0) ⁻¹' {true})
    exact ((measurable_pi_apply (0 : Fin 4)).comp (measurable_pi_apply (1 : Fin 2)))
      (measurableSet_singleton true)
  have hdec : Measurable dec := Measurable.ite hS measurable_const measurable_const
  refine ⟨W, 2, 2, 4, 0, {0}, 1, 1, hL, hgap, hΔL, indicatorREWAEncoder W, 1, 0, p₀, 1 / 2, A, dec,
    hinj, rfl, huniform, Finset.singleton_nonempty 0, hw₀, hw₀_ov,
    isREWAEncoding_indicatorREWAEncoder W, hp₀0, hp₀1, by norm_num, by norm_num, hA, ?_, ?_,
    hdec, ?_⟩
  · let P_near : Measure (Fin 4 → Bool) :=
      MeasureTheory.Measure.pi fun _ : Fin 4 ↦
        ProbabilityTheory.bernoulliMeasure true false (neighborCollisionParam p₀ ρ)
    have : IsProbabilityMeasure P_near := by dsimp [P_near]; infer_instance
    have hP_near_A : P_near.real A = 9 / 16 := by
      have h2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
      have h3 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
      rw [hA_pi, Measure.real_def, Measure.pi_pi, Fin.prod_univ_four]
      simp only [A_coord, Fin.isValue, true_or, or_true, ↓reduceIte, h2, h3, measure_univ, mul_one]
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      have hval : ((neighborCollisionParam p₀ ρ : unitInterval) : ℝ) = 3 / 4 := by
        rw [coe_neighborCollisionParam]; norm_num [p₀, ρ]
      change ((neighborCollisionParam p₀ ρ : unitInterval) : ℝ) *
        ((neighborCollisionParam p₀ ρ : unitInterval) : ℝ) = 9 / 16
      rw [hval]; norm_num
    change P_near.real Aᶜ ≤ 1 / 2
    rw [MeasureTheory.probReal_compl_eq_one_sub hA, hP_near_A]
    norm_num
  · have h2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
    have h3 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
    rw [hA_pi, Measure.real_def, Measure.pi_pi, Fin.prod_univ_four]
    simp only [A_coord, Fin.isValue, true_or, or_true, ↓reduceIte, h2, h3, measure_univ, mul_one]
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    change ((p₀ : ℝ) * (p₀ : ℝ)) ≤ (1 / 2 : ℝ) / (2 : ℝ)
    norm_num [p₀]
  · intro i
    fin_cases i <;> dsimp
    · have hne0 : ({z | dec z ≠ (0 : Fin 2)} : Set (Fin 2 → Fin 4 → Bool)) = S := by
        ext z; by_cases hz : z ∈ S <;> simp [dec, hz]
      let rect0 : Fin 2 → Set (Fin 4 → Bool) := fun j ↦
        Set.univ.pi fun k : Fin 4 ↦ if j = 1 ∧ k = 0 then ({true} : Set Bool) else Set.univ
      have hS_pi : S = Set.univ.pi rect0 := by
        ext z
        simp only [S, rect0, Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro h j k
          fin_cases j <;> fin_cases k <;> simp [h]
        · intro h
          simpa using h 1 0
      rw [hne0, hS_pi, hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi,
        Fin.prod_univ_two]
      simp only [rect0, Measure.pi_pi, Fin.prod_univ_four]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hk1 : (1 : Fin 4) ≠ 0 := by decide
      have hk2 : (2 : Fin 4) ≠ 0 := by decide
      have hk3 : (3 : Fin 4) ≠ 0 := by decide
      simp only [h01, h10, hk1, hk2, hk3, and_false, false_and, and_self, ↓reduceIte,
        measure_univ, mul_one, one_mul]
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      change (p₀ : ℝ) ≤ 1 / 2
      norm_num [p₀]
    · have hne1 : ({z | dec z ≠ (1 : Fin 2)} : Set (Fin 2 → Fin 4 → Bool)) = Sᶜ := by
        ext z; by_cases hz : z ∈ S <;> simp [dec, hz]
      let rect1 : Fin 2 → Set (Fin 4 → Bool) := fun j ↦
        Set.univ.pi fun k : Fin 4 ↦ if j = 1 ∧ k = 0 then ({false} : Set Bool) else Set.univ
      have hSc_pi : Sᶜ = Set.univ.pi rect1 := by
        ext z
        simp only [S, rect1, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ_pi,
          Bool.not_eq_true]
        constructor
        · intro h j k
          fin_cases j <;> fin_cases k <;> simp [h]
        · intro h
          simpa using h 1 0
      rw [hne1, hSc_pi, hashChannelHypothesisMeasure_def, Measure.real_def, Measure.pi_pi,
        Fin.prod_univ_two]
      simp only [rect1, Measure.pi_pi, Fin.prod_univ_four]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hk1 : (1 : Fin 4) ≠ 0 := by decide
      have hk2 : (2 : Fin 4) ≠ 0 := by decide
      have hk3 : (3 : Fin 4) ≠ 0 := by decide
      simp only [h01, hk1, hk2, hk3, and_false, false_and, and_self, ↓reduceIte,
        measure_univ, mul_one, one_mul]
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
      change 1 - ((neighborCollisionParam p₀ ρ : unitInterval) : ℝ) ≤ 1 / 2
      rw [coe_neighborCollisionParam]
      norm_num [p₀, ρ]

end Papers.arxiv_2512_00378

end
