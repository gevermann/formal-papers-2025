module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.AsymptoticNormality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Quadratic Strong Law Preparation: Analytic Series, Kronecker's Lemma, and LIL Bounds

This module establishes the deterministic series, Kronecker averaging, and martingale concentration
lemmas supporting Theorem 3.4 (`\label{hsna_th_qsl}`) and Appendix D (`\label{app_hsna_th_qsl}`)
of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for
logistic regression"* (`arXiv:2512.01790v1`):

1. **Polylogarithmic series and Kronecker's lemma (`QuadraticStrongLawHelpers`)**:
   - Summability of $\sum_{j \ge 0} \frac{1}{(j+1)\log^2(j+2)}$ via comparison with
     $\frac{1}{\log(j+1)} - \frac{1}{\log(j+2)}$ (`summable_one_div_add_one_mul_log_sq`),
   - Kronecker's lemma (`kronecker_lemma_of_tendsto`),
   - Harmonic-logarithmic Cesàro averaging (`tendsto_inv_log_mul_sum_harmonic_weighted`),
   - Iterated-logarithmic Freedman–Borel–Cantelli law for bounded-increment martingales
     (`martingale_eventually_abs_le_const_mul_sqrt_log_log`) and $L^2$ martingale linear growth /
     convergence (`martingale_sq_integral_le`, `martingale_exists_ae_tendsto_of_sq_summable`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Polylogarithmic Series, Kronecker's Lemma, and Iterated-Logarithm Martingale Bound -/

section QuadraticStrongLawHelpers

lemma summable_one_div_add_one_mul_log_sq :
    Summable (fun j : ℕ ↦ (((j : ℝ) + 1) * (Real.log ((j : ℝ) + 2)) ^ 2)⁻¹) := by
  refine summable_of_sum_range_le
    (c := ((Real.log 2) ^ 2)⁻¹ + 2 / Real.log 2)
    (fun j ↦ by
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hj2 : (1 : ℝ) < (j : ℝ) + 2 := by linarith
      have hlog : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos hj2
      positivity) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Finset.range_zero, Finset.sum_empty]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn_pos
    rw [Nat.add_comm 1 m, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add]
    have hterm_le : ∀ k ∈ Finset.range m,
        ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 2)) ^ 2)⁻¹ ≤
          2 * ((Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((k : ℝ) + 3))⁻¹) := by
      intro k _
      have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith
      have hk2 : (1 : ℝ) < (k : ℝ) + 3 := by linarith
      have hlog_k2 : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos hk1
      have hlog_k3 : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos hk2
      let f : ℝ → ℝ := fun x ↦ -(Real.log x)⁻¹
      have hderiv : ∀ x ∈ Set.Icc ((k : ℝ) + 2) ((k : ℝ) + 3),
          HasDerivAt f ((x * (Real.log x) ^ 2)⁻¹) x := by
        intro x hx
        have hx_gt1 : (1 : ℝ) < x := lt_of_lt_of_le hk1 hx.1
        have hx_pos : 0 < x := by linarith
        have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx_gt1).ne'
        have h1 := ((Real.hasDerivAt_log hx_pos.ne').inv hlog_ne).neg
        convert h1 using 1
        field_simp [hx_pos.ne', hlog_ne]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f (by linarith : (k : ℝ) + 2 < (k : ℝ) + 3)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      have hc_gt1 : (1 : ℝ) < c := lt_trans hk1 hc_mem.1
      have hlog_c : 0 < Real.log c := Real.log_pos hc_gt1
      have hlog_c_le : Real.log c ≤ Real.log ((k : ℝ) + 3) :=
        Real.log_le_log (by linarith) hc_mem.2.le
      have hc_prod_le : c * (Real.log c) ^ 2 ≤
          2 * ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 2)) ^ 2) := by
        have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        have hcast2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
        rw [hcast1, hcast2]
        have h1 : c * (Real.log c) ^ 2 ≤ ((k : ℝ) + 3) * (Real.log ((k : ℝ) + 3)) ^ 2 :=
          mul_le_mul hc_mem.2.le
            (pow_le_pow_left₀ hlog_c.le hlog_c_le 2) (sq_nonneg _) (by linarith)
        have h2 : (k : ℝ) + 3 ≤ 2 * ((k : ℝ) + 2) := by linarith
        nlinarith [sq_pos_of_pos hlog_k3]
      have hdiff_eq : (Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((k : ℝ) + 3))⁻¹ =
          (c * (Real.log c) ^ 2)⁻¹ := by
        have hslope : (f ((k : ℝ) + 3) - f ((k : ℝ) + 2)) / (((k : ℝ) + 3) - ((k : ℝ) + 2)) =
            (Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((k : ℝ) + 3))⁻¹ := by
          dsimp only [f]
          ring
        rw [← hslope, ← hc_eq, (hderiv c (Set.Ioo_subset_Icc_self hc_mem)).deriv]
      rw [hdiff_eq]
      have hpos_lhs :
          0 < ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 2)) ^ 2) := by
        have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        have hcast2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
        rw [hcast1, hcast2]
        positivity
      rw [inv_le_comm₀ hpos_lhs (by positivity), _root_.mul_inv_rev, inv_inv]
      linarith [hc_prod_le]
    have htele : ∑ k ∈ Finset.range m,
        ((Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((k : ℝ) + 3))⁻¹) =
        (Real.log 2)⁻¹ - (Real.log ((m : ℝ) + 2))⁻¹ := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ (Real.log ((k : ℝ) + 2))⁻¹) m
      convert h using 3
      · push_cast; ring_nf
      · simp
    have hlog_m2 : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    calc (∑ k ∈ Finset.range m,
            ((((k + 1 : ℕ) : ℝ) + 1) * (Real.log (((k + 1 : ℕ) : ℝ) + 2)) ^ 2)⁻¹) +
          (1 * (Real.log 2) ^ 2)⁻¹
        ≤ (∑ k ∈ Finset.range m,
            2 * ((Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((k : ℝ) + 3))⁻¹)) +
          ((Real.log 2) ^ 2)⁻¹ := by
            rw [one_mul]
            exact add_le_add_left (Finset.sum_le_sum hterm_le) _
      _ = 2 * ((Real.log 2)⁻¹ - (Real.log ((m : ℝ) + 2))⁻¹) + ((Real.log 2) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum, htele]
      _ ≤ ((Real.log 2) ^ 2)⁻¹ + 2 / Real.log 2 := by
            have hinv_nn : 0 ≤ (Real.log ((m : ℝ) + 2))⁻¹ := inv_nonneg.mpr hlog_m2.le
            rw [div_eq_mul_inv]
            linarith

/-- **Kronecker's lemma**: if $b_j > 0$ is nondecreasing with $b_n \to +\infty$ and
$\sum_{j=0}^{n-1} u_j / b_j$ converges to a finite limit as $n \to \infty$, then
$b_n^{-1} \sum_{j=0}^{n-1} u_j \to 0$. -/
lemma kronecker_lemma_of_tendsto {u b : ℕ → ℝ} (hb_pos : ∀ j : ℕ, 0 < b j)
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) {L : ℝ}
    (hs : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, u j / b j) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (b n)⁻¹ * ∑ j ∈ Finset.range n, u j) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, u j / b j
  have hs0 : s 0 = 0 := by simp [s]
  have hu_eq : ∀ j : ℕ, u j = b j * (s (j + 1) - s j) := fun j ↦ by
    have hdiff : s (j + 1) - s j = u j / b j := by simp [s, Finset.sum_range_succ]
    rw [hdiff, mul_div_cancel₀ _ (hb_pos j).ne']
  have habal : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range n, u j =
        b (n - 1) * (s n - L) -
          (∑ j ∈ Finset.Ico 1 n, (b j - b (j - 1)) * (s j - L)) + b 0 * L := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero =>
      simp only [add_zero, Nat.sub_self, Finset.range_one, Finset.sum_singleton,
        Finset.Ico_self, Finset.sum_empty, sub_zero, hu_eq 0, hs0]
      ring
    | succ k ih =>
      have hsub_eq : 1 + k + 1 - 1 = 1 + k := by omega
      have hico : Finset.Ico 1 (1 + k + 1) = insert (1 + k) (Finset.Ico 1 (1 + k)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [← add_assoc, Finset.sum_range_succ, ih, hsub_eq, hico,
        Finset.sum_insert (by simp), hu_eq (1 + k)]
      ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hs (ε / 4) (by linarith))
  let N : ℕ := max N₁ 1
  let C_init : ℝ :=
    (∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * |s j - L|) + |b 0 * L|
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hb_top.eventually (eventually_gt_atTop (2 * C_init / ε + 1)))
  filter_upwards [eventually_ge_atTop (max N N₂)] with n hn
  have hn_N : N ≤ n := (le_max_left _ _).trans hn
  have hn_N₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn_N
  have hbn_pos : 0 < b n := hb_pos n
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hbn_pos), habal n hn1]
  have hsplit_ico : Finset.Ico 1 n = Finset.Ico 1 N ∪ Finset.Ico N n :=
    (Finset.Ico_union_Ico_eq_Ico (le_max_right N₁ 1) hn_N).symm
  have hdisj_ico : Disjoint (Finset.Ico 1 N) (Finset.Ico N n) :=
    Finset.Ico_disjoint_Ico_consecutive 1 N n
  have htail_ico :
      |∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L)| ≤ (ε / 4) * b n := by
    calc |∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L)|
        ≤ ∑ j ∈ Finset.Ico N n, |(b j - b (j - 1)) * (s j - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (ε / 4) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.sub_le j 1)))]
          have hj_N₁ : N₁ ≤ j := (le_max_left N₁ 1).trans (Finset.mem_Ico.mp hj).1
          have hdist := hN₁ j hj_N₁
          rw [Real.dist_eq] at hdist
          exact mul_le_mul_of_nonneg_left hdist.le (sub_nonneg.mpr (hb_mono (Nat.sub_le j 1)))
      _ = (∑ j ∈ Finset.Ico N n, (b j - b (j - 1))) * (ε / 4) := by rw [Finset.sum_mul]
      _ ≤ b n * (ε / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have htele : ∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) ≤ b n := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn_N
            clear hn hn_N hn_N₂ hn1 hbn_pos hsplit_ico hdisj_ico
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simp only [add_zero, Finset.Ico_self, Finset.sum_empty]; exact (hb_pos N).le
            · suffices hsub_tele : ∀ m, 1 ≤ m →
                  ∑ j ∈ Finset.Ico N (N + m), (b j - b (j - 1)) ≤
                    b (N + m - 1) - b (N - 1) by
                have h1 := hsub_tele k hk_pos
                have h2 : b (N + k - 1) ≤ b (N + k) := hb_mono (Nat.sub_le _ 1)
                linarith [(hb_pos (N - 1)).le]
              intro m hm
              induction m, hm using Nat.le_induction with
              | base =>
                have hico1 : Finset.Ico N (N + 1) = {N} := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
                rw [hico1, Finset.sum_singleton]
                simp
              | succ m hm ihm =>
                have hico_m : Finset.Ico N (N + (m + 1)) =
                    insert (N + m) (Finset.Ico N (N + m)) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hico_m, Finset.sum_insert (by simp)]
                have heq1 : N + (m + 1) - 1 = N + m := by omega
                have heq2 : N + m - 1 + 1 = N + m := by omega
                rw [heq1]
                linarith [ihm]
          exact htele
      _ = (ε / 4) * b n := by ring
  have hfirst_term : |b (n - 1) * (s n - L)| ≤ (ε / 4) * b n := by
    rw [abs_mul, abs_of_pos (hb_pos (n - 1))]
    have hdist := hN₁ n ((le_max_left N₁ 1).trans hn_N)
    rw [Real.dist_eq] at hdist
    calc b (n - 1) * |s n - L|
        ≤ b n * (ε / 4) := mul_le_mul (hb_mono (Nat.sub_le n 1)) hdist.le (abs_nonneg _) hbn_pos.le
      _ = (ε / 4) * b n := by ring
  have hinit_term :
      |∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L)| + |b 0 * L| ≤ C_init := by
    dsimp only [C_init]
    refine add_le_add_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) _
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.sub_le j 1)))]
  have hnum_le :
      |b (n - 1) * (s n - L) -
        (∑ j ∈ Finset.Ico 1 n, (b j - b (j - 1)) * (s j - L)) + b 0 * L| ≤
      (ε / 2) * b n + C_init := by
    rw [hsplit_ico, Finset.sum_union hdisj_ico]
    calc |b (n - 1) * (s n - L) -
            ((∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L)) +
              ∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L)) + b 0 * L|
        ≤ |b (n - 1) * (s n - L)| +
            |∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L)| +
            (|∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L)| + |b 0 * L|) := by
          have h1 := abs_add_le
            (b (n - 1) * (s n - L) -
              ((∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L)) +
                ∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L))) (b 0 * L)
          have h2 := abs_sub (b (n - 1) * (s n - L))
            ((∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L)) +
              ∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L))
          have h3 := abs_add_le
            (∑ j ∈ Finset.Ico 1 N, (b j - b (j - 1)) * (s j - L))
            (∑ j ∈ Finset.Ico N n, (b j - b (j - 1)) * (s j - L))
          linarith
      _ ≤ (ε / 4) * b n + (ε / 4) * b n + C_init :=
          add_le_add (add_le_add hfirst_term htail_ico) hinit_term
      _ = (ε / 2) * b n + C_init := by ring
  have hC_div : (b n)⁻¹ * C_init < ε / 2 := by
    have hC_nn : 0 ≤ C_init := by
      dsimp only [C_init]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.sub_le j 1))) (abs_nonneg _)) (abs_nonneg _)
    have hbn_gt := hN₂ n hn_N₂
    rw [inv_mul_eq_div, div_lt_iff₀ hbn_pos]
    have h1 : 2 * C_init / ε < b n := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  calc (b n)⁻¹ * |b (n - 1) * (s n - L) -
          (∑ j ∈ Finset.Ico 1 n, (b j - b (j - 1)) * (s j - L)) + b 0 * L|
      ≤ (b n)⁻¹ * ((ε / 2) * b n + C_init) :=
        mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hbn_pos.le)
    _ = ε / 2 + (b n)⁻¹ * C_init := by
        rw [mul_add, ← mul_assoc, mul_comm (b n)⁻¹ (ε / 2), mul_assoc,
          inv_mul_cancel₀ hbn_pos.ne', mul_one]
    _ < ε := by linarith

/-- **Harmonic-logarithmic Cesàro convergence**: if $c_j \to c$ as $j \to \infty$, then
$(\log n)^{-1} \sum_{j=0}^{n-1} \frac{c_j}{j + 1} \to c$. -/
lemma tendsto_inv_log_mul_sum_harmonic_weighted {c_seq : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto c_seq atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, c_seq j / ((j : ℝ) + 1))
      atTop (𝓝 c) := by
  have hharm_bounds : ∀ (n : ℕ), 2 ≤ n →
      Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ ∧
      ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero =>
      simp only [add_zero, Nat.cast_ofNat]
      have hsum2 : ∑ j ∈ Finset.range 2, (((j : ℝ) + 1))⁻¹ = 3 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      rw [hsum2]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        rw [Real.log_inv] at h
        linarith
      have hlog2_le : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hlog32_le : Real.log (3 / 2) ≤ 1 / 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hlog3_eq : Real.log (2 + 1) = Real.log 2 + Real.log (3 / 2) := by
        rw [← Real.log_mul two_ne_zero (by norm_num)]
        norm_num
      exact ⟨by linarith, by linarith⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hpos1 : (0 : ℝ) < (2 + k : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((2 + k + 1 : ℕ) : ℝ) = ((2 + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [← add_assoc, Finset.sum_range_succ, hcast]
      have hlog_diff1 : Real.log (((2 + k : ℕ) : ℝ) + 1) - Real.log ((2 + k : ℕ) : ℝ) =
          Real.log (1 + (((2 + k : ℕ) : ℝ))⁻¹) := by
        rw [← Real.log_div (by linarith) hpos1.ne']
        congr 1
        field_simp [hpos1.ne']
      have hlog_diff2 : Real.log (((2 + k : ℕ) : ℝ) + 1 + 1) - Real.log (((2 + k : ℕ) : ℝ) + 1) =
          Real.log (1 + (((2 + k : ℕ) : ℝ) + 1)⁻¹) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        congr 1
        field_simp [(by linarith : ((2 + k : ℕ) : ℝ) + 1 ≠ 0)]
      have hlog_upper2 :
          Real.log (1 + (((2 + k : ℕ) : ℝ) + 1)⁻¹) ≤ (((2 + k : ℕ) : ℝ) + 1)⁻¹ := by
        have h := Real.log_le_sub_one_of_pos
          (by positivity : 0 < 1 + (((2 + k : ℕ) : ℝ) + 1)⁻¹)
        linarith
      have hlog_lower1 : (((2 + k : ℕ) : ℝ) + 1)⁻¹ ≤ Real.log (1 + (((2 + k : ℕ) : ℝ))⁻¹) := by
        have hpos_arg : 0 < (1 + (((2 + k : ℕ) : ℝ))⁻¹)⁻¹ := by positivity
        have h := Real.log_le_sub_one_of_pos hpos_arg
        rw [Real.log_inv] at h
        have hinv_eq : (1 + (((2 + k : ℕ) : ℝ))⁻¹)⁻¹ =
            ((2 + k : ℕ) : ℝ) / (((2 + k : ℕ) : ℝ) + 1) := by
          field_simp [hpos1.ne', (by linarith : ((2 + k : ℕ) : ℝ) + 1 ≠ 0)]
        rw [hinv_eq] at h
        have hsub_eq : ((2 + k : ℕ) : ℝ) / (((2 + k : ℕ) : ℝ) + 1) - 1 =
            -(((2 + k : ℕ) : ℝ) + 1)⁻¹ := by
          field_simp [(by linarith : ((2 + k : ℕ) : ℝ) + 1 ≠ 0)]
          ring
        linarith
      have h_step1 : Real.log (((2 + k : ℕ) : ℝ) + 1 + 1) ≤
          (∑ x ∈ Finset.range (2 + k), (((x : ℝ) + 1))⁻¹) + (((2 + k : ℕ) : ℝ) + 1)⁻¹ := by
        calc Real.log (((2 + k : ℕ) : ℝ) + 1 + 1)
            = Real.log (((2 + k : ℕ) : ℝ) + 1) +
                Real.log (1 + (((2 + k : ℕ) : ℝ) + 1)⁻¹) := by
              linarith [hlog_diff2]
          _ ≤ (∑ x ∈ Finset.range (2 + k), (((x : ℝ) + 1))⁻¹) + (((2 + k : ℕ) : ℝ) + 1)⁻¹ :=
              add_le_add ih1 hlog_upper2
      have h_step2 : (∑ x ∈ Finset.range (2 + k), (((x : ℝ) + 1))⁻¹) + (((2 + k : ℕ) : ℝ) + 1)⁻¹ ≤
          1 + Real.log (((2 + k : ℕ) : ℝ) + 1) := by
        calc (∑ x ∈ Finset.range (2 + k), (((x : ℝ) + 1))⁻¹) + (((2 + k : ℕ) : ℝ) + 1)⁻¹
            ≤ (1 + Real.log ((2 + k : ℕ) : ℝ)) + Real.log (1 + (((2 + k : ℕ) : ℝ))⁻¹) :=
              add_le_add ih2 hlog_lower1
          _ = 1 + Real.log (((2 + k : ℕ) : ℝ) + 1) := by
              linarith [hlog_diff1]
      exact ⟨h_step1, h_step2⟩
  have hharm_ratio :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹)
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_inv_atTop_zero.comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
        simpa using hlim)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hlog_le_succ : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      calc (1 : ℝ) = (Real.log (n : ℝ))⁻¹ * Real.log (n : ℝ) :=
            (inv_mul_cancel₀ hlog_pos.ne').symm
        _ ≤ (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (hlog_le_succ.trans (hharm_bounds n hn).1)
              (inv_nonneg.mpr hlog_pos.le)
    · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      calc (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹
          ≤ (Real.log (n : ℝ))⁻¹ * (1 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hharm_bounds n hn).2 (inv_nonneg.mpr hlog_pos.le)
        _ = (Real.log (n : ℝ))⁻¹ + 1 := by
            rw [mul_add, mul_one, inv_mul_cancel₀ hlog_pos.ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc (ε / 4) (by linarith))
  let C_init : ℝ := ∑ j ∈ Finset.range N₁, |c_seq j - c| / ((j : ℝ) + 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hharm_ratio 1 zero_lt_one)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (4 * C_init / ε + 2)))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hharm_ratio (ε / (4 * (|c| + 1))) (by positivity))
  filter_upwards [eventually_ge_atTop (max (max N₁ N₂) (max N₃ (max N₄ 2)))] with n hn
  have hn_N₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_N₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_N₃ : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_N₄ : N₄ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_right _ _).trans hn)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hharm_le2 :
      (Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ ≤ 2 := by
    have hd := hN₂ n hn_N₂
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hsplit : Finset.range n = Finset.range N₁ ∪ Finset.Ico N₁ n := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range N₁) (Finset.Ico N₁ n) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt.mpr (Finset.mem_Ico.mp hx2).1 (Finset.mem_range.mp hx1)
  have hdiff_id :
      (Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, c_seq j / ((j : ℝ) + 1)) - c =
      (Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (c_seq j - c) / ((j : ℝ) + 1)) +
        c * ((Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) - 1) := by
    have hsum_split : ∑ j ∈ Finset.range n, c_seq j / ((j : ℝ) + 1) =
        (∑ j ∈ Finset.range n, (c_seq j - c) / ((j : ℝ) + 1)) +
          c * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_split]
    ring
  rw [Real.dist_eq, hdiff_id]
  have hterm1 :
      |(Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (c_seq j - c) / ((j : ℝ) + 1)| ≤
      (Real.log (n : ℝ))⁻¹ * C_init + ε / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlog_pos), hsplit, Finset.sum_union hdisj]
    have htail :
        |∑ j ∈ Finset.Ico N₁ n, (c_seq j - c) / ((j : ℝ) + 1)| ≤
        (ε / 4) * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ := by
      calc |∑ j ∈ Finset.Ico N₁ n, (c_seq j - c) / ((j : ℝ) + 1)|
          ≤ ∑ j ∈ Finset.Ico N₁ n, |(c_seq j - c) / ((j : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico N₁ n, (ε / 4) * (((j : ℝ) + 1))⁻¹ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [div_eq_mul_inv, abs_mul,
              abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (j : ℝ) + 1))]
            have hd := hN₁ j (Finset.mem_Ico.mp hj).1
            rw [Real.dist_eq] at hd
            exact mul_le_mul_of_nonneg_right hd.le (by positivity)
        _ ≤ ∑ j ∈ Finset.range n, (ε / 4) * (((j : ℝ) + 1))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              (fun _ _ _ ↦ by positivity)
        _ = (ε / 4) * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹ := by rw [← Finset.mul_sum]
    have hhead : |∑ j ∈ Finset.range N₁, (c_seq j - c) / ((j : ℝ) + 1)| ≤ C_init := by
      dsimp only [C_init]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    calc (Real.log (n : ℝ))⁻¹ *
            |(∑ j ∈ Finset.range N₁, (c_seq j - c) / ((j : ℝ) + 1)) +
              ∑ j ∈ Finset.Ico N₁ n, (c_seq j - c) / ((j : ℝ) + 1)|
        ≤ (Real.log (n : ℝ))⁻¹ *
            (C_init + (ε / 4) * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhead htail))
            (inv_nonneg.mpr hlog_pos.le)
      _ = (Real.log (n : ℝ))⁻¹ * C_init +
            (ε / 4) * ((Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) := by
          ring
      _ ≤ (Real.log (n : ℝ))⁻¹ * C_init + (ε / 4) * 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hharm_le2 (by positivity)) _
      _ = (Real.log (n : ℝ))⁻¹ * C_init + ε / 2 := by ring
  have hC_lt : (Real.log (n : ℝ))⁻¹ * C_init < ε / 4 := by
    have hC_nn : 0 ≤ C_init :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (by positivity)
    have hlog_gt := hN₃ n hn_N₃
    dsimp only [Function.comp_apply] at hlog_gt
    rw [inv_mul_eq_div, div_lt_iff₀ hlog_pos]
    have h1 : 4 * C_init / ε < Real.log (n : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hterm2 :
      |c * ((Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) - 1)| < ε / 4 := by
    rw [abs_mul]
    have hd := hN₄ n hn_N₄
    rw [Real.dist_eq] at hd
    have h1 : |c| * |(Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) - 1| ≤
        |c| * (ε / (4 * (|c| + 1))) :=
      mul_le_mul_of_nonneg_left hd.le (abs_nonneg c)
    have h2 : |c| * (ε / (4 * (|c| + 1))) < ε / 4 := by
      have hc1 : 0 < |c| + 1 := by positivity
      calc |c| * (ε / (4 * (|c| + 1)))
          = (|c| / (|c| + 1)) * (ε / 4) := by field_simp [hc1.ne']
        _ < 1 * (ε / 4) :=
            mul_lt_mul_of_pos_right ((div_lt_one hc1).mpr (by linarith)) (by linarith)
        _ = ε / 4 := one_mul _
    linarith
  calc |(Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (c_seq j - c) / ((j : ℝ) + 1)) +
          c * ((Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) - 1)|
      ≤ |(Real.log (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (c_seq j - c) / ((j : ℝ) + 1)| +
          |c * ((Real.log (n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, (((j : ℝ) + 1))⁻¹) - 1)| :=
        abs_add_le _ _
    _ < ((Real.log (n : ℝ))⁻¹ * C_init + ε / 2) + ε / 4 := by linarith
    _ < ε := by linarith

/-- **Iterated-logarithm Freedman–Borel–Cantelli bound** for a bounded-increment martingale:
if $(X_n)_{n \ge 0}$ is a real-valued martingale starting at $0$ with $|X_{k+1} - X_k| \le b$ a.s.,
then $|X_n| \le 8 b \sqrt{n \log(\log n + 2)}$ eventually almost surely. -/
lemma martingale_eventually_abs_le_const_mul_sqrt_log_log {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : LogisticRegressionModel d Ω) {X : ℕ → Ω → ℝ} {b : ℝ}
    (hX : Martingale X M.ℱ M.μ) (hX0 : X 0 =ᵐ[M.μ] 0) (hb_pos : 0 < b)
    (hb : ∀ k : ℕ, ∀ᵐ ω ∂M.μ, |X (k + 1) ω - X k ω| ≤ b) :
    ∀ᵐ ω ∂M.μ, ∀ᶠ n : ℕ in atTop,
      |X n ω| ≤ 8 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
  have hpqv_le : ∀ N : ℕ, ∀ᵐ ω ∂M.μ,
      predictableQuadVariation X M.ℱ M.μ N ω ≤ (N : ℝ) * b ^ 2 := by
    intro N
    have hstep : ∀ k : ℕ, ∀ᵐ ω ∂M.μ,
        M.μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | M.ℱ k] ω ≤ b ^ 2 := by
      intro k
      have hint_sq : Integrable (fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2) M.μ := by
        refine Integrable.of_bound
          ((((hX.stronglyAdapted (k + 1)).mono (M.ℱ.le (k + 1))).sub
            ((hX.stronglyAdapted k).mono (M.ℱ.le k))).norm.pow 2).aestronglyMeasurable
          (b ^ 2) ?_
        filter_upwards [hb k] with ω' hω'
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hb_pos]; exact hω')
      have hmono := condExp_mono (m := M.ℱ k) hint_sq (integrable_const (b ^ 2))
        (by
          filter_upwards [hb k] with ω' hω'
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hb_pos]; exact hω'))
      filter_upwards [hmono] with ω' hω'
      rw [condExp_const (M.ℱ.le k) (b ^ 2)] at hω'
      exact hω'
    have hall : ∀ᵐ ω ∂M.μ, ∀ k : Fin N,
        M.μ[fun ω' ↦ ‖X (k.1 + 1) ω' - X k.1 ω'‖ ^ 2 | M.ℱ k.1] ω ≤ b ^ 2 :=
      ae_all_iff.mpr fun k ↦ hstep k.1
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_def]
    calc ∑ k ∈ Finset.range N, M.μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | M.ℱ k] ω
        ≤ ∑ _ ∈ Finset.range N, b ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
      _ = (N : ℝ) * b ^ 2 := by simp [nsmul_eq_mul]
  have hpqv_mono : ∀ {n N : ℕ}, n ≤ N → ∀ᵐ ω ∂M.μ,
      predictableQuadVariation X M.ℱ M.μ n ω ≤ predictableQuadVariation X M.ℱ M.μ N ω := by
    intro n N hnN
    have hall : ∀ᵐ ω ∂M.μ, ∀ k : Fin N,
        0 ≤ M.μ[fun ω' ↦ ‖X (k.1 + 1) ω' - X k.1 ω'‖ ^ 2 | M.ℱ k.1] ω :=
      ae_all_iff.mpr fun k ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_def, predictableQuadVariation_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
      fun k hk _ ↦ hω ⟨k, Finset.mem_range.mp hk⟩
  let E : ℕ → Set Ω := fun m ↦
    {ω | ∃ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
      4 * b * Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) ≤ |X n ω|}
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ by
    have heq : E m = ⋃ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1)),
        {ω | 4 * b * Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) ≤ |X n ω|} := by
      ext ω
      simp [E]
    rw [heq]
    refine Finset.measurableSet_biUnion (Finset.Icc (2 ^ m) (2 ^ (m + 1))) fun n _ ↦ ?_
    exact measurableSet_le measurable_const
      ((hX.stronglyAdapted n).mono (M.ℱ.le n)).norm.measurable
  have hE_bound : ∀ m ≥ 1, M.μ (E m) ≤ ENNReal.ofReal (2 * (((m : ℝ) + 2) ^ 2)⁻¹) := by
    intro m hm
    let N : ℕ := 2 ^ (m + 1)
    let v : ℝ := (N : ℝ) * b ^ 2
    let ε : ℝ := 4 * b * Real.sqrt ((N : ℝ) * Real.log ((m : ℝ) + 2))
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog_pos : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
      have : 4 ≤ N := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hv_pos : 0 < v := mul_pos hN_pos (sq_pos_of_pos hb_pos)
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have hfreedman := hX.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      hX0 hb_pos.le hb hε_nn hv_pos
    have hmono_all : ∀ᵐ ω ∂M.μ, ∀ k : Fin (N + 1),
        predictableQuadVariation X M.ℱ M.μ k.1 ω ≤ predictableQuadVariation X M.ℱ M.μ N ω :=
      ae_all_iff.mpr fun k ↦ by
        by_cases hkN : k.1 ≤ N
        · exact hpqv_mono hkN
        · exact .of_forall fun _ ↦ by omega
    have hsub_set : E m ⊆
        ({ω | ∃ n : ℕ, ε ≤ |X n ω| ∧ predictableQuadVariation X M.ℱ M.μ n ω ≤ v} ∪
          {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v}) ∪
          {ω | ¬ ∀ k : Fin (N + 1),
            predictableQuadVariation X M.ℱ M.μ k.1 ω ≤ predictableQuadVariation X M.ℱ M.μ N ω} := by
      intro ω hω
      by_cases hm_all : ∀ k : Fin (N + 1),
          predictableQuadVariation X M.ℱ M.μ k.1 ω ≤ predictableQuadVariation X M.ℱ M.μ N ω
      · by_cases hvN : predictableQuadVariation X M.ℱ M.μ N ω ≤ v
        · obtain ⟨n, hn_icc, hn_ge⟩ := hω
          have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_icc).2
          exact Or.inl (Or.inl ⟨n, hn_ge, (hm_all ⟨n, Nat.lt_succ_of_le hn_le⟩).trans hvN⟩)
        · exact Or.inl (Or.inr hvN)
      · exact Or.inr hm_all
    have hnull_v : M.μ {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} = 0 :=
      ae_iff.mp (hpqv_le N)
    have hnull_mono : M.μ {ω | ¬ ∀ k : Fin (N + 1),
        predictableQuadVariation X M.ℱ M.μ k.1 ω ≤ predictableQuadVariation X M.ℱ M.μ N ω} = 0 :=
      ae_iff.mp hmono_all
    have hreal_le : M.μ.real (E m) ≤ 2 * (((m : ℝ) + 2) ^ 2)⁻¹ := by
      have h1 : M.μ.real (E m) ≤
          M.μ.real {ω | ∃ n : ℕ, ε ≤ |X n ω| ∧ predictableQuadVariation X M.ℱ M.μ n ω ≤ v} +
            M.μ.real {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} +
            M.μ.real {ω | ¬ ∀ k : Fin (N + 1),
              predictableQuadVariation X M.ℱ M.μ k.1 ω ≤
                predictableQuadVariation X M.ℱ M.μ N ω} :=
        (measureReal_mono hsub_set).trans
          ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
      have h2 : M.μ.real {ω | ¬ predictableQuadVariation X M.ℱ M.μ N ω ≤ v} = 0 := by
        rw [Measure.real, hnull_v, ENNReal.toReal_zero]
      have h3 : M.μ.real {ω | ¬ ∀ k : Fin (N + 1),
          predictableQuadVariation X M.ℱ M.μ k.1 ω ≤
            predictableQuadVariation X M.ℱ M.μ N ω} = 0 := by
        rw [Measure.real, hnull_mono, ENNReal.toReal_zero]
      rw [h2, h3, add_zero, add_zero] at h1
      have hm_le_N : (m : ℝ) + 2 ≤ (N : ℝ) := by
        have hnat : m + 2 ≤ 2 ^ (m + 1) := by
          clear h1 h2 h3 hnull_v hnull_mono hsub_set hmono_all hfreedman hε_nn hv_pos hN_pos
            hN_ge4 hlog_pos hm1 hm
          induction m with
          | zero => norm_num
          | succ k ih =>
            have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            calc k + 1 + 2 = (k + 2) + 1 := by ring
              _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih hk
              _ = 2 ^ (k + 1 + 1) := by rw [pow_succ]; ring
        exact_mod_cast hnat
      have hlog_le_N : Real.log ((m : ℝ) + 2) ≤ (N : ℝ) :=
        (Real.log_le_self (by positivity)).trans hm_le_N
      have hsqrt_le_N : Real.sqrt ((N : ℝ) * Real.log ((m : ℝ) + 2)) ≤ (N : ℝ) := by
        have h1' : (N : ℝ) * Real.log ((m : ℝ) + 2) ≤ (N : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt ((N : ℝ) * Real.log ((m : ℝ) + 2))
            ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
      have hD_le : v + b * ε / 3 ≤ 4 * (N : ℝ) * b ^ 2 := by
        dsimp only [v, ε]
        nlinarith [sq_pos_of_pos hb_pos]
      have hD_pos : 0 < v + b * ε / 3 := by positivity
      have hexp_arg : 2 * Real.log ((m : ℝ) + 2) ≤ ε ^ 2 / (2 * (v + b * ε / 3)) := by
        rw [le_div_iff₀ (by positivity)]
        have hε_sq : ε ^ 2 = 16 * b ^ 2 * ((N : ℝ) * Real.log ((m : ℝ) + 2)) := by
          dsimp only [ε]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hlog_pos.le)]
          ring
        rw [hε_sq]
        nlinarith [mul_nonneg hN_pos.le hlog_pos.le, sq_pos_of_pos hb_pos]
      have hexp_le :
          Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) ≤ (((m : ℝ) + 2) ^ 2)⁻¹ := by
        have hneg : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -Real.log (((m : ℝ) + 2) ^ 2) := by
          rw [Real.log_pow]
          push_cast
          linarith [show -ε ^ 2 / (2 * (v + b * ε / 3)) =
            -(ε ^ 2 / (2 * (v + b * ε / 3))) from by ring]
        calc Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3)))
            ≤ Real.exp (-Real.log (((m : ℝ) + 2) ^ 2)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log (((m : ℝ) + 2) ^ 2)))⁻¹ := Real.exp_neg _
          _ = (((m : ℝ) + 2) ^ 2)⁻¹ := by rw [Real.exp_log (by positivity)]
      exact h1.trans (hfreedman.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two))
    rw [← ofReal_measureReal (measure_ne_top M.μ (E m))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsum_top : (∑' m : ℕ, M.μ (E m)) ≠ ⊤ := by
    have hs2 : Summable (fun m : ℕ ↦ 2 * (((m : ℝ) + 2) ^ 2)⁻¹) := by
      have hs1 : Summable (fun m : ℕ ↦ (((m : ℝ) + 2) ^ 2)⁻¹) := by
        refine summable_of_sum_range_le (c := 1) (fun _ ↦ by positivity) fun n ↦ ?_
        have hterm : ∀ k ∈ Finset.range n,
            (((k : ℝ) + 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          intro k _
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hsub : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
              (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
            field_simp [hk1.ne', hk2.ne']
            ring
          rw [hsub, inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith
        have htele : ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) =
            1 - ((n : ℝ) + 1)⁻¹ := by
          have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) n
          convert h using 3
          · push_cast; ring_nf
          · simp
        calc ∑ k ∈ Finset.range n, (((k : ℝ) + 2) ^ 2)⁻¹
            ≤ ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) :=
              Finset.sum_le_sum hterm
          _ = 1 - ((n : ℝ) + 1)⁻¹ := htele
          _ ≤ 1 := sub_le_self _ (by positivity)
      exact hs1.mul_left 2
    have htail_le : (∑' k : ℕ, M.μ (E (k + 1))) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹) :=
      tsum_le_tsum fun k ↦ hE_bound (k + 1) (by omega)
    have htail_eq :
        (∑' k : ℕ, ENNReal.ofReal (2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹)) =
          ENNReal.ofReal (∑' k : ℕ, 2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (inv_nonneg.mpr (sq_nonneg _)))
        (hs2.comp_injective (add_left_injective 1))).symm
    have htail_lt : (∑' k : ℕ, M.μ (E (k + 1))) < ⊤ :=
      htail_le.trans_lt (htail_eq ▸ ENNReal.ofReal_lt_top)
    have hsplit_tsum : (∑' m : ℕ, M.μ (E m)) = M.μ (E 0) + ∑' k : ℕ, M.μ (E (k + 1)) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
      refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
      · rcases n with _ | n
        · simp
        · rw [Finset.sum_range_succ', add_comm]
          exact le_iSup_of_le n le_rfl
      · calc M.μ (E 0) + ∑ i ∈ Finset.range n, M.μ (E (i + 1))
            = ∑ i ∈ Finset.range n, M.μ (E (i + 1)) + M.μ (E 0) := add_comm _ _
          _ = ∑ i ∈ Finset.range (n + 1), M.μ (E i) :=
              (Finset.sum_range_succ' (fun i ↦ M.μ (E i)) n).symm
          _ ≤ ⨆ m : ℕ, ∑ i ∈ Finset.range m, M.μ (E i) :=
              le_iSup (fun m ↦ ∑ i ∈ Finset.range m, M.μ (E i)) (n + 1)
    rw [hsplit_tsum]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top M.μ (E 0), htail_lt.ne⟩
  have hbc := measure_limsup_atTop_eq_zero hsum_top
  rw [limsup_eq_iInf_iSup_of_nat] at hbc
  have hae_not : ∀ᵐ ω ∂M.μ, ω ∉ ⋂ m : ℕ, ⋃ i ≥ m, E i := by
    rw [ae_iff]
    simp only [not_not]
    exact hbc
  filter_upwards [hae_not] with ω hω
  simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨m₀, hm₀⟩ := hω
  refine eventually_atTop.mpr ⟨2 ^ (max m₀ 1), fun n hn ↦ ?_⟩
  have hn_ge2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ max m₀ 1 :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ max m₀ 1 := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    exact this.trans hn
  let m : ℕ := Nat.log 2 n
  have hm_ge_m₀ : m₀ ≤ m :=
    (le_max_left m₀ 1).trans ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn)
  have hm_ge1 : 1 ≤ m :=
    (le_max_right m₀ 1).trans ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn)
  have hm_pow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnot_Em := hm₀ m hm_ge_m₀
  dsimp only [E, Set.mem_ofPred_eq] at hnot_Em
  push Not at hnot_Em
  have hlt := hnot_Em n (Finset.mem_Icc.mpr ⟨hm_pow_le, hn_lt_pow.le⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 ^ (m + 1) ≤ 2 * n := by rw [pow_succ]; omega
    exact_mod_cast this
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_of_two_le 2 le_rfl
  have hlog_n_ge : (m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    calc (m : ℝ) * Real.log 2 = Real.log (((2 ^ m : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Real.log_pow]; push_cast; rfl
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hpow_pos (by exact_mod_cast hm_pow_le)
  have hm2_le : (m : ℝ) + 2 ≤ 2 * (Real.log (n : ℝ) + 2) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hlog_m2_le : Real.log ((m : ℝ) + 2) ≤ 2 * Real.log (Real.log (n : ℝ) + 2) := by
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : Real.log ((m : ℝ) + 2) ≤ Real.log (2 * (Real.log (n : ℝ) + 2)) :=
      Real.log_le_log (by positivity) hm2_le
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    have hlog2_le : Real.log 2 ≤ Real.log (Real.log (n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsqrt_le :
      Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) ≤
        2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_nn2 : 0 ≤ Real.log (Real.log (n : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 2))
        ≤ Real.sqrt ((2 * (n : ℝ)) * (2 * Real.log (Real.log (n : ℝ) + 2))) :=
          Real.sqrt_le_sqrt (mul_le_mul h2m1_le hlog_m2_le
            (Real.log_nonneg (by linarith)) (by positivity))
      _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1; ring
      _ = 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc |X n ω| ≤ 4 * b * Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) := hlt.le
    _ ≤ 4 * b * (2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 8 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2)) := by ring

/-- Second-moment linear growth $\mathbb{E}[X_n^2] \le b^2 n$ for a bounded-increment martingale
starting at $0$. -/
lemma martingale_sq_integral_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : LogisticRegressionModel d Ω) {X : ℕ → Ω → ℝ} {b : ℝ}
    (hX : Martingale X M.ℱ M.μ) (hX0 : X 0 =ᵐ[M.μ] 0) (hb_nn : 0 ≤ b)
    (hb : ∀ k : ℕ, ∀ᵐ ω ∂M.μ, |X (k + 1) ω - X k ω| ≤ b) :
    ∀ n : ℕ, Integrable (fun ω ↦ X n ω ^ 2) M.μ ∧ ∫ ω, X n ω ^ 2 ∂M.μ ≤ b ^ 2 * (n : ℝ) := by
  have hX_bdd : ∀ n : ℕ, ∀ᵐ ω ∂M.μ, |X n ω| ≤ b * (n : ℝ) := fun n ↦ by
    induction n with
    | zero =>
      filter_upwards [hX0] with ω hω
      simp [hω]
    | succ m ihm =>
      filter_upwards [hb m, ihm] with ω hbm hm
      calc |X (m + 1) ω| = |(X (m + 1) ω - X m ω) + X m ω| := by ring_nf
        _ ≤ |X (m + 1) ω - X m ω| + |X m ω| := abs_add_le _ _
        _ ≤ b + b * (m : ℝ) := add_le_add hbm hm
        _ = b * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  intro n
  induction n with
  | zero =>
    have h0 : (fun ω ↦ X 0 ω ^ 2) =ᵐ[M.μ] 0 := by
      filter_upwards [hX0] with ω hω
      simp [hω]
    refine ⟨(integrable_zero _ _ _).congr h0.symm, ?_⟩
    rw [integral_congr_ae h0]
    simp
  | succ k ih =>
    obtain ⟨ih_int, ih_le⟩ := ih
    let dX : Ω → ℝ := fun ω ↦ X (k + 1) ω - X k ω
    have hdX_sm : StronglyMeasurable[M.ℱ (k + 1)] dX :=
      (hX.stronglyAdapted (k + 1)).sub ((hX.stronglyAdapted k).mono (M.ℱ.mono (Nat.le_succ k)))
    have hdX_sq_int : Integrable (fun ω ↦ dX ω ^ 2) M.μ := by
      refine Integrable.of_bound
        ((hdX_sm.mono (M.ℱ.le (k + 1))).pow 2).aestronglyMeasurable (b ^ 2) ?_
      filter_upwards [hb k] with ω hbk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbk 2
    have hprod_int : Integrable (fun ω ↦ X k ω * dX ω) M.μ := by
      refine Integrable.of_bound
        ((((hX.stronglyAdapted k).mono (M.ℱ.le k)).mul
          (hdX_sm.mono (M.ℱ.le (k + 1)))).aestronglyMeasurable)
        ((b * (k : ℝ)) * b) ?_
      filter_upwards [hX_bdd k, hb k] with ω hxk hbk
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hxk hbk (abs_nonneg _) (mul_nonneg hb_nn (Nat.cast_nonneg k))
    have hdecomp : (fun ω ↦ X (k + 1) ω ^ 2) =
        fun ω ↦ X k ω ^ 2 + 2 * (X k ω * dX ω) + dX ω ^ 2 := by
      ext ω; dsimp only [dX]; ring
    have hnext_int : Integrable (fun ω ↦ X (k + 1) ω ^ 2) M.μ := by
      rw [hdecomp]
      exact (ih_int.add (hprod_int.const_mul 2)).add hdX_sq_int
    refine ⟨hnext_int, ?_⟩
    have hce_dX : M.μ[dX | M.ℱ k] =ᵐ[M.μ] 0 := by
      have hsub := condExp_sub (hX.integrable (k + 1)) (hX.integrable k) (M.ℱ k)
      have hmart := hX.condExp_ae_eq (Nat.le_succ k)
      have hself :=
        condExp_of_stronglyMeasurable (M.ℱ.le k) (hX.stronglyAdapted k) (hX.integrable k)
      filter_upwards [hsub, hmart] with ω hs hm
      change M.μ[fun ω' ↦ X (k + 1) ω' - X k ω' | M.ℱ k] ω = _ at hs
      rw [hs]
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hm, hself, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hX.stronglyAdapted k) hprod_int
      ((hX.integrable (k + 1)).sub (hX.integrable k))
    have hcross_zero : ∫ ω, X k ω * dX ω ∂M.μ = 0 := by
      rw [← integral_condExp (M.ℱ.le k)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpull, hce_dX] with ω hp hz
      simp only [Pi.zero_apply] at hz
      have hp' : M.μ[fun ω' ↦ X k ω' * dX ω' | M.ℱ k] ω = X k ω * M.μ[dX | M.ℱ k] ω := hp
      rw [hp', hz, mul_zero]
      rfl
    have hdX_sq_le : ∫ ω, dX ω ^ 2 ∂M.μ ≤ b ^ 2 := by
      calc ∫ ω, dX ω ^ 2 ∂M.μ ≤ ∫ _ : Ω, b ^ 2 ∂M.μ := by
            refine integral_mono_ae hdX_sq_int (integrable_const _) ?_
            filter_upwards [hb k] with ω hbk
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hbk 2
        _ = b ^ 2 := by simp [integral_const]
    rw [hdecomp, integral_add (f := fun ω ↦ X k ω ^ 2 + 2 * (X k ω * dX ω))
      (g := fun ω ↦ dX ω ^ 2) (ih_int.add (hprod_int.const_mul 2)) hdX_sq_int,
      integral_add (f := fun ω ↦ X k ω ^ 2) (g := fun ω ↦ 2 * (X k ω * dX ω))
      ih_int (hprod_int.const_mul 2), integral_const_mul, hcross_zero]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- **Almost sure convergence of $L^2$-bounded martingales**: if $(Z_n)_{n \ge 0}$ is a
real-valued martingale starting at $0$ whose increment second moments satisfy
$\mathbb{E}[(Z_{k+1} - Z_k)^2] \le v_k$ with $\sum_{k=0}^\infty v_k \le C < \infty$, then $Z_n$
converges almost surely to a finite limit as $n \to \infty$. -/
lemma martingale_exists_ae_tendsto_of_sq_summable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : LogisticRegressionModel d Ω) {Z : ℕ → Ω → ℝ} {v : ℕ → ℝ} {C : ℝ}
    (hZ : Martingale Z M.ℱ M.μ) (hZ0 : ∀ ω, Z 0 ω = 0)
    (hsq_int : ∀ n : ℕ, Integrable (fun ω ↦ Z n ω ^ 2) M.μ)
    (hstep_var : ∀ k : ℕ,
      ∫ ω, (Z (k + 1) ω - Z k ω) ^ 2 ∂M.μ ≤ v k)
    (hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, v k ≤ C) :
    ∀ᵐ ω ∂M.μ, ∃ L : ℝ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 L) := by
  have hZ_sq_le : ∀ n : ℕ, ∫ ω, Z n ω ^ 2 ∂M.μ ≤ ∑ k ∈ Finset.range n, v k := by
    intro n
    induction n with
    | zero => simp [hZ0]
    | succ k ih =>
      let dZ : Ω → ℝ := fun ω ↦ Z (k + 1) ω - Z k ω
      have hdZ_sm : StronglyMeasurable[M.ℱ (k + 1)] dZ :=
        (hZ.stronglyAdapted (k + 1)).sub ((hZ.stronglyAdapted k).mono (M.ℱ.mono (Nat.le_succ k)))
      have hdZ_sq_int : Integrable (fun ω ↦ dZ ω ^ 2) M.μ := by
        have hid : (fun ω ↦ dZ ω ^ 2) =
            fun ω ↦ 2 * (Z (k + 1) ω ^ 2 + Z k ω ^ 2) - (Z (k + 1) ω + Z k ω) ^ 2 := by
          ext ω; dsimp only [dZ]; ring
        have hdom : Integrable (fun ω ↦ 2 * (Z (k + 1) ω ^ 2 + Z k ω ^ 2)) M.μ :=
          ((hsq_int (k + 1)).add (hsq_int k)).const_mul 2
        refine hdom.mono ((hdZ_sm.mono (M.ℱ.le (k + 1))).pow 2).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
        dsimp only [dZ]
        nlinarith [sq_nonneg (Z (k + 1) ω + Z k ω)]
      have hprod_int : Integrable (fun ω ↦ Z k ω * dZ ω) M.μ := by
        have hdom : Integrable (fun ω ↦ Z k ω ^ 2 + dZ ω ^ 2) M.μ :=
          (hsq_int k).add hdZ_sq_int
        refine hdom.mono
          ((((hZ.stronglyAdapted k).mono (M.ℱ.le k)).mul
            (hdZ_sm.mono (M.ℱ.le (k + 1)))).aestronglyMeasurable)
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (sq_nonneg (Z k ω)) (sq_nonneg (dZ ω)))]
        nlinarith [sq_nonneg (|Z k ω| - |dZ ω|), sq_abs (Z k ω), sq_abs (dZ ω),
          abs_mul (Z k ω) (dZ ω)]
      have hce_dZ : M.μ[dZ | M.ℱ k] =ᵐ[M.μ] 0 := by
        have hsub := condExp_sub (hZ.integrable (k + 1)) (hZ.integrable k) (M.ℱ k)
        have hmart := hZ.condExp_ae_eq (Nat.le_succ k)
        have hself :=
          condExp_of_stronglyMeasurable (M.ℱ.le k) (hZ.stronglyAdapted k) (hZ.integrable k)
        filter_upwards [hsub, hmart] with ω hs hm
        change M.μ[fun ω' ↦ Z (k + 1) ω' - Z k ω' | M.ℱ k] ω = _ at hs
        rw [hs]
        simp only [Pi.sub_apply, Pi.zero_apply]
        rw [hm, hself, sub_self]
      have hpull := condExp_mul_of_stronglyMeasurable_left (hZ.stronglyAdapted k) hprod_int
        ((hZ.integrable (k + 1)).sub (hZ.integrable k))
      have hcross_zero : ∫ ω, Z k ω * dZ ω ∂M.μ = 0 := by
        rw [← integral_condExp (M.ℱ.le k)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpull, hce_dZ] with ω hp hz
        simp only [Pi.zero_apply] at hz
        have hp' : M.μ[fun ω' ↦ Z k ω' * dZ ω' | M.ℱ k] ω = Z k ω * M.μ[dZ | M.ℱ k] ω := hp
        rw [hp', hz, mul_zero]
        rfl
      have hdecomp : (fun ω ↦ Z (k + 1) ω ^ 2) =
          fun ω ↦ Z k ω ^ 2 + 2 * (Z k ω * dZ ω) + dZ ω ^ 2 := by
        ext ω; dsimp only [dZ]; ring
      rw [hdecomp, integral_add (f := fun ω ↦ Z k ω ^ 2 + 2 * (Z k ω * dZ ω))
        (g := fun ω ↦ dZ ω ^ 2) ((hsq_int k).add (hprod_int.const_mul 2)) hdZ_sq_int,
        integral_add (f := fun ω ↦ Z k ω ^ 2) (g := fun ω ↦ 2 * (Z k ω * dZ ω))
        (hsq_int k) (hprod_int.const_mul 2), integral_const_mul, hcross_zero,
        Finset.sum_range_succ]
      linarith [hstep_var k]
  have hC_nn : 0 ≤ C := le_trans (by simp) (hsum_le 0)
  have hL1_bdd : ∀ n : ℕ, eLpNorm (Z n) 1 M.μ ≤ ENNReal.ofReal (1 + C) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hZ.stronglyAdapted n).mono (M.ℱ.le n)).aestronglyMeasurable]
    have hle_lint : ∫⁻ ω, ‖Z n ω‖ₑ ∂M.μ ≤ ∫⁻ ω, ENNReal.ofReal (1 + Z n ω ^ 2) ∂M.μ := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (|Z n ω| - 1), sq_abs (Z n ω)]
    have heq_ofReal : ∫⁻ ω, ENNReal.ofReal (1 + Z n ω ^ 2) ∂M.μ =
        ENNReal.ofReal (∫ ω, (1 + Z n ω ^ 2) ∂M.μ) :=
      (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).add (hsq_int n))
        (.of_forall fun _ ↦ add_nonneg zero_le_one (sq_nonneg _))).symm
    rw [heq_ofReal] at hle_lint
    refine hle_lint.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ Z n ω ^ 2)
      (integrable_const 1) (hsq_int n)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hZ_sq_le n, hsum_le n]
  exact hZ.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hL1_bdd).trans_lt ENNReal.ofReal_lt_top)

end QuadraticStrongLawHelpers

end Papers.arxiv_2512_01790

end
