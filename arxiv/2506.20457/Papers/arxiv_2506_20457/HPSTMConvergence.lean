module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20457.Polynomials
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Convergence of HPSTM and ADM on Banach Spaces and Caputo FPDE Solutions

This module formalizes Section 2.1 (`Basic Idea of HPSTM`), Section 2.2 (`Convergence of HPSTM`,
`Theorem 1`), Section 2.3 (`Basic Idea of ADM`), and Section 2.4 (`Convergence of Adomian
Decomposition Method`, `Theorem 2`) of Maryam Jalili, *A Novel Homotopy Perturbation Sumudu
Transform Method for Nonlinear Fractional PDEs: Applications and Comparative Analysis*,
`arXiv:2506.20457v2`.

## Main declarations

* `hpstmStep`, `hpstmRecurrenceSeq`, `admRecurrenceSeq`, `hpstmRecurrenceSeq_eq_admRecurrenceSeq`:
  Volterra / inverse-Sumudu series recurrence $u_0 = G$, $u_{n+1} = -J(R u_n + A_n)$ for HPSTM
  and ADM and their exact equivalence.
* `sum_hpstmRecurrenceSeq_succ`: exact partial-sum identity
  $\sum_{k=0}^{n+1} u_k = G - J\!\left(R\sum_{k=0}^n u_k + \sum_{k=0}^n A_k(u)\right)$ for
  linear $J$ and $R$.
* `norm_hpstm_term_le_pow`, `norm_partialSum_sub_le_geom`, `cauchySeq_partialSum_of_ratio_le`,
  `summable_of_ratio_le`, `norm_tsum_sub_partialSum_le`: geometric ratio bounds, the Cauchy
  estimate $\|\lambda_n - \lambda_m\| \le \xi^{m+1}\frac{1 - \xi^{n-m}}{1 - \xi}\|u_0\|$ of
  Section 2.2, completeness convergence, and tail error bound on any real Banach space.
* `hpstm_tsum_eq_fixedPoint`, `adm_tsum_eq_fixedPoint`: Banach-space fixed-point theorems
  showing that when $J, R$ are continuous linear operators and $\sum_{n=0}^\infty A_n(u) = N(u^*)$,
  the converged HPSTM / ADM series $u^* = \sum_{k=0}^\infty u_k$ solves
  $u^* = G - J(R u^* + N u^*)$.
* `rlVolterraOp`, `rlVolterraCLM`, `norm_rlVolterraOp_le`, `norm_rlVolterraOp_sub_le`,
  `norm_hpstmVolterraMap_sub_le`: Riemann–Liouville fractional Volterra operator $J^\alpha$ on
  $C([0, T], \mathbb{R})$, its uniform norm bound $T^\alpha / \Gamma(\alpha + 1)$, and its
  Lipschitz contraction estimate.
* `hpstm_solves_caputoFPDE`: every $C^1$ solution of
  $u^* = g + J^\alpha f - J^\alpha(R u^* + N u^*)$ solves the Caputo fractional differential
  equation ${}^C D_{0^+}^\alpha u^*(t) + R u^*(t) + N u^*(t) = f(t)$ on $(0, T)$ with
  $u^*(0) = g(0)$.
* `hpstm_tsum_eq_fixedPoint_unitIntervalWitness`: concrete non-degenerate witness in
  $C([0, 1], \mathbb{R})$ jointly satisfying all hypotheses of `hpstm_tsum_eq_fixedPoint`.

## Source correspondence

* Section 2.1 (`arXiv:2506.20457v2`): HPSTM inverse-Sumudu Volterra formulation and series
  recurrence (`hpstmStep`, `hpstmRecurrenceSeq`, `sum_hpstmRecurrenceSeq_succ`). In the
  coefficient-matching display of Section 2.1, the paper omits the minus sign carried over from
  the inverse-Sumudu equation; we retain the sign-consistent recurrence matching the inverse-Sumudu
  equation and Section 2.3.
* Section 2.2, Theorem 1 (`arXiv:2506.20457v2`): convergence of HPSTM in Banach spaces
  (`norm_hpstm_term_le_pow`, `norm_partialSum_sub_le_geom`, `cauchySeq_partialSum_of_ratio_le`,
  `hpstm_tsum_eq_fixedPoint`, `hpstm_solves_caputoFPDE`).
* Sections 2.3–2.4, Theorem 2 (`arXiv:2506.20457v2`): ADM Volterra formulation, recurrence
  `admRecurrenceSeq`, equivalence `hpstmRecurrenceSeq_eq_admRecurrenceSeq`, and convergence theorem
  `adm_tsum_eq_fixedPoint`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2506_20457

/-! ### HPSTM and ADM Series Recurrences and Equivalence -/

section Recurrence

/-- One step $-J(R u_n + A_n(u))$ of the HPSTM / ADM Volterra iteration on a normed space `E`. -/
noncomputable def hpstmStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J R : E → E) (N : E → E) (u : ℕ → E) (n : ℕ) : E :=
  -J (R (u n) + adomianPoly N u n)

theorem hpstmStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J R : E → E) (N : E → E) (u : ℕ → E) (n : ℕ) :
    hpstmStep J R N u n = -J (R (u n) + adomianPoly N u n) := rfl

/-- Finite prefix sequence of length `n + 1` generating the HPSTM / ADM recurrence. -/
noncomputable def hpstmPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) : ℕ → ℕ → E
  | 0 => fun _ ↦ G
  | n + 1 =>
      let prev := hpstmPrefix G J R N n
      let next := -J (R (prev n) + adomianPoly N prev n)
      fun k ↦ if k ≤ n then prev k else next

private lemma hpstmPrefix_eq_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) :
    hpstmPrefix G J R N m k = hpstmPrefix G J R N n k := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
      have hkm : k ≤ m := hkn.trans hnm
      simp only [hpstmPrefix, hkm, ↓reduceIte, ih]

/-- Recursive HPSTM sequence $u_0 = G$, $u_{n+1} = -J(R u_n + H_n(u))$ on a normed space `E`. -/
noncomputable def hpstmRecurrenceSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) : E :=
  hpstmPrefix G J R N n n

@[simp]
theorem hpstmRecurrenceSeq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) : hpstmRecurrenceSeq G J R N 0 = G := rfl

/-- Recursive step $u_{n+1} = -J(R u_n + H_n(u))$ for `hpstmRecurrenceSeq`. -/
theorem hpstmRecurrenceSeq_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) :
    hpstmRecurrenceSeq G J R N (n + 1) =
      -J (R (hpstmRecurrenceSeq G J R N n) +
        adomianPoly N (hpstmRecurrenceSeq G J R N) n) := by
  have hnot : ¬ n + 1 ≤ n := by omega
  have hsum : ∀ p : ℝ,
      (∑ k ∈ Finset.range (n + 1), p ^ k • hpstmPrefix G J R N n k) =
        ∑ k ∈ Finset.range (n + 1), p ^ k • hpstmRecurrenceSeq G J R N k := by
    intro p
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpstmRecurrenceSeq,
      hpstmPrefix_eq_of_le G J R N le_rfl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hpoly : adomianPoly N (hpstmPrefix G J R N n) n =
      adomianPoly N (hpstmRecurrenceSeq G J R N) n := by
    simp only [adomianPoly_def, homotopyPartialSum_def, hsum]
  change hpstmPrefix G J R N (n + 1) (n + 1) = _
  simp only [hpstmPrefix, hnot, ↓reduceIte, hpoly]
  rfl

/-- Reformulation of `hpstmRecurrenceSeq_succ` via `hpstmStep`. -/
theorem hpstmRecurrenceSeq_succ_eq_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) :
    hpstmRecurrenceSeq G J R N (n + 1) = hpstmStep J R N (hpstmRecurrenceSeq G J R N) n :=
  hpstmRecurrenceSeq_succ G J R N n

/-- Recursive Adomian Decomposition Method (ADM) sequence $u_0 = G$,
$u_{n+1} = -J(R u_n + A_n(u))$ (Section 2.3 of `arXiv:2506.20457v2`). -/
noncomputable def admRecurrenceSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) : E :=
  hpstmRecurrenceSeq G J R N n

theorem admRecurrenceSeq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) :
    admRecurrenceSeq G J R N n = hpstmRecurrenceSeq G J R N n := rfl

@[simp]
theorem admRecurrenceSeq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) : admRecurrenceSeq G J R N 0 = G := rfl

theorem admRecurrenceSeq_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E → E) (N : E → E) (n : ℕ) :
    admRecurrenceSeq G J R N (n + 1) =
      -J (R (admRecurrenceSeq G J R N n) +
        adomianPoly N (admRecurrenceSeq G J R N) n) :=
  hpstmRecurrenceSeq_succ G J R N n

/-- Exact term-by-term equivalence between the HPSTM and ADM series recurrences (Section 3.2
of `arXiv:2506.20457v2`). -/
theorem hpstmRecurrenceSeq_eq_admRecurrenceSeq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : E) (J R : E → E) (N : E → E) :
    hpstmRecurrenceSeq G J R N = admRecurrenceSeq G J R N := rfl

/-- Exact partial-sum identity for linear operators `J` and `R`:
$\sum_{k=0}^{n+1} u_k = G - J\!\left(R\sum_{k=0}^n u_k + \sum_{k=0}^n A_k(u)\right)$. -/
theorem sum_hpstmRecurrenceSeq_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E) (J R : E →ₗ[ℝ] E) (N : E → E) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), hpstmRecurrenceSeq G J R N k =
      G - J (R (∑ k ∈ Finset.range (n + 1), hpstmRecurrenceSeq G J R N k) +
        ∑ k ∈ Finset.range (n + 1), adomianPoly N (hpstmRecurrenceSeq G J R N) k) := by
  induction n with
  | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
        hpstmRecurrenceSeq_zero, hpstmRecurrenceSeq_succ, hpstmRecurrenceSeq_zero,
        sub_eq_add_neg]
  | succ n ih =>
      have hsucc := hpstmRecurrenceSeq_succ G (⇑J) (⇑R) N (n + 1)
      set u := hpstmRecurrenceSeq G (⇑J) (⇑R) N
      calc ∑ k ∈ Finset.range (n + 1 + 2), u k
        _ = ∑ k ∈ Finset.range (n + 2), u k + u (n + 2) := Finset.sum_range_succ u (n + 2)
        _ = (G - J (R (∑ k ∈ Finset.range (n + 1), u k) +
              ∑ k ∈ Finset.range (n + 1), adomianPoly N u k)) +
              (-J (R (u (n + 1)) + adomianPoly N u (n + 1))) := by rw [ih, hsucc]
        _ = G - J (R (∑ k ∈ Finset.range (n + 1), u k + u (n + 1)) +
              (∑ k ∈ Finset.range (n + 1), adomianPoly N u k + adomianPoly N u (n + 1))) := by
            simp only [map_add, sub_eq_add_neg]; abel
        _ = G - J (R (∑ k ∈ Finset.range (n + 1 + 1), u k) +
              ∑ k ∈ Finset.range (n + 1 + 1), adomianPoly N u k) := by
            rw [Finset.sum_range_succ u (n + 1),
              Finset.sum_range_succ (adomianPoly N u) (n + 1)]

end Recurrence

/-! ### Banach-Space Convergence Theorems (Theorems 1 and 2) -/

section BanachConvergence

/-- Geometric norm bound $\|u_n\| \le \xi^n \|u_0\|$ from $\|u_{n+1}\| \le \xi \|u_n\|$
(`0 ≤ ξ`). -/
theorem norm_hpstm_term_le_pow {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {ξ : ℝ} (hξ : 0 ≤ ξ) (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖)
    (n : ℕ) : ‖u n‖ ≤ ξ ^ n * ‖u 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc ‖u (n + 1)‖ ≤ ξ * ‖u n‖ := hratio n
        _ ≤ ξ * (ξ ^ n * ‖u 0‖) := mul_le_mul_of_nonneg_left ih hξ
        _ = ξ ^ (n + 1) * ‖u 0‖ := by rw [pow_succ', mul_assoc]

/-- Finite geometric Cauchy estimate (Section 2.2 of `arXiv:2506.20457v2`):
for $m \le n$ and $0 \le \xi < 1$,
$\left\|\sum_{k=0}^n u_k - \sum_{k=0}^m u_k\right\| \le
\xi^{m+1}\frac{1 - \xi^{n-m}}{1 - \xi}\|u_0\|$. -/
theorem norm_partialSum_sub_le_geom {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) {m n : ℕ} (hmn : m ≤ n) :
    ‖(∑ k ∈ Finset.range (n + 1), u k) - (∑ k ∈ Finset.range (m + 1), u k)‖ ≤
      ξ ^ (m + 1) * (1 - ξ ^ (n - m)) / (1 - ξ) * ‖u 0‖ := by
  have hsdiff : (∑ k ∈ Finset.range (n + 1), u k) - (∑ k ∈ Finset.range (m + 1), u k) =
      ∑ k ∈ Finset.Ico (m + 1) (n + 1), u k :=
    sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico u (Nat.succ_le_succ hmn)).symm
  have hgeom : ∑ k ∈ Finset.Ico (m + 1) (n + 1), ξ ^ k =
      ξ ^ (m + 1) * (1 - ξ ^ (n - m)) / (1 - ξ) := by
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (m + 1) = n - m by omega]
    have hpow : (fun k : ℕ ↦ ξ ^ (m + 1 + k)) = fun k : ℕ ↦ ξ ^ (m + 1) * ξ ^ k := by
      ext k; rw [pow_add]
    rw [hpow, ← Finset.mul_sum, geom_sum_eq (ne_of_lt hξ1)]
    have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hξ1)
    have hξ1' : ξ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hξ1)
    field_simp [h1ξ, hξ1']; ring
  calc ‖(∑ k ∈ Finset.range (n + 1), u k) - (∑ k ∈ Finset.range (m + 1), u k)‖
    _ = ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), u k‖ := by rw [hsdiff]
    _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), ‖u k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), ξ ^ k * ‖u 0‖ :=
        Finset.sum_le_sum fun k _ ↦ norm_hpstm_term_le_pow hξ0 hratio k
    _ = (∑ k ∈ Finset.Ico (m + 1) (n + 1), ξ ^ k) * ‖u 0‖ := by rw [Finset.sum_mul]
    _ = ξ ^ (m + 1) * (1 - ξ ^ (n - m)) / (1 - ξ) * ‖u 0‖ := by rw [hgeom]

private lemma norm_partialSum_sub_le_tail {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) {m n : ℕ} (hmn : m ≤ n) :
    ‖(∑ k ∈ Finset.range (n + 1), u k) - (∑ k ∈ Finset.range (m + 1), u k)‖ ≤
      ξ ^ (m + 1) / (1 - ξ) * ‖u 0‖ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  calc ‖(∑ k ∈ Finset.range (n + 1), u k) - (∑ k ∈ Finset.range (m + 1), u k)‖
    _ ≤ ξ ^ (m + 1) * (1 - ξ ^ (n - m)) / (1 - ξ) * ‖u 0‖ :=
        norm_partialSum_sub_le_geom hξ0 hξ1 hratio hmn
    _ ≤ ξ ^ (m + 1) * 1 / (1 - ξ) * ‖u 0‖ := by
        have hsub1 : 1 - ξ ^ (n - m) ≤ 1 := sub_le_self 1 (pow_nonneg hξ0 _)
        gcongr
    _ = ξ ^ (m + 1) / (1 - ξ) * ‖u 0‖ := by rw [mul_one]

/-- The sequence of partial sums $n \mapsto \sum_{k=0}^n u_k$ is Cauchy in `E` whenever
$\|u_{n+1}\| \le \xi \|u_n\|$ with $0 \le \xi < 1$. -/
theorem cauchySeq_partialSum_of_ratio_le {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) :
    CauchySeq (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), u k) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have htend : Tendsto (fun m : ℕ ↦ ξ ^ (m + 1) / (1 - ξ) * ‖u 0‖) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ξ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξ0 hξ1).comp (tendsto_add_atTop_nat 1)
    simpa using (hpow.div_const (1 - ξ)).mul_const ‖u 0‖
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hbound (k : ℕ) (hk : N ≤ k) : ξ ^ (k + 1) / (1 - ξ) * ‖u 0‖ < ε := by
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (by have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1; positivity)] at hd; exact hd
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]
    exact (norm_partialSum_sub_le_tail hξ0 hξ1 hratio hmn).trans_lt (hbound m hm)
  · rw [dist_eq_norm]
    exact (norm_partialSum_sub_le_tail hξ0 hξ1 hratio hnm).trans_lt (hbound n hn)

private lemma summable_norm_of_ratio_le {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) : Summable (fun k : ℕ ↦ ‖u k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_hpstm_term_le_pow hξ0 hratio)
    ((summable_geometric_of_lt_one hξ0 hξ1).mul_right ‖u 0‖)

/-- Series summability $\sum_{k=0}^\infty u_k$ in a Banach space `E` from $\|u_{n+1}\| \le \xi
\|u_n\|$ (`0 ≤ ξ < 1`). -/
theorem summable_of_ratio_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) : Summable u :=
  (summable_norm_of_ratio_le hξ0 hξ1 hratio).of_norm

/-- Truncation error bound
$\left\|\sum_{k=0}^\infty u_k - \sum_{k=0}^m u_k\right\| \le \frac{\xi^{m+1}}{1 - \xi}\|u_0\|$
in a Banach space `E`. -/
theorem norm_tsum_sub_partialSum_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ ξ * ‖u n‖) (m : ℕ) :
    ‖(∑' k : ℕ, u k) - (∑ k ∈ Finset.range (m + 1), u k)‖ ≤
      ξ ^ (m + 1) / (1 - ξ) * ‖u 0‖ := by
  have hu : Summable u := summable_of_ratio_le hξ0 hξ1 hratio
  have htend : Tendsto (fun n : ℕ ↦ ‖(∑ k ∈ Finset.range (n + 1), u k) -
      (∑ k ∈ Finset.range (m + 1), u k)‖) atTop
      (𝓝 ‖(∑' k : ℕ, u k) - (∑ k ∈ Finset.range (m + 1), u k)‖) :=
    (((hu.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop m] with n hmn
  exact norm_partialSum_sub_le_tail hξ0 hξ1 hratio hmn

/-- **Theorem 1 (Convergence of HPSTM on Banach spaces)**: when $J, R : E \to E$ are continuous
linear operators on a Banach space $E$, the HPSTM recurrence $u = \mathrm{hpstmRecurrenceSeq}\ G\ J\
R\ N$ satisfies $\|u_{n+1}\| \le \xi \|u_n\|$ with $0 \le \xi < 1$, and the He / Adomian series
sums to $N\!\left(\sum_{k=0}^\infty u_k\right)$, the converged HPSTM sum
$u^* = \sum_{k=0}^\infty u_k$ solves $u^* = G - J(R u^* + N u^*)$. -/
theorem hpstm_tsum_eq_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E) (J R : E →L[ℝ] E) (N : E → E) {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ,
      ‖hpstmRecurrenceSeq G J R N (n + 1)‖ ≤ ξ * ‖hpstmRecurrenceSeq G J R N n‖)
    (hN : HasSum (adomianPoly N (hpstmRecurrenceSeq G J R N))
      (N (∑' k : ℕ, hpstmRecurrenceSeq G J R N k))) :
    ∑' k : ℕ, hpstmRecurrenceSeq G J R N k =
      G - J (R (∑' k : ℕ, hpstmRecurrenceSeq G J R N k) +
        N (∑' k : ℕ, hpstmRecurrenceSeq G J R N k)) := by
  set u := hpstmRecurrenceSeq G J R N
  have hu : Summable u := summable_of_ratio_le hξ0 hξ1 hratio
  have hlhs : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 2), u k) atTop
      (𝓝 (∑' k : ℕ, u k)) := (hu.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  have hu_shift : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), u k) atTop
      (𝓝 (∑' k : ℕ, u k)) := (hu.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA_shift : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), adomianPoly N u k) atTop
      (𝓝 (N (∑' k : ℕ, u k))) := hN.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto
      (fun n : ℕ ↦ G - J (R (∑ k ∈ Finset.range (n + 1), u k) +
        ∑ k ∈ Finset.range (n + 1), adomianPoly N u k)) atTop
      (𝓝 (G - J (R (∑' k : ℕ, u k) + N (∑' k : ℕ, u k)))) :=
    tendsto_const_nhds.sub
      ((J.continuous.tendsto _).comp (((R.continuous.tendsto _).comp hu_shift).add hA_shift))
  have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 2), u k) =
      fun n : ℕ ↦ G - J (R (∑ k ∈ Finset.range (n + 1), u k) +
        ∑ k ∈ Finset.range (n + 1), adomianPoly N u k) :=
    funext (sum_hpstmRecurrenceSeq_succ G J.toLinearMap R.toLinearMap N)
  rw [heq] at hlhs; exact tendsto_nhds_unique hlhs hrhs

/-- **Theorem 2 (Convergence of ADM on Banach spaces)**: under the same hypotheses on $J, R, N$
and the ADM recurrence $u = \mathrm{admRecurrenceSeq}\ G\ J\ R\ N$, the converged ADM sum
$u^* = \sum_{k=0}^\infty u_k$ solves $u^* = G - J(R u^* + N u^*)$. -/
theorem adm_tsum_eq_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E) (J R : E →L[ℝ] E) (N : E → E) {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hratio : ∀ n : ℕ,
      ‖admRecurrenceSeq G J R N (n + 1)‖ ≤ ξ * ‖admRecurrenceSeq G J R N n‖)
    (hN : HasSum (adomianPoly N (admRecurrenceSeq G J R N))
      (N (∑' k : ℕ, admRecurrenceSeq G J R N k))) :
    ∑' k : ℕ, admRecurrenceSeq G J R N k =
      G - J (R (∑' k : ℕ, admRecurrenceSeq G J R N k) +
        N (∑' k : ℕ, admRecurrenceSeq G J R N k)) :=
  hpstm_tsum_eq_fixedPoint G J R N hξ0 hξ1 hratio hN

end BanachConvergence

/-! ### Riemann–Liouville Volterra Operator on `C([0, T], ℝ)` and Caputo FPDE Solution -/

section VolterraAndCaputo

/-- Continuous extension of `v : C(Set.Icc (0 : ℝ) T, ℝ)` to `ℝ` via endpoint clamping on
`[0, T]`. -/
def extendIcc {T : ℝ} (hT : 0 ≤ T) (v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  v ⟨max 0 (min T t), le_max_left 0 _, max_le hT (min_le_left T t)⟩

@[simp]
theorem extendIcc_of_mem {T : ℝ} (hT : 0 ≤ T) (v : C(Set.Icc (0 : ℝ) T, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) : extendIcc hT v t = v ⟨t, ht⟩ := by
  have hcl : (⟨max 0 (min T t), le_max_left 0 _, max_le hT (min_le_left T t)⟩ :
      Set.Icc (0 : ℝ) T) = ⟨t, ht⟩ := by
    ext; simp [min_eq_right ht.2, max_eq_right ht.1]
  rw [extendIcc, hcl]

theorem continuous_extendIcc {T : ℝ} (hT : 0 ≤ T) (v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Continuous (extendIcc hT v) :=
  v.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

theorem norm_extendIcc_le {T : ℝ} (hT : 0 ≤ T) (v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    ‖extendIcc hT v t‖ ≤ ‖v‖ := v.norm_coe_le_norm _

/-- Left-sided Riemann–Liouville fractional Volterra integral operator
$(J^\alpha v)(t) = (I_{0^+}^\alpha v)(t)$ on $C([0, T], \mathbb{R})$. -/
noncomputable def rlVolterraOp (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T) :
    C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ) := fun v ↦
  ⟨fun t : Set.Icc (0 : ℝ) T ↦ MeasureTheory.riemannLiouvilleIntegral α 0 (extendIcc hT v) t,
    continuousOn_iff_continuous_domRestrict.mp
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα hT
        (continuous_extendIcc hT v).continuousOn)⟩

@[simp]
theorem rlVolterraOp_apply (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    rlVolterraOp α T hα hT v t =
      MeasureTheory.riemannLiouvilleIntegral α 0 (extendIcc hT v) t := rfl

theorem rlVolterraOp_add (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    rlVolterraOp α T hα hT (u + v) = rlVolterraOp α T hα hT u + rlVolterraOp α T hα hT v := by
  ext t; exact MeasureTheory.riemannLiouvilleIntegral_add
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
      (continuous_extendIcc hT u).continuousOn)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
      (continuous_extendIcc hT v).continuousOn)

theorem rlVolterraOp_sub (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    rlVolterraOp α T hα hT (u - v) = rlVolterraOp α T hα hT u - rlVolterraOp α T hα hT v := by
  ext t; exact MeasureTheory.riemannLiouvilleIntegral_sub
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
      (continuous_extendIcc hT u).continuousOn)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
      (continuous_extendIcc hT v).continuousOn)

theorem rlVolterraOp_smul (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T) (c : ℝ)
    (v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    rlVolterraOp α T hα hT (c • v) = c • rlVolterraOp α T hα hT v := by
  ext t; exact MeasureTheory.riemannLiouvilleIntegral_const_smul α 0 c (extendIcc hT v) t

/-- Uniform norm bound $\|J^\alpha v\| \le \frac{T^\alpha}{\Gamma(\alpha + 1)} \|v\|$ on
$C([0, T], \mathbb{R})$. -/
theorem norm_rlVolterraOp_le {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖rlVolterraOp α T hα hT v‖ ≤ T ^ α / Real.Gamma (α + 1) * ‖v‖ := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hbound := MeasureTheory.norm_riemannLiouvilleIntegral_le hα t.2.1
    (fun s _ ↦ norm_extendIcc_le hT v s)
  rw [sub_zero] at hbound
  calc ‖rlVolterraOp α T hα hT v t‖ ≤ ‖v‖ * (t : ℝ) ^ α / Real.Gamma (α + 1) := hbound
    _ ≤ ‖v‖ * T ^ α / Real.Gamma (α + 1) := by
        have hrpow : (t : ℝ) ^ α ≤ T ^ α := Real.rpow_le_rpow t.2.1 t.2.2 hα.le; gcongr
    _ = T ^ α / Real.Gamma (α + 1) * ‖v‖ := by ring

/-- Bundled continuous $\mathbb{R}$-linear Volterra operator $J^\alpha$ on
$C([0, T], \mathbb{R})$. -/
noncomputable def rlVolterraCLM (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := rlVolterraOp α T hα hT
      map_add' := rlVolterraOp_add α T hα hT
      map_smul' := rlVolterraOp_smul α T hα hT }
    (T ^ α / Real.Gamma (α + 1)) (norm_rlVolterraOp_le hα hT)

@[simp]
theorem rlVolterraCLM_apply (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T)
    (v : C(Set.Icc (0 : ℝ) T, ℝ)) : rlVolterraCLM α T hα hT v = rlVolterraOp α T hα hT v := rfl

/-- Lipschitz bound $\|J^\alpha(R u + N u) - J^\alpha(R v + N v)\| \le
\frac{T^\alpha}{\Gamma(\alpha + 1)}(L_R + L_N)\|u - v\|$ on $C([0, T], \mathbb{R})$. -/
theorem norm_rlVolterraOp_sub_le {α T L_R L_N : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {R N : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hR : ∀ u v, ‖R u - R v‖ ≤ L_R * ‖u - v‖)
    (hN : ∀ u v, ‖N u - N v‖ ≤ L_N * ‖u - v‖)
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖rlVolterraOp α T hα hT (R u + N u) - rlVolterraOp α T hα hT (R v + N v)‖ ≤
      ((T ^ α / Real.Gamma (α + 1)) * (L_R + L_N)) * ‖u - v‖ := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hcoeff_nn : 0 ≤ T ^ α / Real.Gamma (α + 1) := by positivity
  have hRN : ‖(R u + N u) - (R v + N v)‖ ≤ (L_R + L_N) * ‖u - v‖ := by
    rw [show (R u + N u) - (R v + N v) = (R u - R v) + (N u - N v) by abel]
    calc ‖(R u - R v) + (N u - N v)‖ ≤ ‖R u - R v‖ + ‖N u - N v‖ := norm_add_le _ _
      _ ≤ L_R * ‖u - v‖ + L_N * ‖u - v‖ := add_le_add (hR u v) (hN u v)
      _ = (L_R + L_N) * ‖u - v‖ := by ring
  calc ‖rlVolterraOp α T hα hT (R u + N u) - rlVolterraOp α T hα hT (R v + N v)‖
    _ = ‖rlVolterraOp α T hα hT ((R u + N u) - (R v + N v))‖ := by rw [rlVolterraOp_sub]
    _ ≤ (T ^ α / Real.Gamma (α + 1)) * ‖(R u + N u) - (R v + N v)‖ :=
        norm_rlVolterraOp_le hα hT _
    _ ≤ (T ^ α / Real.Gamma (α + 1)) * ((L_R + L_N) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hRN hcoeff_nn
    _ = ((T ^ α / Real.Gamma (α + 1)) * (L_R + L_N)) * ‖u - v‖ := by ring

/-- When $(T^\alpha / \Gamma(\alpha + 1))(L_R + L_N) < 1$, the Volterra fixed-point map
$u \mapsto G - J^\alpha(R u + N u)$ is a strict contraction on $C([0, T], \mathbb{R})$ with
contraction factor $\xi = (T^\alpha / \Gamma(\alpha + 1))(L_R + L_N) \in [0, 1)$. -/
theorem norm_hpstmVolterraMap_sub_le {α T L_R L_N : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {R N : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hR : ∀ u v, ‖R u - R v‖ ≤ L_R * ‖u - v‖)
    (hN : ∀ u v, ‖N u - N v‖ ≤ L_N * ‖u - v‖)
    (hcontr : (T ^ α / Real.Gamma (α + 1)) * (L_R + L_N) < 1)
    (G u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    0 ≤ (T ^ α / Real.Gamma (α + 1)) * (L_R + L_N) ∧
      (T ^ α / Real.Gamma (α + 1)) * (L_R + L_N) < 1 ∧
      ‖(G - rlVolterraOp α T hα hT (R u + N u)) -
          (G - rlVolterraOp α T hα hT (R v + N v))‖ ≤
        ((T ^ α / Real.Gamma (α + 1)) * (L_R + L_N)) * ‖u - v‖ := by
  have hsub : (G - rlVolterraOp α T hα hT (R u + N u)) -
      (G - rlVolterraOp α T hα hT (R v + N v)) =
      -(rlVolterraOp α T hα hT (R u + N u) - rlVolterraOp α T hα hT (R v + N v)) := by abel
  have hbound := norm_rlVolterraOp_sub_le hα hT hR hN u v
  rw [hsub, norm_neg]
  have h1 : (1 : ℝ) ≤ ‖(ContinuousMap.const (Set.Icc (0 : ℝ) T) (1 : ℝ)) - 0‖ := by
    simpa using (ContinuousMap.const (Set.Icc (0 : ℝ) T) (1 : ℝ) - 0).norm_coe_le_norm
      ⟨0, le_rfl, hT⟩
  have hLR : 0 ≤ L_R := by
    have h := hR (ContinuousMap.const _ 1) 0
    have hnn : 0 ≤ ‖R (ContinuousMap.const _ 1) - R 0‖ := norm_nonneg _
    nlinarith
  have hLN : 0 ≤ L_N := by
    have h := hN (ContinuousMap.const _ 1) 0
    have hnn : 0 ≤ ‖N (ContinuousMap.const _ 1) - N 0‖ := norm_nonneg _
    nlinarith
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact ⟨by positivity, hcontr, hbound⟩

private lemma hasDerivAt_riemannLiouvilleIntegral_one_sub_const {α t : ℝ}
    (hα1 : α < 1) (ht : 0 < t) (c : ℝ) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun _ : ℝ ↦ c))
      ((t - 0) ^ (-α) / Real.Gamma (1 - α) * c) t := by
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun _ : ℝ ↦ c) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((s - 0) ^ (1 - α) / Real.Gamma (2 - α)) * c := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hconst := MeasureTheory.riemannLiouvilleIntegral_const (E := ℝ)
      (hα := (by linarith : 0 < 1 - α)) (hax := (mem_Ioi.mp hs).le) c
    rw [smul_eq_mul, show 1 - α + 1 = 2 - α by ring] at hconst; exact hconst
  have hpow : HasDerivAt (fun s : ℝ ↦ (s - 0) ^ (1 - α)) (1 * (t - 0) ^ (-α) * (1 - α)) t :=
    (((hasDerivAt_id' t).sub_const 0).rpow_const (p := 1 - α)
      (Or.inl (sub_pos.mpr ht).ne')).congr_deriv (by rw [show 1 - α - 1 = -α by ring]; ring)
  have hdiv : HasDerivAt (fun s : ℝ ↦ (s - 0) ^ (1 - α) / Real.Gamma (2 - α))
      ((t - 0) ^ (-α) / Real.Gamma (1 - α)) t := by
    refine (hpow.div_const (Real.Gamma (2 - α))).congr_deriv ?_
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
    field_simp [h1α, hG.ne']
  exact (hdiv.mul_const c).congr_of_eventuallyEq hev

private lemma hasDerivAt_riemannLiouvilleIntegral_one_sub_rl {α T t : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hφ : ContinuousOn φ (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (MeasureTheory.riemannLiouvilleIntegral α 0 φ)) (φ t) t := by
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (MeasureTheory.riemannLiouvilleIntegral α 0 φ) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ τ in Set.Ioo 0 s, φ τ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hφ
      (Set.Ioo_subset_Icc_self hs), sub_add_cancel, MeasureTheory.riemannLiouvilleIntegral_one]
  let φext : ℝ → ℝ := fun s ↦ φ (max 0 (min T s))
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  have hφext_cont : Continuous φext :=
    hφ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hφext_eq : ∀ s ∈ Set.Icc 0 T, φext s = φ s := fun s hs ↦ by
    simp [φext, min_eq_right hs.2, max_eq_right hs.1]
  have hd_int : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, φext τ) (φext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφext_cont.intervalIntegrable 0 t)
      hφext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφext_cont.continuousAt
  rw [hφext_eq t (Set.Ioo_subset_Icc_self ht)] at hd_int
  refine hd_int.congr_of_eventuallyEq (hev.trans ?_)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦
    (hφext_eq τ ⟨hτ.1.le, hτ.2.le.trans hs.2.le⟩).symm

/-- **Caputo FPDE recovery (Theorems 1 and 2)**: if $0 < \alpha < 1$, $T > 0$, $u^* \in C^1([0,
T])$, $f$ and $R u^* + N u^*$ are continuous on $[0, T]$, $g$ is constant in time on $[0, T]$, and
$u^*$ solves $u^*(t) = g(t) + (J^\alpha f)(t) - (J^\alpha(R u^* + N u^*))(t)$ on $[0, T]$, then
$u^*(0) = g(0)$ and $({}^C D_{0^+}^\alpha u^*)(t) + R u^*(t) + N u^*(t) = f(t)$ for every
$t \in (0, T)$. -/
theorem hpstm_solves_caputoFPDE {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {R N : (ℝ → ℝ) → (ℝ → ℝ)} {u_star g f : ℝ → ℝ}
    (hu_diff : ContDiffOn ℝ 1 u_star (Set.Icc 0 T)) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hRN_cont : ContinuousOn (R u_star + N u_star) (Set.Icc 0 T))
    (hg_const : ∀ t ∈ Set.Icc 0 T, g t = g 0)
    (heq : ∀ t ∈ Set.Icc 0 T, u_star t = g t + MeasureTheory.riemannLiouvilleIntegral α 0 f t -
      MeasureTheory.riemannLiouvilleIntegral α 0 (R u_star + N u_star) t) :
    u_star 0 = g 0 ∧ ∀ t ∈ Set.Ioo 0 T,
      MeasureTheory.caputoDeriv α 0 u_star t + R u_star t + N u_star t = f t := by
  have hu0 : u_star 0 = g 0 := by
    have h0 := heq 0 ⟨le_rfl, hT.le⟩
    rw [MeasureTheory.riemannLiouvilleIntegral_same,
      MeasureTheory.riemannLiouvilleIntegral_same, add_zero, sub_zero] at h0; exact h0
  refine ⟨hu0, fun t ht ↦ ?_⟩
  have h1α : 0 < 1 - α := by linarith
  let rhsFn : ℝ → ℝ := fun s ↦
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun _ : ℝ ↦ g 0) s +
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (MeasureTheory.riemannLiouvilleIntegral α 0 f) s -
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (MeasureTheory.riemannLiouvilleIntegral α 0 (R u_star + N u_star)) s
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 u_star =ᶠ[𝓝 t] rhsFn := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 u_star s =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          ((fun _ : ℝ ↦ g 0) + MeasureTheory.riemannLiouvilleIntegral α 0 f -
            MeasureTheory.riemannLiouvilleIntegral α 0 (R u_star + N u_star)) s := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hs.2.le⟩
      dsimp only [Pi.sub_apply, Pi.add_apply]; rw [heq τ hτ_icc, hg_const τ hτ_icc]
    have hi1 : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ g 0) s :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable h1α continuousOn_const
    have hi2 := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable h1α
      ((MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hT.le hf_cont).mono
        (Set.Icc_subset_Icc_right hs.2.le)) (x := s)
    have hi3 := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable h1α
      ((MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hT.le hRN_cont).mono
        (Set.Icc_subset_Icc_right hs.2.le)) (x := s)
    dsimp only [rhsFn]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub (hi1.add hi2) hi3,
      MeasureTheory.riemannLiouvilleIntegral_add hi1 hi2]
  have hd_rhs : HasDerivAt rhsFn
      ((t - 0) ^ (-α) / Real.Gamma (1 - α) * g 0 + f t - (R u_star t + N u_star t)) t :=
    ((hasDerivAt_riemannLiouvilleIntegral_one_sub_const hα1 ht.1 (g 0)).add
      (hasDerivAt_riemannLiouvilleIntegral_one_sub_rl hα0 hα1 hf_cont ht)).sub
      (hasDerivAt_riemannLiouvilleIntegral_one_sub_rl hα0 hα1 hRN_cont ht)
  have hrl_eq : MeasureTheory.riemannLiouvilleDeriv α 0 u_star t =
      (t - 0) ^ (-α) / Real.Gamma (1 - α) * g 0 + f t - (R u_star t + N u_star t) := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def]; exact (hd_rhs.congr_of_eventuallyEq hev).deriv
  have hcap_eq := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hu_diff ht
  rw [smul_eq_mul, hu0, hrl_eq] at hcap_eq; linarith

end VolterraAndCaputo

/-! ### Concrete Non-Degenerate Witness on `C(Set.Icc (0 : ℝ) 1, ℝ)` -/

section ConcreteWitness

private noncomputable def witnessMonomial (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ((-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (t : ℝ) ^ n, by fun_prop⟩

private lemma witnessMonomial_zero_eq_const :
    witnessMonomial 0 = ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 2 : ℝ) := by
  ext t; simp [witnessMonomial]

private lemma witnessMonomial_ne_zero (n : ℕ) : witnessMonomial n ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, by simp⟩) h
  simp only [witnessMonomial, ContinuousMap.coe_mk, ContinuousMap.zero_apply, one_pow,
    mul_one, mul_eq_zero] at h1
  rcases h1 with hneg | hpow
  · exact pow_ne_zero n (by norm_num) hneg
  · exact pow_ne_zero (n + 1) (by norm_num) hpow

private lemma norm_witnessMonomial (n : ℕ) : ‖witnessMonomial n‖ = (1 / 2 : ℝ) ^ (n + 1) := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    simp only [witnessMonomial, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
      abs_of_nonneg t.2.1]
    have htpow : (t : ℝ) ^ n ≤ 1 := pow_le_one₀ t.2.1 t.2.2
    calc (1 / 2 : ℝ) ^ (n + 1) * (t : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := by gcongr
      _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _
  · have hle := (witnessMonomial n).norm_coe_le_norm ⟨1, by simp⟩
    simpa [witnessMonomial, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using hle

private lemma witnessVolterra_witnessMonomial (n : ℕ) :
    -(rlVolterraCLM 1 1 zero_lt_one zero_le_one)
      ((((n : ℝ) + 1) * (1 / 2 : ℝ)) • witnessMonomial n) = witnessMonomial (n + 1) := by
  ext t
  have hext : Set.EqOn (extendIcc zero_le_one ((((n : ℝ) + 1) * (1 / 2 : ℝ)) • witnessMonomial n))
      (fun τ : ℝ ↦ (((n : ℝ) + 1) * (1 / 2 : ℝ) * ((-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1))) * τ ^ n)
      (Set.Ioo 0 (t : ℝ)) := by
    intro τ hτ
    rw [extendIcc_of_mem zero_le_one _ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩,
      ContinuousMap.smul_apply, witnessMonomial, ContinuousMap.coe_mk, smul_eq_mul]; ring
  rw [ContinuousMap.neg_apply, rlVolterraCLM_apply, rlVolterraOp_apply,
    MeasureTheory.riemannLiouvilleIntegral_congr hext,
    MeasureTheory.riemannLiouvilleIntegral_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_const_mul,
    integral_pow, zero_pow_eq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
    witnessMonomial, ContinuousMap.coe_mk]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ), pow_succ (1 / 2 : ℝ)]; field_simp [hn1]; ring

private lemma hpstmRecurrenceSeq_witness (n : ℕ) :
    hpstmRecurrenceSeq (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 2 : ℝ))
      (rlVolterraCLM 1 1 zero_lt_one zero_le_one) 0 (fun v ↦ v ^ 2) n = witnessMonomial n := by
  rw [← witnessMonomial_zero_eq_const]
  set u := hpstmRecurrenceSeq (witnessMonomial 0) (rlVolterraCLM 1 1 zero_lt_one zero_le_one)
    0 (fun v ↦ v ^ 2)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
          rw [show u (n + 1) = -rlVolterraCLM 1 1 zero_lt_one zero_le_one
            ((0 : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ)) (u n) +
              adomianPoly (fun v ↦ v ^ 2) u n) from hpstmRecurrenceSeq_succ _ _ _ _ n,
            Pi.zero_apply, zero_add, adomianPoly_sq]
          have hterm : ∀ j ∈ Finset.range (n + 1),
              u j * u (n - j) = (1 / 2 : ℝ) • witnessMonomial n := by
            intro j hj
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [ih j (Nat.lt_succ_of_le hjn), ih (n - j) (by omega)]
            ext t
            simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply,
              witnessMonomial, ContinuousMap.coe_mk, smul_eq_mul]
            have hpow2 : (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (n - j + 1) =
                (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
            calc ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1)) * (t : ℝ) ^ j *
                  (((-1 : ℝ) ^ (n - j) * (1 / 2 : ℝ) ^ (n - j + 1)) * (t : ℝ) ^ (n - j))
              _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j)) *
                    ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (n - j + 1)) *
                    ((t : ℝ) ^ j * (t : ℝ) ^ (n - j)) := by ring
              _ = (-1 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) * (t : ℝ) ^ n := by
                    rw [← pow_add (-1 : ℝ), ← pow_add (t : ℝ), Nat.add_sub_of_le hjn, hpow2]
              _ = (1 / 2 : ℝ) * (((-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (t : ℝ) ^ n) := by ring
          have hsum : ∑ j ∈ Finset.range (n + 1), u j * u (n - j) =
              (((n : ℝ) + 1) * (1 / 2 : ℝ)) • witnessMonomial n := by
            rw [Finset.sum_congr rfl hterm]; ext t; simp; ring
          rw [hsum]; exact witnessVolterra_witnessMonomial n

/-- Concrete non-degenerate witness in the Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)` verifying all
hypotheses of `hpstm_tsum_eq_fixedPoint` jointly for the nonlinear Volterra equation
$u^*(t) = \frac{1}{2} - \int_0^t (u^*(\tau))^2\,\mathrm{d}\tau$: every HPSTM iterate
$u_n(t) = (-1)^n 2^{-(n+1)} t^n$ is nonzero, satisfies $\|u_{n+1}\| \le \frac{1}{2}\|u_n\|$,
the Adomian / He series sums to $(u^*)^2$, and $u^* = \sum_{k=0}^\infty u_k$ solves the fixed-point
equation. -/
theorem hpstm_tsum_eq_fixedPoint_unitIntervalWitness :
    let G : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 2 : ℝ)
    let J : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
      rlVolterraCLM 1 1 zero_lt_one zero_le_one
    let R : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) := 0
    let N : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun v ↦ v ^ 2
    let u := hpstmRecurrenceSeq G J R N
    (∀ n : ℕ, u n ≠ 0) ∧
      (∀ n : ℕ, ‖u (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖u n‖) ∧
      HasSum (adomianPoly N u) (N (∑' k : ℕ, u k)) ∧
      ∑' k : ℕ, u k = G - J (R (∑' k : ℕ, u k) + N (∑' k : ℕ, u k)) := by
  dsimp only
  set G : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 / 2 : ℝ)
  set J := rlVolterraCLM 1 1 zero_lt_one zero_le_one
  set u := hpstmRecurrenceSeq G J 0 (fun v ↦ v ^ 2)
  have hu_eq : ∀ n : ℕ, u n = witnessMonomial n := hpstmRecurrenceSeq_witness
  have hne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by rw [hu_eq]; exact witnessMonomial_ne_zero n
  have hratio : ∀ n : ℕ, ‖u (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖u n‖ := fun n ↦ by
    rw [hu_eq, hu_eq, norm_witnessMonomial, norm_witnessMonomial, pow_succ]
    exact le_of_eq (mul_comm _ _)
  have hhasSum : HasSum (adomianPoly (fun v : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ v ^ 2) u)
      ((∑' k : ℕ, u k) ^ 2) :=
    hasSum_adomianPoly_sq (summable_norm_of_ratio_le (by norm_num) (by norm_num) hratio)
  exact ⟨hne, hratio, hhasSum,
    hpstm_tsum_eq_fixedPoint G J 0 (fun v ↦ v ^ 2) (by norm_num) (by norm_num) hratio hhasSum⟩

end ConcreteWitness

end Papers.arxiv_2506_20457
