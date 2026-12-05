module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.Defs

import PaperLib.Analysis.UnivalentFunctions.Littlewood
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Radial Parseval, Rogosinski $L^2$ Subordination, and Sub-Disc Area Bounds

This module establishes the complex-analytic $L^2$ and sub-disc Dirichlet area inequalities on
`Metric.ball (0 : ℂ) 1` and the disk Schur class `Complex.IsDiskSchur` under standard Lean
axioms:

1. **Radial $L^2$ Parseval identity**: Parseval's series identity for circle averages
   `Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ` of holomorphic functions on `Metric.ball 0 1`.
2. **Rogosinski $L^2$ partial-sum subordination and weighted Abel summation**: Rogosinski's
   partial-sum inequality $\sum_{n=1}^k |a_n(f)|^2 \le \sum_{n=1}^k |a_n(g)|^2$ under
   `Complex.IsSubordinate f g`, specialization to `Complex.IsDiskSchur` via unit-disc Möbius
   subordination, and antitone weighted Abel summation starting at $n = 1$.
3. **Kayumov–Ponnusamy and Ismagilov sub-disc area bounds**: sharp inequalities for
   `Complex.diskDirichletArea f r / Real.pi` and `pseudoAreaRatio f r` on
   $0 \le r \le 1 / \sqrt{2}$, together with an explicit refutation at
   $r = 4 / 5 > 1 / \sqrt{2}$ on $z \mapsto z^2$.

## Main declarations

- `Papers.arxiv_2512_04768.hasSum_circleAverage_norm_sq`,
  `Papers.arxiv_2512_04768.circleAverage_norm_sq_eq_tsum`: radial $L^2$ Parseval identity.
- `Papers.arxiv_2512_04768.sum_norm_taylorCoeffZero_sq_le_of_isSubordinate`,
  `Papers.arxiv_2512_04768.IsDiskSchur.sum_norm_taylorCoeffZero_sq_le`,
  `Papers.arxiv_2512_04768.IsDiskSchur.tsum_weight_mul_norm_taylorCoeffZero_sq_le`:
  Rogosinski $L^2$ partial-sum subordination and antitone weighted Abel summation.
- `Papers.arxiv_2512_04768.IsDiskSchur.diskDirichletArea_div_pi_le`,
  `Papers.arxiv_2512_04768.IsDiskSchur.diskDirichletArea_lt_pi`,
  `Papers.arxiv_2512_04768.IsDiskSchur.pseudoAreaRatio_le`,
  `Papers.arxiv_2512_04768.counterexample_pseudoAreaRatio_gt_inv_sqrt_two`: sharp bounds on
  $S_r/\pi$ and $S_r/(\pi - S_r)$ for $0 \le r \le 1 / \sqrt{2}$ and failure at $r = 4 / 5$.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1.2: `hasSum_circleAverage_norm_sq`,
  `circleAverage_norm_sq_eq_tsum`, `IsDiskSchur.diskDirichletArea_lt_pi`,
  `IsDiskSchur.pseudoAreaRatio_le`, `counterexample_pseudoAreaRatio_gt_inv_sqrt_two`.
- Section 2: `sum_norm_taylorCoeffZero_sq_le_of_isSubordinate`,
  `IsDiskSchur.sum_norm_taylorCoeffZero_sq_le`,
  `IsDiskSchur.tsum_weight_mul_norm_taylorCoeffZero_sq_le`,
  `IsDiskSchur.diskDirichletArea_div_pi_le`.

## Formalization Notes

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), displayed inequality
`\label{e-11.18}` in Section 1.2 states the pseudo-area ratio bound
$S_r / (\pi - S_r) \le r^2 (1 - |a_0|^2)^2 / ((1 - r^2)(1 - r^2 |a_0|^4))$ without displaying the
radius restriction $r \le 1 / \sqrt{2}$ stated in `\label{ee-2.1}`. For $r = 4 / 5 \in
(1 / \sqrt{2}, 1)$, the disk Schur map $f(z) = z^2$ satisfies $S_{4/5}(f) = (512 / 625)\pi < \pi$
and $S_{4/5}(f) / (\pi - S_{4/5}(f)) = 512 / 113 > 16 / 9$, as verified in
`counterexample_pseudoAreaRatio_gt_inv_sqrt_two`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2512_04768

/-! ### Radial $L^2$ Parseval identity on `Metric.ball (0 : ℂ) 1` -/

private lemma integral_exp_int_mul_two_pi (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.ofReal_mul]
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hcongr : (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) :=
      funext fun _ ↦ by ring_nf
    have hper : Complex.exp ((k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hcongr, integral_exp_mul_complex hc]
    simp [Complex.ofReal_mul, hper]

private lemma circleAverage_norm_sq_finset_sum (c : ℕ → ℂ) (M : ℕ) (ρ : ℝ) :
    Real.circleAverage (fun z ↦ ‖∑ n ∈ Finset.range M, c n * z ^ n‖ ^ 2) 0 ρ =
      ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ρ ^ (2 * n) := by
  let S : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range M, c n * z ^ n
  have hnorm_re : ∀ θ : ℝ, ‖S (circleMap 0 ρ θ)‖ ^ 2 =
      (starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ)).re := fun θ ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexpand : ∀ θ : ℝ, starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ) =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc starRingEnd ℂ (c m * (circleMap 0 ρ θ) ^ m) * (c n * (circleMap 0 ρ θ) ^ n)
        = (starRingEnd ℂ (c m) * c n * ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n)) *
            (starRingEnd ℂ (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))) *
              Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by
          simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul, map_mul, map_pow,
            Complex.conj_ofReal]
          ring
      _ = (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← pow_add, ← Complex.exp_conj, ← Complex.exp_add]
          congr 2
          simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
  have hint_term : ∀ m n : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      volume 0 (2 * Real.pi) := fun m n ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hint_prod : IntervalIntegrable
      (fun θ : ℝ ↦ starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hint_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ)) =
      (2 * Real.pi : ℂ) *
        ∑ m ∈ Finset.range M, starRingEnd ℂ (c m) * c m * (ρ : ℂ) ^ (2 * m) := by
    simp_rw [hexpand]
    have hint_sum : ∀ m : ℕ, IntervalIntegrable
        (fun θ : ℝ ↦ ∑ n ∈ Finset.range M,
          (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) := fun m ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ hint_sum m]
    have hinner : ∀ m ∈ Finset.range M,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range M,
            (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
              Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
          (2 * Real.pi : ℂ) * (starRingEnd ℂ (c m) * c m * (ρ : ℂ) ^ (2 * m)) := by
      intro m hm
      rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint_term m n]
      have hterm : ∀ n ∈ Finset.range M,
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (starRingEnd ℂ (c m) * c n * (ρ : ℂ) ^ (m + n)) *
                Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            if n = m then (2 * Real.pi : ℂ) * (starRingEnd ℂ (c m) * c m * (ρ : ℂ) ^ (2 * m))
            else 0 := by
        intro n _
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi]
        have hiff : ((n : ℤ) - (m : ℤ) = 0) ↔ n = m := by omega
        simp only [hiff]
        split_ifs with hnm
        · subst hnm; rw [← two_mul]; ring
        · simp
      rw [Finset.sum_congr rfl hterm]
      simp [hm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  change Real.circleAverage (fun z ↦ ‖S z‖ ^ 2) 0 ρ = _
  rw [Real.circleAverage_def]
  simp_rw [hnorm_re]
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_prod
  change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ)).re) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      starRingEnd ℂ (S (circleMap 0 ρ θ)) * S (circleMap 0 ρ θ)).re at hre_comm
  rw [smul_eq_mul, hre_comm, hint_eval]
  have hre_sum : ((2 * Real.pi : ℂ) *
        ∑ m ∈ Finset.range M, starRingEnd ℂ (c m) * c m * (ρ : ℂ) ^ (2 * m)).re =
      (2 * Real.pi) * ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 * ρ ^ (2 * m) := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hre_sum, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- **Radial $L^2$ Parseval identity on the unit disc.** For `f` complex differentiable on
`Metric.ball (0 : ℂ) 1` and `0 ≤ ρ < 1`, the series $\sum_{n=0}^\infty |a_n|^2 \rho^{2n}$ sums
to the circle average of `‖f‖ ^ 2` on `Metric.sphere 0 ρ`. -/
theorem hasSum_circleAverage_norm_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ) := by
  have hu := Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨hρ0, hρ1⟩
  let B : ℝ := ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ρ ^ n
  let F : ℕ → ℝ → ℝ := fun M θ ↦
    ‖∑ n ∈ Finset.range M, Complex.taylorCoeffZero f n * (circleMap 0 ρ θ) ^ n‖ ^ 2
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 ρ θ‖ = ρ := fun θ ↦ by
    rw [norm_circleMap_zero, abs_of_nonneg hρ0]
  have hcm_mem : ∀ θ : ℝ, circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, hcm_norm]; exact hρ1
  have hF_le : ∀ M : ℕ, ∀ θ : ℝ, ‖F M θ‖ ≤ B ^ 2 := fun M θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖∑ n ∈ Finset.range M,
        Complex.taylorCoeffZero f n * (circleMap 0 ρ θ) ^ n‖ ≤ B := by
      calc ‖∑ n ∈ Finset.range M, Complex.taylorCoeffZero f n * (circleMap 0 ρ θ) ^ n‖
          ≤ ∑ n ∈ Finset.range M,
              ‖Complex.taylorCoeffZero f n * (circleMap 0 ρ θ) ^ n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range M, ‖Complex.taylorCoeffZero f n‖ * ρ ^ n :=
            Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, hcm_norm]
        _ ≤ B := hu.sum_le_tsum (Finset.range M) fun k _ ↦
            mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hint_tendsto :
      Tendsto (fun M ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F M θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ^ 2)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B ^ 2)
      (Filter.Eventually.of_forall fun M ↦ (by fun_prop : Continuous (F M)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun M ↦ ae_of_all _ fun θ _ ↦ hF_le M θ)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦
        (((Complex.hasSum_taylorCoeffZero_mul_pow hf (hcm_mem θ)).tendsto_sum_nat).norm).pow 2)
  have havg_tendsto : Tendsto
      (fun M ↦ ∑ n ∈ Finset.range M, ‖Complex.taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n)) atTop
      (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ)) := by
    refine (hint_tendsto.const_smul (2 * Real.pi)⁻¹).congr fun M ↦ ?_
    change Real.circleAverage
      (fun z ↦ ‖∑ n ∈ Finset.range M, Complex.taylorCoeffZero f n * z ^ n‖ ^ 2) 0 ρ = _
    exact circleAverage_norm_sq_finset_sum (Complex.taylorCoeffZero f) M ρ
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _)) _).mpr havg_tendsto

/-- Radial $L^2$ Parseval identity in `tsum` form on `Metric.ball (0 : ℂ) 1`. -/
theorem circleAverage_norm_sq_eq_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ =
      ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n) :=
  (hasSum_circleAverage_norm_sq hf hρ0 hρ1).tsum_eq.symm

private lemma sum_le_of_mul_pow_le_on_Ioo (u : ℕ → ℝ) (M : ℕ) {C : ℝ}
    (h : ∀ ρ ∈ Ioo (0 : ℝ) 1, (∑ n ∈ Finset.range M, u n * ρ ^ (2 * n)) ≤ C) :
    (∑ n ∈ Finset.range M, u n) ≤ C := by
  let Φ : ℝ → ℝ := fun ρ ↦ ∑ n ∈ Finset.range M, u n * ρ ^ (2 * n)
  have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one)
  have htend : Tendsto Φ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (Φ 1)) :=
    (by fun_prop : Continuous Φ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [Φ] using le_of_tendsto htend (eventually_nhdsWithin_of_forall h)

/-! ### Rogosinski $L^2$ partial-sum subordination and weighted Abel summation -/

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, g n) = ∑ m ∈ Finset.range k, g (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_range_succ_eq_zero_add_Icc (g : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1), g n) = g 0 + ∑ n ∈ Finset.Icc 1 k, g n := by
  rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range, add_comm]

private lemma taylorCoeffZero_finset_sum_pow (c : ℕ → ℂ) (M n : ℕ) :
    Complex.taylorCoeffZero (fun w ↦ ∑ m ∈ Finset.range M, c m * w ^ m) n =
      if n < M then c n else 0 := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ if m < M then c m else 0)
    (fun w _ ↦ ?_) n
  have hsum : ∑ m ∈ Finset.range M, (if m < M then c m else 0) * w ^ m =
      ∑ m ∈ Finset.range M, c m * w ^ m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range M) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  simp [Nat.not_lt.mpr hm]

private lemma taylorCoeffZero_pow_mul_eq_zero_of_lt {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1)) {m n : ℕ} (hn : n < m) :
    Complex.taylorCoeffZero (fun w ↦ w ^ m * H w) n = 0 := by
  let d : ℕ → ℂ := fun j ↦ if m ≤ j then Complex.taylorCoeffZero H (j - m) else 0
  have hd_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ d j * w ^ j) (w ^ m * H w) := fun w hw ↦ by
    rw [← hasSum_nat_add_iff' m]
    have hinit : (∑ j ∈ Finset.range m, d j * w ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [d, Nat.not_le.mpr (Finset.mem_range.mp hj)]
    rw [hinit, sub_zero]
    refine ((Complex.hasSum_taylorCoeffZero_mul_pow hH hw).mul_left (w ^ m)).congr_fun fun k ↦ ?_
    simp only [d, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; ring
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := d) hd_sum n]
  simp [d, Nat.not_le.mpr hn]

private lemma taylorCoeffZero_succ_eq_taylorCoeffZero_dslope {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hG0 : G 0 = 0) (n : ℕ) :
    Complex.taylorCoeffZero G (n + 1) = Complex.taylorCoeffZero (dslope G 0) n := by
  have hd : DifferentiableOn ℂ (dslope G 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hG
  let c : ℕ → ℂ := fun j ↦ if j = 0 then 0 else Complex.taylorCoeffZero (dslope G 0) (j - 1)
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ c j * w ^ j) (G w) := fun w hw ↦ by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, c, ↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_sub_cancel]
    have hmul : G w = w * dslope G 0 w := by
      have h := sub_smul_dslope G 0 w
      rw [sub_zero, smul_eq_mul, hG0, sub_zero] at h
      exact h.symm
    rw [hmul]
    exact ((Complex.hasSum_taylorCoeffZero_mul_pow hd hw).mul_left w).congr_fun fun k ↦ by ring
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := c) hsum (n + 1)]
  simp [c]

private lemma exists_eq_pow_mul_of_taylorCoeffZero_eq_zero :
    ∀ (m : ℕ) {G : ℂ → ℂ}, DifferentiableOn ℂ G (Metric.ball 0 1) →
      (∀ n < m, Complex.taylorCoeffZero G n = 0) →
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, G w = w ^ m * H w
  | 0, G, hG, _ => ⟨G, hG, fun _ _ ↦ by simp⟩
  | m + 1, G, hG, hzero => by
    have hG0 : G 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ m)
    have hd : DifferentiableOn ℂ (dslope G 0) (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hG
    have hd_zero : ∀ n < m, Complex.taylorCoeffZero (dslope G 0) n = 0 := fun n hn ↦ by
      rw [← taylorCoeffZero_succ_eq_taylorCoeffZero_dslope hG hG0 n]
      exact hzero (n + 1) (Nat.succ_lt_succ hn)
    obtain ⟨H, hH, hGH⟩ := exists_eq_pow_mul_of_taylorCoeffZero_eq_zero m hd hd_zero
    refine ⟨H, hH, fun w hw ↦ ?_⟩
    have hmul : G w = w * dslope G 0 w := by
      have h := sub_smul_dslope G 0 w
      rw [sub_zero, smul_eq_mul, hG0, sub_zero] at h
      exact h.symm
    rw [hmul, hGH w hw, ← mul_assoc, ← pow_succ']

private lemma taylorCoeffZero_sub {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f₁ z - f₂ z) n =
      Complex.taylorCoeffZero f₁ n - Complex.taylorCoeffZero f₂ n := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun k ↦ Complex.taylorCoeffZero f₁ k - Complex.taylorCoeffZero f₂ k) (fun z hz ↦ ?_) n
  exact ((Complex.hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
    (Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun k ↦ by ring

/-- **Rogosinski $L^2$ partial-sum subordination inequality.** If `g` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and `f` is Lindelöf subordinate to `g` (`Complex.IsSubordinate f g`), then
for every `k : ℕ`, $\sum_{n=1}^k |a_n(f)|^2 \le \sum_{n=1}^k |a_n(g)|^2$. -/
theorem sum_norm_taylorCoeffZero_sq_le_of_isSubordinate {f g : ℂ → ℂ}
    (hsub : Complex.IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero f n‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero g n‖ ^ 2 := by
  have h0_eq : f 0 = g 0 := hsub.map_zero_eq
  rw [Complex.isSubordinate_iff] at hsub
  obtain ⟨ω, hω, hfg⟩ := hsub
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (hg.comp hω.differentiableOn hω.mapsTo).congr hfg
  let P : ℂ → ℂ := fun w ↦ ∑ n ∈ Finset.range (k + 1), Complex.taylorCoeffZero g n * w ^ n
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := fun w _ ↦
    (by fun_prop : DifferentiableAt ℂ P w).differentiableWithinAt
  have hPω_diff : DifferentiableOn ℂ (P ∘ ω) (Metric.ball 0 1) :=
    hP_diff.comp hω.differentiableOn hω.mapsTo
  have hrem_zero : ∀ n < k + 1, Complex.taylorCoeffZero (fun w ↦ g w - P w) n = 0 := fun n hn ↦ by
    rw [taylorCoeffZero_sub hg hP_diff, taylorCoeffZero_finset_sum_pow]
    simp [hn]
  obtain ⟨H, hH_diff, hH_eq⟩ :=
    exists_eq_pow_mul_of_taylorCoeffZero_eq_zero (k + 1) (hg.sub hP_diff) hrem_zero
  have hω_dslope : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  let Ψ : ℂ → ℂ := fun z ↦ (dslope ω 0 z) ^ (k + 1) * H (ω z)
  have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball 0 1) :=
    (hω_dslope.pow (k + 1)).mul (hH_diff.comp hω.differentiableOn hω.mapsTo)
  have hfP_eqOn : Set.EqOn (fun z ↦ f z - (P ∘ ω) z) (fun z ↦ z ^ (k + 1) * Ψ z)
      (Metric.ball 0 1) := fun z hz ↦ by
    have hω_mul : ω z = z * dslope ω 0 z := by
      have h := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
      exact h.symm
    dsimp only [Ψ]
    rw [hfg hz]
    change (g - P) (ω z) = z ^ (k + 1) * (dslope ω 0 z ^ (k + 1) * H (ω z))
    rw [hH_eq (ω z) (hω.mapsTo hz), hω_mul, mul_pow]; ring
  have hcoeff_eq : ∀ n < k + 1, Complex.taylorCoeffZero f n =
      Complex.taylorCoeffZero (P ∘ ω) n := fun n hn ↦ by
    have h1 : Complex.taylorCoeffZero (fun z ↦ f z - (P ∘ ω) z) n =
        Complex.taylorCoeffZero (fun z ↦ z ^ (k + 1) * Ψ z) n := by
      simp only [← taylorCoeffAtZero_eq_taylorCoeffZero]
      exact Complex.taylorCoeffAtZero_congr hfP_eqOn n
    rw [taylorCoeffZero_sub hf_diff hPω_diff, taylorCoeffZero_pow_mul_eq_zero_of_lt hΨ_diff hn]
      at h1
    exact sub_eq_zero.mp h1
  have hsub_P : Complex.IsSubordinate (P ∘ ω) P :=
    Complex.isSubordinate_iff.mpr ⟨ω, hω, fun _ _ ↦ rfl⟩
  have hrange_le : (∑ n ∈ Finset.range (k + 1), ‖Complex.taylorCoeffZero f n‖ ^ 2) ≤
      ∑ n ∈ Finset.range (k + 1), ‖Complex.taylorCoeffZero g n‖ ^ 2 := by
    refine sum_le_of_mul_pow_le_on_Ioo (fun n ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2)
      (k + 1) fun ρ hρ ↦ ?_
    have hparseval_Pω := hasSum_circleAverage_norm_sq hPω_diff hρ.1.le hρ.2
    calc (∑ n ∈ Finset.range (k + 1), ‖Complex.taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n))
        = ∑ n ∈ Finset.range (k + 1),
            ‖Complex.taylorCoeffZero (P ∘ ω) n‖ ^ 2 * ρ ^ (2 * n) :=
          Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff_eq n (Finset.mem_range.mp hn)]
      _ ≤ Real.circleAverage (fun z ↦ ‖(P ∘ ω) z‖ ^ 2) 0 ρ :=
          (hparseval_Pω.summable.sum_le_tsum (Finset.range (k + 1))
            fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)).trans_eq
            hparseval_Pω.tsum_eq
      _ ≤ Real.circleAverage (fun w ↦ ‖P w‖ ^ 2) 0 ρ :=
          hsub_P.circleAverage_norm_sq_le hP_diff hρ.1 hρ.2
      _ = ∑ n ∈ Finset.range (k + 1), ‖Complex.taylorCoeffZero g n‖ ^ 2 * ρ ^ (2 * n) :=
          circleAverage_norm_sq_finset_sum (Complex.taylorCoeffZero g) (k + 1) ρ
      _ ≤ ∑ n ∈ Finset.range (k + 1), ‖Complex.taylorCoeffZero g n‖ ^ 2 :=
          Finset.sum_le_sum fun n _ ↦
            mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ.1.le hρ.2.le)
  rw [sum_range_succ_eq_zero_add_Icc, sum_range_succ_eq_zero_add_Icc,
    Complex.taylorCoeffZero_zero, Complex.taylorCoeffZero_zero, h0_eq] at hrange_le
  linarith

private lemma isSubordinate_moebius_of_norm_zero_lt_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (h0 : ‖f 0‖ < 1) :
    Complex.IsSubordinate f (fun w : ℂ ↦ (w + f 0) / (1 + starRingEnd ℂ (f 0) * w)) := by
  have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) := by
    rcases hf.lt_one_or_eqOn_const with hlt | ⟨c, hc1, heq⟩
    · exact fun z hz ↦ mem_ball_zero_iff.mpr (hlt z hz)
    · exfalso
      have heq0 := heq (mem_ball_self one_pos)
      rw [Function.const_apply] at heq0
      have hnorm : ‖f 0‖ = 1 := by rw [heq0, hc1]
      linarith
  let ω : ℂ → ℂ := fun z ↦ (f z - f 0) / (1 - starRingEnd ℂ (f 0) * f z)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one h0).comp
      hf.differentiableOn hmaps
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    have hp := TauCeti.pseudoHyperbolicExpr_map_le hf.differentiableOn hmaps hz
      (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right] at hp
    exact mem_ball_zero_iff.mpr (hp.trans_lt (mem_ball_zero_iff.mp hz))
  have hω_zero : ω 0 = 0 := by simp [ω]
  refine Complex.isSubordinate_iff.mpr
    ⟨ω, Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω_zero⟩, fun z hz ↦ ?_⟩
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one h0 (hmaps hz)
  simpa [ω, Function.comp_apply, sub_neg_eq_add, neg_mul] using hinv.symm

private lemma differentiableOn_moebius_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableOn ℂ (fun w ↦ (w + c) / (1 + starRingEnd ℂ c * w)) (Metric.ball 0 1) := by
  refine (differentiableOn_id.add (differentiableOn_const c)).div
    ((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_const (starRingEnd ℂ c)).mul differentiableOn_id)) fun w hw ↦ ?_
  have hlt : ‖-(starRingEnd ℂ c * w)‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg w) hc.le).trans_lt (mem_ball_zero_iff.mp hw)
  rw [show (1 : ℂ) + starRingEnd ℂ c * w = 1 - -(starRingEnd ℂ c * w) by ring]
  exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

private lemma taylorCoeffZero_moebius_succ_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) (m : ℕ) :
    Complex.taylorCoeffZero (fun w ↦ (w + c) / (1 + starRingEnd ℂ c * w)) (m + 1) =
      ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * (-starRingEnd ℂ c) ^ m := by
  let coeff : ℕ → ℂ := fun n ↦
    match n with
    | 0 => c
    | j + 1 => ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * (-starRingEnd ℂ c) ^ j
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ coeff n * w ^ n) ((w + c) / (1 + starRingEnd ℂ c * w)) :=
    fun w hw ↦ by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, coeff, pow_zero, mul_one]
      have hlt : ‖(-starRingEnd ℂ c) * w‖ < 1 := by
        rw [norm_mul, norm_neg, Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg w) hc.le).trans_lt (mem_ball_zero_iff.mp hw)
      have hden_ne : (1 : ℂ) + starRingEnd ℂ c * w ≠ 0 := by
        rw [show (1 : ℂ) + starRingEnd ℂ c * w = 1 - (-starRingEnd ℂ c) * w by ring]
        exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
      have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left
        (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * w)
      have hval : (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * w) * (1 - (-starRingEnd ℂ c) * w)⁻¹ =
          (w + c) / (1 + starRingEnd ℂ c * w) - c := by
        have hcc : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
        rw [show (1 : ℂ) - (-starRingEnd ℂ c) * w = 1 + starRingEnd ℂ c * w by ring,
          div_sub' hden_ne, ← div_eq_mul_inv]
        congr 1; push_cast; linear_combination w * hcc
      rw [hval] at hgeom
      exact hgeom.congr_fun fun j ↦ by rw [mul_pow]; ring
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := coeff) hsum (m + 1)

/-- **Rogosinski $L^2$ partial-sum bound on $\mathcal{B}$.** For every `f` in
`Complex.IsDiskSchur` and every `k : ℕ`,
$\sum_{n=1}^k |a_n|^2 \le (1 - |a_0|^2)^2 \sum_{n=0}^{k-1} |a_0|^{2n}$. -/
theorem IsDiskSchur.sum_norm_taylorCoeffZero_sq_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero f n‖ ^ 2) ≤
      (1 - ‖f 0‖ ^ 2) ^ 2 * ∑ n ∈ Finset.range k, (‖f 0‖ ^ 2) ^ n := by
  rcases (IsDiskSchur.norm_apply_zero_le_one hf).lt_or_eq with h0 | h0
  · have hle := sum_norm_taylorCoeffZero_sq_le_of_isSubordinate
      (isSubordinate_moebius_of_norm_zero_lt_one hf h0)
      (differentiableOn_moebius_of_norm_lt_one h0) k
    simp_rw [sum_Icc_one_eq_sum_range] at hle ⊢
    refine hle.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [taylorCoeffZero_moebius_succ_of_norm_lt_one h0 m, norm_mul, norm_pow, norm_neg,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul,
      mul_comm m 2, pow_mul]
  · have hlhs : (∑ n ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero f n‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [IsDiskSchur.taylorCoeffZero_eq_zero_of_norm_zero_eq_one hf h0
          (Finset.mem_Icc.mp hn).1, norm_zero, zero_pow two_ne_zero]
    rw [hlhs, h0]; simp

private lemma abel_sum_range (W A : ℕ → ℝ) :
    ∀ M : ℕ, (∑ m ∈ Finset.range M, W m * A m) =
      (∑ j ∈ Finset.range M, (W j - W (j + 1)) * (∑ i ∈ Finset.range (j + 1), A i)) +
        W M * (∑ i ∈ Finset.range M, A i)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, abel_sum_range W A M, Finset.sum_range_succ,
      Finset.sum_range_succ (f := A)]
    ring

/-- **Antitone weighted Abel summation on $\mathcal{B}$ (starting at `n = 1`).** For `f` in
`Complex.IsDiskSchur` and any sequence `w : ℕ → ℝ` that is nonnegative and antitone on
`Set.Ici 1`, the weighted series $\sum_{n=0}^\infty w(n + 1) |a_{n+1}|^2$ is summable and bounded
above by $(1 - |a_0|^2)^2 \sum_{n=0}^\infty w(n + 1) |a_0|^{2n}$. -/
theorem IsDiskSchur.tsum_weight_mul_norm_taylorCoeffZero_sq_le {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) {w : ℕ → ℝ} (hw0 : ∀ n, 1 ≤ n → 0 ≤ w n)
    (hw_anti : AntitoneOn w (Set.Ici 1)) :
    Summable (fun n : ℕ ↦ w (n + 1) * ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2) ∧
      (∑' n : ℕ, w (n + 1) * ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2) ≤
        (1 - ‖f 0‖ ^ 2) ^ 2 * ∑' n : ℕ, w (n + 1) * (‖f 0‖ ^ 2) ^ n := by
  have hw_le_w1 : ∀ m : ℕ, w (m + 1) ≤ w 1 := fun m ↦
    hw_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)
  have hu_sum : Summable (fun m : ℕ ↦ ‖Complex.taylorCoeffZero f (m + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr (IsDiskSchur.tsum_norm_taylorCoeffZero_sq_le_one hf).1
  have hwu_sum : Summable (fun m : ℕ ↦ w (m + 1) * ‖Complex.taylorCoeffZero f (m + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hw0 _ (by omega)) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (hw_le_w1 m) (sq_nonneg _)) (hu_sum.mul_left (w 1))
  refine ⟨hwu_sum, ?_⟩
  rcases (IsDiskSchur.norm_apply_zero_le_one hf).lt_or_eq with h0 | h0
  · let a : ℝ := ‖f 0‖
    have ha2_lt : a ^ 2 < 1 := by nlinarith [norm_nonneg (f 0)]
    have hwv_sum : Summable (fun m : ℕ ↦ w (m + 1) * (a ^ 2) ^ m) :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (hw0 _ (by omega)) (pow_nonneg (sq_nonneg a) m))
        (fun m ↦ mul_le_mul_of_nonneg_right (hw_le_w1 m) (pow_nonneg (sq_nonneg a) m))
        ((summable_geometric_of_lt_one (sq_nonneg a) ha2_lt).mul_left (w 1))
    let u : ℕ → ℝ := fun m ↦ ‖Complex.taylorCoeffZero f (m + 1)‖ ^ 2
    let v : ℕ → ℝ := fun m ↦ (1 - a ^ 2) ^ 2 * (a ^ 2) ^ m
    have hpart_le : ∀ k : ℕ, (∑ m ∈ Finset.range k, u m) ≤ ∑ m ∈ Finset.range k, v m := fun k ↦ by
      rw [← sum_Icc_one_eq_sum_range (fun n ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2) k]
      simpa [v, a, Finset.mul_sum] using IsDiskSchur.sum_norm_taylorCoeffZero_sq_le hf k
    have hM_le : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, w (m + 1) * u m) ≤ ∑ m ∈ Finset.range M, w (m + 1) * v m := by
      intro M
      rw [abel_sum_range (fun m ↦ w (m + 1)) u M, abel_sum_range (fun m ↦ w (m + 1)) v M]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
        (mul_le_mul_of_nonneg_left (hpart_le M) (hw0 (M + 1) (by omega)))
      exact mul_le_mul_of_nonneg_left (hpart_le (j + 1))
        (sub_nonneg.mpr (hw_anti (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)))
    have hwv_scaled : Summable (fun m ↦ w (m + 1) * v m) :=
      (hwv_sum.mul_left ((1 - a ^ 2) ^ 2)).congr fun m ↦ by dsimp only [v]; ring
    have htsum_le := hwu_sum.tsum_le_of_sum_range_le fun M ↦
      (hM_le M).trans (hwv_scaled.sum_le_tsum (Finset.range M) fun m _ ↦
        mul_nonneg (hw0 _ (by omega)) (mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg a) m)))
    refine htsum_le.trans_eq ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp only [v]; ring
  · have hlhs : (fun n : ℕ ↦ w (n + 1) * ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [IsDiskSchur.taylorCoeffZero_eq_zero_of_norm_zero_eq_one hf h0 (by omega), norm_zero,
          zero_pow two_ne_zero, mul_zero]
    rw [hlhs, tsum_zero, h0]; simp

/-! ### Kayumov–Ponnusamy and Ismagilov sub-disc area bounds ($0 \le r \le 1 / \sqrt{2}$) -/

private lemma tsum_succ_mul_geometric_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, (n + 1 : ℝ) * q ^ n) = 1 / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hadd : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * q ^ n) (q / (1 - q) ^ 2 + (1 - q)⁻¹) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm)).congr_fun fun n ↦ by ring
  rw [hadd.tsum_eq]
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  field_simp [hne]; ring

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  have hgt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact (div_lt_one (zero_lt_one.trans hgt)).mpr hgt

private lemma sq_le_half_of_le_inv_sqrt_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 2) :
    r ^ 2 ≤ 1 / 2 := by
  have h1 : r ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1

private lemma antitoneOn_mul_pow_of_sq_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 2) :
    AntitoneOn (fun n : ℕ ↦ (n : ℝ) * r ^ (2 * n)) (Set.Ici 1) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) * r ^ (2 * (n + 1)) ≤ (n : ℝ) * r ^ (2 * n) := by
    intro n hn
    have hn_le : ((n + 1 : ℕ) : ℝ) * (1 / 2) ≤ (n : ℝ) := by
      have hreal : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hreal ⊢; linarith
    have hrpow : 0 ≤ r ^ (2 * n) := pow_nonneg hr0 _
    calc ((n + 1 : ℕ) : ℝ) * r ^ (2 * (n + 1))
        = (((n + 1 : ℕ) : ℝ) * r ^ 2) * r ^ (2 * n) := by rw [Nat.mul_succ, pow_add]; ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * (1 / 2)) * r ^ (2 * n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg _)) hrpow
      _ ≤ (n : ℝ) * r ^ (2 * n) := mul_le_mul_of_nonneg_right hn_le hrpow
  intro i hi j hj hij
  rw [mem_Ici] at hi
  clear hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    change ((i + d + 1 : ℕ) : ℝ) * r ^ (2 * (i + d + 1)) ≤ (i : ℝ) * r ^ (2 * i)
    exact (hstep (i + d) (by omega)).trans ih

/-- **Kayumov–Ponnusamy normalized sub-disc area bound.** For every `f` in
`Complex.IsDiskSchur` and `0 ≤ r ≤ 1 / √2`,
$S_r(f) / \pi \le r^2 (1 - |a_0|^2)^2 / (1 - |a_0|^2 r^2)^2$. -/
theorem IsDiskSchur.diskDirichletArea_div_pi_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 2) :
    Complex.diskDirichletArea f r / Real.pi ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 := by
  have hr1 : r < 1 := hr.trans_lt inv_sqrt_two_lt_one
  have hr2 : r ^ 2 ≤ 1 / 2 := sq_le_half_of_le_inv_sqrt_two hr0 hr
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) * r ^ (2 * n)
  have hw0 : ∀ n, 1 ≤ n → 0 ≤ w n := fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
  have hle := (IsDiskSchur.tsum_weight_mul_norm_taylorCoeffZero_sq_le hf hw0
    (antitoneOn_mul_pow_of_sq_le_half hr0 hr2)).2
  have hlhs : Complex.diskDirichletArea f r / Real.pi =
      ∑' n : ℕ, w (n + 1) * ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 := by
    rw [Complex.diskDirichletArea_div_pi_eq_tsum_succ hf.differentiableOn ⟨hr0, hr1⟩]
    exact tsum_congr fun n ↦ by dsimp only [w]; push_cast; ring
  have ha1 : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  have ha2_le : ‖f 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f 0)]
  have hq0 : 0 ≤ ‖f 0‖ ^ 2 * r ^ 2 := by positivity
  have hq1 : ‖f 0‖ ^ 2 * r ^ 2 < 1 := by nlinarith [sq_nonneg r]
  have hrhs : (1 - ‖f 0‖ ^ 2) ^ 2 * (∑' n : ℕ, w (n + 1) * (‖f 0‖ ^ 2) ^ n) =
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2 := by
    have hterm : (fun n : ℕ ↦ w (n + 1) * (‖f 0‖ ^ 2) ^ n) =
        fun n : ℕ ↦ r ^ 2 * ((n + 1 : ℝ) * (‖f 0‖ ^ 2 * r ^ 2) ^ n) :=
      funext fun n ↦ by dsimp only [w]; push_cast; ring
    rw [hterm, tsum_mul_left, tsum_succ_mul_geometric_of_lt_one hq0 hq1]; ring
  rw [hlhs, ← hrhs]
  exact hle

/-- For every `f` in `Complex.IsDiskSchur` and `0 ≤ r ≤ 1 / √2`,
`Complex.diskDirichletArea f r < Real.pi`. -/
theorem IsDiskSchur.diskDirichletArea_lt_pi {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 2) :
    Complex.diskDirichletArea f r < Real.pi := by
  have ha1 : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  exact (div_lt_one Real.pi_pos).mp
    ((IsDiskSchur.diskDirichletArea_div_pi_le hf hr0 hr).trans_lt
      (areaBoundRatio_lt_one_and_eq (norm_nonneg _) ha1 hr0
        (hr.trans_lt inv_sqrt_two_lt_one)).1)

/-- **Ismagilov pseudo-area ratio bound on $\mathcal{B}$.** For every `f` in
`Complex.IsDiskSchur` and `0 ≤ r ≤ 1 / √2`,
$S_r(f) / (\pi - S_r(f)) \le r^2 (1 - |a_0|^2)^2 / ((1 - r^2)(1 - r^2 |a_0|^4))$. -/
theorem IsDiskSchur.pseudoAreaRatio_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 2) :
    pseudoAreaRatio f r ≤
      r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * ‖f 0‖ ^ 4)) := by
  have ha1 : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  obtain ⟨hy_lt1, hy_ratio⟩ := areaBoundRatio_lt_one_and_eq (norm_nonneg _) ha1 hr0
    (hr.trans_lt inv_sqrt_two_lt_one)
  let x : ℝ := Complex.diskDirichletArea f r / Real.pi
  let y : ℝ := r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2
  have hx_lt1 : x < 1 :=
    (div_lt_one Real.pi_pos).mpr (IsDiskSchur.diskDirichletArea_lt_pi hf hr0 hr)
  have hxy : x ≤ y := IsDiskSchur.diskDirichletArea_div_pi_le hf hr0 hr
  have hlhs_eq : pseudoAreaRatio f r = x / (1 - x) := by
    have hS : Complex.diskDirichletArea f r = Real.pi * x :=
      (mul_div_cancel₀ _ Real.pi_pos.ne').symm
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt1.ne'
    rw [pseudoAreaRatio_def, hS]
    field_simp [Real.pi_pos.ne', h1x]
  rw [hlhs_eq, ← hy_ratio]
  change x / (1 - x) ≤ y / (1 - y)
  rw [div_le_div_iff₀ (sub_pos.mpr hx_lt1) (sub_pos.mpr hy_lt1)]
  linarith

/-- **Sharpness of the radius restriction $r \le 1 / \sqrt{2}$ in the pseudo-area ratio bound.**
The self-map $f(z) = z^2 \in \mathcal{B}$ at $r = 4 / 5 \in (1 / \sqrt{2}, 1)$ satisfies
$S_{4/5}(f) < \pi$, yet $S_{4/5}(f) / (\pi - S_{4/5}(f)) = 512 / 113 > 16 / 9$. -/
theorem counterexample_pseudoAreaRatio_gt_inv_sqrt_two :
    Complex.IsDiskSchur (fun z : ℂ ↦ z ^ 2) ∧
      (4 / 5 : ℝ) ∈ Set.Ioo (1 / Real.sqrt 2) 1 ∧
      Complex.diskDirichletArea (fun z : ℂ ↦ z ^ 2) (4 / 5) < Real.pi ∧
      pseudoAreaRatio (fun z : ℂ ↦ z ^ 2) (4 / 5) >
        (4 / 5 : ℝ) ^ 2 * (1 - ‖(fun z : ℂ ↦ z ^ 2) 0‖ ^ 2) ^ 2 /
          ((1 - (4 / 5 : ℝ) ^ 2) *
            (1 - (4 / 5 : ℝ) ^ 2 * ‖(fun z : ℂ ↦ z ^ 2) 0‖ ^ 4)) := by
  have hf : Complex.IsDiskSchur (fun z : ℂ ↦ z ^ 2) := Complex.isDiskSchur_monomial 2
  have hr_mem : (4 / 5 : ℝ) ∈ Set.Ioo (1 / Real.sqrt 2) 1 := by
    refine ⟨?_, by norm_num⟩
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 5), one_mul]
    have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 4) hsqrt_pos]
  have hcoeff : ∀ n : ℕ, Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) n =
      if n = 2 then 1 else 0 := fun n ↦ by
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun k ↦ if k = 2 then (1 : ℂ) else 0) (fun z _ ↦ ?_) n
    refine (hasSum_ite_eq 2 (z ^ 2)).congr_fun fun k ↦ ?_
    split_ifs with hk <;> simp [hk]
  have harea_div :
      Complex.diskDirichletArea (fun z : ℂ ↦ z ^ 2) (4 / 5) / Real.pi = 512 / 625 := by
    rw [Complex.diskDirichletArea_div_pi_eq_tsum hf.differentiableOn
      (⟨by norm_num, by norm_num⟩ : (4 / 5 : ℝ) ∈ Set.Ico 0 1)]
    have hterm : (fun n : ℕ ↦
          (n : ℝ) * ‖Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) n‖ ^ 2 * (4 / 5 : ℝ) ^ (2 * n)) =
        fun n : ℕ ↦ if n = 2 then (512 / 625 : ℝ) else 0 := funext fun n ↦ by
      rw [hcoeff n]
      split_ifs with hn
      · subst hn; norm_num
      · simp
    rw [hterm, tsum_ite_eq]
  have harea : Complex.diskDirichletArea (fun z : ℂ ↦ z ^ 2) (4 / 5) = (512 / 625) * Real.pi :=
    (div_eq_iff Real.pi_pos.ne').mp harea_div
  have hlt_pi : Complex.diskDirichletArea (fun z : ℂ ↦ z ^ 2) (4 / 5) < Real.pi := by
    rw [harea]; linarith [Real.pi_pos]
  refine ⟨hf, hr_mem, hlt_pi, ?_⟩
  rw [pseudoAreaRatio_def, harea,
    show Real.pi - 512 / 625 * Real.pi = (113 / 625) * Real.pi by ring,
    mul_div_mul_right _ _ Real.pi_pos.ne']
  norm_num

end Papers.arxiv_2512_04768
