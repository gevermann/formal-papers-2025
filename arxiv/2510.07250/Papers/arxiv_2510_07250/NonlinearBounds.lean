module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearDerivs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Positivity, Tail, Zero-Integral, and Regularity Bounds (`arXiv:2510.07250`)

Supporting positivity, Gaussian tail, zero-integral, and regularity verification lemmas for
Section 2.3 of `arXiv:2510.07250`:
- `positivity_nonlinear_core`, `positivity_nonlinear_a`, `positivity_nonlinear_a_scaled`,
  `positivity_nonlinear_b_radius`, `positivity_nonlinear_b`, `positivity_nonlinear_c`
  (`\label{lemma:positivity-nonlinear}` (a)–(c));
- `targetRegularity_nonlinearTarget` (verifying `TargetRegularityAssumptions`).

## Implementation notes

- In `proof-thm-2.tex:150` (`appendix.tex:280`), `positivity_nonlinear_a` stated $\tau \ge 4e^3
  \widetilde{C}_f^2 (L_f(2N) \vee 1) N$ with linear $L_f(2N) \vee 1$, dropping the square from
  $((L_f(2k) \vee 1)^{2k}) = ((L_f(2k) \vee 1)^2)^k$ and omitting $\tau \ge 1$; we formalize
  both the repaired quadratic condition for $|y - f(x/\tau)| \le \sqrt{\tau}$ and the scaled
  ball $|y - f(x/\tau)| \le \sqrt{\tau / (L_f(2N) \vee 1)}$ under linear $L_f(2N) \vee 1$.
-/

@[expose] public section

noncomputable section

open Filter PaperLib MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma tsk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x =
      ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := rfl

private lemma pHermite_eq (n : ℕ) (x : ℝ) :
    physHermite n x =
      (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := rfl

private lemma normHermite_eq (n : ℕ) (x : ℝ) :
    normHermite n x =
      physHermite n x / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)) := rfl

/-- Core positivity estimate on `|y - f (x / τ)| ≤ Real.sqrt r` for `1 ≤ r`, yielding both
`positivity_nonlinear_a` (`r = τ`) and `positivity_nonlinear_a_scaled` (`r = τ / (L ⊔ 1)`). -/
theorem positivity_nonlinear_core {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ r : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (hr : 1 ≤ r)
    (N : ℕ) (hN : 1 ≤ N)
    (hτ : 8 * Real.exp 2 * cTildeLink ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 *
      (N : ℝ) * (r / τ) ≤ τ)
    {x y : ℝ} (hx : |x| ≤ τ) (hy : |y - f (x / τ)| ≤ Real.sqrt r) :
    0 ≤ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x := by
  let L : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hr_sqrt : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
  have hx_div : |x / τ| ≤ 1 := by rw [abs_div, abs_of_pos hτ_pos]; exact (div_le_one hτ_pos).mpr hx
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      (1 / (((2 * k)‼ : ℕ) : ℝ)) *
        |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
      nonlinearTargetDensity f τ y x * (1 / 2 : ℝ) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let n := 2 * k
    have hn : 1 ≤ n := by omega
    let φg : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2))
    rw [linkDerivs_gaussian_eq hf hcT.ne' hτ_pos.ne' hn y x, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (div_nonneg hcT.le hτ_pos.le) n),
      abs_of_nonneg (Nat.cast_nonneg _)]
    let term (m : Fin n → ℕ) : ℝ :=
      ((-1 : ℝ) ^ (∑ j : Fin n, m j) * φg *
          physHermite (∑ j : Fin n, m j) ((f (x / τ) - y) / Real.sqrt 2) /
          ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
            (cTildeLink ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)
    change (1 / (((2 * k)‼ : ℕ) : ℝ)) *
      ((cTildeLink / τ) ^ n * (n ! : ℝ) * |∑ m ∈ partitionTuples n, term m|) ≤ _
    have hsum_abs : |∑ m ∈ partitionTuples n, term m| ≤
        2 * φg * r ^ k * Real.exp n * L ^ n := by
      have h_each : ∀ m ∈ partitionTuples n, |term m| ≤ 2 * φg * r ^ k * L ^ n := by
        intro m hm
        dsimp only [term]
        rw [mem_partitionTuples] at hm
        set K : ℕ := ∑ j : Fin n, m j
        have hKn : K ≤ n := (Finset.sum_le_sum fun j _ ↦
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_eq hm
        let h : ℕ → ℝ := fun j ↦ |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))
        have hprod_sqrt : ∏ j : Fin n, (h (j.1 + 1) / Real.sqrt 2) ^ (m j) =
            ((Real.sqrt 2) ^ K)⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j) := by
          simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
            show ∑ j : Fin n, m j = K from rfl, div_eq_inv_mul]
        have hphys_div : |physHermite K ((f (x / τ) - y) / Real.sqrt 2)| *
            ((Real.sqrt 2) ^ K)⁻¹ ≤ 2 * (K ! : ℝ) * (Real.sqrt r) ^ K := by
          rw [pHermite_eq, abs_mul, abs_pow, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
            div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
            mul_comm ((Real.sqrt 2) ^ K), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
          exact abs_aeval_hermite_le_of_le K hr_sqrt (by rwa [abs_sub_comm])
        have hr_K : (Real.sqrt r) ^ K ≤ r ^ k := by
          have h1 := pow_le_pow_right₀ hr_sqrt hKn
          rwa [pow_mul, Real.sq_sqrt (by positivity)] at h1
        have hsum_le_L : ∑ j ∈ Finset.Icc 1 n, h j ≤ L :=
          (sum_iteratedDeriv_div_le_linkL hf cTildeLink n hx_div).trans
            ((linkL_mono hf hcT.le (by omega : n ≤ 2 * N)).trans (le_max_left _ _))
        have hmult : ((K ! : ℝ) / ∏ j : Fin n, ((m j)! : ℝ)) *
            ∏ j : Fin n, h (j.1 + 1) ^ (m j) ≤ L ^ K :=
          (multinomial_prod_le_sum_Icc_pow m h (fun _ ↦ by positivity)).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le_L K)
        have hLK : L ^ K ≤ L ^ n := pow_le_pow_right₀ hL1 hKn
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : 0 < φg),
          abs_of_pos (Finset.prod_pos fun _ _ ↦ by positivity :
            (0 : ℝ) < ∏ j : Fin n, ((m j)! : ℝ)),
          Finset.abs_prod]
        simp_rw [abs_pow, abs_div, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
          show ∀ j : ℕ, |cTildeLink ^ j * (j ! : ℝ)| = cTildeLink ^ j * (j ! : ℝ) from
            fun j ↦ abs_of_pos (by positivity)]
        change (φg * |physHermite K ((f (x / τ) - y) / Real.sqrt 2)| / ∏ j : Fin n, ((m j)! : ℝ)) *
          ∏ j : Fin n, (h (j.1 + 1) / Real.sqrt 2) ^ (m j) ≤ _
        rw [hprod_sqrt]
        calc (φg * |physHermite K ((f (x / τ) - y) / Real.sqrt 2)| / ∏ j : Fin n, ((m j)! : ℝ)) *
            (((Real.sqrt 2) ^ K)⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j))
            = φg * (|physHermite K ((f (x / τ) - y) / Real.sqrt 2)| * ((Real.sqrt 2) ^ K)⁻¹) *
              ((∏ j : Fin n, ((m j)! : ℝ))⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by ring
          _ ≤ φg * (2 * (K ! : ℝ) * (Real.sqrt r) ^ K) *
              ((∏ j : Fin n, ((m j)! : ℝ))⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by gcongr
          _ = 2 * φg * (Real.sqrt r) ^ K *
              (((K ! : ℝ) / ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by
              ring
          _ ≤ 2 * φg * r ^ k * L ^ K := by gcongr
          _ ≤ 2 * φg * r ^ k * L ^ n := by gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_each).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((partitionTuples n).card : ℝ) * (2 * φg * r ^ k * L ^ n)
          ≤ Real.exp n * (2 * φg * r ^ k * L ^ n) := by gcongr; exact card_partitionTuples_le n
        _ = 2 * φg * r ^ k * Real.exp n * L ^ n := by ring
    have hfac_df : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ k :=
      (factorial_div_doubleFactorial_le k).trans
        (pow_le_pow_left₀ (by positivity) (by gcongr; exact_mod_cast hk.2) k)
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ k := le_self_pow₀ (by norm_num) (by omega : k ≠ 0)
    have hntd : φg = nonlinearTargetDensity f τ y x := by
      dsimp only [φg]; rw [ntd_eq, div_pow, Real.sq_sqrt zero_lt_two.le]; congr 2; ring
    have hbase : 4 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * r / τ ^ 2 ≤ 1 / 2 := by
      have hdiv : 8 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * (r / τ) / τ ≤ 1 :=
        (div_le_one hτ_pos).mpr hτ
      have heq : 4 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * r / τ ^ 2 =
          (1 / 2 : ℝ) * (8 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * (r / τ) / τ) := by
        ring
      rw [heq]; linarith
    have hexp2 : Real.exp ((2 * k : ℕ) : ℝ) = (Real.exp 2) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (1 / (((2 * k)‼ : ℕ) : ℝ)) *
          ((cTildeLink / τ) ^ n * (n ! : ℝ) * |∑ m ∈ partitionTuples n, term m|)
        ≤ (1 / (((2 * k)‼ : ℕ) : ℝ)) * ((cTildeLink / τ) ^ n * (n ! : ℝ) *
            (2 * φg * r ^ k * Real.exp ((2 * k : ℕ) : ℝ) * L ^ n)) := by gcongr
      _ = nonlinearTargetDensity f τ y x *
            ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) * 2 *
              (cTildeLink / τ) ^ (2 * k) * r ^ k * Real.exp ((2 * k : ℕ) : ℝ) * L ^ (2 * k)) := by
            rw [hntd]; dsimp [n]; ring
      _ ≤ nonlinearTargetDensity f τ y x *
            ((2 * (N : ℝ)) ^ k * (2 : ℝ) ^ k *
              (cTildeLink / τ) ^ (2 * k) * r ^ k * (Real.exp 2) ^ k * L ^ (2 * k)) := by
            rw [hexp2]; gcongr; exact ntd_eq f τ y x ▸ by positivity
      _ = nonlinearTargetDensity f τ y x *
            (4 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * r / τ ^ 2) ^ k := by
            congr 1
            rw [show (4 : ℝ) = 2 * 2 by norm_num]
            simp only [div_pow, mul_pow, ← pow_mul]
            ring
      _ ≤ nonlinearTargetDensity f τ y x * (1 / 2 : ℝ) ^ k := by
            gcongr; exact ntd_eq f τ y x ▸ by positivity
  have hsum_le : ∑ k ∈ Finset.Icc 1 N,
      (-((-1 : ℝ) ^ k * (1 : ℝ) ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x) ≤
      nonlinearTargetDensity f τ y x := by
    have hgeom : ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1 := by
      have hm := mul_geom_sum (1 / 2 : ℝ) (N + 1)
      have hsub : ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤
          ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k - 1 := by
        have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
        conv_rhs => rhs; rw [← pow_zero (1 / 2 : ℝ)]
        rw [← Finset.sum_erase_eq_sub h0]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_erase.mpr ⟨by rw [Finset.mem_Icc] at hk; omega,
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)⟩)
          (fun _ _ _ ↦ by positivity)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
      linarith
    calc ∑ k ∈ Finset.Icc 1 N,
          (-((-1 : ℝ) ^ k * (1 : ℝ) ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x)
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x| := by
          refine Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq ?_
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
            one_pow, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), one_div]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, nonlinearTargetDensity f τ y x * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum hterm
      _ = nonlinearTargetDensity f τ y x * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ nonlinearTargetDensity f τ y x * 1 :=
          mul_le_mul_of_nonneg_left hgeom (ntd_eq f τ y x ▸ by positivity)
      _ = nonlinearTargetDensity f τ y x := mul_one _
  rw [tsk_eq, Finset.sum_range_succ']
  have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
  simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
  have hshift : ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ (k + 1) * (1 : ℝ) ^ (2 * (k + 1)) / (((2 * (k + 1))‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * (k + 1)) (fun t ↦ nonlinearTargetDensity f τ y t) x =
      -∑ k ∈ Finset.Icc 1 N,
        (-((-1 : ℝ) ^ k * (1 : ℝ) ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ by ring)
  rw [hshift]; linarith

/-- Repaired positivity lemma (`\label{lemma:positivity-nonlinear}` (a)) on
`|y - f(x/τ)| ≤ √τ` under the quadratic `L ⊔ 1` condition. -/
theorem positivity_nonlinear_a {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (N : ℕ) (hN : 1 ≤ N)
    (hτ : 4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ)
    {x y : ℝ} (hx : |x| ≤ τ) (hy : |y - f (x / τ)| ≤ Real.sqrt τ) :
    0 ≤ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : (1 : ℝ) ≤ 4 * Real.exp 3 := by
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two he1 3
      rw [← Real.exp_nat_mul] at h
      have h2 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      have h3 : ((3 : ℕ) : ℝ) * 1 = 3 := by norm_num
      rw [← h2, h3] at h; exact h
    linarith
  have hcT1 : (1 : ℝ) ≤ (cTildeLink ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hL1 : (1 : ℝ) ≤ (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ_one : 1 ≤ τ :=
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hcT1) hL1) hN1).trans hτ
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_one
  refine positivity_nonlinear_core hf hcT hτ_pos hτ_one N hN ?_ hx hy
  have h8 : 8 * Real.exp 2 ≤ 4 * Real.exp 3 := by
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 2]
  have hcT_le : cTildeLink ^ 2 ≤ (cTildeLink ⊔ 1) ^ 2 :=
    pow_le_pow_left₀ hcT.le (le_max_left _ _) 2
  rw [div_self hτ_pos.ne', mul_one]
  exact (by gcongr : 8 * Real.exp 2 * cTildeLink ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 *
      (N : ℝ) ≤
    4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 *
      (N : ℝ)).trans hτ

/-- Scaled positivity lemma on `|y - f(x/τ)| ≤ √(τ / (L_f(2N) ⊔ 1))` under linear
`L_f(2N) ⊔ 1`. -/
theorem positivity_nonlinear_a_scaled {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (N : ℕ) (hN : 1 ≤ N)
    (hτ : 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) * (N : ℝ) ≤ τ)
    {x y : ℝ} (hx : |x| ≤ τ)
    (hy : |y - f (x / τ)| ≤ Real.sqrt (τ / (linkL f cTildeLink (2 * N) ⊔ 1))) :
    0 ≤ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x := by
  let L : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  have hL0 : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
    rw [← Real.exp_nat_mul] at h
    have h2 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have h3 : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
    rw [← h2, h3] at h; exact h
  have hcT1 : (1 : ℝ) ≤ (cTildeLink ⊔ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_cN : 1 ≤ 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * (N : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hcT1) hN1
  have hL_le_τ : L ≤ τ :=
    (le_mul_of_one_le_left hL0.le h1_cN).trans (hτ.trans_eq' (by ring))
  have hτ_pos : 0 < τ := hL0.trans_le hL_le_τ
  refine positivity_nonlinear_core hf hcT hτ_pos ((one_le_div hL0).mpr hL_le_τ) N hN ?_ hx hy
  have hcT_le : cTildeLink ^ 2 ≤ (cTildeLink ⊔ 1) ^ 2 :=
    pow_le_pow_left₀ hcT.le (le_max_left _ _) 2
  have heq : 8 * Real.exp 2 * cTildeLink ^ 2 * L ^ 2 * (N : ℝ) * (τ / L / τ) =
      8 * Real.exp 2 * cTildeLink ^ 2 * L * (N : ℝ) := by field_simp [hτ_pos.ne', hL0.ne']
  rw [heq]
  exact (by gcongr : 8 * Real.exp 2 * cTildeLink ^ 2 * L * (N : ℝ) ≤
    8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L * (N : ℝ)).trans hτ

private lemma continuous_iteratedDeriv_nonlinearTargetDensity_y {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) {τ : ℝ} (hτ_pos : 0 < τ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Continuous (fun y : ℝ ↦ iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x) := by
  let term (m : Fin n → ℕ) (y : ℝ) : ℝ :=
    ((-1 : ℝ) ^ (∑ j : Fin n, m j) * ((Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2))) *
      physHermite (∑ j : Fin n, m j) ((f (x / τ) - y) / Real.sqrt 2) /
      ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
        ((1 : ℝ) ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)
  have heq : (fun y : ℝ ↦ iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x) =
      fun y ↦ (1 / τ) ^ n * (n ! : ℝ) * ∑ m ∈ partitionTuples n, term m y := by
    ext y; exact linkDerivs_gaussian_eq hf one_ne_zero hτ_pos.ne' hn y x
  rw [heq]
  have hterm_cont : ∀ m : Fin n → ℕ, Continuous (term m) := fun m ↦ by
    refine Continuous.mul (Continuous.div_const
      (Continuous.mul (Continuous.mul continuous_const ?_) ?_) _) continuous_const
    · exact continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).div_const (Real.sqrt 2)).pow 2).neg)
    · simp_rw [pHermite_eq]
      exact continuous_const.mul ((Polynomial.hermite (∑ j : Fin n, m j)).continuous_aeval.comp
        (((continuous_const.sub continuous_id).div_const (Real.sqrt 2)).mul continuous_const))
  have hsum_cont : ∀ s : Finset (Fin n → ℕ), Continuous fun y : ℝ ↦ ∑ m ∈ s, term m y := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert m s hms ih => simp_rw [Finset.sum_insert hms]; exact (hterm_cont m).add ih
  exact continuous_const.mul (hsum_cont (partitionTuples n))

/-- Integrability in `y` of `iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x`. -/
theorem integrable_iteratedDeriv_nonlinearTargetDensity {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {τ : ℝ} (hτ_pos : 0 < τ) (n : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x) volume := by
  cases n with
  | zero =>
    have h0 : (fun y ↦ iteratedDeriv 0 (fun t ↦ nonlinearTargetDensity f τ y t) x) =
        fun y ↦ ProbabilityTheory.gaussianPDFReal (f (x / τ)) 1 y := by
      ext y; rw [iteratedDeriv_zero]; rfl
    rw [h0]
    exact integrable_gaussianPDFReal (f (x / τ)) 1
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    let μ₀ : ℝ := f (x / τ)
    let C : ℝ := ((2 : ℝ) ^ (m + 1) / τ ^ (m + 1)) * ((m + 1)! : ℝ) *
      Real.exp ((m + 1 : ℕ) : ℝ) *
      max ((∑ j ∈ Finset.Icc 1 (m + 1),
        |iteratedDeriv j f (x / τ)| / ((1 : ℝ) ^ j * (j ! : ℝ))) ^ (m + 1)) 1
    have hint_g : Integrable (fun y : ℝ ↦ Real.exp (-((y - μ₀) ^ 2 / 4))) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right μ₀).congr
        (ae_of_all _ fun y ↦ by dsimp only; congr 1; ring)
    refine (hint_g.const_mul C).mono'
      (continuous_iteratedDeriv_nonlinearTargetDensity_y hf hτ_pos hn x).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hbd := aux_derivative_bound_nonlinear hf one_pos hτ_pos hn y x
    have hexp_eq : -(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2) = -((y - μ₀) ^ 2 / 4) := by
      dsimp only [μ₀]; rw [div_pow, Real.sq_sqrt zero_lt_two.le]; ring
    rw [hexp_eq] at hbd
    rw [Real.norm_eq_abs]
    exact hbd.trans_eq (by dsimp only [C]; ring)

/-- Radius-generalized tail derivative integral bound for `positivity_nonlinear_b`. -/
theorem positivity_nonlinear_b_radius {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ r : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| ≤ τ) :
    (∫ y in Set.Ioi (f (x / τ) + Real.sqrt r),
        |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x|) +
      (∫ y in Set.Iio (f (x / τ) - Real.sqrt r),
        |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x|) ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * ((2 * k)! : ℝ) *
        (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) *
        (linkL f cTildeLink (2 * k) ⊔ 1) ^ (2 * k) := by
  let L : ℝ := linkL f cTildeLink (2 * k) ⊔ 1
  let μ₀ : ℝ := f (x / τ)
  let C : ℝ := ((2 * cTildeLink) ^ (2 * k) / τ ^ (2 * k)) * ((2 * k)! : ℝ) *
    Real.exp ((2 * k : ℕ) : ℝ) * L ^ (2 * k)
  have hC0 : 0 ≤ C := by positivity
  have hx_div : |x / τ| ≤ 1 := by rw [abs_div, abs_of_pos hτ_pos]; exact (div_le_one hτ_pos).mpr hx
  have hS_le : max ((∑ j ∈ Finset.Icc 1 (2 * k),
      |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (2 * k)) 1 ≤ L ^ (2 * k) :=
    max_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ((sum_iteratedDeriv_div_le_linkL hf cTildeLink (2 * k) hx_div).trans (le_max_left _ _)) _)
      (one_le_pow₀ (le_max_right _ _))
  have hpt : ∀ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
      C * Real.exp (-((y - μ₀) ^ 2 / 4)) := fun y ↦ by
    have hbd := aux_derivative_bound_nonlinear hf hcT hτ_pos (by omega : 1 ≤ 2 * k) y x
    have hexp_eq : -(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2) = -((y - μ₀) ^ 2 / 4) := by
      dsimp only [μ₀]; rw [div_pow, Real.sq_sqrt zero_lt_two.le]; ring
    rw [hexp_eq] at hbd
    exact hbd.trans (by
      calc Real.exp (-((y - μ₀) ^ 2 / 4)) * ((2 * cTildeLink) ^ (2 * k) / τ ^ (2 * k)) *
            ((2 * k)! : ℝ) * Real.exp ((2 * k : ℕ) : ℝ) * max _ 1
          ≤ Real.exp (-((y - μ₀) ^ 2 / 4)) * ((2 * cTildeLink) ^ (2 * k) / τ ^ (2 * k)) *
              ((2 * k)! : ℝ) * Real.exp ((2 * k : ℕ) : ℝ) * L ^ (2 * k) := by gcongr
        _ = C * Real.exp (-((y - μ₀) ^ 2 / 4)) := by dsimp only [C]; ring)
  have hint_g : Integrable (fun y : ℝ ↦ Real.exp (-((y - μ₀) ^ 2 / 4))) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right μ₀).congr
      (ae_of_all _ fun y ↦ by dsimp only; congr 1; ring)
  have hint_d := (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).abs
  have hI1 : ∫ y in Set.Ioi (μ₀ + Real.sqrt r),
      |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
      C * ∫ t in Set.Ioi (Real.sqrt r), Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    refine (setIntegral_mono_on hint_d.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Ioi fun y _ ↦ hpt y).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self (fun t ↦ (Set.Ioi (Real.sqrt r)).indicator
        (fun u ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) t) μ₀]
    congr 1; ext y
    by_cases hy : μ₀ + Real.sqrt r < y
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : Real.sqrt r < y - μ₀))]
      congr 1; ring
    · simp [hy, show ¬ Real.sqrt r < y - μ₀ by linarith]
  have hI2 : ∫ y in Set.Iio (μ₀ - Real.sqrt r),
      |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
      C * ∫ t in Set.Iio (-Real.sqrt r), Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    refine (setIntegral_mono_on hint_d.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Iio fun y _ ↦ hpt y).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_sub_right_eq_self (fun t ↦ (Set.Iio (-Real.sqrt r)).indicator
        (fun u ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) t) μ₀]
    congr 1; ext y
    by_cases hy : y < μ₀ - Real.sqrt r
    · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hy),
        Set.indicator_of_mem (Set.mem_Iio.mpr (by linarith : y - μ₀ < -Real.sqrt r))]
      congr 1; ring
    · simp [hy, show ¬ y - μ₀ < -Real.sqrt r by linarith]
  have htail := integral_tail_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (a := Real.sqrt r)
    (by norm_num) (Real.sqrt_nonneg _)
  have htail_bd : Real.sqrt (Real.pi / (1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (Real.sqrt r) ^ 2) ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) := by
    rw [Real.sq_sqrt hr.le, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (4 : ℝ) = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hexp : Real.exp (-(1 / 4 : ℝ) * r) ≤ Real.exp (-r / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi) :=
      Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
    gcongr
  have hC_eq : C = ((2 * k)! : ℝ) * (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) * L ^ (2 * k) := by
    dsimp only [C]
    rw [show Real.exp ((2 * k : ℕ) : ℝ) = (Real.exp 1) ^ (2 * k) by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf,
      div_pow, mul_pow, mul_pow, mul_pow]
    ring
  calc (∫ y in Set.Ioi (μ₀ + Real.sqrt r), _) + (∫ y in Set.Iio (μ₀ - Real.sqrt r), _)
      ≤ C * ((∫ t in Set.Ioi (Real.sqrt r), Real.exp (-(1 / 4 : ℝ) * t ^ 2)) +
          (∫ t in Set.Iio (-Real.sqrt r), Real.exp (-(1 / 4 : ℝ) * t ^ 2))) := by linarith
    _ ≤ C * (2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8)) := by
          gcongr; exact htail.trans htail_bd
    _ = 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * ((2 * k)! : ℝ) *
          (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) * L ^ (2 * k) := by rw [hC_eq]; ring

/-- Tail derivative integral bound (`\label{lemma:positivity-nonlinear}` (b)). -/
theorem positivity_nonlinear_b {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| ≤ τ) :
    (∫ y in Set.Ioi (f (x / τ) + Real.sqrt τ),
        |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x|) +
      (∫ y in Set.Iio (f (x / τ) - Real.sqrt τ),
        |iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x|) ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (-τ / 8) * ((2 * k)! : ℝ) *
        (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) *
        (linkL f cTildeLink (2 * k) ⊔ 1) ^ (2 * k) :=
  positivity_nonlinear_b_radius hf hcT hτ_pos hτ_pos hk hx

/-- Zero-integral identity (`\label{lemma:positivity-nonlinear}` (c)):
$\int_{\mathbb{R}} \nabla_x^{(n)} v(y; x)\,dy = 0$ for $n \ge 1$. -/
theorem positivity_nonlinear_c {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {τ : ℝ} (hτ_pos : 0 < τ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∫ y : ℝ, iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x) = 0 := by
  let term (m : Fin n → ℕ) (y : ℝ) : ℝ :=
    ((-1 : ℝ) ^ (∑ j : Fin n, m j) * ((Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2))) *
      physHermite (∑ j : Fin n, m j) ((f (x / τ) - y) / Real.sqrt 2) /
      ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
        ((1 : ℝ) ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)
  have heq : (fun y : ℝ ↦ iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x) =
      fun y ↦ (1 / τ) ^ n * (n ! : ℝ) * ∑ m ∈ partitionTuples n, term m y := by
    ext y; exact linkDerivs_gaussian_eq hf one_ne_zero hτ_pos.ne' hn y x
  have hmode : ∀ K : ℕ, 1 ≤ K →
      Integrable (fun y : ℝ ↦ Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2)) *
        physHermite K ((f (x / τ) - y) / Real.sqrt 2)) volume ∧
      (∫ y : ℝ, Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2)) *
        physHermite K ((f (x / τ) - y) / Real.sqrt 2)) = 0 := by
    intro K hK
    let Ck : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) *
      Real.sqrt (Real.sqrt Real.pi)
    have hpt : ∀ u : ℝ, Real.exp (-u ^ 2) * physHermite K u =
        Ck * (TauCeti.hermiteFunction K u * TauCeti.hermiteFunction 0 u) := fun u ↦ by
      have hK_eq := normHermite_mul_exp_eq_hermiteFunction K u
      have h0_eq := normHermite_mul_exp_eq_hermiteFunction 0 u
      have hp0 : physHermite 0 u = 1 := by simp [pHermite_eq]
      rw [normHermite_eq] at hK_eq h0_eq
      rw [hp0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_one] at h0_eq
      have hne1 : Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) ≠ 0 := by positivity
      have hne2 : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
      have hexp : Real.exp (-u ^ 2) = Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hK_eq, ← h0_eq, hexp]; dsimp only [Ck]
      calc Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) * physHermite K u
          = (Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) *
              (Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)))⁻¹) *
            (Real.sqrt (Real.sqrt Real.pi) * (Real.sqrt (Real.sqrt Real.pi))⁻¹) *
            (Real.exp (-(u ^ 2 / 2)) * Real.exp (-(u ^ 2 / 2)) * physHermite K u) := by
              rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2, one_mul, one_mul]
        _ = _ := by ring
    have hint_prod : Integrable
        (fun u : ℝ ↦ TauCeti.hermiteFunction K u * TauCeti.hermiteFunction 0 u) volume := by
      refine (TauCeti.integrable_hermiteFunction 0).norm.mono'
        ((TauCeti.continuous_hermiteFunction K).mul
          (TauCeti.continuous_hermiteFunction 0)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_hermiteFunction_le_one K u)
    have hint_u : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2) * physHermite K u) volume := by
      simp_rw [hpt]; exact hint_prod.const_mul Ck
    have hint0_u : (∫ u : ℝ, Real.exp (-u ^ 2) * physHermite K u) = 0 := by
      simp_rw [hpt, integral_const_mul]
      rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction K 0, ite_eq_right (by omega),
        mul_zero]
    let a : ℝ := -(Real.sqrt 2)⁻¹
    let b : ℝ := f (x / τ) / Real.sqrt 2
    have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne')
    have hsub_eq : ∀ y : ℝ, (f (x / τ) - y) / Real.sqrt 2 = a * y + b := fun y ↦ by
      dsimp only [a, b]; ring
    simp_rw [hsub_eq]
    refine ⟨((integrable_comp_mul_left_iff
        (fun z ↦ Real.exp (-(z + b) ^ 2) * physHermite K (z + b)) ha).mpr
        (by simpa only [add_comm] using hint_u.comp_add_right b)).congr
        (ae_of_all _ fun _ ↦ rfl), ?_⟩
    rw [show (fun y : ℝ ↦ Real.exp (-(a * y + b) ^ 2) * physHermite K (a * y + b)) =
        fun y ↦ (fun z ↦ Real.exp (-(z + b) ^ 2) * physHermite K (z + b)) (a * y) from rfl,
      Measure.integral_comp_mul_left (fun z ↦ Real.exp (-(z + b) ^ 2) * physHermite K (z + b)) a,
      integral_add_right_eq_self (fun u ↦ Real.exp (-u ^ 2) * physHermite K u) b, hint0_u,
      smul_eq_mul, mul_zero]
  have hterm : ∀ m ∈ partitionTuples n,
      Integrable (term m) volume ∧ (∫ y : ℝ, term m y) = 0 := by
    intro m hm
    rw [mem_partitionTuples] at hm
    have hK_pos : 1 ≤ ∑ j : Fin n, m j := by
      by_contra hlt
      have h0 : ∑ j : Fin n, m j = 0 := by omega
      have hall : ∀ j : Fin n, m j = 0 :=
        fun j ↦ Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
      simp [hall] at hm; omega
    obtain ⟨hi, hz⟩ := hmode (∑ j : Fin n, m j) hK_pos
    let C : ℝ := ((-1 : ℝ) ^ (∑ j : Fin n, m j) * (Real.sqrt (2 * Real.pi))⁻¹ /
      ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
        ((1 : ℝ) ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)
    have hfun : term m = fun y ↦ C * (Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2)) *
        physHermite (∑ j : Fin n, m j) ((f (x / τ) - y) / Real.sqrt 2)) := by
      ext y; dsimp only [term, C]; ring
    rw [hfun]
    exact ⟨hi.const_mul C, by rw [integral_const_mul, hz, mul_zero]⟩
  rw [heq, integral_const_mul, integral_finsetSum _ fun m hm ↦ (hterm m hm).1]
  simp only [Finset.sum_eq_zero (fun m hm ↦ (hterm m hm).2), mul_zero]

private lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ∀ k : ℕ, ContDiff ℝ ⊤ (iteratedDeriv k g)
  | 0 => by simpa using hg
  | k + 1 => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_top (contDiff_succ_iff_deriv.mp hg).2.2 k

/-- Verification of `TargetRegularityAssumptions Θ 1 (nonlinearTargetDensity f τ)` under
`LinkAssumptions f cLink cTildeLink` whenever `2 * √2 * max 1 |θ| ≤ τ` for all `θ ∈ Θ`. -/
theorem targetRegularity_nonlinearTarget {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hτ_pos : 0 < τ)
    {Θ : Set ℝ} (hΘ : ∀ θ ∈ Θ, 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) :
    TargetRegularityAssumptions Θ 1 (nonlinearTargetDensity f τ) := by
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have hsmooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ nonlinearTargetDensity f τ y x) := fun y ↦ by
    rw [show (fun x ↦ nonlinearTargetDensity f τ y x) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (x / τ)) ^ 2 / 2)) from
        funext fun x ↦ ntd_eq f τ y x]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub (hLink.smooth.comp (contDiff_id.div_const τ))).pow 2).div_const 2).neg)
  have hint_q : ∀ (m : ℕ) (y θ : ℝ), θ ∈ Θ →
      Integrable (fun x : ℝ ↦ iteratedDeriv m (fun t ↦ nonlinearTargetDensity f τ y t) x *
        Real.exp (-((x - θ) ^ 2 / 4))) volume := fun m y θ hθ ↦ by
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-((x - θ) ^ 2 / 4))) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right θ).congr
        (ae_of_all _ fun x ↦ by dsimp only; congr 1; ring)
    have hmeas : Continuous (fun x : ℝ ↦
        iteratedDeriv m (fun t ↦ nonlinearTargetDensity f τ y t) x *
          Real.exp (-((x - θ) ^ 2 / 4))) :=
      ((hsmooth y).continuous_iteratedDeriv m (by simp)).mul (by fun_prop)
    cases m with
    | zero =>
      refine (hexp_int.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero, ntd_eq, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
        (Real.exp_pos _).le
    | succ k =>
      have hm1 : 1 ≤ k + 1 := Nat.succ_pos k
      let C : ℝ := ((2 * cTildeLink) ^ (k + 1) / τ ^ (k + 1)) * ((k + 1)! : ℝ) *
        Real.exp ((k + 1 : ℕ) : ℝ)
      have hlink_int := (hLink.derivIntegrable (k + 1) θ τ hm1 (hΘ θ hθ)).const_mul
        (Real.sqrt (2 * Real.pi))
      have hlink_simp : Integrable (fun t : ℝ ↦
          (∑ j ∈ Finset.Icc 1 (k + 1), |iteratedDeriv j f ((θ + Real.sqrt 2 * t) / τ)| /
            (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) * Real.exp (-(t ^ 2 / 2))) volume := by
        refine hlink_int.congr (ae_of_all _ fun t ↦ ?_)
        have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        dsimp only; field_simp [hsq]
      have hS_int : Integrable (fun x : ℝ ↦
          (∑ j ∈ Finset.Icc 1 (k + 1), |iteratedDeriv j f (x / τ)| /
            (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) *
            Real.exp (-((x - θ) ^ 2 / 4))) volume := by
        have hcomp := ((integrable_comp_div_iff (fun t : ℝ ↦
            (∑ j ∈ Finset.Icc 1 (k + 1), |iteratedDeriv j f ((θ + Real.sqrt 2 * t) / τ)| /
              (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) * Real.exp (-(t ^ 2 / 2)))
            (Real.sqrt_pos.mpr zero_lt_two).ne').mpr hlink_simp).comp_sub_right θ
        refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
        have harg1 : (θ + Real.sqrt 2 * ((x - θ) / Real.sqrt 2)) / τ = x / τ := by
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
        have harg2 : ((x - θ) / Real.sqrt 2) ^ 2 / 2 = (x - θ) ^ 2 / 4 := by
          rw [div_pow, Real.sq_sqrt zero_lt_two.le]; ring
        dsimp only [Function.comp_apply]; rw [harg1, harg2]
      refine ((hS_int.add hexp_int).const_mul C).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hbd := aux_derivative_bound_nonlinear hLink.smooth hcT hτ_pos hm1 y x
      have hexp1 : Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hmax : max ((∑ j ∈ Finset.Icc 1 (k + 1),
          |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1)) 1 ≤
          (∑ j ∈ Finset.Icc 1 (k + 1),
            |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) + 1 :=
        max_le (le_add_of_nonneg_right zero_le_one)
          (le_add_of_nonneg_left (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
      have hbd' : |iteratedDeriv (k + 1) (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
          C * ((∑ j ∈ Finset.Icc 1 (k + 1),
            |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) + 1) := by
        calc |iteratedDeriv (k + 1) (fun t ↦ nonlinearTargetDensity f τ y t) x|
            ≤ 1 * ((2 * cTildeLink) ^ (k + 1) / τ ^ (k + 1)) * ((k + 1)! : ℝ) *
                Real.exp ((k + 1 : ℕ) : ℝ) *
                max ((∑ j ∈ Finset.Icc 1 (k + 1),
                  |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1)) 1 :=
              hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp1 (by positivity))
                  (by positivity)) (by positivity)) (by positivity))
          _ ≤ C * ((∑ j ∈ Finset.Icc 1 (k + 1),
                |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (k + 1) + 1) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hmax (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right hbd' (Real.exp_pos _).le).trans_eq (by ring)
  refine ⟨hsmooth, fun k y θ hθ ↦ ?_, fun y θ _ ↦ ?_⟩
  · let g : ℝ → ℝ := iteratedDeriv k (fun t ↦ nonlinearTargetDensity f τ y t)
    let w : ℝ → ℝ := fun x ↦ Real.exp (-((x - θ) ^ 2 / 2))
    let F : ℝ → ℝ := fun x ↦ g x * w x
    have hg_cd : ContDiff ℝ ⊤ g := contDiff_iteratedDeriv_top (hsmooth y) k
    have hw_cd : ContDiff ℝ ⊤ w :=
      Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).div_const 2).neg
    have hF_cd : ContDiff ℝ 1 F := (hg_cd.mul hw_cd).of_le le_top
    have hexp_le : ∀ x : ℝ, Real.exp (-((x - θ) ^ 2 / 2)) ≤ Real.exp (-((x - θ) ^ 2 / 4)) :=
      fun x ↦ Real.exp_le_exp.mpr (by linarith [sq_nonneg (x - θ)])
    have hF_int : Integrable F volume := by
      refine (hint_q k y θ hθ).norm.mono' hF_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hexp_le x) (abs_nonneg _)
    have hderiv_eq : deriv F = fun x ↦
        iteratedDeriv (k + 1) (fun t ↦ nonlinearTargetDensity f τ y t) x * w x -
          (x - θ) * g x * w x := by
      ext x
      have hdg : HasDerivAt g
          (iteratedDeriv (k + 1) (fun t ↦ nonlinearTargetDensity f τ y t) x) x := by
        rw [iteratedDeriv_succ]; exact (hg_cd.differentiable (by simp) x).hasDerivAt
      have hdw : HasDerivAt w (-(x - θ) * w x) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -((t - θ) ^ 2 / 2)) (-(x - θ)) x :=
          ((((hasDerivAt_id x).sub_const θ).pow 2).div_const 2).neg.congr_deriv
            (by dsimp only [id]; ring)
        simpa [w, mul_comm (w x)] using h1.exp
      exact (hdg.mul hdw).deriv.trans (by ring)
    have hF_dint : Integrable (deriv F) volume := by
      have hmeas_d : Continuous (deriv F) := by
        rw [hderiv_eq]
        exact (((hsmooth y).continuous_iteratedDeriv (k + 1) (by simp)).mul
          hw_cd.continuous).sub (((continuous_id.sub continuous_const).mul
            hg_cd.continuous).mul hw_cd.continuous)
      refine ((hint_q (k + 1) y θ hθ).norm.add (hint_q k y θ hθ).norm).mono'
        hmeas_d.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      have hu_exp : |x - θ| * w x ≤ Real.exp (-((x - θ) ^ 2 / 4)) := by
        have h1 : |x - θ| ≤ (x - θ) ^ 2 / 4 + 1 := by
          nlinarith [sq_nonneg (|x - θ| - 2), sq_abs (x - θ)]
        calc |x - θ| * w x
            ≤ Real.exp ((x - θ) ^ 2 / 4) * Real.exp (-((x - θ) ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right (h1.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
          _ = Real.exp (-((x - θ) ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hderiv_eq, Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hexp_le x) (abs_nonneg _)
      · calc |((x - θ) * g x * w x)| = |g x| * (|x - θ| * w x) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
          _ ≤ |g x| * Real.exp (-((x - θ) ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left hu_exp (abs_nonneg _)
          _ = |iteratedDeriv k (fun t ↦ nonlinearTargetDensity f τ y t) x *
                Real.exp (-((x - θ) ^ 2 / 4))| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    obtain ⟨htop, hbot, _⟩ := tendsto_atTop_atBot_zero_of_integrable_deriv hF_cd hF_int hF_dint
    simpa [F, g, w] using ⟨htop, hbot⟩
  · have hexp_int : Integrable (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-x ^ 2)) volume := by
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul (2 * Real.pi)⁻¹
    refine hexp_int.mono' ((((hsmooth y).continuous.comp (by fun_prop)).pow 2).mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
      ntd_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp1 : Real.exp ((2 : ℕ) * -((y - f ((Real.sqrt 2 * 1 * x + θ) / τ)) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg 2) (neg_nonpos.mpr (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp1)
      (Real.exp_pos _).le

end Papers.arxiv_2510_07250
