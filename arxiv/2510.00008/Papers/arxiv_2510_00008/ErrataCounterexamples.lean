module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "A Universal Space of
   Arithmetic Functions:The Banach--Hilbert Hybrid Space U", arXiv:2510.00008 (v1),
   https://arxiv.org/abs/2510.00008. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_00008.DirichletSeries
public import Papers.arxiv_2510_00008.HybridCounterexamples
public import Papers.arxiv_2510_00008.HybridSpace
public import Papers.arxiv_2510_00008.LogWeightedSpace

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formal Counterexamples to Source Discrepancies (`arXiv:2510.00008v1`)

This module formalizes concrete counterexamples on canonical arithmetic function carriers to the
mathematical discrepancies documented in `Papers/arxiv-2510.00008/README.md`
(`## Formalization Notes`) for Es-said En-naoui, *"A Universal Space of Arithmetic Functions: The
Banach--Hilbert Hybrid Space $\mathbf{U}$"*, `arXiv:2510.00008v1`:

1. **Remark 2.2** (re-exported from `HybridCounterexamples`): `idArith`, `totientArith`,
   `divisorCountArith`, and `logArith` do not belong to `HybridSpaceU`.
2. **Definition 2.1 vs. Sections 3--5** (`logWeightArith`, `powerTwoSpikeArith`): the hybrid norm
   $\|\cdot\|_{\mathbf{U}}$ and the logarithmically weighted supremum norm on
   `LogWeightedSpaceU` are not equivalent; neither space contains the other.
3. **Example 3.5** (`not_memLogWeightedSpaceU_totient`, `not_memLogWeightedSpaceU_divisorCount`):
   neither $\varphi(n)$ nor the divisor-counting function $d(n) = \sigma_0(n)$ belongs to
   `LogWeightedSpaceU ℝ`.
4. **Proposition 4.4** (`not_exists_universal_divisor_log_sq_bound`,
   `not_exists_universal_divisor_log_bound`, `not_memLogWeightedSpaceU_mul_self`): both the
   exponent-2 inequality $\sum_{d \mid n} \log(2+d)\log(2+n/d) \le C (\log(2+n))^2$ and the
   exponent-1 inequality fail for any uniform constant $C$, and `LogWeightedSpaceU ℝ` is not
   closed under unrestricted Dirichlet convolution.
5. **Proposition 5.2** (`zeta_growth_bound_zero`,
   `not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero`, `disproof_prop_5_2`,
   `not_differentiableOn_lSeries_zeta_re_gt_zero`): the constant function $\zeta(n) = 1$
   ($n \ge 1$) lies in `LogWeightedSpaceU ℂ` and satisfies $|\zeta(n)| \le 1 \cdot n^0$
   ($\alpha = 0 < 1$), yet its Dirichlet series admits no holomorphic extension to
   $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ because $\zeta(s)$ has a simple pole at $s = 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_00008

open Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Elementary Growth Helpers -/

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hlt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt).le

private lemma two_add_pow_le_pow_add_two {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    2 + b ^ k ≤ b ^ (k + 2) := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have h2 : 4 ≤ b ^ 2 := by nlinarith
  have h3 : 4 * b ^ k ≤ b ^ 2 * b ^ k := Nat.mul_le_mul_right (b ^ k) h2
  have h4 : b ^ 2 * b ^ k = b ^ (k + 2) := by ring
  omega

private lemma logWeight_two_pow_le (k : ℕ) : logWeight (2 ^ k) ≤ (k : ℝ) + 2 := by
  rw [logWeight_def]
  have hpow : 2 + ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast two_add_pow_le_pow_add_two (by norm_num) k
  calc
    Real.log (2 + ((2 ^ k : ℕ) : ℝ)) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
      Real.log_le_log (by positivity) hpow
    _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((k + 2 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)
    _ = (k : ℝ) + 2 := by push_cast; ring

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private lemma mul_add_three_le_two_pow (k : ℕ) :
    (k : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hlin : ((2 * k + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have hnat : 2 * k + 4 ≤ 2 ^ (k + 2) := by
        have h1 : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
        calc
          2 * k + 4 ≤ 4 * (k + 1) := by omega
          _ ≤ 4 * 2 ^ k := Nat.mul_le_mul_left 4 h1
          _ = 2 ^ (k + 2) := by ring
      exact_mod_cast hnat
    have halg :
        ((k + 1 : ℕ) : ℝ) * ((k + 1 + 3 : ℕ) : ℝ) =
          (k : ℝ) * ((k + 3 : ℕ) : ℝ) + ((2 * k + 4 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [halg, pow_succ (2 : ℝ) (k + 2)]
    linarith

/-! ### 2. Definition 2.1 vs. Sections 3--5: Non-Equivalence of Norms -/

/-- Disproof of the norm equivalence between `LogWeightedSpaceU` and `HybridSpaceU`
(Definition 2.1 vs. Sections 3--5): `logWeightArith ℂ` lies in `LogWeightedSpaceU ℂ`
(`memLogWeightedSpaceU_logWeightArith`), yet its logarithmic-average seminorm is infinite. -/
theorem avgENorm_logWeightArith_eq_top : avgENorm (logWeightArith ℂ) = ⊤ := by
  have hle : avgENorm logArith ≤ avgENorm (logWeightArith ℂ) := by
    rw [avgENorm_def]
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hlog_nonneg : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ ArithmeticFunction.log n := fun n hn ↦ by
      rw [ArithmeticFunction.log_apply]
      exact Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1)
    have hsum_log :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logArith n / (n : ℂ)‖ =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.log n / (n : ℝ) := by
      have hcast :
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logArith n / (n : ℂ) =
            ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.log n / (n : ℝ) : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun n _ ↦ by simp [logArith_apply]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun n hn ↦ div_nonneg (hlog_nonneg n hn) (Nat.cast_nonneg n))]
    have hsum_wt :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeightArith ℂ n / (n : ℂ)‖ =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeight n / (n : ℝ) := by
      have hcast :
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeightArith ℂ n / (n : ℂ) =
            ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeight n / (n : ℝ) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
        have hval : logWeightArith ℂ n = (logWeight n : ℂ) := by
          change logWeightElement ℂ n = algebraMap ℝ ℂ (logWeight n)
          rw [logWeightElement_apply, ite_eq_right hn0]
        rw [hval]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (logWeight_nonneg _) (Nat.cast_nonneg _))]
    have hsum_le :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logArith n / (n : ℂ)‖ ≤
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeightArith ℂ n / (n : ℂ)‖ := by
      rw [hsum_log, hsum_wt]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_le : ArithmeticFunction.log n ≤ logWeight n := by
        rw [ArithmeticFunction.log_apply, logWeight_def]
        exact Real.log_le_log (Nat.cast_pos.mpr hn1) (by linarith)
      exact div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
    have hlogx : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    have hdiv :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logArith n / (n : ℂ)‖ / Real.log (2 + x) ≤
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logWeightArith ℂ n / (n : ℂ)‖ / Real.log (2 + x) :=
      div_le_div_of_nonneg_right hsum_le hlogx
    exact (ENNReal.ofReal_le_ofReal hdiv).trans (partialSum_le_avgENorm (logWeightArith ℂ) hx)
  rw [avgENorm_logArith_eq_top] at hle
  exact eq_top_iff.mpr hle

/-- `logWeightArith ℂ` belongs to `LogWeightedSpaceU ℂ` yet does not belong to `HybridSpaceU`. -/
theorem hybridENorm_logWeightArith_eq_top : hybridENorm (logWeightArith ℂ) = ⊤ := by
  rw [hybridENorm_def, avgENorm_logWeightArith_eq_top, add_top]

/-- Disproof of norm equivalence: `logWeightArith ℂ` defines no element of `HybridSpaceU`. -/
theorem not_mem_hybridSpaceU_logWeightArith :
    ¬ ∃ u : HybridSpaceU, (u : ArithmeticFunction ℂ) = logWeightArith ℂ := by
  rintro ⟨u, hu⟩
  have hlt := u.hybridENorm_lt_top
  rw [hu, hybridENorm_logWeightArith_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

/-- Sparse dyadic spike function $f(2^{4k}) = (-1)^k 2^k$ (and $0$ elsewhere), demonstrating the
converse separation: $f \in \mathbf{U}$ while $f \notin \mathrm{LogWeightedSpaceU}(\mathbb{C})$. -/
@[expose] noncomputable def powerTwoSpikeArith : ArithmeticFunction ℂ where
  toFun n :=
    if n = 2 ^ (4 * (n.log2 / 4)) then
      ((-1 : ℂ) ^ (n.log2 / 4)) * ((2 : ℂ) ^ (n.log2 / 4))
    else 0
  map_zero' := by simp

theorem powerTwoSpikeArith_apply_two_pow_four_mul (k : ℕ) :
    powerTwoSpikeArith (2 ^ (4 * k)) = ((-1 : ℂ) ^ k) * ((2 : ℂ) ^ k) := by
  have hlog : (2 ^ (4 * k)).log2 = 4 * k := Nat.log2_two_pow
  have hdiv : 4 * k / 4 = k := Nat.mul_div_right k (by norm_num)
  simp [powerTwoSpikeArith, hlog, hdiv]

/-- `powerTwoSpikeArith` is unbounded relative to `log(2 + n)` and hence does not lie in
`LogWeightedSpaceU ℂ`. -/
theorem not_memLogWeightedSpaceU_powerTwoSpikeArith :
    ¬ MemLogWeightedSpaceU powerTwoSpikeArith := by
  rw [memLogWeightedSpaceU_iff]
  rintro ⟨C, hC⟩
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ k ≤ C * ((4 * k + 2 : ℕ) : ℝ) := by
    intro k
    have hmem := hC ⟨2 ^ (4 * k), rfl⟩
    dsimp only at hmem
    rw [powerTwoSpikeArith_apply_two_pow_four_mul] at hmem
    have hnorm : ‖((-1 : ℂ) ^ k) * ((2 : ℂ) ^ k)‖ = (2 : ℝ) ^ k := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      norm_num
    rw [hnorm, div_le_iff₀ (logWeight_pos (2 ^ (4 * k)))] at hmem
    have hC0 : 0 ≤ C := by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlogp : 0 < logWeight (2 ^ (4 * k)) := logWeight_pos _
      by_contra hCneg
      push Not at hCneg
      nlinarith
    have hlog := logWeight_two_pow_le (4 * k)
    have hcast : ((4 * k : ℕ) : ℝ) + 2 = ((4 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hlog
    exact hmem.trans (mul_le_mul_of_nonneg_left hlog hC0)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (5 * max C 0 + 1)
  have h1 := hbound (k0 + 3)
  have h2 := mul_add_three_le_two_pow k0
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have h5k : ((4 * (k0 + 3) + 2 : ℕ) : ℝ) ≤ 5 * ((k0 + 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hcontr : (2 : ℝ) ^ (k0 + 3) ≤ (max C 0 * 5) * ((k0 + 3 : ℕ) : ℝ) := by
    calc
      (2 : ℝ) ^ (k0 + 3) ≤ C * ((4 * (k0 + 3) + 2 : ℕ) : ℝ) := h1
      _ ≤ max C 0 * ((4 * (k0 + 3) + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ max C 0 * (5 * ((k0 + 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h5k (le_max_right C 0)
      _ = (max C 0 * 5) * ((k0 + 3 : ℕ) : ℝ) := by ring
  have hk_pos : (0 : ℝ) < ((k0 + 3 : ℕ) : ℝ) := by positivity
  have hpow_le : (2 : ℝ) ^ (k0 + 2) ≤ (2 : ℝ) ^ (k0 + 3) := by
    rw [pow_succ (2 : ℝ) (k0 + 2)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k0 + 2)]
  nlinarith

/-- `powerTwoSpikeArith` has finite extended hybrid norm and therefore defines an element of
`HybridSpaceU`. -/
theorem hybridENorm_powerTwoSpikeArith_lt_top : hybridENorm powerTwoSpikeArith < ⊤ := by
  rw [hybridENorm_def]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hhilbert_le :
        hilbertENorm powerTwoSpikeArith ≤
          ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      rw [hilbertENorm_def, iSup_subtype']
      refine iSup_le fun s ↦ ?_
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal
              (‖powerTwoSpikeArith n‖ ^ 2 /
                ((n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2)) ≤
            ENNReal.ofReal ((1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
        intro n
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [powerTwoSpikeArith, ArithmeticFunction.coe_mk]
        split_ifs with hn
        · set k := n.log2 / 4
          have hn1 : 1 ≤ n := by
            rw [hn]
            exact Nat.one_le_two_pow
          have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
          have hlog_ge_one : (1 : ℝ) ≤ Real.log (2 + (n : ℝ)) := by
            have h := logWeight_ge_one_of_pos (Nat.succ_le_iff.mp hn1)
            rwa [logWeight_def] at h
          have hnorm_sq : ‖((-1 : ℂ) ^ k) * ((2 : ℂ) ^ k)‖ ^ 2 = (2 : ℝ) ^ (2 * k) := by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
            norm_num
            rw [← pow_mul, mul_comm k 2]
          have hpow_ge : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (2 * s.1) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith [s.2])
          have hdenom : (n : ℝ) ^ (2 : ℝ) ≤
              (n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2 := by
            set A : ℝ := (n : ℝ) ^ (2 : ℝ)
            set B : ℝ := (n : ℝ) ^ (2 * s.1)
            set L : ℝ := (Real.log (2 + (n : ℝ))) ^ 2
            have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg n) 2
            have hL : 1 ≤ L := by nlinarith
            nlinarith
          have hn_rpow : (n : ℝ) ^ (2 : ℝ) =
              (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (3 / 2 : ℝ) := by
            have hn_cast : (n : ℝ) = (2 : ℝ) ^ (4 * k) := by
              rw [hn]
              norm_cast
            conv_lhs => rw [hn_cast]
            conv_rhs => rw [hn_cast]
            rw [← Real.rpow_natCast (2 : ℝ) (4 * k),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (2 : ℝ) (2 * k), ← Real.rpow_add (by norm_num)]
            congr 1
            push_cast
            ring
          calc
            ‖((-1 : ℂ) ^ k) * ((2 : ℂ) ^ k)‖ ^ 2 /
                ((n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2)
              ≤ (2 : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 : ℝ) := by
                rw [hnorm_sq]
                exact div_le_div₀ (by positivity) le_rfl (by positivity) hdenom
            _ = (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
                rw [hn_rpow]
                have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
                have hn32_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
                field_simp
        · simp [Real.rpow_nonneg]
      calc
        (∑' n : ℕ, ENNReal.ofReal
            (‖powerTwoSpikeArith n‖ ^ 2 /
              ((n : ℝ) ^ (2 * s.1) * (Real.log (2 + (n : ℝ))) ^ 2))) ^ (1 / 2 : ℝ)
          ≤ (∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable)
              (by norm_num)
        _ = (ENNReal.ofReal (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
            congr 1
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsummable).symm
        _ = ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by norm_num)
    exact lt_of_le_of_lt hhilbert_le ENNReal.ofReal_lt_top
  · have hgeom : Summable (fun k : ℕ ↦ ((1 / 8 : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have havg_le : avgENorm powerTwoSpikeArith ≤
        ENNReal.ofReal (∑' k : ℕ, ((1 / 8 : ℝ)) ^ k) := by
      rw [avgENorm_def, iSup_subtype']
      refine iSup_le fun x ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog1 : (1 : ℝ) ≤ Real.log (2 + x.1) := by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h13 : (1 : ℝ) ≤ Real.log 3 := ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt).le
        exact h13.trans (Real.log_le_log (by norm_num) (by linarith [x.2]))
      have hlog_pos : 0 < Real.log (2 + x.1) := lt_of_lt_of_le zero_lt_one hlog1
      rw [div_le_iff₀ hlog_pos]
      let M := ⌊x.1⌋₊
      have hsub :
          (Finset.Icc 1 M).filter (fun n ↦ n = 2 ^ (4 * (n.log2 / 4))) ⊆
            (Finset.range (M + 1)).image (fun k ↦ 2 ^ (4 * k)) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_image]
        refine ⟨n.log2 / 4, Finset.mem_range.mpr ?_, hn.2.symm⟩
        have hlog_le : n.log2 ≤ n :=
          le_trans (Nat.lt_two_pow_self).le
            (Nat.log2_self_le (Nat.one_le_iff_ne_zero.mp hn.1.1))
        have hk_le : n.log2 / 4 ≤ n := le_trans (Nat.div_le_self _ 4) hlog_le
        exact Nat.lt_succ_of_le (hk_le.trans hn.1.2)
      have hsum_norm :
          ∑ n ∈ Finset.Icc 1 M, ‖powerTwoSpikeArith n / (n : ℂ)‖ ≤
            ∑' k : ℕ, ((1 / 8 : ℝ)) ^ k := by
        calc
          ∑ n ∈ Finset.Icc 1 M, ‖powerTwoSpikeArith n / (n : ℂ)‖
            = ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ n = 2 ^ (4 * (n.log2 / 4))),
                ‖powerTwoSpikeArith n / (n : ℂ)‖ := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M)
                (fun n ↦ n = 2 ^ (4 * (n.log2 / 4)))]
              have hzero :
                  ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ ¬ n = 2 ^ (4 * (n.log2 / 4))),
                    ‖powerTwoSpikeArith n / (n : ℂ)‖ = 0 := by
                refine Finset.sum_eq_zero fun n hn ↦ ?_
                have hnot := (Finset.mem_filter.mp hn).2
                simp [powerTwoSpikeArith, hnot]
              rw [hzero, add_zero]
          _ ≤ ∑ n ∈ (Finset.range (M + 1)).image (fun k ↦ 2 ^ (4 * k)),
                ‖powerTwoSpikeArith n / (n : ℂ)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)
          _ = ∑ k ∈ Finset.range (M + 1),
                ‖powerTwoSpikeArith (2 ^ (4 * k)) / ((2 ^ (4 * k) : ℕ) : ℂ)‖ := by
              refine Finset.sum_image fun a _ b _ hab ↦ ?_
              have h4 : 4 * a = 4 * b := Nat.pow_right_injective (by norm_num) hab
              omega
          _ = ∑ k ∈ Finset.range (M + 1), ((1 / 8 : ℝ)) ^ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [powerTwoSpikeArith_apply_two_pow_four_mul, norm_div, norm_mul, norm_pow,
                norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
              norm_num
              rw [pow_mul (2 : ℝ) 4 k, div_pow, one_pow]
              have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
              rw [h24]
              have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
              calc
                (2 : ℝ) ^ k / (16 : ℝ) ^ k = (2 : ℝ) ^ k / ((2 : ℝ) ^ k * (8 : ℝ) ^ k) := by
                  rw [← mul_pow]
                  norm_num
                _ = 1 / (8 : ℝ) ^ k := by field_simp
          _ ≤ ∑' k : ℕ, ((1 / 8 : ℝ)) ^ k := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)
      calc
        ‖∑ n ∈ Finset.Icc 1 M, powerTwoSpikeArith n / (n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 M, ‖powerTwoSpikeArith n / (n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑' k : ℕ, ((1 / 8 : ℝ)) ^ k := hsum_norm
        _ ≤ (∑' k : ℕ, ((1 / 8 : ℝ)) ^ k) * Real.log (2 + x.1) :=
          le_mul_of_one_le_right (tsum_nonneg fun _ ↦ by positivity) hlog1
    exact lt_of_le_of_lt havg_le ENNReal.ofReal_lt_top

/-! ### 3. Example 3.5: Non-Membership of `φ(n)` and `d(n) = σ₀(n)` in `LogWeightedSpaceU ℝ` -/

/-- Disproof of Example 3.5 for Euler's totient function:
$\varphi \notin \mathrm{LogWeightedSpaceU}(\mathbb{R})$. -/
theorem not_memLogWeightedSpaceU_totient :
    ¬ MemLogWeightedSpaceU
        (⟨fun n ↦ (Nat.totient n : ℝ), by simp⟩ : ArithmeticFunction ℝ) := by
  rintro ⟨C, hC⟩
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ k ≤ C * ((k + 3 : ℕ) : ℝ) := by
    intro k
    have hmem := hC ⟨2 ^ (k + 1), rfl⟩
    change ‖(Nat.totient (2 ^ (k + 1)) : ℝ)‖ / logWeight (2 ^ (k + 1)) ≤ C at hmem
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)] at hmem
    have htot : ((2 ^ (k + 1 - 1) * (2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      simp
    rw [htot, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (logWeight_pos (2 ^ (k + 1)))] at hmem
    have hC0 : 0 ≤ C := by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlogp : 0 < logWeight (2 ^ (k + 1)) := logWeight_pos _
      by_contra hCneg
      push Not at hCneg
      nlinarith
    have hlog := logWeight_two_pow_le (k + 1)
    have hcast : ((k + 1 : ℕ) : ℝ) + 2 = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hlog
    exact hmem.trans (mul_le_mul_of_nonneg_left hlog hC0)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 * max C 0 + 1)
  have h1 := hbound (k0 + 3)
  have h2 := mul_add_three_le_two_pow k0
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hk_le : ((k0 + 3 + 3 : ℕ) : ℝ) ≤ 2 * ((k0 + 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hk_pos : (0 : ℝ) < ((k0 + 3 : ℕ) : ℝ) := by positivity
  have hpow_le : (2 : ℝ) ^ (k0 + 2) ≤ (2 : ℝ) ^ (k0 + 3) := by
    rw [pow_succ (2 : ℝ) (k0 + 2)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k0 + 2)]
  have hcontr : (2 : ℝ) ^ (k0 + 3) ≤ (max C 0 * 2) * ((k0 + 3 : ℕ) : ℝ) := by
    calc
      (2 : ℝ) ^ (k0 + 3) ≤ C * ((k0 + 3 + 3 : ℕ) : ℝ) := h1
      _ ≤ max C 0 * ((k0 + 3 + 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ max C 0 * (2 * ((k0 + 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_le (le_max_right C 0)
      _ = (max C 0 * 2) * ((k0 + 3 : ℕ) : ℝ) := by ring
  nlinarith

private def euclidPair : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | k + 1 =>
    let P := (euclidPair k).2
    let p := Nat.minFac (P + 1)
    (p, P * p)

private def euclidPrime (k : ℕ) : ℕ :=
  (euclidPair k).1

private def euclidPrimorial (k : ℕ) : ℕ :=
  (euclidPair k).2

private lemma euclidPrimorial_pos (k : ℕ) : 0 < euclidPrimorial k := by
  induction k with
  | zero => norm_num [euclidPrimorial, euclidPair]
  | succ k ih =>
    dsimp [euclidPrimorial, euclidPair]
    exact Nat.mul_pos ih (Nat.minFac_pos _)

private lemma euclidPrime_prime (k : ℕ) : (euclidPrime k).Prime := by
  cases k with
  | zero => exact Nat.prime_two
  | succ k =>
    dsimp [euclidPrime, euclidPair]
    refine Nat.minFac_prime ?_
    have hpos : 0 < euclidPrimorial k := euclidPrimorial_pos k
    dsimp [euclidPrimorial] at hpos
    omega

private lemma euclidPrimorial_succ_le_two_pow (k : ℕ) :
    euclidPrimorial k + 1 ≤ 2 ^ (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    norm_num [euclidPrimorial, euclidPair]
  | succ k ih =>
    have hek : euclidPrime (k + 1) ≤ euclidPrimorial k + 1 :=
      Nat.minFac_le (by omega)
    have hprod : euclidPrimorial (k + 1) = euclidPrimorial k * euclidPrime (k + 1) := rfl
    have hsq : (2 ^ (2 ^ (k + 1))) ^ 2 = 2 ^ (2 ^ (k + 2)) := by
      rw [← pow_mul, pow_succ (2 : ℕ) (k + 1)]
    have hpos : 1 ≤ 2 ^ (2 ^ (k + 1)) := Nat.one_le_two_pow
    have hcalc : euclidPrimorial k * euclidPrime (k + 1) + 1 ≤ (2 ^ (2 ^ (k + 1))) ^ 2 := by
      nlinarith
    have hstep : euclidPrimorial (k + 1) + 1 ≤ 2 ^ (2 ^ (k + 2)) :=
      hcalc.trans_eq hsq
    have hk_eq : k + 1 + 1 = k + 2 := by omega
    rw [hk_eq]
    exact hstep

private lemma sigma_zero_euclidPrimorial_cube (k : ℕ) :
    ArithmeticFunction.sigma 0 ((euclidPrimorial k) ^ 3) = 4 ^ (k + 1) := by
  induction k with
  | zero =>
    have h2 : euclidPrimorial 0 = 2 := rfl
    rw [h2, ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
    norm_num
  | succ k ih =>
    have hprod : euclidPrimorial (k + 1) = euclidPrimorial k * euclidPrime (k + 1) := rfl
    have hcop_base : Nat.Coprime (euclidPrimorial k) (euclidPrime (k + 1)) := by
      refine (((euclidPrime_prime (k + 1)).coprime_iff_not_dvd).mpr fun hdvd ↦ ?_).symm
      have hdvd2 : euclidPrime (k + 1) ∣ euclidPrimorial k + 1 := Nat.minFac_dvd _
      have hdvd_one : euclidPrime (k + 1) ∣ 1 := (Nat.dvd_add_right hdvd).mp hdvd2
      exact (euclidPrime_prime (k + 1)).not_dvd_one hdvd_one
    have hcop : Nat.Coprime ((euclidPrimorial k) ^ 3) ((euclidPrime (k + 1)) ^ 3) :=
      hcop_base.pow 3 3
    rw [hprod, mul_pow,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih, ArithmeticFunction.sigma_zero_apply_prime_pow (euclidPrime_prime (k + 1)),
      show 3 + 1 = 4 by norm_num, ← pow_succ]

/-- Disproof of Example 3.5 for the divisor-counting function $d(n) = \sigma_0(n)$:
$d \notin \mathrm{LogWeightedSpaceU}(\mathbb{R})$. -/
theorem not_memLogWeightedSpaceU_divisorCount :
    ¬ MemLogWeightedSpaceU
        (⟨fun n ↦ (ArithmeticFunction.sigma 0 n : ℝ), by simp⟩ : ArithmeticFunction ℝ) := by
  rintro ⟨C, hC⟩
  have hbound : ∀ k : ℕ, (4 : ℝ) ^ (k + 1) ≤ C * ((3 * 2 ^ (k + 1) + 2 : ℕ) : ℝ) := by
    intro k
    let n := (euclidPrimorial k) ^ 3
    have hmem := hC ⟨n, rfl⟩
    change ‖(ArithmeticFunction.sigma 0 n : ℝ)‖ / logWeight n ≤ C at hmem
    rw [sigma_zero_euclidPrimorial_cube] at hmem
    push_cast at hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (logWeight_pos n)] at hmem
    have hC0 : 0 ≤ C := by
      have h4p : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
      have hlogp : 0 < logWeight n := logWeight_pos n
      by_contra hCneg
      push Not at hCneg
      nlinarith
    have hn_le : n ≤ 2 ^ (3 * 2 ^ (k + 1)) := by
      have hp := euclidPrimorial_succ_le_two_pow k
      calc
        (euclidPrimorial k) ^ 3 ≤ (2 ^ (2 ^ (k + 1))) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 2 ^ (3 * 2 ^ (k + 1)) := by rw [← pow_mul, mul_comm]
    have hlog : logWeight n ≤ ((3 * 2 ^ (k + 1) + 2 : ℕ) : ℝ) := by
      calc
        logWeight n ≤ logWeight (2 ^ (3 * 2 ^ (k + 1))) := logWeight_mono hn_le
        _ ≤ ((3 * 2 ^ (k + 1) : ℕ) : ℝ) + 2 := logWeight_two_pow_le (3 * 2 ^ (k + 1))
        _ = ((3 * 2 ^ (k + 1) + 2 : ℕ) : ℝ) := by push_cast; ring
    exact hmem.trans (mul_le_mul_of_nonneg_left hlog hC0)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (4 * max C 0 + 1)
  have h1 := hbound k0
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have h32 : ((3 * 2 ^ (k0 + 1) + 2 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (k0 + 1) := by
    push_cast
    have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ k0 := one_le_pow₀ (by norm_num)
    rw [pow_succ (2 : ℝ) k0]
    linarith
  have h4k : (4 : ℝ) ^ (k0 + 1) = (2 : ℝ) ^ (k0 + 1) * (2 : ℝ) ^ (k0 + 1) := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, mul_pow]
  have hk_le_2k : ((k0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k0 + 1) := by
    have : k0 + 1 ≤ 2 ^ (k0 + 1) := (Nat.le_succ (k0 + 1)).trans (nat_add_one_le_two_pow (k0 + 1))
    exact_mod_cast this
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k0 + 1) := by positivity
  have hcontr : (2 : ℝ) ^ (k0 + 1) * (2 : ℝ) ^ (k0 + 1) ≤
      (max C 0 * 4) * (2 : ℝ) ^ (k0 + 1) := by
    calc
      (2 : ℝ) ^ (k0 + 1) * (2 : ℝ) ^ (k0 + 1) = (4 : ℝ) ^ (k0 + 1) := h4k.symm
      _ ≤ C * ((3 * 2 ^ (k0 + 1) + 2 : ℕ) : ℝ) := h1
      _ ≤ max C 0 * ((3 * 2 ^ (k0 + 1) + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ max C 0 * (4 * (2 : ℝ) ^ (k0 + 1)) :=
          mul_le_mul_of_nonneg_left h32 (le_max_right C 0)
      _ = (max C 0 * 4) * (2 : ℝ) ^ (k0 + 1) := by ring
  have hk_bound : ((k0 + 1 : ℕ) : ℝ) ≤ max C 0 * 4 :=
    hk_le_2k.trans (le_of_mul_le_mul_right hcontr h2k_pos)
  push_cast at hk_bound
  linarith

/-! ### 4. Proposition 4.4: Non-Universality of the Divisor-Log Bound & Convolution Non-Closure -/

private lemma prime_pow_eq_of_mul {p m₁ m₂ a₁ a₂ : ℕ} (hp : p.Prime)
    (hm₁ : ¬ p ∣ m₁) (hm₂ : ¬ p ∣ m₂) (h : p ^ a₁ * m₁ = p ^ a₂ * m₂) : a₁ = a₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : p ^ (a₁ + 1) ∣ p ^ a₁ * m₁ := by
      rw [h]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hlt) _
    rw [pow_succ] at hdvd
    exact hm₁ ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a₁)).mp hdvd)
  · have hdvd : p ^ (a₂ + 1) ∣ p ^ a₂ * m₂ := by
      rw [← h]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hgt) _
    rw [pow_succ] at hdvd
    exact hm₂ ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a₂)).mp hdvd)

private lemma two_three_five_pow_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : 2 ^ a₁ * 3 ^ b₁ * 5 ^ c₁ = 2 ^ a₂ * 3 ^ b₂ * 5 ^ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h' : 2 ^ a₁ * (3 ^ b₁ * 5 ^ c₁) = 2 ^ a₂ * (3 ^ b₂ * 5 ^ c₂) := by
    simpa only [mul_assoc] using h
  have h2_ndvd : ∀ b c : ℕ, ¬ 2 ∣ 3 ^ b * 5 ^ c := fun b c hd ↦ by
    rcases Nat.prime_two.dvd_mul.mp hd with h3 | h5
    · have := Nat.prime_two.dvd_of_dvd_pow h3
      omega
    · have := Nat.prime_two.dvd_of_dvd_pow h5
      omega
  have ha : a₁ = a₂ :=
    prime_pow_eq_of_mul Nat.prime_two (h2_ndvd b₁ c₁) (h2_ndvd b₂ c₂) h'
  subst ha
  have h35 : 3 ^ b₁ * 5 ^ c₁ = 3 ^ b₂ * 5 ^ c₂ :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₁) h'
  have h3_ndvd : ∀ c : ℕ, ¬ 3 ∣ 5 ^ c := fun c hd ↦ by
    have := Nat.prime_three.dvd_of_dvd_pow hd
    omega
  have hb : b₁ = b₂ :=
    prime_pow_eq_of_mul Nat.prime_three (h3_ndvd c₁) (h3_ndvd c₂) h35
  subst hb
  have hc_pow : 5 ^ c₁ = 5 ^ c₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h35
  exact ⟨rfl, rfl, Nat.pow_right_injective (by norm_num) hc_pow⟩

private lemma thirty_pow_divisor_log_sum_lower (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ 3 ≤
      ∑ d ∈ (30 ^ k).divisors, logWeight d * logWeight (30 ^ k / d) := by
  let S := (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))) ×ˢ (Finset.range (k + 1))).image
    (fun p : (ℕ × ℕ) × ℕ ↦ 2 ^ p.1.1 * 3 ^ p.1.2 * 5 ^ p.2)
  have hsub : S ⊆ (30 ^ k).divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_range] at habc
    rw [Nat.mem_divisors]
    refine ⟨?_, by positivity⟩
    have h30 : 30 ^ k = 2 ^ k * 3 ^ k * 5 ^ k := by
      have : (30 : ℕ) = 2 * 3 * 5 := by norm_num
      rw [this, mul_pow, mul_pow]
    rw [h30]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp habc.1.1))
        (Nat.pow_dvd_pow 3 (Nat.lt_succ_iff.mp habc.1.2)))
      (Nat.pow_dvd_pow 5 (Nat.lt_succ_iff.mp habc.2))
  have hcard : S.card = (k + 1) ^ 3 := by
    rw [Finset.card_image_of_injOn]
    · simp [pow_succ, mul_assoc]
    · intro ⟨⟨a₁, b₁⟩, c₁⟩ _ ⟨⟨a₂, b₂⟩, c₂⟩ _ hpq
      obtain ⟨ha, hb, hc⟩ := two_three_five_pow_inj hpq
      exact Prod.ext (Prod.ext ha hb) hc
  have hterm : ∀ d ∈ S, (1 : ℝ) ≤ logWeight d * logWeight (30 ^ k / d) := by
    intro d hd
    have hmem := hsub hd
    rw [Nat.mem_divisors] at hmem
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hmem)
    have hq_pos : 0 < 30 ^ k / d :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) hmem.1) hd_pos
    have h1 := logWeight_ge_one_of_pos hd_pos
    have h2 := logWeight_ge_one_of_pos hq_pos
    nlinarith
  have h1 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ∑ d ∈ S, logWeight d * logWeight (30 ^ k / d) := by
    calc
      ((k + 1 : ℕ) : ℝ) ^ 3 = (S.card : ℝ) := by rw [hcard]; push_cast; ring
      _ = ∑ _ ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ d ∈ S, logWeight d * logWeight (30 ^ k / d) := Finset.sum_le_sum hterm
  refine h1.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    mul_nonneg (logWeight_nonneg _) (logWeight_nonneg _)

private lemma logWeight_thirty_pow_le (k : ℕ) :
    logWeight (30 ^ k) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 30 := by
  rw [logWeight_def]
  have hpow : 2 + ((30 ^ k : ℕ) : ℝ) ≤ (30 : ℝ) ^ (k + 2) := by
    exact_mod_cast two_add_pow_le_pow_add_two (by norm_num) k
  calc
    Real.log (2 + ((30 ^ k : ℕ) : ℝ)) ≤ Real.log ((30 : ℝ) ^ (k + 2)) :=
      Real.log_le_log (by positivity) hpow
    _ = ((k + 2 : ℕ) : ℝ) * Real.log 30 := by rw [Real.log_pow]

/-- Disproof of the literal printed exponent-2 inequality in Proposition 4.4: there is no uniform
constant $C$ such that $\sum_{d \mid n} \log(2+d)\log(2+n/d) \le C (\log(2+n))^2$ for all
$n \ge 1$. -/
theorem not_exists_universal_divisor_log_sq_bound :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ n.divisors, logWeight d * logWeight (n / d) ≤ C * (logWeight n) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨k0, hk0⟩ := exists_nat_gt (4 * max C 0 * (Real.log 30) ^ 2)
  have h1 := thirty_pow_divisor_log_sum_lower k0
  have h2 := hC (30 ^ k0) (Nat.one_le_pow k0 30 (by norm_num))
  have h3 := logWeight_thirty_pow_le k0
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hlog30 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  have hk_pos : (0 : ℝ) < ((k0 + 1 : ℕ) : ℝ) := by positivity
  have hk2_le : ((k0 + 2 : ℕ) : ℝ) ≤ 2 * ((k0 + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hlog_sq :
      (logWeight (30 ^ k0)) ^ 2 ≤ (2 * ((k0 + 1 : ℕ) : ℝ) * Real.log 30) ^ 2 := by
    refine pow_le_pow_left₀ (logWeight_nonneg _) ?_ 2
    exact h3.trans (mul_le_mul_of_nonneg_right hk2_le hlog30)
  have hcontr : ((k0 + 1 : ℕ) : ℝ) ^ 3 ≤
      ((k0 + 1 : ℕ) : ℝ) ^ 2 * (4 * max C 0 * (Real.log 30) ^ 2) := by
    calc
      ((k0 + 1 : ℕ) : ℝ) ^ 3
        ≤ ∑ d ∈ (30 ^ k0).divisors, logWeight d * logWeight (30 ^ k0 / d) := h1
      _ ≤ C * (logWeight (30 ^ k0)) ^ 2 := h2
      _ ≤ max C 0 * (logWeight (30 ^ k0)) ^ 2 :=
          mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
      _ ≤ max C 0 * (2 * ((k0 + 1 : ℕ) : ℝ) * Real.log 30) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (le_max_right C 0)
      _ = ((k0 + 1 : ℕ) : ℝ) ^ 2 * (4 * max C 0 * (Real.log 30) ^ 2) := by ring
  have hk_le : ((k0 + 1 : ℕ) : ℝ) ≤ 4 * max C 0 * (Real.log 30) ^ 2 := by
    have hpow : ((k0 + 1 : ℕ) : ℝ) ^ 3 = ((k0 + 1 : ℕ) : ℝ) ^ 2 * ((k0 + 1 : ℕ) : ℝ) := by ring
    rw [hpow] at hcontr
    exact le_of_mul_le_mul_left hcontr (sq_pos_of_pos hk_pos)
  push_cast at hk_le
  linarith

/-- Disproof of Proposition 4.4 (divisor-sum bound): there is no uniform constant $C$ such that
$\sum_{d \mid n} \log(2+d)\log(2+n/d) \le C \log(2+n)$ for all $n \ge 1$. -/
theorem not_exists_universal_divisor_log_bound :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ n.divisors, logWeight d * logWeight (n / d) ≤ C * logWeight n := by
  rintro ⟨C, hC⟩
  refine not_exists_universal_divisor_log_sq_bound ⟨max C 0, fun n hn ↦ ?_⟩
  have h1 := hC n hn
  have hge : (1 : ℝ) ≤ logWeight n := logWeight_ge_one_of_pos hn
  have hsq : logWeight n ≤ (logWeight n) ^ 2 := by nlinarith
  calc
    ∑ d ∈ n.divisors, logWeight d * logWeight (n / d) ≤ C * logWeight n := h1
    _ ≤ max C 0 * logWeight n := mul_le_mul_of_nonneg_right (le_max_left C 0) (logWeight_nonneg n)
    _ ≤ max C 0 * (logWeight n) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_max_right C 0)

/-- Disproof of Proposition 4.4 (algebra closure): `LogWeightedSpaceU ℝ` is not closed under
Dirichlet convolution, as `(logWeightArith ℝ) * (logWeightArith ℝ)` leaves the space. -/
theorem not_memLogWeightedSpaceU_mul_self :
    ¬ MemLogWeightedSpaceU ((logWeightArith ℝ) * (logWeightArith ℝ)) := by
  rw [memLogWeightedSpaceU_iff]
  rintro ⟨C, hC⟩
  refine not_exists_universal_divisor_log_bound ⟨C, fun n hn ↦ ?_⟩
  have hmem := hC ⟨n, rfl⟩
  dsimp only at hmem
  have hconv : ((logWeightArith ℝ) * (logWeightArith ℝ)) n =
      ∑ d ∈ n.divisors, logWeight d * logWeight (n / d) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ logWeightArith ℝ a * logWeightArith ℝ b)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.mem_divisors] at hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have hq0 : n / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hn hd.1) (Nat.pos_of_ne_zero hd0)).ne'
    have hval : ∀ m : ℕ, m ≠ 0 → logWeightArith ℝ m = logWeight m := fun m hm ↦ by
      change logWeightElement ℝ m = algebraMap ℝ ℝ (logWeight m)
      rw [logWeightElement_apply, ite_eq_right hm]
    rw [hval d hd0, hval (n / d) hq0]
  have hsum_nn : 0 ≤ ∑ d ∈ n.divisors, logWeight d * logWeight (n / d) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (logWeight_nonneg _) (logWeight_nonneg _)
  rw [hconv, Real.norm_eq_abs, abs_of_nonneg hsum_nn, div_le_iff₀ (logWeight_pos n)] at hmem
  exact hmem

/-! ### 5. Proposition 5.2: Pole of `ζ(s)` at `s = 1 > α = 0` -/

/-- The constant arithmetic function $\zeta(n) = 1$ ($n \ge 1$) satisfies the growth bound
$|\zeta(n)| \le 1 \cdot n^0$ with exponent $\alpha = 0$. -/
theorem zeta_growth_bound_zero (n : ℕ) (hn : n ≠ 0) :
    ‖((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)‖ ≤ 1 * (n : ℝ) ^ (0 : ℝ) := by
  simp [ArithmeticFunction.zeta_apply, hn]

/-- Totalization-free disproof of holomorphic continuation in Proposition 5.2: the Dirichlet series
$L(\zeta, s)$ admits no holomorphic extension to $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$
agreeing with $L(\zeta, s)$ on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1\}$, because $\zeta(s)$ has
a simple pole of residue $1$ at $s = 1$. -/
theorem not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero :
    ¬ ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g {s : ℂ | (0 : ℝ) < s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          g s = LSeries (fun n : ℕ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
  rintro ⟨g, hdiff, hagree⟩
  have hopen : IsOpen {s : ℂ | (0 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousAt g 1 :=
    DifferentiableAt.continuousAt
      ((hdiff 1 (by simp)).differentiableAt (hopen.mem_nhds (by simp)))
  have htend_ofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_inj.ne.mpr (ne_of_gt ht)
  have htend_g : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) :=
    hcont.tendsto.comp (htend_ofReal.mono_right nhdsWithin_le_nhds)
  have htend_zero : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * g (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ (t : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal : Continuous (fun t : ℝ ↦ (t : ℂ)))
          |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using hsub.mul htend_g
  have htend_one : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * g (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hres : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * riemannZeta (t : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      riemannZeta_residue_one.comp htend_ofReal
    refine hres.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hre : 1 < ((t : ℂ)).re := by simpa using ht
    rw [hagree (t : ℂ) hre]
    congr 1
    exact (lSeries_zetaLogWeighted hre).symm
  exact one_ne_zero (tendsto_nhds_unique htend_one htend_zero)

/-- Full-hypothesis disproof of Proposition 5.2: `zetaLogWeighted : LogWeightedSpaceU ℂ` satisfies
the polynomial growth bound $|\zeta(n)| \le 1 \cdot n^0$ with $\alpha = 0 < 1$, yet its Dirichlet
series admits no holomorphic extension to $\{s \in \mathbb{C} : \mathrm{Re}(s) > \alpha\}$. -/
theorem disproof_prop_5_2 :
    ∃ (f : LogWeightedSpaceU ℂ) (C α : ℝ),
      α < 1 ∧
      (∀ n : ℕ, n ≠ 0 → ‖(f : ArithmeticFunction ℂ) n‖ ≤ C * (n : ℝ) ^ α) ∧
      ¬ ∃ g : ℂ → ℂ,
          DifferentiableOn ℂ g {s : ℂ | α < s.re} ∧
          ∀ s : ℂ, 1 < s.re →
            g s = LSeries (fun n : ℕ ↦ (f : ArithmeticFunction ℂ) n) s :=
  ⟨zetaLogWeighted, 1, 0, zero_lt_one, zeta_growth_bound_zero,
    not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero⟩

/-- Disproof of Proposition 5.2: although $|\zeta(n)| \le n^0$ ($\alpha = 0$), the Dirichlet series
$L(\zeta, s)$ is not holomorphic on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$
because $\zeta(s)$ has a simple pole at $s = 1 > 0$. -/
theorem not_differentiableOn_lSeries_zeta_re_gt_zero :
    ¬ DifferentiableOn ℂ
        (LSeries (fun n : ℕ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n))
        {s : ℂ | (0 : ℝ) < s.re} :=
  fun hdiff ↦ not_exists_holomorphic_extension_lSeries_zeta_re_gt_zero ⟨_, hdiff, fun _ _ ↦ rfl⟩

end Papers.arxiv_2510_00008

end
