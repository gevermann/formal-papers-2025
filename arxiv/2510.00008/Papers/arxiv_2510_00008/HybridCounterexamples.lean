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
public import Papers.arxiv_2510_00008.HybridSpace
public import Papers.arxiv_2510_00008.HybridSpaceExamples

import Papers.arxiv_2510_00008.LogWeightedSpace

/-!
# Counterexamples to Remark 2.2 in `HybridSpaceU` (`arXiv:2510.00008v1`)

This module formalizes concrete counterexamples on canonical arithmetic function carriers to the
unbounded-function claims in **Remark 2.2** of Es-said En-naoui, *"A Universal Space of Arithmetic
Functions: The Banach--Hilbert Hybrid Space $\mathbf{U}$"*, `arXiv:2510.00008v1` (see
`Papers/arxiv-2510.00008/README.md`, `## Formalization Notes`):

* `idArith`: $f(n) = n^\alpha$ ($\alpha = 1 > 0$) has `avgENorm idArith = ⊤` and does not lie in
  `HybridSpaceU`.
* `totientArith`: Euler's totient function $\varphi(n)$ has `avgENorm totientArith = ⊤` and does
  not lie in `HybridSpaceU`.
* `divisorCountArith`: the divisor-counting function $\tau(n) = \sigma_0(n)$ has
  `avgENorm divisorCountArith = ⊤` and does not lie in `HybridSpaceU`.
* `logArith`: the natural logarithm $\log n$ has `avgENorm logArith = ⊤` and does not lie in
  `HybridSpaceU`.
* `hybridSpaceU_nontrivial`: non-vacuity witness showing that `HybridSpaceU` contains nonzero
  elements (e.g. `zetaHybrid`).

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

private lemma eq_top_of_forall_nat_le {x : ℝ≥0∞} (hx : ∀ k : ℕ, ENNReal.ofReal (k : ℝ) ≤ x) :
    x = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_gt x.toReal
  have hle : ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal x.toReal := by
    rw [ENNReal.ofReal_toReal hne]
    exact hx k
  have hk_le : (k : ℝ) ≤ x.toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  linarith

/-! ### Non-Vacuity Witness for `HybridSpaceU` -/

/-- Non-vacuity witness: `HybridSpaceU` contains nonzero elements (e.g. `zetaHybrid`). -/
theorem hybridSpaceU_nontrivial : ∃ u : HybridSpaceU, u ≠ 0 := by
  refine ⟨⟨(ArithmeticFunction.zeta : ArithmeticFunction ℂ), hybridENorm_zeta_lt_top⟩, ?_⟩
  intro h
  have h1 := congr_arg (fun u : HybridSpaceU ↦ u 1) h
  change (ArithmeticFunction.zeta : ArithmeticFunction ℂ) 1 = (0 : HybridSpaceU) 1 at h1
  simp at h1

/-! ### Remark 2.2: Non-Membership of `n`, `φ(n)`, `τ(n)`, and `log n` in `HybridSpaceU` -/

/-- The identity arithmetic function $n \mapsto n$ on $\mathbb{C}$. -/
@[expose] def idArith : ArithmeticFunction ℂ where
  toFun n := (n : ℂ)
  map_zero' := by simp

@[simp]
theorem idArith_apply (n : ℕ) : idArith n = (n : ℂ) :=
  rfl

/-- Euler's totient function $n \mapsto \varphi(n)$ viewed as a complex arithmetic function. -/
@[expose] def totientArith : ArithmeticFunction ℂ where
  toFun n := (Nat.totient n : ℂ)
  map_zero' := by simp

@[simp]
theorem totientArith_apply (n : ℕ) : totientArith n = (Nat.totient n : ℂ) :=
  rfl

/-- Disproof of Remark 2.2 for $f(n) = n^\alpha$ ($\alpha = 1 > 0$): the logarithmic-average
seminorm of `idArith` is infinite. -/
theorem avgENorm_idArith_eq_top : avgENorm idArith = ⊤ := by
  refine eq_top_of_forall_nat_le fun k ↦ ?_
  let m : ℕ := k + 3
  let N : ℕ := 2 ^ m
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, idArith n / (n : ℂ) = (N : ℂ) := by
    rw [Nat.floor_natCast]
    have hterm : ∀ n ∈ Finset.Icc 1 N, idArith n / (n : ℂ) = 1 := by
      intro n hn
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
      rw [idArith_apply, div_self hn0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp
  have hbound : (k : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, idArith n / (n : ℂ)‖ /
      Real.log (2 + (N : ℝ)) := by
    rw [hsum, Complex.norm_natCast, ← logWeight_def N, le_div_iff₀ (logWeight_pos N)]
    have hlog : logWeight N ≤ ((k + 5 : ℕ) : ℝ) := by
      have h1 := logWeight_two_pow_le m
      have hm : (m : ℝ) + 2 = ((k + 5 : ℕ) : ℝ) := by
        dsimp [m]
        push_cast
        ring
      linarith
    have hk_le : ((k + 5 : ℕ) : ℝ) ≤ 2 * ((k + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpow : 2 * ((k : ℝ) * ((k + 3 : ℕ) : ℝ)) ≤ (N : ℝ) := by
      have h2 := mul_add_three_le_two_pow k
      have hN_eq : (N : ℝ) = (2 : ℝ) ^ (k + 2) * 2 := by
        dsimp [N, m]
        push_cast
        rw [pow_succ]
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k, logWeight_nonneg N]
  exact (ENNReal.ofReal_le_ofReal hbound).trans (partialSum_le_avgENorm idArith hx1)

/-- Disproof of Remark 2.2 for $f(n) = n^\alpha$ ($\alpha = 1 > 0$): `idArith` does not lie in
`HybridSpaceU`. -/
theorem hybridENorm_idArith_eq_top : hybridENorm idArith = ⊤ := by
  rw [hybridENorm_def, avgENorm_idArith_eq_top, add_top]

/-- Disproof of Remark 2.2 for $f(n) = n^\alpha$ ($\alpha = 1 > 0$): no element of `HybridSpaceU`
has underlying arithmetic function `idArith`. -/
theorem not_mem_hybridSpaceU_idArith :
    ¬ ∃ u : HybridSpaceU, (u : ArithmeticFunction ℂ) = idArith := by
  rintro ⟨u, hu⟩
  have hlt := u.hybridENorm_lt_top
  rw [hu, hybridENorm_idArith_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

private lemma half_succ_le_sum_totient_div (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) + 1) / 2 ≤ ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / (d : ℝ) := by
  have hsum_id : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ n ∈ Finset.Icc 1 N, n = N * (N + 1) := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), mul_add, ih]
        ring
    have hcast : (2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    linarith
  have htot :
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (Nat.totient d : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact_mod_cast (Nat.sum_totient n).symm
  have hswap :
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (Nat.totient d : ℝ) =
        ∑ d ∈ Finset.Icc 1 N,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ∣ n), (Nat.totient d : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
    have hsub : n.divisors ⊆ Finset.Icc 1 N := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hd),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd.1).trans (Finset.mem_Icc.mp hn).2⟩
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro d hd
      have hndvd : ¬ d ∣ n := fun hdvd ↦
        (Finset.mem_sdiff.mp hd).2 (Nat.mem_divisors.mpr ⟨hdvd, hn0⟩)
      exact ite_eq_right hndvd
    · intro d hd
      exact (ite_eq_left (Nat.mem_divisors.mp hd).1).symm
  have hcard : ∀ d ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hd1)
    have hsub : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) ⊆
        (Finset.Icc 1 (N / d)).image (fun m ↦ d * m) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨m, rfl⟩
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        simp only [not_le, Nat.lt_one_iff] at hm0
        subst hm0
        simp at hn
      · exact (Nat.le_div_iff_mul_le (Nat.succ_le_iff.mp hd1)).mpr (by linarith [hn.1.2])
    have hcard_le : ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d :=
      (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    exact (Nat.cast_le.mpr hcard_le).trans hdiv_le
  have hupper :
      ∑ d ∈ Finset.Icc 1 N,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ∣ n), (Nat.totient d : ℝ) ≤
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / (d : ℝ) := by
    calc
      ∑ d ∈ Finset.Icc 1 N,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ∣ n), (Nat.totient d : ℝ)
        = ∑ d ∈ Finset.Icc 1 N,
            (((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card : ℝ) * (Nat.totient d : ℝ) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) * (Nat.totient d : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          exact mul_le_mul_of_nonneg_right (hcard d hd) (Nat.cast_nonneg _)
      _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hmul : (N : ℝ) * (((N : ℝ) + 1) / 2) ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℝ) / (d : ℝ) := by
    linarith [hsum_id, htot, hswap, hupper]
  exact le_of_mul_le_mul_left hmul hN_pos

/-- Disproof of Remark 2.2 for Euler's totient function $\varphi$: the logarithmic-average
seminorm of `totientArith` is infinite. -/
theorem avgENorm_totientArith_eq_top : avgENorm totientArith = ⊤ := by
  refine eq_top_of_forall_nat_le fun k ↦ ?_
  let m : ℕ := 2 * k + 4
  let N : ℕ := 2 ^ m
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hsum :
      ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, totientArith n / (n : ℂ)‖ =
        ∑ n ∈ Finset.Icc 1 N, (Nat.totient n : ℝ) / (n : ℝ) := by
    rw [Nat.floor_natCast]
    have hcast :
        ∑ n ∈ Finset.Icc 1 N, totientArith n / (n : ℂ) =
          ((∑ n ∈ Finset.Icc 1 N, (Nat.totient n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [totientArith_apply]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hbound : (k : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, totientArith n / (n : ℂ)‖ /
      Real.log (2 + (N : ℝ)) := by
    rw [hsum, ← logWeight_def N, le_div_iff₀ (logWeight_pos N)]
    have hlog : logWeight N ≤ ((2 * k + 6 : ℕ) : ℝ) := by
      have h1 := logWeight_two_pow_le m
      have hm : (m : ℝ) + 2 = ((2 * k + 6 : ℕ) : ℝ) := by
        dsimp [m]
        push_cast
        ring
      linarith
    have hk_le : ((2 * k + 6 : ℕ) : ℝ) ≤ 2 * ((2 * k + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2k : 2 * ((2 * k : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) ≤ (N : ℝ) / 2 := by
      have h2 := mul_add_three_le_two_pow (2 * k)
      have hN_eq : (N : ℝ) = (2 : ℝ) ^ (2 * k + 2) * 4 := by
        dsimp [N, m]
        push_cast
        have h4 : 2 * k + 4 = (2 * k + 2) + 2 := by omega
        rw [h4, pow_add]
        norm_num
      push_cast at h2 ⊢
      linarith
    have htot := half_succ_le_sum_totient_div N hN1
    nlinarith [Nat.cast_nonneg (α := ℝ) k, logWeight_nonneg N]
  exact (ENNReal.ofReal_le_ofReal hbound).trans (partialSum_le_avgENorm totientArith hx1)

/-- Disproof of Remark 2.2 for Euler's totient function $\varphi$: `totientArith` does not lie in
`HybridSpaceU`. -/
theorem hybridENorm_totientArith_eq_top : hybridENorm totientArith = ⊤ := by
  rw [hybridENorm_def, avgENorm_totientArith_eq_top, add_top]

/-- Disproof of Remark 2.2 for Euler's totient function $\varphi$: no element of `HybridSpaceU`
has underlying arithmetic function `totientArith`. -/
theorem not_mem_hybridSpaceU_totientArith :
    ¬ ∃ u : HybridSpaceU, (u : ArithmeticFunction ℂ) = totientArith := by
  rintro ⟨u, hu⟩
  have hlt := u.hybridENorm_lt_top
  rw [hu, hybridENorm_totientArith_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

/-- The divisor-counting function $n \mapsto \tau(n) = \sigma_0(n)$ viewed as a complex arithmetic
function. -/
@[expose] def divisorCountArith : ArithmeticFunction ℂ where
  toFun n := (ArithmeticFunction.sigma 0 n : ℂ)
  map_zero' := by simp

@[simp]
theorem divisorCountArith_apply (n : ℕ) :
    divisorCountArith n = (ArithmeticFunction.sigma 0 n : ℂ) :=
  rfl

private lemma pairwiseDisjoint_dyadicBlocks (S : Finset ℕ) :
    Set.PairwiseDisjoint (S : Set ℕ) (fun j ↦ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a hai haj
  rw [Finset.mem_Icc] at hai haj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    have hpos : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
    omega
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega

private lemma dyadic_block_div_lower {f : ℕ → ℝ} (j : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1), c ≤ f n) :
    c / 2 ≤ ∑ n ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) : Finset ℕ), f n / (n : ℝ) := by
  have hcard : (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
    rw [Nat.card_Icc]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hterm : ∀ n ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1),
      c / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ f n / (n : ℝ) := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos j) hn_icc.1)
    have hn_le : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hn_icc.2.trans (Nat.sub_le _ 1)
    calc
      c / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ f n / ((2 ^ (j + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (hf n hn) (by positivity)
      _ ≤ f n / (n : ℝ) :=
        div_le_div_of_nonneg_left (hc.trans (hf n hn)) hn_pos hn_le
  calc
    c / 2 = ((2 ^ j : ℕ) : ℝ) * (c / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
      push_cast; rw [pow_succ]; field_simp
    _ = ∑ _n ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1), c / ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1), f n / (n : ℝ) :=
      Finset.sum_le_sum hterm

private lemma dyadic_block_subset_Icc {j M : ℕ} (hj : j + 1 ≤ M) :
    Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) ⊆ Finset.Icc 1 (2 ^ M) := by
  intro a ha
  rw [Finset.mem_Icc] at ha ⊢
  have hpow : 2 ^ (j + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hj
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

private lemma half_mul_le_harmonic_two_pow (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ a ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (a : ℝ) := by
  let B : ℕ → Finset ℕ := fun j ↦ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)
  have hsub : (Finset.range m).biUnion B ⊆ Finset.Icc 1 (2 ^ m) := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, hj, haj⟩
    exact dyadic_block_subset_Icc (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) haj
  have h1 : (m : ℝ) / 2 = ∑ _j ∈ Finset.range m, ((1 : ℝ) / 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_one_div]
  have h2 : ∑ _j ∈ Finset.range m, ((1 : ℝ) / 2) ≤
      ∑ j ∈ Finset.range m, ∑ a ∈ B j, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ dyadic_block_div_lower j zero_le_one (fun _ _ ↦ le_rfl)
  have h3 : ∑ j ∈ Finset.range m, ∑ a ∈ B j, (1 : ℝ) / (a : ℝ) =
      ∑ a ∈ (Finset.range m).biUnion B, (1 : ℝ) / (a : ℝ) :=
    (Finset.sum_biUnion (pairwiseDisjoint_dyadicBlocks (Finset.range m))).symm
  have h4 : ∑ a ∈ (Finset.range m).biUnion B, (1 : ℝ) / (a : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 (2 ^ m) : Finset ℕ), (1 : ℝ) / (a : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  exact h1.trans_le (h2.trans (h3.trans_le h4))

private lemma sq_harmonic_le_sum_sigma_zero_div (M : ℕ) :
    (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 (M ^ 2), (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) := by
  have hsq :
      (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 =
        ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    push_cast; ring
  have hmaps : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, p.1 * p.2 ∈ Finset.Icc 1 (M ^ 2) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨Nat.mul_pos hp.1.1 hp.2.1, (Nat.mul_le_mul hp.1.2 hp.2.2).trans_eq (sq M).symm⟩
  rw [hsq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1
  have hconst :
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 = n),
          (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
        (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 = n)).card : ℝ) /
          (n : ℝ) := by
    have hterm :
        ∀ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 = n),
          (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) = (1 : ℝ) / (n : ℝ) :=
      fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard :
      ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 = n)).card ≤
        ArithmeticFunction.sigma 0 n := by
    rw [ArithmeticFunction.sigma_zero_apply]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hn0⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hp hq
      have hp1 : 0 < p.1 := Nat.succ_le_iff.mp hp.1.1.1
      exact Prod.ext hpq (Nat.mul_left_cancel hp1 (hp.2.trans (hq.2.symm.trans (by rw [hpq]))))
  rw [hconst]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg n)

/-- Disproof of Remark 2.2 for the divisor-counting function $\tau(n) = \sigma_0(n)$: the
logarithmic-average seminorm of `divisorCountArith` is infinite. -/
theorem avgENorm_divisorCountArith_eq_top : avgENorm divisorCountArith = ⊤ := by
  refine eq_top_of_forall_nat_le fun k ↦ ?_
  let m : ℕ := 8 * k + 8
  let M : ℕ := 2 ^ m
  let N : ℕ := 2 ^ (2 * m)
  have hN_eq : N = M ^ 2 := by dsimp [N, M]; rw [← pow_mul, mul_comm m 2]
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
  have hsum :
      ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, divisorCountArith n / (n : ℂ)‖ =
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) := by
    rw [Nat.floor_natCast]
    have hcast :
        ∑ n ∈ Finset.Icc 1 N, divisorCountArith n / (n : ℂ) =
          ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun n _ ↦ by simp [divisorCountArith_apply]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hharm : ((m : ℝ) / 2) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) := by
    have h2 : ((m : ℝ) / 2) ^ 2 ≤ (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 := by
      dsimp [M]; exact pow_le_pow_left₀ (by positivity) (half_mul_le_harmonic_two_pow m) 2
    rw [hN_eq]
    exact h2.trans (sq_harmonic_le_sum_sigma_zero_div M)
  have hbound : (k : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, divisorCountArith n / (n : ℂ)‖ /
      Real.log (2 + (N : ℝ)) := by
    rw [hsum, ← logWeight_def N, le_div_iff₀ (logWeight_pos N)]
    have hlog : logWeight N ≤ (16 * (k : ℝ) + 18 : ℝ) := by
      have h1 := logWeight_two_pow_le (2 * m)
      have hm : ((2 * m : ℕ) : ℝ) + 2 = (16 * (k : ℝ) + 18 : ℝ) := by
        dsimp [m]; push_cast; ring
      linarith
    have hquad_nat : k * (16 * k + 18) ≤ (4 * k + 4) * (4 * k + 4) := by
      have hid : (4 * k + 4) * (4 * k + 4) = k * (16 * k + 18) + (14 * k + 16) := by ring
      omega
    have hquad : (k : ℝ) * (16 * (k : ℝ) + 18 : ℝ) ≤ ((m : ℝ) / 2) ^ 2 := by
      have hcast : (k : ℝ) * (16 * (k : ℝ) + 18 : ℝ) ≤
          ((4 * k + 4 : ℕ) : ℝ) * ((4 * k + 4 : ℕ) : ℝ) := by
        exact_mod_cast hquad_nat
      have hm2 : ((m : ℝ) / 2) ^ 2 = ((4 * k + 4 : ℕ) : ℝ) * ((4 * k + 4 : ℕ) : ℝ) := by
        dsimp [m]; push_cast; ring
      linarith
    calc
      (k : ℝ) * logWeight N ≤ (k : ℝ) * (16 * (k : ℝ) + 18 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ ((m : ℝ) / 2) ^ 2 := hquad
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) := hharm
  exact (ENNReal.ofReal_le_ofReal hbound).trans (partialSum_le_avgENorm divisorCountArith hx1)

/-- Disproof of Remark 2.2 for the divisor-counting function $\tau(n) = \sigma_0(n)$:
`divisorCountArith` does not lie in `HybridSpaceU`. -/
theorem hybridENorm_divisorCountArith_eq_top : hybridENorm divisorCountArith = ⊤ := by
  rw [hybridENorm_def, avgENorm_divisorCountArith_eq_top, add_top]

/-- Disproof of Remark 2.2 for $\tau(n) = \sigma_0(n)$: no element of `HybridSpaceU` has
underlying arithmetic function `divisorCountArith`. -/
theorem not_mem_hybridSpaceU_divisorCountArith :
    ¬ ∃ u : HybridSpaceU, (u : ArithmeticFunction ℂ) = divisorCountArith := by
  rintro ⟨u, hu⟩
  have hlt := u.hybridENorm_lt_top
  rw [hu, hybridENorm_divisorCountArith_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

/-- The natural logarithm $n \mapsto \log n$ viewed as a complex arithmetic function (with
$\log 0 = 0$). -/
@[expose] noncomputable def logArith : ArithmeticFunction ℂ where
  toFun n := (ArithmeticFunction.log n : ℂ)
  map_zero' := by simp

@[simp]
theorem logArith_apply (n : ℕ) : logArith n = (ArithmeticFunction.log n : ℂ) :=
  rfl

/-- Disproof of Remark 2.2 for the natural logarithm $f(n) = \log n$: the logarithmic-average
seminorm of `logArith` is infinite. -/
theorem avgENorm_logArith_eq_top : avgENorm logArith = ⊤ := by
  refine eq_top_of_forall_nat_le fun k ↦ ?_
  let m : ℕ := 4 * k + 8
  let N : ℕ := 2 ^ (m + 1)
  let B : ℕ → Finset ℕ := fun j ↦ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
  have hlog_nonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ArithmeticFunction.log n := fun n hn ↦ by
    rw [ArithmeticFunction.log_apply]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1)
  have hsum_eq :
      ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, logArith n / (n : ℂ)‖ =
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.log n / (n : ℝ) := by
    rw [Nat.floor_natCast]
    have hcast :
        ∑ n ∈ Finset.Icc 1 N, logArith n / (n : ℂ) =
          ((∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.log n / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun n _ ↦ by simp [logArith_apply]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun n hn ↦ div_nonneg (hlog_nonneg n hn) (Nat.cast_nonneg n))]
  have hsub : (Finset.Icc 1 m).biUnion B ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨j, hj, hnj⟩
    exact dyadic_block_subset_Icc (Nat.succ_le_succ (Finset.mem_Icc.mp hj).2) hnj
  have hsum_j : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ j ∈ Finset.Icc 1 m, j = m * (m + 1) := by
      induction m with
      | zero => simp
      | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 d), mul_add, ih]; ring
    have hcast : (2 : ℝ) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    linarith
  have hblock : ∀ j ∈ Finset.Icc 1 m,
      (j : ℝ) * (Real.log 2 / 2) ≤ ∑ n ∈ B j, ArithmeticFunction.log n / (n : ℝ) := by
    intro j _
    rw [mul_div_assoc']
    refine dyadic_block_div_lower j (mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num)))
      fun n hn ↦ ?_
    rw [ArithmeticFunction.log_apply]
    calc
      (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
      _ = Real.log ((2 ^ j : ℕ) : ℝ) := by norm_cast
      _ ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  have h1 : ((m : ℝ) * ((m : ℝ) + 1) / 2) * (Real.log 2 / 2) =
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (Real.log 2 / 2) := by
    rw [← Finset.sum_mul, hsum_j]
  have h2 : ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (Real.log 2 / 2) ≤
      ∑ j ∈ Finset.Icc 1 m, ∑ n ∈ B j, ArithmeticFunction.log n / (n : ℝ) :=
    Finset.sum_le_sum hblock
  have h3 : ∑ j ∈ Finset.Icc 1 m, ∑ n ∈ B j, ArithmeticFunction.log n / (n : ℝ) =
      ∑ n ∈ (Finset.Icc 1 m).biUnion B, ArithmeticFunction.log n / (n : ℝ) :=
    (Finset.sum_biUnion (pairwiseDisjoint_dyadicBlocks (Finset.Icc 1 m))).symm
  have h4 : ∑ n ∈ (Finset.Icc 1 m).biUnion B, ArithmeticFunction.log n / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.log n / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn _ ↦ div_nonneg (hlog_nonneg n hn) (Nat.cast_nonneg n))
  have hdyadic :
      ((m : ℝ) * ((m : ℝ) + 1) / 2) * (Real.log 2 / 2) ≤
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.log n / (n : ℝ) :=
    h1.trans_le (h2.trans (h3.trans_le h4))
  have hlogN : logWeight N ≤ ((m + 3 : ℕ) : ℝ) * Real.log 2 := by
    rw [logWeight_def]
    have hpow : 2 + ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      exact_mod_cast two_add_pow_le_pow_add_two (by norm_num) (m + 1)
    calc
      Real.log (2 + (N : ℝ)) ≤ Real.log ((2 : ℝ) ^ (m + 3)) :=
        Real.log_le_log (by positivity) hpow
      _ = ((m + 3 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hbound : (k : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, logArith n / (n : ℂ)‖ /
      Real.log (2 + (N : ℝ)) := by
    rw [hsum_eq, ← logWeight_def N, le_div_iff₀ (logWeight_pos N)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hquad_nat : 4 * (k * (m + 3)) ≤ m * (m + 1) := by
      have hid : m * (m + 1) = 4 * (k * (m + 3)) + (24 * k + 72) := by dsimp [m]; ring
      omega
    have hquad : (k : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) / 4 := by
      have hcast : (4 : ℝ) * ((k : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hquad_nat
      linarith
    calc
      (k : ℝ) * logWeight N
        ≤ (k : ℝ) * (((m + 3 : ℕ) : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _)
      _ = ((k : ℝ) * ((m + 3 : ℕ) : ℝ)) * Real.log 2 := by ring
      _ ≤ ((m : ℝ) * ((m : ℝ) + 1) / 4) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hquad hlog2_pos.le
      _ = ((m : ℝ) * ((m : ℝ) + 1) / 2) * (Real.log 2 / 2) := by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.log n / (n : ℝ) := hdyadic
  exact (ENNReal.ofReal_le_ofReal hbound).trans (partialSum_le_avgENorm logArith hx1)

/-- Disproof of Remark 2.2 for the natural logarithm $f(n) = \log n$: `logArith` does not lie in
`HybridSpaceU`. -/
theorem hybridENorm_logArith_eq_top : hybridENorm logArith = ⊤ := by
  rw [hybridENorm_def, avgENorm_logArith_eq_top, add_top]

/-- Disproof of Remark 2.2 for $f(n) = \log n$: no element of `HybridSpaceU` has underlying
arithmetic function `logArith`. -/
theorem not_mem_hybridSpaceU_logArith :
    ¬ ∃ u : HybridSpaceU, (u : ArithmeticFunction ℂ) = logArith := by
  rintro ⟨u, hu⟩
  have hlt := u.hybridENorm_lt_top
  rw [hu, hybridENorm_logArith_eq_top] at hlt
  exact lt_irrefl ⊤ hlt

end Papers.arxiv_2510_00008

end
