module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Papers.arxiv_2509_23069.FITMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uncountably Many Cutoff Windows for FIT Markov Chains

This module formalizes the family of fruit-inosculated-tree (FIT) Markov chains exhibiting
nontrivial asymptotic total-variation profiles across an uncountable continuum of polynomial window
scales $n^\alpha$ ($\alpha \in (0, 1)$). At time $\lfloor n + c n^\alpha \rfloor$, the worst-case
total-variation distance converges to $1$ for $c \le 0$ and to $1 - \alpha$ for $c > 0$.

## Main declarations

* `uncountableBranchCount`, `uncountableLengths`, `uncountableWeights`, `uncountableEps`,
  `uncountableWindowTvDist`: parameters $k^{(n)} = \lfloor \ln \ln n \rfloor$,
  $\ell_0^{(n)} = n$, $\ell_i^{(n)} = \lfloor n^{i/(k^{(n)}+1)} \rfloor$,
  $\rho_i^{(n)} = 1 / k^{(n)}$, $\varepsilon_n = 2^{-n}$, and associated worst-case total-variation
  distance $\mathrm{d}^{(n)}$.
* `uncountableBranchCount_eight`, `not_isFITParams_uncountable_eight`,
  `uncountableBranchCount_sixteen`, `not_isFITParams_uncountable_sixteen`,
  `uncountableBranchCount_1618`, `not_isFITParams_uncountable_1618`,
  `not_forall_ge_eight_isFITParams_uncountable`: boundary counterexamples showing that
  $k^{(n)} < 2$ for $8 \le n \le 1618$, refuting membership in $\mathcal{P}$ below $1619$.
* `two_le_uncountableBranchCount`, `isFITParams_uncountable`: sharp parameter validity
  $(k^{(n)}, \ell^{(n)}, \rho^{(n)}) \in \mathcal{P}$ for all $n \ge 1619$.
* `tendsto_uncountableWindowTvDist`: for every $\alpha \in (0, 1)$ and $c \in \mathbb{R}$,
  $\mathrm{d}^{(n)}(\lfloor n + c n^\alpha \rfloor)$ converges to $1$ if $c \le 0$ and to
  $1 - \alpha$ if $c > 0$.
* `tendsto_uncountableWindowTvDist_half_one`, `tendsto_uncountableWindowTvDist_half_neg_one`:
  concrete non-vacuity specializations at $\alpha = 1/2$ with $c = 1$ (limit $1/2$) and $c = -1$
  (limit $1$).

## Source correspondence

`main.tex`:
* Section 4.1 (`main.tex:810-813`): `uncountableBranchCount`, `uncountableLengths`,
  `uncountableWeights`, `uncountableEps`, `uncountableWindowTvDist`,
  `uncountableBranchCount_eight`, `not_isFITParams_uncountable_eight`,
  `uncountableBranchCount_sixteen`, `not_isFITParams_uncountable_sixteen`,
  `uncountableBranchCount_1618`, `not_isFITParams_uncountable_1618`,
  `not_forall_ge_eight_isFITParams_uncountable`, `two_le_uncountableBranchCount`,
  `isFITParams_uncountable`.
* Proposition 4.1 (`main.tex:814-827`): `tendsto_uncountableWindowTvDist`,
  `tendsto_uncountableWindowTvDist_half_one`, `tendsto_uncountableWindowTvDist_half_neg_one`.

## Formalization notes

* Section 4.1 (`main.tex:812, 815`) indexes the FIT family by $n \ge 8$. However,
  $k^{(8)} = \lfloor \ln \ln 8 \rfloor = 0$ (`uncountableBranchCount_eight`),
  $k^{(16)} = \lfloor \ln \ln 16 \rfloor = 1$ (`uncountableBranchCount_sixteen`), and more
  generally $k^{(n)} \le 1$ for all $n \le 1618$ (`uncountableBranchCount_1618`), whereas the
  parameter class $\mathcal{P}$ (`IsFITParams`, `main.tex:399-401`) requires $k \ge 2$ (and
  $\rho_i = 1/k$ degenerates at $k = 0$). Since $e^{e^2} \approx 1618.178$, the exact threshold for
  $(k^{(n)}, \ell^{(n)}, \rho^{(n)}) \in \mathcal{P}$ is $n \ge 1619$ (`isFITParams_uncountable`),
  leaving the $n \to \infty$ limit in Proposition 4.1 unchanged (`tendsto_uncountableWindowTvDist`).
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set
open scoped BigOperators Topology

/-! ### 1. Parameter definitions for the uncountable-windows FIT family -/

section Definitions

/-- Branch count $k^{(n)} = \lfloor \ln \ln n \rfloor$ of the polynomial-scale FIT chain at index
$n$. -/
noncomputable def uncountableBranchCount (n : ℕ) : ℕ :=
  ⌊Real.log (Real.log (n : ℝ))⌋₊

lemma uncountableBranchCount_def (n : ℕ) :
    uncountableBranchCount n = ⌊Real.log (Real.log (n : ℝ))⌋₊ := rfl

/-- Trunk and branch lengths $\ell^{(n)}$ of the polynomial-scale FIT chain:
$\ell_0^{(n)} = n$ and $\ell_{i+1}^{(n)} = \lfloor n^{(i+1)/(k^{(n)}+1)} \rfloor$ for
$0 \le i < k^{(n)}$. -/
noncomputable def uncountableLengths (n : ℕ) : Fin (uncountableBranchCount n + 1) → ℕ :=
  Fin.cases n fun i ↦
    ⌊(n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((uncountableBranchCount n : ℝ) + 1))⌋₊

lemma uncountableLengths_def (n : ℕ) :
    uncountableLengths n = Fin.cases n fun i ↦
      ⌊(n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((uncountableBranchCount n : ℝ) + 1))⌋₊ := rfl

@[simp, grind =]
lemma uncountableLengths_zero (n : ℕ) : uncountableLengths n 0 = n := rfl

@[simp, grind =]
lemma uncountableLengths_succ (n : ℕ) (i : Fin (uncountableBranchCount n)) :
    uncountableLengths n i.succ =
      ⌊(n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((uncountableBranchCount n : ℝ) + 1))⌋₊ := rfl

/-- Uniform branch weights $\rho_i^{(n)} = 1 / k^{(n)}$ of the polynomial-scale FIT chain. -/
noncomputable def uncountableWeights (n : ℕ) : Fin (uncountableBranchCount n) → ℝ :=
  fun _ ↦ 1 / (uncountableBranchCount n : ℝ)

lemma uncountableWeights_def (n : ℕ) :
    uncountableWeights n = fun _ ↦ 1 / (uncountableBranchCount n : ℝ) := rfl

@[simp, grind =]
lemma uncountableWeights_apply (n : ℕ) (i : Fin (uncountableBranchCount n)) :
    uncountableWeights n i = 1 / (uncountableBranchCount n : ℝ) := rfl

/-- Perturbation parameter $\varepsilon_n = 2^{-n}$ of the polynomial-scale FIT chain. -/
noncomputable def uncountableEps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma uncountableEps_def (n : ℕ) : uncountableEps n = (1 / 2 : ℝ) ^ n := rfl

/-- Worst-case total-variation distance $\mathrm{d}^{(n)}(t)$ of the polynomial-scale FIT Markov
chain at index $n$ and discrete step $t$. -/
noncomputable def uncountableWindowTvDist (n : ℕ) : ℕ → ℝ :=
  fitMaxTvDist (uncountableBranchCount n) (uncountableLengths n) (uncountableWeights n)
    (uncountableEps n)

lemma uncountableWindowTvDist_def (n : ℕ) :
    uncountableWindowTvDist n =
      fitMaxTvDist (uncountableBranchCount n) (uncountableLengths n) (uncountableWeights n)
        (uncountableEps n) := rfl

end Definitions

/-! ### 2. Small-index counterexamples and sharp threshold $n \ge 1619$ -/

section ParameterValidity

private lemma exp_exp_two_gt_1618 : (1618 : ℝ) < Real.exp (Real.exp 2) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (7.38905 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.exp_one_pow]
    nlinarith
  set u : ℝ := 7.38905 / 16
  have hu_pos : 0 ≤ u := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu_pos 7
  have hu_lb : (1.58695 : ℝ) ≤ Real.exp u := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, u] at hsum
    norm_num at hsum ⊢
    linarith
  have hpow : (1618 : ℝ) < (1.58695 : ℝ) ^ 16 := by norm_num
  have hexp16 : (Real.exp u) ^ 16 = Real.exp 7.38905 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    norm_num
  calc (1618 : ℝ) < (1.58695 : ℝ) ^ 16 := hpow
    _ ≤ (Real.exp u) ^ 16 := pow_le_pow_left₀ (by norm_num) hu_lb 16
    _ = Real.exp 7.38905 := hexp16
    _ < Real.exp (Real.exp 2) := Real.exp_lt_exp.mpr he2

private lemma exp_exp_two_lt_1619 : Real.exp (Real.exp 2) < (1619 : ℝ) := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < (7.38912 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.exp_one_pow]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  set u : ℝ := 7.38912 / 16
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; norm_num
  have hbd := Real.exp_bound' hu0 hu1 (n := 5) (by decide)
  have hu_ub : Real.exp u ≤ (1.587 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, u] at hbd
    norm_num at hbd ⊢
    linarith
  have hexp16 : (Real.exp u) ^ 16 = Real.exp 7.38912 := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    norm_num
  calc Real.exp (Real.exp 2) < Real.exp 7.38912 := Real.exp_lt_exp.mpr he2
    _ = (Real.exp u) ^ 16 := hexp16.symm
    _ ≤ (1.587 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos u).le hu_ub 16
    _ < (1619 : ℝ) := by norm_num

/-- At $n = 8$, the branch count $\lfloor \ln \ln 8 \rfloor$ equals $0$. -/
theorem uncountableBranchCount_eight : uncountableBranchCount 8 = 0 := by
  rw [uncountableBranchCount_def, Nat.floor_eq_zero]
  have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hlog8_lt : Real.log (8 : ℝ) < Real.exp 1 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.exp_one_gt_d9]
  exact (Real.log_lt_iff_lt_exp hlog8_pos).mpr hlog8_lt

/-- At $n = 8$, the polynomial-scale parameters fail `IsFITParams` because $k^{(8)} = 0 < 2$. -/
theorem not_isFITParams_uncountable_eight :
    ¬ IsFITParams (uncountableBranchCount 8) (uncountableLengths 8) (uncountableWeights 8) := by
  intro h
  have hk := h.1
  rw [uncountableBranchCount_eight] at hk
  omega

/-- At $n = 16$, the branch count $\lfloor \ln \ln 16 \rfloor$ equals $1$. -/
theorem uncountableBranchCount_sixteen : uncountableBranchCount 16 = 1 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog16_gt : Real.exp 1 < Real.log (16 : ℝ) := by
    rw [h16, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hlog16_pos : 0 < Real.log (16 : ℝ) := (Real.exp_pos 1).trans hlog16_gt
  have he2 : 4 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_two]
  have hlog16_lt : Real.log (16 : ℝ) < Real.exp 2 := by
    rw [h16, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, he2]
  have h1 : (1 : ℝ) < Real.log (Real.log (16 : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlog16_pos).mpr hlog16_gt
  have h2 : Real.log (Real.log (16 : ℝ)) < 2 :=
    (Real.log_lt_iff_lt_exp hlog16_pos).mpr hlog16_lt
  rw [uncountableBranchCount_def, Nat.cast_ofNat, Nat.floor_eq_iff (by linarith)]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- At $n = 16$, the polynomial-scale parameters fail `IsFITParams` because $k^{(16)} = 1 < 2$. -/
theorem not_isFITParams_uncountable_sixteen :
    ¬ IsFITParams (uncountableBranchCount 16) (uncountableLengths 16) (uncountableWeights 16) := by
  intro h
  have hk := h.1
  rw [uncountableBranchCount_sixteen] at hk
  omega

/-- Even at $n = 1618 = \lfloor e^{e^2} \rfloor$, the branch count $\lfloor \ln \ln 1618 \rfloor$
equals $1$. -/
theorem uncountableBranchCount_1618 : uncountableBranchCount 1618 = 1 := by
  have hmono : Real.log (16 : ℝ) ≤ Real.log (1618 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h16 : Real.exp 1 < Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hgt : Real.exp 1 < Real.log (1618 : ℝ) := h16.trans_le hmono
  have hpos : 0 < Real.log (1618 : ℝ) := (Real.exp_pos 1).trans hgt
  have hlt : Real.log (1618 : ℝ) < Real.exp 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_exp_two_gt_1618
  have h1 : (1 : ℝ) < Real.log (Real.log (1618 : ℝ)) :=
    (Real.lt_log_iff_exp_lt hpos).mpr hgt
  have h2 : Real.log (Real.log (1618 : ℝ)) < 2 :=
    (Real.log_lt_iff_lt_exp hpos).mpr hlt
  rw [uncountableBranchCount_def, Nat.cast_ofNat, Nat.floor_eq_iff (by linarith)]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- At $n = 1618$, the polynomial-scale parameters still fail `IsFITParams` because
$k^{(1618)} = 1 < 2$. -/
theorem not_isFITParams_uncountable_1618 :
    ¬ IsFITParams (uncountableBranchCount 1618) (uncountableLengths 1618)
        (uncountableWeights 1618) := by
  intro h
  have hk := h.1
  rw [uncountableBranchCount_1618] at hk
  omega

/-- Not every index $n \ge 8$ yields a valid strict FIT parameter tuple in $\mathcal{P}$. -/
theorem not_forall_ge_eight_isFITParams_uncountable :
    ¬ ∀ n ≥ 8,
        IsFITParams (uncountableBranchCount n) (uncountableLengths n) (uncountableWeights n) :=
  fun h ↦ not_isFITParams_uncountable_eight (h 8 le_rfl)

private lemma mul_log_two_lt_exp_nat {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 1) * Real.log 2 < Real.exp (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      have he2 : 4 < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_gt_two]
      rw [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9, he2]
  | succ k hk ih =>
      have hexp1 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hexp_pos : 0 < Real.exp (k : ℝ) := Real.exp_pos (k : ℝ)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      rw [Nat.cast_succ, Real.exp_add]
      nlinarith

/-- For every $n \ge 1619 = \lceil e^{e^2} \rceil$, the branch count $k^{(n)}$ satisfies
$2 \le k^{(n)}$. -/
theorem two_le_uncountableBranchCount {n : ℕ} (hn : 1619 ≤ n) :
    2 ≤ uncountableBranchCount n := by
  have hnR : (1619 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp_lt : Real.exp (Real.exp 2) < (n : ℝ) := exp_exp_two_lt_1619.trans_le hnR
  have hlog_gt : Real.exp 2 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := (Real.exp_pos 2).trans hlog_gt
  have hll_gt : (2 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlog_pos).mpr hlog_gt
  rw [uncountableBranchCount_def]
  exact Nat.le_floor hll_gt.le

/-- For every $n \ge 1619$, the polynomial-scale parameters
$(k^{(n)}, \ell^{(n)}, \rho^{(n)})$ form a valid strict FIT tuple in $\mathcal{P}$. -/
theorem isFITParams_uncountable {n : ℕ} (hn : 1619 ≤ n) :
    IsFITParams (uncountableBranchCount n) (uncountableLengths n) (uncountableWeights n) := by
  set k := uncountableBranchCount n
  have hk2 : 2 ≤ k := two_le_uncountableBranchCount hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hk_pos_R : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hll_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    have hexp_lt : Real.exp (Real.exp 2) < (n : ℝ) :=
      exp_exp_two_lt_1619.trans_le (Nat.cast_le.mpr hn)
    have hlog_gt : Real.exp 2 < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
    exact le_of_lt ((by positivity : (0 : ℝ) < 2).trans
      ((Real.lt_log_iff_exp_lt hlog_pos).mpr hlog_gt))
  have hk_le_ll : (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) := Nat.floor_le hll_nonneg
  have hexp_le_log : Real.exp (k : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hlog_pos).mp hk_le_ll
  set r : ℝ := (n : ℝ) ^ (1 / ((k : ℝ) + 1))
  have hr_gt_two : 2 < r := by
    have hlt_log : Real.log 2 < Real.log (n : ℝ) * (1 / ((k : ℝ) + 1)) := by
      rw [mul_one_div, lt_div_iff₀ hk_pos_R, mul_comm]
      exact (mul_log_two_lt_exp_nat hk2).trans_le hexp_le_log
    have hr_eq : r = Real.exp (Real.log (n : ℝ) * (1 / ((k : ℝ) + 1))) :=
      Real.rpow_def_of_pos hn_pos _
    rw [hr_eq, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr hlt_log
  have hr_pow (m : ℕ) :
      (n : ℝ) ^ ((m : ℝ) / ((k : ℝ) + 1)) = r ^ m := by
    rw [show (m : ℝ) / ((k : ℝ) + 1) = (1 / ((k : ℝ) + 1)) * (m : ℝ) by ring,
      Real.rpow_mul hn_pos.le, Real.rpow_natCast]
  rw [isFITParams_iff]
  refine ⟨hk2, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.cases hn1 fun i ↦ ?_
    rw [uncountableLengths_succ, show ((i : ℕ) + 1 : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) by push_cast; rfl,
      hr_pow ((i : ℕ) + 1)]
    have hpow_ge : r ≤ r ^ ((i : ℕ) + 1) :=
      le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
    exact Nat.le_floor (by push_cast; linarith)
  · intro i
    rw [uncountableLengths_succ, uncountableLengths_zero]
    have hexp_le1 : (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one hk_pos_R]
      exact_mod_cast (Nat.succ_le_of_lt i.2).trans (Nat.le_succ k)
    have hrpow_le : (n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le1
    exact Nat.floor_le_of_le hrpow_le
  · intro i j hij
    dsimp only
    rw [uncountableLengths_succ, uncountableLengths_succ,
      show ((i : ℕ) + 1 : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) by push_cast; rfl,
      show ((j : ℕ) + 1 : ℝ) = (((j : ℕ) + 1 : ℕ) : ℝ) by push_cast; rfl,
      hr_pow ((i : ℕ) + 1), hr_pow ((j : ℕ) + 1)]
    have hij_nat : (i : ℕ) + 2 ≤ (j : ℕ) + 1 := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    have hpow_i : r ≤ r ^ ((i : ℕ) + 1) :=
      le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
    have hstep : r ^ ((i : ℕ) + 1) + 1 ≤ r ^ ((i : ℕ) + 2) := by
      have hmul : r ^ ((i : ℕ) + 1) + 1 ≤ r ^ ((i : ℕ) + 1) * r := by nlinarith
      rwa [← pow_succ] at hmul
    have hmono_pow : r ^ ((i : ℕ) + 2) ≤ r ^ ((j : ℕ) + 1) :=
      pow_le_pow_right₀ (by linarith) hij_nat
    have hfl_le : (⌊r ^ ((i : ℕ) + 1)⌋₊ : ℝ) ≤ r ^ ((i : ℕ) + 1) :=
      Nat.floor_le (by positivity)
    have hsucc_le : ⌊r ^ ((i : ℕ) + 1)⌋₊ + 1 ≤ ⌊r ^ ((j : ℕ) + 1)⌋₊ :=
      Nat.le_floor (by push_cast; linarith)
    omega
  · intro _
    rw [uncountableWeights_apply]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  · simp only [uncountableWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact mul_one_div_cancel hk_ne

end ParameterValidity

/-! ### 3. Asymptotic profiles across uncountably many windows -/

section WindowAsymptotics

private lemma eight_mul_add_eight_lt_two_pow {n : ℕ} (hn : 7 ≤ n) :
    8 * (n : ℝ) + 8 < (2 : ℝ) ^ n := by
  have hnat : 8 * n + 8 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hpow : 16 ≤ 2 ^ m :=
          (show 16 ≤ 2 ^ 7 by decide).trans (Nat.pow_le_pow_right (by decide) hm)
        rw [Nat.pow_succ]
        omega
  exact_mod_cast hnat

private lemma uncountableEps_mem_Ioo {n : ℕ} (hn : 7 ≤ n) :
    uncountableEps n ∈ Set.Ioo (0 : ℝ) (1 / (8 * (n : ℝ) + 8)) := by
  rw [uncountableEps_def, one_div_pow]
  refine ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) ?_⟩
  exact eight_mul_add_eight_lt_two_pow hn

private lemma tendsto_linear_mul_half_pow :
    Tendsto (fun n : ℕ ↦ (16 * (n : ℝ) + 8) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℕ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num)
  have hlin : Tendsto (fun n : ℕ ↦ 16 * ((n : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ n) +
      8 * ((n : ℝ) ^ (0 : ℕ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (h1.const_mul 16).add (h0.const_mul 8)
  refine hlin.congr fun n ↦ ?_
  rw [one_div_pow]
  ring

private lemma tendsto_uncountableBranchCount_atTop :
    Tendsto (fun n : ℕ ↦ (uncountableBranchCount n : ℝ)) atTop atTop := by
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hll.eventually_ge_atTop (max b 0 + 1)] with n hn
  have h0 : 0 ≤ Real.log (Real.log (n : ℝ)) := le_trans (by positivity) hn
  have hlt : Real.log (Real.log (n : ℝ)) - 1 < (uncountableBranchCount n : ℝ) := by
    rw [uncountableBranchCount_def]
    linarith [Nat.lt_floor_add_one (Real.log (Real.log (n : ℝ)))]
  linarith [le_max_left b 0]

private lemma card_filter_val_lt_eq {k m : ℕ} (hmk : m ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).card = m := by
  have himg : (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).image Fin.val =
      Finset.range m := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hri⟩ ↦ hri ▸ hi, fun hr ↦ ⟨⟨r, hr.trans_le hmk⟩, hr, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma card_filter_val_lt_le (k m : ℕ) :
    (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).card ≤ m := by
  have hsub : (Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < m)).image Fin.val ⊆
      Finset.range m := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range m)

private lemma tendsto_fitHitCDF_uncountable_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ fitHitCDF (uncountableBranchCount n) (uncountableLengths n)
      (uncountableWeights n) (⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊ : ℝ)) atTop (𝓝 α) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk_atTop := tendsto_uncountableBranchCount_atTop
  have hk_inv : Tendsto (fun n : ℕ ↦ 1 / (uncountableBranchCount n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk_atTop
  have hratio_k : Tendsto (fun n : ℕ ↦
      ((uncountableBranchCount n : ℝ) + 1) / (uncountableBranchCount n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hk_inv
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [ eventually_ge_atTop 1619 ] with n hn
    have hk_ne : (uncountableBranchCount n : ℝ) ≠ 0 := by
      exact_mod_cast (by have := two_le_uncountableBranchCount hn; omega :
        uncountableBranchCount n ≠ 0)
    field_simp
  have hlog_c : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hlog_2c : Tendsto (fun n : ℕ ↦ Real.log (2 * c) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  let loBound : ℕ → ℝ := fun n ↦
    ((uncountableBranchCount n : ℝ) + 1) / (uncountableBranchCount n : ℝ) *
      (α + Real.log c / Real.log (n : ℝ)) - 1 / (uncountableBranchCount n : ℝ)
  let hiBound : ℕ → ℝ := fun n ↦
    ((uncountableBranchCount n : ℝ) + 1) / (uncountableBranchCount n : ℝ) *
      (α + Real.log (2 * c) / Real.log (n : ℝ))
  have hlo_lim : Tendsto loBound atTop (𝓝 α) := by
    have h := (hratio_k.mul ((tendsto_const_nhds (x := α)).add hlog_c)).sub hk_inv
    simpa [loBound] using h
  have hhi_lim : Tendsto hiBound atTop (𝓝 α) := by
    have h := hratio_k.mul ((tendsto_const_nhds (x := α)).add hlog_2c)
    simpa [hiBound] using h
  have hrpow_atTop : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ α) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα.1).comp tendsto_natCast_atTop_atTop)
  have hev_lo_pos : ∀ᶠ n : ℕ in atTop, 0 < α + Real.log c / Real.log (n : ℝ) :=
    ((tendsto_const_nhds (x := α)).add hlog_c).eventually (lt_mem_nhds (by simpa using hα.1))
  have hev_lo_lt1 : ∀ᶠ n : ℕ in atTop, α + Real.log c / Real.log (n : ℝ) < 1 :=
    ((tendsto_const_nhds (x := α)).add hlog_c).eventually (gt_mem_nhds (by simpa using hα.2))
  have hev_hi_pos : ∀ᶠ n : ℕ in atTop, 0 < α + Real.log (2 * c) / Real.log (n : ℝ) :=
    ((tendsto_const_nhds (x := α)).add hlog_2c).eventually (lt_mem_nhds (by simpa using hα.1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1619, hev_lo_pos, hev_lo_lt1] with n hn hpos_lo hlt1_lo
    set k := uncountableBranchCount n
    have hk2 : 2 ≤ k := two_le_uncountableBranchCount hn
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set B := ((k : ℝ) + 1) * (α + Real.log c / Real.log (n : ℝ))
    have hB_pos : 0 ≤ B := mul_nonneg hk1_pos.le hpos_lo.le
    have hB_lt : B < (k : ℝ) + 1 := by nlinarith
    have hm_le_k : ⌊B⌋₊ ≤ k := by
      have hlt_succ : ⌊B⌋₊ < k + 1 := (Nat.floor_lt hB_pos).mpr (by exact_mod_cast hB_lt)
      omega
    have ht_eq : ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊ = n + ⌊c * (n : ℝ) ^ α⌋₊ := by
      rw [add_comm (n : ℝ), Nat.floor_add_natCast (by positivity), add_comm]
    have hsub : Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ⌊B⌋₊) ⊆
        Finset.univ.filter (fun i : Fin k ↦
          uncountableLengths n 0 + uncountableLengths n i.succ ≤
            ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [uncountableLengths_zero, uncountableLengths_succ, ht_eq]
      refine Nat.add_le_add_left (Nat.floor_mono ?_) n
      have hi_le : ((i : ℕ) + 1 : ℝ) ≤ B := by
        have hnat : (i : ℕ) + 1 ≤ ⌊B⌋₊ := hi
        exact (show ((i : ℕ) + 1 : ℝ) ≤ (⌊B⌋₊ : ℝ) by exact_mod_cast hnat).trans
          (Nat.floor_le hB_pos)
      have hexp_le : (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) * Real.log (n : ℝ) ≤
          Real.log (c * (n : ℝ) ^ α) := by
        have hdiv : ((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1) ≤ α + Real.log c / Real.log (n : ℝ) :=
          (div_le_iff₀ hk1_pos).mpr (by dsimp only [B] at hi_le; linarith)
        have hmul := mul_le_mul_of_nonneg_right hdiv hlog_pos.le
        have hcancel : (α + Real.log c / Real.log (n : ℝ)) * Real.log (n : ℝ) =
            α * Real.log (n : ℝ) + Real.log c := by
          rw [add_mul, div_mul_cancel₀ _ hlog_pos.ne']
        rw [hcancel] at hmul
        rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn_pos α).ne', Real.log_rpow hn_pos]
        linarith
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)),
        ← Real.exp_log (mul_pos hc (Real.rpow_pos_of_pos hn_pos α))]
      exact Real.exp_le_exp.mpr hexp_le
    have hcard_ge : (⌊B⌋₊ : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin k ↦
          uncountableLengths n 0 + uncountableLengths n i.succ ≤
            ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊)).card : ℝ) := by
      rw [← card_filter_val_lt_eq hm_le_k]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    rw [fitHitCDF_nat_eq_sum_filter]
    simp only [uncountableWeights_apply, Finset.sum_const, nsmul_eq_mul]
    have hfl_gt : B - 1 < (⌊B⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one B]
    have hlo_eq : loBound n = (B - 1) * (1 / (k : ℝ)) := by
      dsimp only [loBound, B, k]
      field_simp
    rw [hlo_eq]
    exact mul_le_mul_of_nonneg_right (hfl_gt.le.trans hcard_ge) (by positivity)
  · filter_upwards [eventually_ge_atTop 1619, hrpow_atTop.eventually_ge_atTop 1,
      hev_hi_pos] with n hn hcn1 hpos_hi
    set k := uncountableBranchCount n
    have hk2 : 2 ≤ k := two_le_uncountableBranchCount hn
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set B := ((k : ℝ) + 1) * (α + Real.log (2 * c) / Real.log (n : ℝ))
    have hB_pos : 0 ≤ B := mul_nonneg hk1_pos.le hpos_hi.le
    have ht_eq : ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊ = n + ⌊c * (n : ℝ) ^ α⌋₊ := by
      rw [add_comm (n : ℝ), Nat.floor_add_natCast (by positivity), add_comm]
    have hsub : Finset.univ.filter (fun i : Fin k ↦
        uncountableLengths n 0 + uncountableLengths n i.succ ≤
          ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊) ⊆
        Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < ⌊B⌋₊) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [uncountableLengths_zero, uncountableLengths_succ, ht_eq] at hi
      have hfl_le : ⌊(n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))⌋₊ ≤ ⌊c * (n : ℝ) ^ α⌋₊ :=
        Nat.le_of_add_le_add_left hi
      have hxi_lt : (n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)) < 2 * c * (n : ℝ) ^ α := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1)))
        have h2 : (⌊(n : ℝ) ^ (((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1))⌋₊ : ℝ) ≤
            (⌊c * (n : ℝ) ^ α⌋₊ : ℝ) := Nat.cast_le.mpr hfl_le
        have h3 : (⌊c * (n : ℝ) ^ α⌋₊ : ℝ) ≤ c * (n : ℝ) ^ α := Nat.floor_le (by positivity)
        linarith
      have hlog_lt := Real.log_lt_log
        (Real.rpow_pos_of_pos hn_pos _) hxi_lt
      rw [Real.log_rpow hn_pos,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos α).ne',
        Real.log_rpow hn_pos] at hlog_lt
      have hdiv_lt : ((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1) <
          α + Real.log (2 * c) / Real.log (n : ℝ) := by
        have hlt' : ((i : ℕ) + 1 : ℝ) / ((k : ℝ) + 1) <
            (Real.log (2 * c) + α * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          (lt_div_iff₀ hlog_pos).mpr hlog_lt
        have heq_rhs : (Real.log (2 * c) + α * Real.log (n : ℝ)) / Real.log (n : ℝ) =
            α + Real.log (2 * c) / Real.log (n : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne', add_comm]
        rwa [heq_rhs] at hlt'
      have hi_lt_B : ((i : ℕ) + 1 : ℝ) < B := by
        have hmul_lt := (div_lt_iff₀ hk1_pos).mp hdiv_lt
        dsimp only [B]
        linarith
      have hi_le_fl : (i : ℕ) + 1 ≤ ⌊B⌋₊ :=
        Nat.le_floor (by push_cast; exact hi_lt_B.le)
      omega
    have hcard_le : ((Finset.univ.filter (fun i : Fin k ↦
        uncountableLengths n 0 + uncountableLengths n i.succ ≤
          ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊)).card : ℝ) ≤ B := by
      have hnat : (Finset.univ.filter (fun i : Fin k ↦
          uncountableLengths n 0 + uncountableLengths n i.succ ≤
            ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊)).card ≤ ⌊B⌋₊ :=
        (Finset.card_le_card hsub).trans (card_filter_val_lt_le k ⌊B⌋₊)
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB_pos)
    rw [fitHitCDF_nat_eq_sum_filter]
    simp only [uncountableWeights_apply, Finset.sum_const, nsmul_eq_mul]
    have hhi_eq : hiBound n = B * (1 / (k : ℝ)) := by
      dsimp only [hiBound, B, k]
      field_simp
    rw [hhi_eq]
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)

/-- For every $\alpha \in (0, 1)$ and $c \in \mathbb{R}$, the worst-case total-variation distance
$\mathrm{d}^{(n)}(\lfloor n + c n^\alpha \rfloor)$ of the polynomial-scale FIT chain converges as
$n \to \infty$ to $1$ when $c \le 0$ and to $1 - \alpha$ when $c > 0$. -/
theorem tendsto_uncountableWindowTvDist {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ uncountableWindowTvDist n ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊)
      atTop (𝓝 (if c ≤ 0 then 1 else 1 - α)) := by
  let tSeq : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) + c * (n : ℝ) ^ α⌋₊
  let FSeq : ℕ → ℝ := fun n ↦
    fitTargetProfile (uncountableBranchCount n) (uncountableLengths n)
      (uncountableWeights n) (tSeq n : ℝ)
  have hF_lim : Tendsto FSeq atTop (𝓝 (if c ≤ 0 then 1 else 1 - α)) := by
    split_ifs with hc
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1619] with n hn
      have hW := (isFITParams_uncountable hn).isWeakFITParams
      have hle : (tSeq n : ℝ) ≤ (uncountableLengths n 0 : ℝ) := by
        rw [uncountableLengths_zero]
        exact Nat.cast_le.mpr (Nat.floor_le_of_le
          (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))))
      exact (fitTargetProfile_eq_one_of_le_ell_zero hW hle).symm
    · push Not at hc
      have hG := tendsto_fitHitCDF_uncountable_pos hα hc
      simpa only [FSeq, fitTargetProfile_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hG
  have hdiff : Tendsto (fun n : ℕ ↦ uncountableWindowTvDist n (tSeq n) - FSeq n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_linear_mul_half_pow
    filter_upwards [eventually_ge_atTop 1619] with n hn
    rw [Real.norm_eq_abs, uncountableWindowTvDist_def]
    have hW := (isFITParams_uncountable hn).isWeakFITParams
    have hε : uncountableEps n ∈
        Set.Ioo (0 : ℝ) (1 / (8 * (uncountableLengths n 0 : ℝ) + 8)) := by
      rw [uncountableLengths_zero]
      exact uncountableEps_mem_Ioo (by omega)
    simpa only [uncountableLengths_zero, uncountableEps_def] using
      abs_fitMaxTvDist_sub_fitTargetProfile_le_linear hW hε (tSeq n)
  simpa using hF_lim.add hdiff

/-- Concrete positive-shift witness ($\alpha = 1/2$, $c = 1$):
$\mathrm{d}^{(n)}(\lfloor n + n^{1/2} \rfloor) \to 1/2$ as $n \to \infty$. -/
theorem tendsto_uncountableWindowTvDist_half_one :
    Tendsto (fun n : ℕ ↦ uncountableWindowTvDist n ⌊(n : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)⌋₊)
      atTop (𝓝 (1 / 2)) := by
  have h := tendsto_uncountableWindowTvDist (α := 1 / 2) ⟨by norm_num, by norm_num⟩ 1
  norm_num at h
  simpa only [one_mul] using h

/-- Concrete negative-shift witness ($\alpha = 1/2$, $c = -1$):
$\mathrm{d}^{(n)}(\lfloor n - n^{1/2} \rfloor) \to 1$ as $n \to \infty$. -/
theorem tendsto_uncountableWindowTvDist_half_neg_one :
    Tendsto (fun n : ℕ ↦ uncountableWindowTvDist n ⌊(n : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)⌋₊)
      atTop (𝓝 1) := by
  have h := tendsto_uncountableWindowTvDist (α := 1 / 2) ⟨by norm_num, by norm_num⟩ (-1)
  norm_num at h
  simpa only [sub_eq_add_neg, neg_one_mul] using h

end WindowAsymptotics

end Papers.arxiv_2509_23069
