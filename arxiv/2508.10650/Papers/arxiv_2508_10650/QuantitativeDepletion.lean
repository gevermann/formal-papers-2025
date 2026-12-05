module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_10650.SensoryDepletion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Quantitative Periodic Depletion Gaps

Formalization of the linear sensory difference recursion and periodic quantitative depletion
lemma from Section 5 of Alpay and Kilictas (*The $\Phi$-Process:
Operator--Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a Quantitative
Application to Sensory Depletion*, `arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.linearDiffTraj`,
  `Papers.arxiv_2508_10650.linearDiffTraj_eq_sum`,
  `Papers.arxiv_2508_10650.norm_linearDiffTraj_le`,
  `Papers.arxiv_2508_10650.sensoryTraj_sub_cutOff_eq_linearDiffTraj`: linear difference
  recursion $\Delta_{n+1} = \rho(\Delta_n + d_n)$, finite-sum representation, uniform norm bound,
  and exact identification with the finite-time surgical deficit
  $x_n^{\mathrm{intact}} - x_n^{\mathrm{circ}}$.
- `Papers.arxiv_2508_10650.periodic_linearDiffTraj_subseq_ge`,
  `Papers.arxiv_2508_10650.periodic_linearDiffTraj_ge`,
  `Papers.arxiv_2508_10650.periodic_linearDiffTraj_liminf_ge`,
  `Papers.arxiv_2508_10650.periodic_linearDiffTraj_limsup_ge`,
  `Papers.arxiv_2508_10650.periodic_depletion_ge`,
  `Papers.arxiv_2508_10650.periodic_stationary_linearDiffTraj_tendsto`,
  `Papers.arxiv_2508_10650.periodic_stationary_depletion_ge`,
  `Papers.arxiv_2508_10650.counterexample_lem_quant_gap`: subsequential $\rho / (1 - \rho^m)$
  $\limsup$ bound, universal $\rho^m / (1 - \rho^m)$ $\liminf$ bound, stationary $m = 1$ limit,
  and period-2 non-convergence counterexample.

## Source correspondence

- `\label{lem:quant-gap}`: `linearDiffTraj`, `linearDiffTraj_eq_sum`, `norm_linearDiffTraj_le`,
  `sensoryTraj_sub_cutOff_eq_linearDiffTraj`, `periodic_linearDiffTraj_subseq_ge`,
  `periodic_linearDiffTraj_ge`, `periodic_linearDiffTraj_eventually_ge`,
  `periodic_linearDiffTraj_liminf_ge`, `periodic_linearDiffTraj_limsup_ge`,
  `periodic_depletion_ge`, `periodic_stationary_linearDiffTraj_tendsto`,
  `periodic_stationary_depletion_ge`, `counterexample_lem_quant_gap`.

## Formalization Notes

- In `\label{lem:quant-gap}` (`arXiv:2508.10650v1`), for period $m \ge 2$ the non-autonomous gap
  sequence $\Delta_n$ need not converge as $n \to \infty$ (`counterexample_lem_quant_gap`): along
  $n = qm + 1$ it achieves $\frac{\rho}{1 - \rho^m}\delta v$ in $\limsup$, whereas along $n = qm$
  it satisfies $\Delta_{2q} < \frac{1}{3} < \frac{2}{3} = \frac{\rho}{1 - \rho^2}\delta v$ at
  $\rho = 1/2$, yielding $\liminf_{n \to \infty} U(\Delta_n) \ge \frac{\rho^m}{1 - \rho^m}\delta
  U(v)$ for all $n$ (`periodic_linearDiffTraj_liminf_ge`). Only at $m = 1$ (and for stationary
  inputs) do the $\liminf$ and $\limsup$ constants coincide (`periodic_stationary_depletion_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section LinearDifferenceTrajectory

open Filter MeasureTheory Set
open scoped Topology NNReal

variable {H : Type*}

/-- Linear sensory difference recursion $\Delta_0 = 0$, $\Delta_{n+1} = \rho(\Delta_n + d_n)$. -/
def linearDiffTraj [AddCommMonoid H] [Module ℝ H] (ρ : ℝ) (d : ℕ → H) : ℕ → H
  | 0 => 0
  | n + 1 => ρ • (linearDiffTraj ρ d n + d n)

/-- Definitional unfolding of `linearDiffTraj`. -/
theorem linearDiffTraj_def [AddCommMonoid H] [Module ℝ H] (ρ : ℝ) (d : ℕ → H) (n : ℕ) :
    linearDiffTraj ρ d n = Nat.rec 0 (fun k prev ↦ ρ • (prev + d k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [linearDiffTraj, ih]

/-- Base step of `linearDiffTraj`. -/
@[simp, grind =]
theorem linearDiffTraj_zero [AddCommMonoid H] [Module ℝ H] (ρ : ℝ) (d : ℕ → H) :
    linearDiffTraj ρ d 0 = 0 :=
  rfl

/-- Inductive step of `linearDiffTraj`. -/
@[simp, grind =]
theorem linearDiffTraj_succ [AddCommMonoid H] [Module ℝ H] (ρ : ℝ) (d : ℕ → H) (n : ℕ) :
    linearDiffTraj ρ d (n + 1) = ρ • (linearDiffTraj ρ d n + d n) :=
  rfl

/-- Explicit finite-sum solution $\Delta_n = \sum_{t=0}^{n-1} \rho^{n-t} d_t$ of the linear
difference recursion. -/
theorem linearDiffTraj_eq_sum [AddCommMonoid H] [Module ℝ H] (ρ : ℝ) (d : ℕ → H) (n : ℕ) :
    linearDiffTraj ρ d n = ∑ t ∈ Finset.range n, ρ ^ (n - t) • d t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearDiffTraj_succ, ih, Finset.sum_range_succ, smul_add, Finset.smul_sum,
      Nat.add_sub_cancel_left]
    simp only [pow_one]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t < n := Finset.mem_range.mp ht
    rw [smul_smul, ← pow_succ', Nat.succ_sub hlt.le]

/-- When $\rho \ge 0$ and all increments $d_t$ lie in the positive cone $H_+$, every iterate
`linearDiffTraj ρ d n` stays in $H_+$. -/
theorem linearDiffTraj_nonneg [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H]
    [Module ℝ H] [PosSMulMono ℝ H] {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ → H} (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) :
    0 ≤ linearDiffTraj ρ d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearDiffTraj_succ]
    exact smul_nonneg hρ (add_nonneg ih (hd n))

/-- Exact identification of the linear trajectory gap $x_n^{\mathrm{intact}} - x_n^{\mathrm{circ}}$
with `linearDiffTraj ρ (fun k ↦ E (s k) - E (P_F (s k))) n`. -/
theorem sensoryTraj_sub_cutOff_eq_linearDiffTraj {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ρ : ℝ) (E : Lp ℝ 1 μ →L[ℝ] H) (s : ℕ → Lp ℝ 1 μ) (n : ℕ) :
    sensoryTraj (fun z ↦ ρ • z) E s n -
        sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n =
      linearDiffTraj ρ (fun k ↦ E (s k) - E (cutOffLp F hF (s k))) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sensoryTraj_succ, sensoryTraj_succ, linearDiffTraj_succ, ← smul_sub, ← ih]
    congr 1
    abel

/-- Any partial sum over `I ⊆ Finset.range n` bounds `linearDiffTraj ρ d n` from below when
`0 ≤ ρ` and `∀ t, 0 ≤ d t`. -/
theorem sum_subset_le_linearDiffTraj [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H]
    [Module ℝ H] [PosSMulMono ℝ H] {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ → H} (hd : ∀ t, 0 ≤ d t)
    {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.range n) :
    ∑ t ∈ I, ρ ^ (n - t) • d t ≤ linearDiffTraj ρ d n := by
  rw [linearDiffTraj_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg hI fun t _ _ ↦ ?_
  exact smul_nonneg (pow_nonneg hρ _) (hd t)

/-- If $\rho \in (0, 1)$ and $\|d_t\| \le M$ for all $t$, then $\| \Delta_n \| \le
\frac{\rho}{1 - \rho} M$ for every $n$. -/
theorem norm_linearDiffTraj_le [NormedAddCommGroup H] [NormedSpace ℝ H] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℕ → H} {M : ℝ} (hM : ∀ t, ‖d t‖ ≤ M) (n : ℕ) :
    ‖linearDiffTraj ρ d n‖ ≤ (ρ / (1 - ρ)) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg (d 0)).trans (hM 0)
  have hnorm_sum : ‖linearDiffTraj ρ d n‖ ≤ ∑ t ∈ Finset.range n, ρ ^ (n - t) * M := by
    rw [linearDiffTraj_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ0 _)]
    exact mul_le_mul_of_nonneg_left (hM t) (pow_nonneg hρ0 _)
  have hsum_eq : ∑ t ∈ Finset.range n, ρ ^ (n - t) * M =
      (∑ j ∈ Finset.range n, ρ ^ (j + 1)) * M := by
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_nbij' (fun t ↦ n - 1 - t) (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_range] at ht ⊢; omega
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro t ht; simp only [Finset.mem_range] at ht; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro t ht; simp only [Finset.mem_range] at ht; congr 1; omega
  have hgeom : ∑ j ∈ Finset.range n, ρ ^ (j + 1) ≤ ρ / (1 - ρ) := by
    have hpow : ∑ j ∈ Finset.range n, ρ ^ (j + 1) = ρ * ∑ j ∈ Finset.range n, ρ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    rw [hpow, geom_sum_eq hρ1.ne]
    have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne.symm
    have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hsub : (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) := by
      have hne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
      field_simp
      ring
    rw [hsub]
    have hle1 : 1 - ρ ^ n ≤ 1 := sub_le_self 1 (pow_nonneg hρ0 _)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hρ0 hle1) hpos.le
  exact hnorm_sum.trans (hsum_eq ▸ mul_le_mul_of_nonneg_right hgeom hM0)

private lemma geom_shifted_sum {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m)
    (r q : ℕ) :
    ∑ k ∈ Finset.range q, ρ ^ (r + k * m) =
      ρ ^ r * (1 - ρ ^ (q * m)) / (1 - ρ ^ m) := by
  have hm0 : m ≠ 0 := by omega
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0.le hρ1 hm0
  have hne : ρ ^ m ≠ 1 := hρm.ne
  have hgeom := geom_sum_eq hne q
  have hsum_eq : ∑ k ∈ Finset.range q, ρ ^ (r + k * m) =
      ρ ^ r * ∑ k ∈ Finset.range q, (ρ ^ m) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, mul_comm k m, pow_mul]
  rw [hsum_eq, hgeom, mul_div_assoc', ← pow_mul, mul_comm m q]
  have h1 : 1 - ρ ^ m ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : ρ ^ m - 1 = -(1 - ρ ^ m) := by ring
  have h3 : ρ ^ (q * m) - 1 = -(1 - ρ ^ (q * m)) := by ring
  rw [h2, h3]
  field_simp

end LinearDifferenceTrajectory

section PeriodicQuantGap

open Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [PartialOrder H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H]

/-- Subsequential quantitative lower bound for `\label{lem:quant-gap}` along $n = qm + 1$:
when $d_{km} \ge \delta v$ for all $k \ge 1$ and $d_t \ge 0$ for all $t$, one has
$\frac{\rho(1 - \rho^{qm})}{1 - \rho^m}\delta v \le \Delta_{qm + 1}$. -/
theorem periodic_linearDiffTraj_subseq_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (v : H)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t) (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ d (k * m)) (q : ℕ) :
    ((ρ * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ) • v ≤
      linearDiffTraj ρ d (q * m + 1) := by
  let I : Finset ℕ := (Finset.range q).image fun j ↦ (q - j) * m
  have hI_sub : I ⊆ Finset.range (q * m + 1) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hj ⊢
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right m (Nat.sub_le q j))
  have hinj : Set.InjOn (fun j ↦ (q - j) * m) (Finset.range q) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmul := mul_right_cancel₀ (by omega : m ≠ 0) hab
    omega
  have hsum_le : ∑ j ∈ Finset.range q, ρ ^ (1 + j * m) • (δ • v) ≤
      ∑ t ∈ I, ρ ^ (q * m + 1 - t) • d t := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hge1 : 1 ≤ q - j := by omega
    have hexp : q * m + 1 - (q - j) * m = 1 + j * m := by
      have hmul : (q - j) * m + j * m = q * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj.le]
      omega
    rw [hexp]
    exact smul_le_smul_of_nonneg_left (hd (q - j) hge1) (pow_nonneg hρ0.le _)
  have hsum_eq : ∑ j ∈ Finset.range q, ρ ^ (1 + j * m) • (δ • v) =
      ((ρ * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ) • v := by
    have hcomb : ∀ j ∈ Finset.range q,
        ρ ^ (1 + j * m) • (δ • v) = (ρ ^ (1 + j * m) * δ) • v := fun j _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl hcomb, ← Finset.sum_smul, ← Finset.sum_mul,
      geom_shifted_sum hρ0 hρ1 hm 1 q, pow_one]
  calc
    ((ρ * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ) • v
        = ∑ j ∈ Finset.range q, ρ ^ (1 + j * m) • (δ • v) := hsum_eq.symm
    _ ≤ ∑ t ∈ I, ρ ^ (q * m + 1 - t) • d t := hsum_le
    _ ≤ linearDiffTraj ρ d (q * m + 1) := sum_subset_le_linearDiffTraj hρ0.le hd0 hI_sub

/-- Sharp universal lower bound valid at every step `n ≥ 1` with $q = (n - 1) / m$:
$\frac{\rho^m(1 - \rho^{qm})}{1 - \rho^m}\delta v \le \Delta_n$. -/
theorem periodic_linearDiffTraj_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t) (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ d (k * m))
    {n : ℕ} (hn : 1 ≤ n) :
    ((ρ ^ m * (1 - ρ ^ (((n - 1) / m) * m)) / (1 - ρ ^ m)) * δ) • v ≤
      linearDiffTraj ρ d n := by
  let q := (n - 1) / m
  let I : Finset ℕ := (Finset.range q).image fun j ↦ (q - j) * m
  have hqm : q * m ≤ n - 1 := Nat.div_mul_le_self (n - 1) m
  have hn_le : n ≤ (q + 1) * m := by
    have hlt : n - 1 < (q + 1) * m := by
      simpa only [q, Nat.add_one_mul] using Nat.lt_div_mul_add (a := n - 1) (by omega : 0 < m)
    omega
  have hI_sub : I ⊆ Finset.range n := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hj ⊢
    have h1 : (q - j) * m ≤ q * m := Nat.mul_le_mul_right m (Nat.sub_le q j)
    omega
  have hinj : Set.InjOn (fun j ↦ (q - j) * m) (Finset.range q) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmul := mul_right_cancel₀ (by omega : m ≠ 0) hab
    omega
  have hsum_le : ∑ j ∈ Finset.range q, ρ ^ (m + j * m) • (δ • v) ≤
      ∑ t ∈ I, ρ ^ (n - t) • d t := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hge1 : 1 ≤ q - j := by omega
    have hexp_le : n - (q - j) * m ≤ m + j * m := by
      have hmul : (q - j) * m + (m + j * m) = (q + 1) * m := by
        calc
          (q - j) * m + (m + j * m) = (q - j + j + 1) * m := by ring
          _ = (q + 1) * m := by rw [Nat.sub_add_cancel hj.le]
      omega
    have hpow_le : ρ ^ (m + j * m) ≤ ρ ^ (n - (q - j) * m) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le hexp_le
    calc
      ρ ^ (m + j * m) • (δ • v)
          ≤ ρ ^ (n - (q - j) * m) • (δ • v) :=
            smul_le_smul_of_nonneg_right hpow_le (smul_nonneg hδ hv)
      _ ≤ ρ ^ (n - (q - j) * m) • d ((q - j) * m) :=
            smul_le_smul_of_nonneg_left (hd (q - j) hge1) (pow_nonneg hρ0.le _)
  have hsum_eq : ∑ j ∈ Finset.range q, ρ ^ (m + j * m) • (δ • v) =
      ((ρ ^ m * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ) • v := by
    have hcomb : ∀ j ∈ Finset.range q,
        ρ ^ (m + j * m) • (δ • v) = (ρ ^ (m + j * m) * δ) • v := fun j _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl hcomb, ← Finset.sum_smul, ← Finset.sum_mul,
      geom_shifted_sum hρ0 hρ1 hm m q]
  calc
    ((ρ ^ m * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ) • v
        = ∑ j ∈ Finset.range q, ρ ^ (m + j * m) • (δ • v) := hsum_eq.symm
    _ ≤ ∑ t ∈ I, ρ ^ (n - t) • d t := hsum_le
    _ ≤ linearDiffTraj ρ d n := sum_subset_le_linearDiffTraj hρ0.le hd0 hI_sub

/-- Asymptotic $\varepsilon$-lower bound under periodic events: for every $\varepsilon > 0$,
eventually $((\frac{\rho^m}{1 - \rho^m}\delta) - \varepsilon) v \le \Delta_n$. -/
theorem periodic_linearDiffTraj_eventually_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t) (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ d (k * m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (((ρ ^ m / (1 - ρ ^ m)) * δ - ε) • v) ≤ linearDiffTraj ρ d n := by
  let g : ℕ → ℝ := fun n ↦ (ρ ^ m * (1 - ρ ^ (((n - 1) / m) * m)) / (1 - ρ ^ m)) * δ
  have hlim_q : Tendsto (fun n : ℕ ↦ (n - 1) / m) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * m + 1, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
  have hpow_zero : Tendsto (fun n : ℕ ↦ ρ ^ (((n - 1) / m) * m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ ↦ (ρ ^ m) ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hρ0.le m)
        (pow_lt_one₀ hρ0.le hρ1 (by omega))
    have hcomp : Tendsto (fun n ↦ (ρ ^ m) ^ ((n - 1) / m)) atTop (𝓝 0) := h1.comp hlim_q
    refine hcomp.congr fun n ↦ ?_
    rw [← pow_mul, mul_comm m]
  have hg_lim : Tendsto g atTop (𝓝 ((ρ ^ m / (1 - ρ ^ m)) * δ)) := by
    have hconst : (ρ ^ m / (1 - ρ ^ m)) * δ =
        (ρ ^ m * (1 - 0) / (1 - ρ ^ m)) * δ := by ring
    rw [hconst]
    exact ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow_zero)).div_const _).mul_const δ
  have hev_lt : ∀ᶠ n in atTop, (ρ ^ m / (1 - ρ ^ m)) * δ - ε < g n :=
    hg_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hev_lt, eventually_ge_atTop 1] with n hgn hn1
  exact (smul_le_smul_of_nonneg_right hgn.le hv).trans
    (periodic_linearDiffTraj_ge hρ0 hρ1 hm hδ hv hd0 hd hn1)

/-- Asymptotic $\liminf$ bound under periodic stimulation for any positive continuous linear
functional `U : H →L[ℝ] ℝ` when increments `(d t)` are norm-bounded:
$\frac{\rho^m}{1 - \rho^m}\delta\, U(v) \le \liminf_{n \to \infty} U(\Delta_n)$. -/
theorem periodic_linearDiffTraj_liminf_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t) (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ d (k * m))
    (hdbdd : ∃ M : ℝ, ∀ t, ‖d t‖ ≤ M)
    (U : H →L[ℝ] ℝ) (hU : ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ U x) :
    (ρ ^ m / (1 - ρ ^ m)) * δ * U v ≤
      Filter.liminf (fun n ↦ U (linearDiffTraj ρ d n)) atTop := by
  obtain ⟨M, hM⟩ := hdbdd
  have hcb : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ U (linearDiffTraj ρ d n)) := by
    refine Filter.isCoboundedUnder_ge_of_le atTop (x := ‖U‖ * ((ρ / (1 - ρ)) * M)) fun n ↦ ?_
    exact (le_abs_self _).trans ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_linearDiffTraj_le hρ0.le hρ1 hM n) (norm_nonneg U)))
  have hU_mono : ∀ ⦃x y : H⦄, x ≤ y → U x ≤ U y := fun x y hxy ↦ by
    have hdiff : 0 ≤ U (y - x) := hU (sub_nonneg.mpr hxy)
    rw [map_sub] at hdiff
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hge_ev : ∀ᶠ n in atTop,
      (ρ ^ m / (1 - ρ ^ m)) * δ * U v - ε ≤ U (linearDiffTraj ρ d n) := by
    rcases eq_or_lt_of_le (hU hv) with hUv0 | hUvpos
    · refine Eventually.of_forall fun n ↦ ?_
      have hnn : 0 ≤ U (linearDiffTraj ρ d n) := hU (linearDiffTraj_nonneg hρ0.le hd0 n)
      rw [← hUv0, mul_zero]
      linarith
    · have hev := periodic_linearDiffTraj_eventually_ge hρ0 hρ1 hm hδ hv hd0 hd
        (ε := ε / U v) (div_pos hε hUvpos)
      filter_upwards [hev] with n hn
      have hUn := hU_mono hn
      rw [map_smul, smul_eq_mul, sub_mul, div_mul_cancel₀ _ hUvpos.ne'] at hUn
      exact hUn
  have hlim : (ρ ^ m / (1 - ρ ^ m)) * δ * U v - ε ≤
      Filter.liminf (fun n ↦ U (linearDiffTraj ρ d n)) atTop :=
    Filter.le_liminf_of_le hcb hge_ev
  linarith

/-- Subsequential $\limsup$ bound under periodic stimulation: along $n = qm + 1$ the deficit
reaches the $\frac{\rho}{1 - \rho^m}\delta U(v)$ constant asymptotically. -/
theorem periodic_linearDiffTraj_limsup_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (v : H)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t) (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ d (k * m))
    (hdbdd : ∃ M : ℝ, ∀ t, ‖d t‖ ≤ M)
    (U : H →L[ℝ] ℝ) (hU : ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ U x) :
    (ρ / (1 - ρ ^ m)) * δ * U v ≤
      Filter.limsup (fun n ↦ U (linearDiffTraj ρ d n)) atTop := by
  obtain ⟨M, hM⟩ := hdbdd
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ U (linearDiffTraj ρ d n)) := by
    refine Filter.isBoundedUnder_of ⟨‖U‖ * ((ρ / (1 - ρ)) * M), fun n ↦ ?_⟩
    exact (le_abs_self _).trans ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_linearDiffTraj_le hρ0.le hρ1 hM n) (norm_nonneg U)))
  have hU_mono : ∀ ⦃x y : H⦄, x ≤ y → U x ≤ U y := fun x y hxy ↦ by
    have hdiff : 0 ≤ U (y - x) := hU (sub_nonneg.mpr hxy)
    rw [map_sub] at hdiff
    linarith
  have hpow : Tendsto (fun q : ℕ ↦ ρ ^ (q * m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ ↦ (ρ ^ m) ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hρ0.le m)
        (pow_lt_one₀ hρ0.le hρ1 (by omega))
    refine h1.congr fun q ↦ ?_
    rw [← pow_mul, mul_comm m q]
  have hcoeff : Tendsto (fun q : ℕ ↦ (ρ * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ * U v)
      atTop (𝓝 ((ρ / (1 - ρ ^ m)) * δ * U v)) := by
    convert (((tendsto_const_nhds (x := ρ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      hpow)).div_const (1 - ρ ^ m)).mul_const δ |>.mul_const (U v) using 1
    ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ q in atTop,
      (ρ / (1 - ρ ^ m)) * δ * U v - ε <
        (ρ * (1 - ρ ^ (q * m)) / (1 - ρ ^ m)) * δ * U v :=
    hcoeff.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  rw [eventually_atTop] at hev
  obtain ⟨Q, hQ⟩ := hev
  have hfreq : ∃ᶠ n in atTop,
      (ρ / (1 - ρ ^ m)) * δ * U v - ε ≤ U (linearDiffTraj ρ d n) := by
    rw [frequently_atTop]
    intro a
    let q := max Q a
    have hq_ge : a ≤ q * m + 1 :=
      (le_max_right Q a).trans ((Nat.le_mul_of_pos_right q hm).trans (Nat.le_succ _))
    refine ⟨q * m + 1, hq_ge, ?_⟩
    have hq_sub := hQ q (le_max_left Q a)
    have h_ord := periodic_linearDiffTraj_subseq_ge hρ0 hρ1 hm δ v hd0 hd q
    have hUn := hU_mono h_ord
    rw [map_smul, smul_eq_mul] at hUn
    exact hq_sub.le.trans hUn
  have hle := Filter.le_limsup_of_frequently_le hfreq hbd
  linarith

/-- Periodic depletion bound directly stated for `sensoryTraj` and `cutOffLp` with bounded stimuli
$(s_n)$: $\frac{\rho^m}{1 - \rho^m}\delta\, U(v) \le \liminf_{n \to \infty} U(x_n^{\mathrm{int}}
- x_n^{\mathrm{circ}})$ and $\frac{\rho}{1 - \rho^m}\delta\, U(v) \le \limsup_{n \to \infty}
U(x_n^{\mathrm{int}} - x_n^{\mathrm{circ}})$. -/
theorem periodic_depletion_ge {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) (hsbdd : ∃ M : ℝ, ∀ t, ‖s t‖ ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    (hd : ∀ k : ℕ, 1 ≤ k → δ • v ≤ E (s (k * m)) - E (cutOffLp F hF (s (k * m))))
    (U : H →L[ℝ] ℝ) (hU : ∀ ⦃x : H⦄, 0 ≤ x → 0 ≤ U x) :
    (ρ ^ m / (1 - ρ ^ m)) * δ * U v ≤ Filter.liminf (fun n ↦ U (sensoryTraj (fun z ↦ ρ • z) E s n -
      sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n)) atTop ∧
    (ρ / (1 - ρ ^ m)) * δ * U v ≤ Filter.limsup (fun n ↦ U (sensoryTraj (fun z ↦ ρ • z) E s n -
      sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n)) atTop := by
  let d : ℕ → H := fun k ↦ E (s k) - E (cutOffLp F hF (s k))
  have hd0 : ∀ t, 0 ≤ d t := fun t ↦ by
    have hdiff : 0 ≤ E (s t - cutOffLp F hF (s t)) :=
      hE (sub_nonneg.mpr (cutOffLp_le_self F hF (hs t)))
    simpa [d, map_sub] using hdiff
  obtain ⟨M, hM⟩ := hsbdd
  have hdbdd : ∃ M' : ℝ, ∀ t, ‖d t‖ ≤ M' := ⟨2 * ‖E‖ * M, fun t ↦ by
    have hnorm : ‖d t‖ ≤ ‖E (s t)‖ + ‖E (cutOffLp F hF (s t))‖ := norm_sub_le _ _
    have h1 : ‖E (s t)‖ ≤ ‖E‖ * M :=
      (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _))
    have hcut_norm : ‖cutOffLp F hF (s t)‖ ≤ M :=
      ((cutOffLp F hF).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_cutOffLp_le_one F hF)).trans (hM t))
    have h2 : ‖E (cutOffLp F hF (s t))‖ ≤ ‖E‖ * M :=
      (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left hcut_norm (norm_nonneg _))
    linarith⟩
  have hcongr : (fun n ↦ U (sensoryTraj (fun z ↦ ρ • z) E s n -
      sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n)) =
      fun n ↦ U (linearDiffTraj ρ d n) := by
    funext n
    rw [sensoryTraj_sub_cutOff_eq_linearDiffTraj]
  rw [hcongr]
  exact ⟨periodic_linearDiffTraj_liminf_ge hρ0 hρ1 hm hδ hv hd0 hd hdbdd U hU,
    periodic_linearDiffTraj_limsup_ge hρ0 hρ1 hm δ v hd0 hd hdbdd U hU⟩

omit [PartialOrder H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H] in
/-- Stationary ($m = 1$, constant gap $d_t = d_0$) limit of `linearDiffTraj`:
$\Delta_n = \frac{\rho(1 - \rho^n)}{1 - \rho} d_0 \to \frac{\rho}{1 - \rho} d_0$. -/
theorem periodic_stationary_linearDiffTraj_tendsto {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (d₀ : H) :
    (∀ n : ℕ, linearDiffTraj ρ (fun _ ↦ d₀) n = (ρ * (1 - ρ ^ n) / (1 - ρ)) • d₀) ∧
      Tendsto (linearDiffTraj ρ (fun _ ↦ d₀)) atTop (𝓝 ((ρ / (1 - ρ)) • d₀)) := by
  have hformula : ∀ n : ℕ,
      linearDiffTraj ρ (fun _ ↦ d₀) n = (ρ * (1 - ρ ^ n) / (1 - ρ)) • d₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [linearDiffTraj_succ, ih]
      nth_rw 2 [← one_smul ℝ d₀]
      rw [← add_smul, smul_smul]
      congr 1
      have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne.symm
      rw [pow_succ']
      field_simp
      ring
  refine ⟨hformula, ?_⟩
  have hfn : linearDiffTraj ρ (fun _ ↦ d₀) =
      fun n ↦ (ρ * (1 - ρ ^ n) / (1 - ρ)) • d₀ := funext hformula
  rw [hfn]
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hcoeff : Tendsto (fun n : ℕ ↦ ρ * (1 - ρ ^ n) / (1 - ρ)) atTop (𝓝 (ρ / (1 - ρ))) := by
    have hconst : ρ / (1 - ρ) = ρ * (1 - 0) / (1 - ρ) := by ring
    rw [hconst]
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)).div_const _
  exact hcoeff.smul tendsto_const_nhds

omit [IsOrderedAddMonoid H] in
/-- Stationary periodic depletion corollary directly for `sensoryUpdate (fun z ↦ ρ • z) E` and
`cutOffLp`: $\Phi_{\mathrm{intact}}^{(\infty)}(0) - \Phi_{\mathrm{circ}}^{(\infty)}(0) \ge
\frac{\rho}{1 - \rho} \delta v$. -/
theorem periodic_stationary_depletion_ge {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [CompleteSpace H]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (E : Lp ℝ 1 μ →L[ℝ] H) (s : Lp ℝ 1 μ) (δ : ℝ) (v : H)
    (hd : δ • v ≤ E s - E (cutOffLp F hF s)) :
    (ρ / (1 - ρ) * δ) • v ≤
      omegaLimit (sensoryUpdate (fun z ↦ ρ • z) E s) 0 -
        omegaLimit (sensoryUpdate (fun z ↦ ρ • z) E (cutOffLp F hF s)) 0 := by
  have _ : Nonempty H := ⟨0⟩
  let B : H → H := fun z ↦ ρ • z
  have hKB : ContractingWith ⟨ρ, hρ0.le⟩ B := by
    refine ⟨NNReal.coe_lt_one.mp hρ1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (ρ • x) (ρ • y) ≤ ρ * dist x y
    rw [dist_smul₀, Real.norm_of_nonneg hρ0.le]
  have hlc_int : IsLogicallyContractive (sensoryUpdate B E s) := by
    refine ContractingWith.isLogicallyContractive ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [sensoryUpdate_apply] using hKB.dist_le_mul (x + E s) (y + E s)
  have hlc_circ : IsLogicallyContractive (sensoryUpdate B E (cutOffLp F hF s)) := by
    refine ContractingWith.isLogicallyContractive ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [sensoryUpdate_apply] using
      hKB.dist_le_mul (x + E (cutOffLp F hF s)) (y + E (cutOffLp F hF s))
  obtain ⟨xi, hxi_spec, _⟩ := existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hlc_int
  obtain ⟨xc, hxc_spec, _⟩ := existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hlc_circ
  have h_int_traj : Tendsto (sensoryTraj B E (fun _ ↦ s)) atTop
      (𝓝 (omegaLimit (sensoryUpdate B E s) 0)) := by
    rw [(hxi_spec.2 0).2]
    have hfun : sensoryTraj B E (fun _ ↦ s) = fun m ↦ (sensoryUpdate B E s)^[m] 0 :=
      funext (sensoryTraj_const_eq_iterate B E s)
    rw [hfun]
    exact (hxi_spec.2 0).1
  have h_circ_traj : Tendsto (sensoryTraj B E (fun _ ↦ cutOffLp F hF s)) atTop
      (𝓝 (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0)) := by
    rw [(hxc_spec.2 0).2]
    have hfun : sensoryTraj B E (fun _ ↦ cutOffLp F hF s) =
        fun m ↦ (sensoryUpdate B E (cutOffLp F hF s))^[m] 0 :=
      funext (sensoryTraj_const_eq_iterate B E (cutOffLp F hF s))
    rw [hfun]
    exact (hxc_spec.2 0).1
  have hsub_traj : Tendsto
      (linearDiffTraj ρ (fun _ ↦ E s - E (cutOffLp F hF s))) atTop
      (𝓝 (omegaLimit (sensoryUpdate B E s) 0 -
        omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0)) := by
    have hcongr : linearDiffTraj ρ (fun _ ↦ E s - E (cutOffLp F hF s)) =
        fun n ↦ sensoryTraj B E (fun _ ↦ s) n -
          sensoryTraj B E (fun _ ↦ cutOffLp F hF s) n := by
      funext n
      exact (sensoryTraj_sub_cutOff_eq_linearDiffTraj F hF ρ E (fun _ ↦ s) n).symm
    rw [hcongr]
    exact h_int_traj.sub h_circ_traj
  have hstat := (periodic_stationary_linearDiffTraj_tendsto hρ0.le hρ1
    (E s - E (cutOffLp F hF s))).2
  have hlim_eq : omegaLimit (sensoryUpdate B E s) 0 -
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 =
      (ρ / (1 - ρ)) • (E s - E (cutOffLp F hF s)) :=
    tendsto_nhds_unique hsub_traj hstat
  rw [hlim_eq, mul_smul]
  have hpos : 0 ≤ ρ / (1 - ρ) := div_nonneg hρ0.le (sub_pos.mpr hρ1).le
  exact smul_le_smul_of_nonneg_left hd hpos

/-- Counterexample for `\label{lem:quant-gap}` when period $m = 2$: with $S = \mathrm{Fin}\, 1$,
$\mu = \mathrm{count}$, $F = \mathrm{Set.univ}$, $H = \mathbb{R}$, $E = L^1.\mathrm{integralCLM}'$,
$\rho = 1 / 2$, $\delta = 1$, $v = 1$, and $s_t = 1$ at even $t \ge 2$ ($0$ otherwise), all
hypotheses hold, yet $\Delta_{2q} < \frac{1}{3} < \frac{2}{3} = \frac{\rho}{1 - \rho^2}\delta v$
with $\Delta_{2q} \to 1 / 3$ and $\Delta_{2q + 1} \to 2 / 3$, so $\Delta_n$ fails to converge and
$\liminf_n \Delta_n < \frac{\rho}{1 - \rho^2}\delta v$. -/
theorem counterexample_lem_quant_gap :
    let μ : Measure (Fin 1) := Measure.count
    let F : Set (Fin 1) := Set.univ
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    let ρ : ℝ := 1 / 2
    let B : ℝ → ℝ := fun z ↦ ρ * z
    let m : ℕ := 2
    ∃ s : ℕ → Lp ℝ 1 μ,
      (∀ t, 0 ≤ s t) ∧
      (∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u) ∧
      (∀ k : ℕ, 1 ≤ k → 1 ≤ E (s (k * m)) - E (cutOffLp F hF (s (k * m)))) ∧
      (∀ q : ℕ,
        sensoryTraj B E s (2 * q) - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) (2 * q) <
          1 / 3) ∧
      Tendsto (fun q ↦ sensoryTraj B E s (2 * q) -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) (2 * q)) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun q ↦ sensoryTraj B E s (2 * q + 1) -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) (2 * q + 1)) atTop
        (𝓝 (ρ / (1 - ρ ^ m) * 1 * 1)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun n ↦ sensoryTraj B E s n -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n) atTop (𝓝 L)) ∧
      Filter.liminf (fun n ↦ sensoryTraj B E s n -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n) atTop <
        ρ / (1 - ρ ^ m) * 1 * 1 := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  let ρ : ℝ := 1 / 2
  let B : ℝ → ℝ := fun z ↦ ρ * z
  let m : ℕ := 2
  have h1_mem : MemLp (fun _ : Fin 1 ↦ (1 : ℝ)) 1 μ := (memLp_top_const (1 : ℝ)).mono_exponent
    le_top
  let oneLp : Lp ℝ 1 μ := h1_mem.toLp (fun _ ↦ 1)
  have hone0 : 0 ≤ oneLp := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [Measure.ae_count_iff.mp h1_mem.coeFn_toLp i]
    norm_num
  have hE1 : E oneLp = 1 := by
    change L1.integralCLM' ℝ oneLp = 1
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn oneLp)]
    simp [oneLp, μ]
  have hE_pos : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u := fun u hu ↦ by
    change 0 ≤ L1.integralCLM' ℝ u
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral]
    exact integral_nonneg_of_ae ((Lp.coeFn_nonneg u).mpr hu)
  have hcut_zero : ∀ u : Lp ℝ 1 μ, cutOffLp F hF u = 0 := fun u ↦ by
    refine Lp.ext ?_
    filter_upwards [cutOffLp_ae F hF u, Lp.coeFn_zero ℝ 1 μ] with x hcut hzero
    rw [hcut, hzero]
    simp [F]
  let s : ℕ → Lp ℝ 1 μ := fun t ↦ if Even t ∧ 2 ≤ t then oneLp else 0
  have hs0 : ∀ t, 0 ≤ s t := fun t ↦ by
    dsimp [s]
    split_ifs
    · exact hone0
    · exact le_rfl
  have hd_val : ∀ t, E (s t) - E (cutOffLp F hF (s t)) =
      if Even t ∧ 2 ≤ t then (1 : ℝ) else 0 := fun t ↦ by
    rw [hcut_zero (s t), map_zero, sub_zero]
    dsimp [s]
    split_ifs
    · exact hE1
    · exact map_zero E
  have hd_ge : ∀ k : ℕ, 1 ≤ k → 1 ≤ E (s (k * m)) - E (cutOffLp F hF (s (k * m))) := by
    intro k hk
    rw [hd_val (k * m)]
    have hev : Even (k * m) := ⟨k, by dsimp [m]; ring⟩
    have hge2 : 2 ≤ k * m := by dsimp [m]; nlinarith
    simp [hev, hge2]
  let Δ : ℕ → ℝ := fun n ↦
    sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n
  have hΔ_eq : ∀ n, Δ n = linearDiffTraj ρ (fun t ↦ E (s t) - E (cutOffLp F hF (s t))) n :=
    fun n ↦ sensoryTraj_sub_cutOff_eq_linearDiffTraj F hF ρ E s n
  have hstep : ∀ n, Δ (n + 1) = (1 / 2 : ℝ) * (Δ n + if Even n ∧ 2 ≤ n then 1 else 0) :=
    fun n ↦ by
      rw [hΔ_eq (n + 1), linearDiffTraj_succ, hΔ_eq n, hd_val n, smul_eq_mul]
  have hclosed : ∀ q : ℕ,
      (q = 0 → Δ (2 * q) = 0) ∧
      (1 ≤ q → Δ (2 * q) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (q - 1))) := by
    intro q
    induction q with
    | zero =>
      refine ⟨fun _ ↦ by simp [Δ], fun h ↦ by omega⟩
    | succ q ih =>
      refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      rcases eq_or_ne q 0 with rfl | hq0
      · have h0 : Δ 0 = 0 := ih.1 rfl
        have h1 : Δ 1 = 0 := by rw [hstep 0, h0]; norm_num
        have h2 : Δ 2 = 0 := by rw [hstep 1, h1]; norm_num
        simpa using h2
      · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hprev := ih.2 hq1
        have h2q : 2 ≤ 2 * q := by omega
        have hev : Even (2 * q) := ⟨q, by ring⟩
        have hsucc1 : Δ (2 * q + 1) = (1 / 2 : ℝ) * (Δ (2 * q) + 1) := by
          rw [hstep (2 * q)]
          simp [hev, h2q]
        have hodd : ¬ Even (2 * q + 1) := by simp
        have hsucc2 : Δ (2 * (q + 1)) = (1 / 2 : ℝ) * Δ (2 * q + 1) := by
          rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, hstep (2 * q + 1)]
          simp [hodd]
        rw [hsucc2, hsucc1, hprev, Nat.add_sub_cancel]
        have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
        nth_rw 2 [hq_eq]
        rw [pow_succ']
        ring
  have heven_lt : ∀ q : ℕ, Δ (2 * q) < 1 / 3 := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [(hclosed 0).1 rfl]; norm_num
    · rw [(hclosed q).2 (Nat.one_le_iff_ne_zero.mpr hq0)]
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (q - 1) := by positivity
      linarith
  have heven_lim : Tendsto (fun q ↦ Δ (2 * q)) atTop (𝓝 (1 / 3)) := by
    have hpow : Tendsto (fun q : ℕ ↦ (1 / 4 : ℝ) ^ (q - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h0.comp (tendsto_sub_atTop_nat 1)
    have hlim_rhs : Tendsto (fun q : ℕ ↦ (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (q - 1)))
        atTop (𝓝 (1 / 3)) := by
      convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow) using 1
      norm_num
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact ((hclosed q).2 hq).symm
  have hodd_lim : Tendsto (fun q ↦ Δ (2 * q + 1)) atTop (𝓝 (ρ / (1 - ρ ^ m) * 1 * 1)) := by
    have htarget : ρ / (1 - ρ ^ m) * 1 * 1 = 2 / 3 := by dsimp [ρ, m]; norm_num
    rw [htarget]
    have hpow : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * (Δ (2 * q) + 1)) atTop (𝓝 (2 / 3)) := by
      convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (heven_lim.add (tendsto_const_nhds (x := (1 : ℝ)))) using 1
      norm_num
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have h2q : 2 ≤ 2 * q := by omega
    have hev : Even (2 * q) := ⟨q, by ring⟩
    rw [hstep (2 * q)]
    simp [hev, h2q]
  have hnot_lim : ¬ ∃ L : ℝ, Tendsto Δ atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h2 : Tendsto (fun q : ℕ ↦ 2 * q) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by omega⟩
    have h21 : Tendsto (fun q : ℕ ↦ 2 * q + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by omega⟩
    have h13 : (1 / 3 : ℝ) = L := tendsto_nhds_unique heven_lim (hL.comp h2)
    have h23 : (2 / 3 : ℝ) = L := by
      have hodd' : Tendsto (fun q ↦ Δ (2 * q + 1)) atTop (𝓝 (2 / 3)) := by
        have htarget : ρ / (1 - ρ ^ m) * 1 * 1 = 2 / 3 := by dsimp [ρ, m]; norm_num
        rwa [← htarget]
      exact tendsto_nhds_unique hodd' (hL.comp h21)
    linarith
  have hfreq : ∃ᶠ n in atTop, Δ n ≤ 1 / 3 := by
    rw [frequently_atTop]
    intro a
    exact ⟨2 * a, by omega, (heven_lt a).le⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop Δ :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ by
      rw [hΔ_eq]
      exact linearDiffTraj_nonneg (by norm_num) (fun t ↦ by
        rw [hd_val]
        split_ifs <;> norm_num) n⟩
  have hliminf_lt : Filter.liminf Δ atTop < ρ / (1 - ρ ^ m) * 1 * 1 := by
    have hle : Filter.liminf Δ atTop ≤ 1 / 3 := Filter.liminf_le_of_frequently_le hfreq hbdd
    have htarget : ρ / (1 - ρ ^ m) * 1 * 1 = 2 / 3 := by dsimp [ρ, m]; norm_num
    linarith
  exact ⟨s, hs0, hE_pos, hd_ge, heven_lt, heven_lim, hodd_lim, hnot_lim, hliminf_lt⟩

end PeriodicQuantGap

end Papers.arxiv_2508_10650
