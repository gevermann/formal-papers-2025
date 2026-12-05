module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Polynomial.Sturm.Tarski

import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm
import Mathlib.Analysis.MeanInequalities
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# RPCD Polynomial Expansions, Sturm Verification, and Finite-$m$ Bounds

Formalizes $\alpha, \beta, \gamma, \delta, T_1, T_2$, their closed-form identities (`eq:abcd`),
exact integer coefficient series (`secb.tex:523-631`), `lem:increasing` (`secb.tex:975-985`),
Sturm's theorem (`prop:sturm`, `sturm_theorem`) with the $m = 3$ worked example
(`secc.tex:150-204`), and an exact Bernstein positivity verifier proving all finite-$m$
inequalities (`secb.tex:654-659`, `secc.tex:10-15`), all under standard Lean axioms.

## Source correspondence

`eq:abcd` (`secb.tex:217-229`), `secb.tex:505-662`, `lem:increasing` (`secb.tex:974-985`), and
Appendix C (`secc.tex:1-206`) of `arXiv:2505.23152`.

## Formalization Notes

In `secc.tex:67-69`, `tau(n, s)` already divides by $n(n - 1)$, while `secc.tex:119, 129, 139`
divide by $m(m - 1)$ a second time. Consequently `secc.tex:153-204` prints
$1/4 - T_2(3, \sigma)/36 = -\sigma^6/9 + 2\sigma^5/9 - \sigma^4/9 - \sigma^2/18 + \sigma/9 + 7/36$
while labelling it $1/4 - T_2(3, \sigma)/6$ (`m3SeccPrintedPoly_ne_m3SturmPoly_zero`: at
$\sigma = 0$, $7/36 \ne -1/12$). Both $1/4 - T_2(3, \sigma)/6$ (`T2_m3_le_quarter_of_sturm`, also
having $V_{3/5} = V_1 = 3$) and all four finite-$m$ inequality families hold and are proved below.
-/

open scoped BigOperators Polynomial

namespace Papers.arxiv_2505_23152

public section

/-! ### Section 1: Explicit Definitions and Closed-Form Identities (`eq:abcd`) -/

/-- Partial geometric sum $s_n(\sigma) = \sum_{i=0}^{n-1} \sigma^i$. -/
def sSum (n : ℕ) (σ : ℝ) : ℝ := ∑ i : Fin n, σ ^ (i : ℕ)
theorem sSum_def (n : ℕ) (σ : ℝ) : sSum n σ = ∑ i : Fin n, σ ^ (i : ℕ) := by rfl

/-- Partial even-power geometric sum $t_n(\sigma) = \sum_{i=0}^{n-1} \sigma^{2i}$. -/
def tSum (n : ℕ) (σ : ℝ) : ℝ := ∑ i : Fin n, σ ^ (2 * (i : ℕ))
theorem tSum_def (n : ℕ) (σ : ℝ) : tSum n σ = ∑ i : Fin n, σ ^ (2 * (i : ℕ)) := by rfl

/-- Largest eigenvalue $L = n - (n - 1)\sigma$ of the permutation-invariant Hessian $A_n$. -/
def maxEigPi (n : ℕ) (σ : ℝ) : ℝ := (n : ℝ) - ((n : ℝ) - 1) * σ
theorem maxEigPi_def (n : ℕ) (σ : ℝ) : maxEigPi n σ = (n : ℝ) - ((n : ℝ) - 1) * σ := by rfl

/-- Polynomial $\alpha(n, \sigma) = \sum_{i=0}^{n-1} (1 - L\sigma^i)^2$ (`eq:abcd`). -/
def alphaVal (n : ℕ) (σ : ℝ) : ℝ := ∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ)) ^ 2
theorem alphaVal_def (n : ℕ) (σ : ℝ) :
    alphaVal n σ = ∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ)) ^ 2 := by rfl

/-- Polynomial $\beta(n, \sigma) = \sum_{i,j} C_{ij}^2$ (`eq:abcd`). -/
def betaVal (n : ℕ) (σ : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if (i : ℕ) < (j : ℕ) then -(1 - σ) * σ ^ (i : ℕ)
     else (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ))) ^ 2
theorem betaVal_def (n : ℕ) (σ : ℝ) :
    betaVal n σ = ∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) < (j : ℕ) then -(1 - σ) * σ ^ (i : ℕ)
       else (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ))) ^ 2 := by rfl

/-- Polynomial $\gamma(n, \sigma) = (\sum_{i=0}^{n-1} (1 - L\sigma^i))^2$ (`eq:abcd`). -/
def gammaVal (n : ℕ) (σ : ℝ) : ℝ := (∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ))) ^ 2
theorem gammaVal_def (n : ℕ) (σ : ℝ) :
    gammaVal n σ = (∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ))) ^ 2 := by rfl

/-- Polynomial $\delta(n, \sigma) = \sum_{i=0}^{n-1} (\sigma^n - \sigma^{i+1})^2$ (`eq:abcd`). -/
def deltaVal (n : ℕ) (σ : ℝ) : ℝ := ∑ i : Fin n, (σ ^ n - σ ^ ((i : ℕ) + 1)) ^ 2
theorem deltaVal_def (n : ℕ) (σ : ℝ) :
    deltaVal n σ = ∑ i : Fin n, (σ ^ n - σ ^ ((i : ℕ) + 1)) ^ 2 := by rfl

/-- Combined polynomial $T_1(n, \sigma) = n(\beta + \delta) - (\alpha + \gamma)$. -/
def T1Val (n : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) * (betaVal n σ + deltaVal n σ) - (alphaVal n σ + gammaVal n σ)
theorem T1Val_def (n : ℕ) (σ : ℝ) :
    T1Val n σ = (n : ℝ) * (betaVal n σ + deltaVal n σ) - (alphaVal n σ + gammaVal n σ) := by rfl

/-- Combined polynomial $T_2(n, \sigma) = (\alpha + \gamma) - (\beta + \delta)$. -/
def T2Val (n : ℕ) (σ : ℝ) : ℝ :=
  (alphaVal n σ + gammaVal n σ) - (betaVal n σ + deltaVal n σ)
theorem T2Val_def (n : ℕ) (σ : ℝ) :
    T2Val n σ = (alphaVal n σ + gammaVal n σ) - (betaVal n σ + deltaVal n σ) := by rfl

/-- At $\sigma = 1$, $L = 1$. -/
@[simp] theorem maxEigPi_one (n : ℕ) : maxEigPi n 1 = 1 := by unfold maxEigPi; ring
/-- At $\sigma = 1$, $\alpha(n, 1) = 0$. -/
@[simp] theorem alphaVal_one (n : ℕ) : alphaVal n 1 = 0 := by simp [alphaVal]
/-- At $\sigma = 1$, $\beta(n, 1) = 0$. -/
@[simp] theorem betaVal_one (n : ℕ) : betaVal n 1 = 0 := by simp [betaVal]
/-- At $\sigma = 1$, $\gamma(n, 1) = 0$. -/
@[simp] theorem gammaVal_one (n : ℕ) : gammaVal n 1 = 0 := by simp [gammaVal]
/-- At $\sigma = 1$, $\delta(n, 1) = 0$. -/
@[simp] theorem deltaVal_one (n : ℕ) : deltaVal n 1 = 0 := by simp [deltaVal]
/-- At $\sigma = 1$, $T_1(n, 1) = 0$. -/
@[simp] theorem T1Val_one (n : ℕ) : T1Val n 1 = 0 := by simp [T1Val]
/-- At $\sigma = 1$, $T_2(n, 1) = 0$. -/
@[simp] theorem T2Val_one (n : ℕ) : T2Val n 1 = 0 := by simp [T2Val]

/-- Closed form of $s_n(\sigma)$ for $\sigma \ne 1$. -/
theorem sSum_eq_div (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) : sSum n σ = (1 - σ ^ n) / (1 - σ) := by
  rw [sSum, Fin.sum_univ_eq_sum_range (fun i => σ ^ i), geom_sum_eq h1 n]
  have hne : 1 - σ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hne' : σ - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [hne, hne']; ring

/-- Closed form of $t_n(\sigma)$ for $\sigma \ne \pm 1$. -/
theorem tSum_eq_div (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    tSum n σ = (1 - σ ^ (2 * n)) / (1 - σ ^ 2) := by
  have hsq : σ ^ 2 ≠ 1 := fun h => by
    rcases mul_eq_zero.mp (by linarith : (σ - 1) * (σ + 1) = 0) with h' | h'
    · exact h1 (by linarith)
    · exact hm1 (by linarith)
  have hrew : tSum n σ = ∑ i ∈ Finset.range n, (σ ^ 2) ^ i := by
    rw [tSum, Fin.sum_univ_eq_sum_range (fun i => σ ^ (2 * i))]
    exact Finset.sum_congr rfl fun i _ => pow_mul σ 2 i
  rw [hrew, geom_sum_eq hsq n, ← pow_mul]
  have hne : 1 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
  have hne' : σ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq
  field_simp [hne, hne']; ring

/-- Closed-form expression for $\alpha(n, \sigma)$ (`eq:abcd`). -/
theorem alphaVal_eq_closed (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    alphaVal n σ = (n : ℝ) - 2 * maxEigPi n σ * ((1 - σ ^ n) / (1 - σ)) +
      (maxEigPi n σ) ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2)) := by
  have hterm : ∀ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ)) ^ 2 =
      1 - 2 * maxEigPi n σ * σ ^ (i : ℕ) + (maxEigPi n σ) ^ 2 * σ ^ (2 * (i : ℕ)) := fun i => by
    rw [mul_comm 2 (i : ℕ), pow_mul]; ring
  rw [alphaVal]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [← sSum, ← tSum, sSum_eq_div n h1, tSum_eq_div n h1 hm1]

/-- Closed-form expression for $\gamma(n, \sigma)$ (`eq:abcd`). -/
theorem gammaVal_eq_closed (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) :
    gammaVal n σ = (1 - 1 / (1 - σ) + ((n : ℝ) - 1 + 1 / (1 - σ)) * σ ^ n) ^ 2 := by
  have hsum : ∑ i : Fin n, (1 - maxEigPi n σ * σ ^ (i : ℕ)) =
      (n : ℝ) - maxEigPi n σ * sSum n σ := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]; rfl
  rw [gammaVal, hsum, sSum_eq_div n h1, maxEigPi]
  congr 1; field_simp [sub_ne_zero.mpr h1.symm]; ring

/-- Closed-form expression for $\delta(n, \sigma)$ (`eq:abcd`). -/
theorem deltaVal_eq_closed (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    deltaVal n σ = (n : ℝ) * σ ^ (2 * n) - 2 * σ ^ (n + 1) * ((1 - σ ^ n) / (1 - σ)) +
      σ ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2)) := by
  have hterm : ∀ i : Fin n, (σ ^ n - σ ^ ((i : ℕ) + 1)) ^ 2 =
      σ ^ (2 * n) - 2 * σ ^ (n + 1) * σ ^ (i : ℕ) + σ ^ 2 * σ ^ (2 * (i : ℕ)) := fun i => by
    rw [two_mul n, pow_add, pow_succ, pow_succ, two_mul (i : ℕ), pow_add]; ring
  rw [deltaVal]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← sSum, ← tSum, sSum_eq_div n h1, tSum_eq_div n h1 hm1]

/-- Closed-form expression for $\beta(n, \sigma)$ (`eq:abcd`). -/
theorem betaVal_eq_closed (n : ℕ) {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    betaVal n σ = (1 - σ) / (1 + σ) *
      (2 * (n : ℝ) - (n : ℝ) * σ ^ (2 * n) -
        2 * (1 - σ ^ (n + 1)) * ((1 - σ ^ n) / (1 - σ)) -
        σ ^ 2 * ((1 - σ ^ (2 * n)) / (1 - σ ^ 2))) := by
  have h1' : 1 - σ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hm1' : 1 + σ ≠ 0 := fun h => hm1 (by linarith)
  have hsq : 1 - σ ^ 2 ≠ 0 := by
    rw [show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring]; exact mul_ne_zero h1' hm1'
  have hinner : ∀ j : Fin n,
      (∑ i : Fin n, (if (i : ℕ) < (j : ℕ) then -(1 - σ) * σ ^ (i : ℕ)
         else (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ))) ^ 2) =
        (1 - σ) ^ 2 * (tSum n σ + (1 - 2 * σ ^ (j : ℕ)) * tSum (n - (j : ℕ)) σ) := fun j => by
    have hsplit : ∀ i : Fin n,
        (if (i : ℕ) < (j : ℕ) then -(1 - σ) * σ ^ (i : ℕ)
         else (1 - σ) * (σ ^ ((i : ℕ) - (j : ℕ)) - σ ^ (i : ℕ))) ^ 2 =
          (1 - σ) ^ 2 * σ ^ (2 * (i : ℕ)) + if (j : ℕ) ≤ (i : ℕ) then
            (1 - σ) ^ 2 * (1 - 2 * σ ^ (j : ℕ)) * σ ^ (2 * ((i : ℕ) - (j : ℕ))) else 0 := by
      intro i; by_cases hlt : (i : ℕ) < (j : ℕ)
      · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬((j : ℕ) ≤ (i : ℕ))),
          two_mul (i : ℕ), pow_add]; ring
      · have hle : (j : ℕ) ≤ (i : ℕ) := by omega
        have hpow : σ ^ (i : ℕ) = σ ^ (j : ℕ) * σ ^ ((i : ℕ) - (j : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [ite_eq_right hlt, ite_eq_left hle, two_mul (i : ℕ), pow_add,
          two_mul ((i : ℕ) - (j : ℕ)), pow_add, hpow]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [← tSum]
    have htail :
        (∑ i : Fin n, if (j : ℕ) ≤ (i : ℕ) then
            (1 - σ) ^ 2 * (1 - 2 * σ ^ (j : ℕ)) * σ ^ (2 * ((i : ℕ) - (j : ℕ))) else 0) =
          (1 - σ) ^ 2 * (1 - 2 * σ ^ (j : ℕ)) * tSum (n - (j : ℕ)) σ := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, tSum,
        Fin.sum_univ_eq_sum_range (fun k => σ ^ (2 * k))]
      congr 1
      refine Finset.sum_bij (fun i _ => (i : ℕ) - (j : ℕ))
        (fun i hi => Finset.mem_range.mpr (by simp at hi; omega))
        (fun _ hi₁ _ hi₂ heq => Fin.ext (by simp at hi₁ hi₂; omega))
        (fun k hk => ⟨⟨(j : ℕ) + k, by rw [Finset.mem_range] at hk; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_add_right _ _,
          by simp⟩)
        (fun _ _ => rfl)
    rw [htail]; ring
  rw [betaVal, Finset.sum_comm]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, tSum_eq_div _ h1 hm1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 :
      (∑ j : Fin n, (1 - 2 * σ ^ (j : ℕ)) * ((1 - σ ^ (2 * (n - (j : ℕ)))) / (1 - σ ^ 2))) =
        ((n : ℝ) - 2 * (1 - σ ^ (n + 1)) * sSum n σ - σ ^ 2 * tSum n σ) / (1 - σ ^ 2) := by
    simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]; congr 1
    have hterm : ∀ j : Fin n, (1 - 2 * σ ^ (j : ℕ)) * (1 - σ ^ (2 * (n - (j : ℕ)))) =
        1 - 2 * σ ^ (j : ℕ) - σ ^ 2 * σ ^ (2 * (j.rev : ℕ)) +
          2 * σ ^ (n + 1) * σ ^ (j.rev : ℕ) := fun j => by
      have hp1 : σ ^ (2 * (n - (j : ℕ))) = σ ^ 2 * σ ^ (2 * (j.rev : ℕ)) := by
        rw [show 2 * (n - (j : ℕ)) = 2 + 2 * (j.rev : ℕ) by simp only [Fin.val_rev]; omega, pow_add]
      have hp2 : σ ^ (j : ℕ) * σ ^ (2 * (n - (j : ℕ))) = σ ^ (n + 1) * σ ^ (j.rev : ℕ) := by
        rw [← pow_add, show (j : ℕ) + 2 * (n - (j : ℕ)) = (n + 1) + (j.rev : ℕ) by
          simp only [Fin.val_rev]; omega, pow_add]
      linear_combination -hp1 + 2 * hp2
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hrev_s : (∑ j : Fin n, σ ^ (j.rev : ℕ)) = sSum n σ :=
      Equiv.sum_comp Fin.revPerm (fun j : Fin n => σ ^ (j : ℕ))
    have hrev_t : (∑ j : Fin n, σ ^ (2 * (j.rev : ℕ))) = tSum n σ :=
      Equiv.sum_comp Fin.revPerm (fun j : Fin n => σ ^ (2 * (j : ℕ)))
    rw [hrev_s, hrev_t, ← sSum]; ring
  rw [hsum2, sSum_eq_div n h1, tSum_eq_div n h1 hm1]; field_simp [h1', hm1', hsq]; ring

/-! ### Section 2: Exact Polynomial Coefficient Series (`secb.tex:523-631`) -/

/-- Coefficient $a_k$ of $\sigma^k$ in $\alpha(n, \sigma)$ (`secb.tex:523-532`). -/
def aCoeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then m ^ 2 - m
  else if k < n then if k % 2 = 1 then -2 * m ^ 2 + 2 * m - 2 else 2 * m ^ 2 - 2 * m - 1
  else if k = n then if n % 2 = 1 then -2 * (m - 1) ^ 2 else 2 * m ^ 2 - 1
  else if k < 2 * n then if k % 2 = 1 then -2 * m * (m - 1) else 2 * m ^ 2 - 2 * m + 1
  else if k = 2 * n then (m - 1) ^ 2 else 0

/-- Coefficient $b_k$ of $\sigma^k$ in $\beta(n, \sigma)$ (`secb.tex:556-563`). -/
def bCoeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then 2 * m - 2
  else if k = n then if n % 2 = 1 then -3 * m + 3 else 3 * m + 1
  else if k = 2 * n then m - 1
  else if k < 2 * n then if k % 2 = 1 then -(4 * m - 1 - (k : ℤ)) else 4 * m - 1 - (k : ℤ)
  else 0

/-- Coefficient $c_k$ of $\sigma^k$ in $\gamma(n, \sigma)$ (`secb.tex:575-581`). -/
def cCoeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then 0 else if k ≤ n then (k : ℤ) - 1
  else if k < 2 * n then 1 - (k : ℤ) else if k = 2 * n then (m - 1) ^ 2 else 0

/-- Coefficient $d_k$ of $\sigma^k$ in $\delta(n, \sigma)$ (`secb.tex:593-600`). -/
def dCoeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then 0 else if k ≤ n then if k % 2 = 1 then 0 else 1
  else if k < 2 * n then if k % 2 = 1 then -2 else -1 else if k = 2 * n then m - 1 else 0

/-- Coefficient $t_{1, k}$ of $\sigma^k$ in $T_1(n, \sigma)$ (`secb.tex:610-617`). -/
def t1Coeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then m ^ 2 - m
  else if k ≤ n then
    if k % 2 = 1 then (m - 1) * (k : ℤ) - 2 * m ^ 2 - m + 3
    else -(m + 1) * (k : ℤ) + 2 * m ^ 2 + 2 * m + 2
  else if k ≤ 2 * n then
    if k % 2 = 1 then (m + 1) * (k : ℤ) - 2 * m ^ 2 - 3 * m - 1
    else -(m - 1) * (k : ℤ) + 2 * m ^ 2 - 2
  else 0

theorem t1Coeff_def (n k : ℕ) :
    t1Coeff n k =
      if k = 0 then (n : ℤ) ^ 2 - (n : ℤ)
      else if k ≤ n then
        if k % 2 = 1 then ((n : ℤ) - 1) * (k : ℤ) - 2 * (n : ℤ) ^ 2 - (n : ℤ) + 3
        else -((n : ℤ) + 1) * (k : ℤ) + 2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) + 2
      else if k ≤ 2 * n then
        if k % 2 = 1 then ((n : ℤ) + 1) * (k : ℤ) - 2 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 1
        else -((n : ℤ) - 1) * (k : ℤ) + 2 * (n : ℤ) ^ 2 - 2
      else 0 := by rfl

/-- Coefficient $t_{2, k}$ of $\sigma^k$ in $T_2(n, \sigma)$ (`secb.tex:621-630`). -/
def t2Coeff (n k : ℕ) : ℤ :=
  let m : ℤ := n
  if k = 0 then m ^ 2 - 3 * m + 2
  else if k < n then
    if k % 2 = 1 then -2 * m ^ 2 + 6 * m - 4 else 2 * (k : ℤ) + 2 * m ^ 2 - 6 * m - 2
  else if k = n then if n % 2 = 1 then -2 * m ^ 2 + 8 * m - 6 else 2 * m ^ 2 - 2 * m - 4
  else if k ≤ 2 * n then
    if k % 2 = 1 then -2 * (k : ℤ) - 2 * m ^ 2 + 6 * m + 2 else 2 * m ^ 2 - 6 * m + 4
  else 0

theorem t2Coeff_def (n k : ℕ) :
    t2Coeff n k =
      if k = 0 then (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2
      else if k < n then
        if k % 2 = 1 then -2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) - 4
        else 2 * (k : ℤ) + 2 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 2
      else if k = n then
        if n % 2 = 1 then -2 * (n : ℤ) ^ 2 + 8 * (n : ℤ) - 6
        else 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) - 4
      else if k ≤ 2 * n then
        if k % 2 = 1 then -2 * (k : ℤ) - 2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) + 2
        else 2 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 4
      else 0 := by rfl

private lemma poly_eq_sum_of_nine_deltas {f : ℝ → ℝ} {c : ℕ → ℤ} {n : ℕ}
    (hf : Continuous f) (hc : ∀ k > 2 * n, c k = 0) (a b d : ℤ)
    (v0 v1 v2 vn vn1 vn2 v2n v2n1 v2n2 : ℤ)
    (hfac : ∀ s : ℝ, s ≠ 1 → s ≠ -1 → (a : ℝ) + (b : ℝ) * s + (d : ℝ) * s ^ 2 ≠ 0)
    (hstep : ∀ k, a * c k + b * (if 1 ≤ k then c (k - 1) else 0) +
        d * (if 2 ≤ k then c (k - 2) else 0) =
      (if k = 0 then v0 else 0) + (if k = 1 then v1 else 0) + (if k = 2 then v2 else 0) +
      (if k = n then vn else 0) + (if k = n + 1 then vn1 else 0) + (if k = n + 2 then vn2 else 0) +
      (if k = 2 * n then v2n else 0) + (if k = 2 * n + 1 then v2n1 else 0) +
      (if k = 2 * n + 2 then v2n2 else 0))
    (hclosed : ∀ s : ℝ, s ≠ 1 → s ≠ -1 →
      (v0 : ℝ) + (v1 : ℝ) * s + (v2 : ℝ) * s ^ 2 + (vn : ℝ) * s ^ n + (vn1 : ℝ) * s ^ (n + 1) +
        (vn2 : ℝ) * s ^ (n + 2) + (v2n : ℝ) * s ^ (2 * n) + (v2n1 : ℝ) * s ^ (2 * n + 1) +
        (v2n2 : ℝ) * s ^ (2 * n + 2) =
      ((a : ℝ) + (b : ℝ) * s + (d : ℝ) * s ^ 2) * f s) (σ : ℝ) :
    f σ = ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * σ ^ k := by
  have hne : ∀ s : ℝ, s ≠ 1 → s ≠ -1 →
      f s = ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k := fun s h1 hm1 => by
    have h0 : ∑ k ∈ Finset.range (2 * n + 3), (c k : ℝ) * s ^ k =
        ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hc (2 * n + 1) (by omega),
        hc (2 * n + 2) (by omega)]; simp
    have h1s : ∑ k ∈ Finset.range (2 * n + 3),
        ((if 1 ≤ k then c (k - 1) else 0 : ℤ) : ℝ) * s ^ k =
        s * ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Int.cast_zero, zero_mul, add_zero,
        Nat.le_add_left, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, hc (2 * n + 1) (by omega)]
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    have h2s : ∑ k ∈ Finset.range (2 * n + 3),
        ((if 2 ≤ k then c (k - 2) else 0 : ℤ) : ℝ) * s ^ k =
        s ^ 2 * ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
      simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, Int.cast_zero,
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ => by
        rw [ite_eq_left (by omega : 2 ≤ k + 1 + 1), show k + 1 + 1 - 2 = k by omega,
          pow_succ, pow_succ]; ring
    have hsum : ∑ k ∈ Finset.range (2 * n + 3),
        ((a * c k + b * (if 1 ≤ k then c (k - 1) else 0) +
          d * (if 2 ≤ k then c (k - 2) else 0) : ℤ) : ℝ) * s ^ k =
        ((a : ℝ) + (b : ℝ) * s + (d : ℝ) * s ^ 2) * f s := by
      rw [Finset.sum_congr rfl fun k _ => by rw [hstep k]]
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, apply_ite Int.cast, Int.cast_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, show 0 < 2 * n + 3 by omega,
        show 1 < 2 * n + 3 by omega, show 2 < 2 * n + 3 by omega, show n < 2 * n + 3 by omega,
        show n + 1 < 2 * n + 3 by omega, show n + 2 < 2 * n + 3 by omega,
        show 2 * n < 2 * n + 3 by omega, show 2 * n + 1 < 2 * n + 3 by omega,
        show 2 * n + 2 < 2 * n + 3 by omega, ↓reduceIte, pow_zero, mul_one, pow_one]
      exact (hclosed s h1 hm1).trans (by ring)
    simp_rw [Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, h0, h1s, h2s] at hsum
    exact (mul_left_cancel₀ (hfac s h1 hm1) (by linarith)).symm
  have hR : Continuous (fun s : ℝ => ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k) := by
    fun_prop
  have hpt : ∀ x dir : ℝ, (∀ m : ℕ, x + dir * (1 / ((m : ℝ) + 1)) ≠ 1 ∧
      x + dir * (1 / ((m : ℝ) + 1)) ≠ -1) →
      f x = ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * x ^ k := fun x dir h => by
    let u : ℕ → ℝ := fun m => x + dir * (1 / ((m : ℝ) + 1))
    have hu : Filter.Tendsto u Filter.atTop (nhds x) := by
      simpa [u] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := dir)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hfg : f ∘ u = (fun s : ℝ => ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * s ^ k) ∘ u :=
      funext fun m => hne (u m) (h m).1 (h m).2
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu)
      (hfg ▸ hR.continuousAt.tendsto.comp hu)
  by_cases h1 : σ = 1
  · subst h1; exact hpt 1 1 fun m => by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  · by_cases hm1 : σ = -1
    · subst hm1; exact hpt (-1) (-1) fun m => by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    · exact hne σ h1 hm1

/-- Exact polynomial expansion of $\alpha(n, \sigma)$ for $n \ge 2$ (`secb.tex:521-533`). -/
theorem alphaVal_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    alphaVal n σ = ∑ k ∈ Finset.range (2 * n + 1), (aCoeff n k : ℝ) * σ ^ k := by
  refine poly_eq_sum_of_nine_deltas (by unfold alphaVal maxEigPi; fun_prop)
    (fun k hk => by grind [aCoeff]) 1 0 (-1) ((n : ℤ) ^ 2 - n) (-2 * (n : ℤ) ^ 2 + 2 * n - 2)
    ((n : ℤ) ^ 2 - n - 1) (2 * (n : ℤ)) 2 (-2 * ((n : ℤ) - 1)) (-(n : ℤ) ^ 2)
    (2 * (n : ℤ) * (n - 1)) (-((n : ℤ) - 1) ^ 2) (fun s h1 hm1 => by
      push_cast; rw [show (1 : ℝ) + 0 * s + -1 * s ^ 2 = (1 - s) * (1 + s) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1.symm) (fun h => hm1 (by linarith)))
    (fun k => by grind (splits := 25) [aCoeff]) (fun s h1 hm1 => ?_) σ
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hsq : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    exact mul_ne_zero h1' (fun h => hm1 (by linarith))
  rw [alphaVal_eq_closed n h1 hm1, maxEigPi]; push_cast
  rw [pow_succ s n, pow_succ s (n + 1), pow_succ s (2 * n), pow_succ s (2 * n + 1)]
  field_simp [h1', hsq]; ring

/-- Exact polynomial expansion of $\beta(n, \sigma)$ for $n \ge 2$ (`secb.tex:554-564`). -/
theorem betaVal_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    betaVal n σ = ∑ k ∈ Finset.range (2 * n + 1), (bCoeff n k : ℝ) * σ ^ k := by
  have hL : Continuous (betaVal n) := by
    have ht : ∀ i j : Fin n, Continuous (fun s : ℝ =>
        (if (i : ℕ) < (j : ℕ) then -(1 - s) * s ^ (i : ℕ)
         else (1 - s) * (s ^ ((i : ℕ) - (j : ℕ)) - s ^ (i : ℕ))) ^ 2) := fun i j => by
      split_ifs <;> fun_prop
    unfold betaVal; fun_prop
  refine poly_eq_sum_of_nine_deltas hL (fun k hk => by grind [bCoeff]) 1 2 1
    (2 * (n : ℤ) - 2) (-2) (-2 * (n : ℤ) - 1) 2 4 2 (-(n : ℤ)) (-2) ((n : ℤ) - 1)
    (fun s _ hm1 => by
      push_cast; rw [show (1 : ℝ) + 2 * s + 1 * s ^ 2 = (1 + s) ^ 2 by ring]
      exact pow_ne_zero 2 (fun h => hm1 (by linarith)))
    (fun k => by grind (splits := 25) [bCoeff]) (fun s h1 hm1 => ?_) σ
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hm1' : 1 + s ≠ 0 := fun h => hm1 (by linarith)
  have hsq : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; exact mul_ne_zero h1' hm1'
  rw [betaVal_eq_closed n h1 hm1]; push_cast
  rw [pow_succ s n, pow_succ s (n + 1), two_mul n, pow_add s n n, pow_succ s (n + n),
    pow_succ s (n + n + 1)]
  field_simp [h1', hm1', hsq]; ring

/-- Exact polynomial expansion of $\gamma(n, \sigma)$ for $n \ge 2$ (`secb.tex:574-582`). -/
theorem gammaVal_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    gammaVal n σ = ∑ k ∈ Finset.range (2 * n + 1), (cCoeff n k : ℝ) * σ ^ k := by
  refine poly_eq_sum_of_nine_deltas (by unfold gammaVal maxEigPi; fun_prop)
    (fun k hk => by grind [cCoeff]) 1 (-2) 1 0 0 1 0 (-2 * (n : ℤ)) (2 * ((n : ℤ) - 1))
    ((n : ℤ) ^ 2) (-2 * (n : ℤ) * (n - 1)) (((n : ℤ) - 1) ^ 2) (fun s h1 _ => by
      push_cast; rw [show (1 : ℝ) + -2 * s + 1 * s ^ 2 = (1 - s) ^ 2 by ring]
      exact pow_ne_zero 2 (sub_ne_zero.mpr h1.symm))
    (fun k => by grind (splits := 25) [cCoeff]) (fun s h1 _ => ?_) σ
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [gammaVal_eq_closed n h1]; push_cast
  rw [pow_succ s n, pow_succ s (n + 1), two_mul n, pow_add s n n, pow_succ s (n + n),
    pow_succ s (n + n + 1)]
  field_simp [h1']; ring

/-- Exact polynomial expansion of $\delta(n, \sigma)$ for $n \ge 2$ (`secb.tex:585-601`). -/
theorem deltaVal_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    deltaVal n σ = ∑ k ∈ Finset.range (2 * n + 1), (dCoeff n k : ℝ) * σ ^ k := by
  refine poly_eq_sum_of_nine_deltas (by unfold deltaVal; fun_prop)
    (fun k hk => by grind [dCoeff]) 1 0 (-1) 0 0 1 0 (-2) (-2) (n : ℤ) 2 (1 - (n : ℤ))
    (fun s h1 hm1 => by
      push_cast; rw [show (1 : ℝ) + 0 * s + -1 * s ^ 2 = (1 - s) * (1 + s) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1.symm) (fun h => hm1 (by linarith)))
    (fun k => by grind (splits := 25) [dCoeff]) (fun s h1 hm1 => ?_) σ
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hsq : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    exact mul_ne_zero h1' (fun h => hm1 (by linarith))
  rw [deltaVal_eq_closed n h1 hm1]; push_cast
  rw [pow_succ s n, pow_succ s (n + 1), two_mul n, pow_add s n n, pow_succ s (n + n),
    pow_succ s (n + n + 1)]
  field_simp [h1', hsq]; ring

/-- Termwise relation $t_{1, k} = n(b_k + d_k) - (a_k + c_k)$ for $n \ge 2$ and $k \le 2n$. -/
theorem t1Coeff_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 * n) :
    t1Coeff n k = (n : ℤ) * (bCoeff n k + dCoeff n k) - (aCoeff n k + cCoeff n k) := by
  by_cases h2n : k = 2 * n
  · subst h2n
    simp [t1Coeff, aCoeff, bCoeff, cCoeff, dCoeff, show 2 * n ≠ 0 by omega,
      show ¬(2 * n ≤ n) by omega, show ¬(2 * n < n) by omega, show 2 * n ≠ n by omega,
      show (2 * n) % 2 = 0 by omega]; ring
  · grind [t1Coeff, aCoeff, bCoeff, cCoeff, dCoeff]

/-- Termwise relation $t_{2, k} = (a_k + c_k) - (b_k + d_k)$ for $n \ge 2$ and $k \le 2n$. -/
theorem t2Coeff_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 * n) :
    t2Coeff n k = (aCoeff n k + cCoeff n k) - (bCoeff n k + dCoeff n k) := by
  by_cases h2n : k = 2 * n
  · subst h2n
    simp [t2Coeff, aCoeff, bCoeff, cCoeff, dCoeff, show 2 * n ≠ 0 by omega,
      show ¬(2 * n < n) by omega, show ¬(2 * n ≤ n) by omega, show 2 * n ≠ n by omega,
      show (2 * n) % 2 = 0 by omega]; ring
  · grind [t2Coeff, aCoeff, bCoeff, cCoeff, dCoeff]

/-- Exact polynomial expansion of $T_1(n, \sigma)$ for $n \ge 2$ (`secb.tex:605, 610-617`). -/
theorem T1Val_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    T1Val n σ = ∑ k ∈ Finset.range (2 * n + 1), (t1Coeff n k : ℝ) * σ ^ k := by
  rw [T1Val, alphaVal_eq_sum hn, betaVal_eq_sum hn, gammaVal_eq_sum hn, deltaVal_eq_sum hn,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [t1Coeff_eq hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring

/-- Exact polynomial expansion of $T_2(n, \sigma)$ for $n \ge 2$ (`secb.tex:606, 621-630`). -/
theorem T2Val_eq_sum {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    T2Val n σ = ∑ k ∈ Finset.range (2 * n + 1), (t2Coeff n k : ℝ) * σ ^ k := by
  rw [T2Val, alphaVal_eq_sum hn, betaVal_eq_sum hn, gammaVal_eq_sum hn, deltaVal_eq_sum hn,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [t2Coeff_eq hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring

/-! ### Section 3: Monotonicity Lemma (`lem:increasing`, `secb.tex:975-985`) -/

/-- `lem:increasing` (`secb.tex:975-985`): $(1 + c / n)^n$ is increasing in $n \ge 1$ whenever
$n + c \ge 0$, proved via weighted AM-GM. -/
theorem one_add_div_pow_mono {c : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ (n : ℝ) + c) :
    (1 + c / (n : ℝ)) ^ n ≤ (1 + c / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hx : 0 ≤ 1 + c / (n : ℝ) := by
    rw [show 1 + c / (n : ℝ) = ((n : ℝ) + c) / (n : ℝ) by field_simp [hn_pos.ne']]
    exact div_nonneg hc hn_pos.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    zero_le_one hx (show 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) = 1 by
      field_simp [hn1_pos.ne']; ring)
  have hrhs : 1 / ((n : ℝ) + 1) * 1 + (n : ℝ) / ((n : ℝ) + 1) * (1 + c / (n : ℝ)) =
      1 + c / ((n + 1 : ℕ) : ℝ) := by push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  rw [Real.one_rpow, one_mul, hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hamgm (n + 1)
  have hlhs : ((1 + c / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (n + 1) =
      (1 + c / (n : ℝ)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    push_cast; rw [div_mul_cancel₀ _ hn1_pos.ne', Real.rpow_natCast]
  rwa [hlhs] at hpow

/-- Iterated `lem:increasing`: for $1 \le m \le n$ and $m + c \ge 0$,
$(1 + c / m)^m \le (1 + c / n)^n$. -/
theorem one_add_div_pow_le_of_le {c : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hc : 0 ≤ (m : ℝ) + c) : (1 + c / (m : ℝ)) ^ m ≤ (1 + c / (n : ℝ)) ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    exact ih.trans (one_add_div_pow_mono (hm.trans hmk) (by linarith))

/-- Corollary of `lem:increasing` for $(1 - \sigma / m)^{2m}$. -/
theorem one_sub_div_pow_two_mul_le_of_le {σ : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hσ : σ ≤ (m : ℝ)) : (1 - σ / (m : ℝ)) ^ (2 * m) ≤ (1 - σ / (n : ℝ)) ^ (2 * n) := by
  have hbase : 0 ≤ 1 - σ / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]; exact hσ
  have hmono := one_add_div_pow_le_of_le (c := -σ) hm hmn (by linarith)
  simp only [neg_div, ← sub_eq_add_neg] at hmono
  rw [mul_comm 2 m, pow_mul, mul_comm 2 n, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hbase m) hmono 2

/-- Corollary of `lem:increasing` for $(1 - 1 / m)^m$. -/
theorem one_sub_inv_pow_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (1 - 1 / (m : ℝ)) ^ m ≤ (1 - 1 / (n : ℝ)) ^ n := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  simpa [neg_div, ← sub_eq_add_neg] using one_add_div_pow_le_of_le (c := -1) hm hmn (by linarith)

/-! ### Section 4: Sturm's Theorem (`prop:sturm`) and the $m = 3$ Example (`secc.tex:150-204`) -/

/-- `prop:sturm` (`secb.tex:635-649`): Sturm's root-counting theorem over $\mathbb{R}$, wrapping
`TauCeti.Sturm.card_roots_toFinset`. -/
theorem sturm_theorem (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card :=
  TauCeti.Sturm.card_roots_toFinset p hab ha hb

/-- Inequality principle (`secb.tex:651`): if a polynomial has $V_a - V_b = 0$, does not vanish at
$a, b$, and is positive at one endpoint, then it is nonnegative on $[a, b]$. -/
theorem poly_nonneg_on_Icc_of_sturm (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0)
    (hV : (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b = 0)
    (hpos : 0 < p.eval a ∨ 0 < p.eval b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x := by
  have hp0 : p ≠ 0 := fun h => ha (by simp [h])
  have hcard : (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card = 0 := by
    have := sturm_theorem p hab ha hb; omega
  have hno_root : ∀ r ∈ Set.Icc a b, p.eval r ≠ 0 := fun r hr hzero => by
    rcases eq_or_lt_of_le hr.1 with rfl | hlt1; · exact ha hzero
    rcases eq_or_lt_of_le hr.2 with rfl | hlt2; · exact hb hzero
    have hmem : r ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b) :=
      Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hzero), hlt1, hlt2⟩
    exact absurd (Finset.card_pos.mpr ⟨r, hmem⟩) (by omega)
  intro x hx; by_contra hneg; push Not at hneg
  rcases hpos with hpa | hpb
  · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx.1 p.continuous.continuousOn ⟨hneg.le, hpa.le⟩
    exact hno_root c ⟨hc.1, hc.2.trans hx.2⟩ hce
  · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx.2 p.continuous.continuousOn ⟨hneg.le, hpb.le⟩
    exact hno_root c ⟨hx.1.trans hc.1, hc.2⟩ hce

private def qSign (q : ℚ) : SignType :=
  match q.num with | Int.ofNat 0 => 0 | Int.ofNat (_ + 1) => 1 | Int.negSucc _ => -1

private def qSignVarGo : SignType → List SignType → ℕ
  | _, [] => 0 | prev, 0 :: t => qSignVarGo prev t | 0, s :: t => qSignVarGo s t
  | prev, s :: t => (if prev == s then 0 else 1) + qSignVarGo s t

private def polySignVarAt (cs : List (List ℚ)) (x : ℚ) : ℕ :=
  qSignVarGo 0 (cs.map fun p => qSign (Polynomial.polyEval p x))

private lemma qSign_eq_sign (q : ℚ) : qSign q = SignType.sign q := by
  cases h : q.num with
  | ofNat n => cases n with
    | zero => simp [qSign, Rat.num_eq_zero.mp h]
    | succ n =>
      rw [qSign, h, sign_pos (Rat.num_pos.mp (h ▸ Nat.cast_pos.mpr (Nat.succ_pos n)))]
  | negSucc n => rw [qSign, h, sign_neg (Rat.num_neg.mp (h ▸ Int.negSucc_lt_zero n))]

private lemma qSignVarGo_eq :
    ∀ (prev : SignType) (l : List SignType), qSignVarGo prev l = List.signVariations (prev :: l)
  | _, [] => by simp [qSignVarGo]
  | prev, s :: t => by
    by_cases hs : s = 0
    · subst hs; cases prev <;> simp [qSignVarGo, List.signVariations_zero_cons,
        List.signVariations_cons_zero_cons, qSignVarGo_eq]
    · by_cases hp : prev = 0
      · subst hp; cases s <;>
          simp [qSignVarGo, List.signVariations_zero_cons, qSignVarGo_eq]
      · have := List.signVariations_cons_cons_of_ne_zero t hp hs
        cases prev <;> cases s <;> simp_all [qSignVarGo, qSignVarGo_eq, Nat.add_comm]

private lemma polySignVarAt_sturm_eq (l : List ℚ) (x : ℚ) :
    polySignVarAt (Polynomial.polySturmSeq l (Polynomial.polyDeriv l)) x =
      TauCeti.Sturm.signVariationsAt
        (Polynomial.sturmSeq ((Polynomial.ratListToPoly l).map (Rat.castHom ℝ))
          ((Polynomial.ratListToPoly l).map (Rat.castHom ℝ)).derivative) (x : ℝ) := by
  set pQ : ℚ[X] := Polynomial.ratListToPoly l
  rw [Polynomial.derivative_map, Polynomial.sturmSeq_map, show (x : ℝ) = Rat.castHom ℝ x from rfl,
    TauCeti.Sturm.signVariationsAt_map _ (Rat.castHom ℝ) Rat.cast_strictMono x,
    ← Polynomial.ratListToPoly_polyDeriv, ← Polynomial.map_ratListToPoly_polySturmSeq,
    polySignVarAt, qSignVarGo_eq, List.signVariations_zero_cons,
    TauCeti.Sturm.signVariationsAt_def]
  apply List.signVariations_congr
  simp only [List.map_map, Function.comp_def, Polynomial.eval_ratListToPoly]
  exact List.map_congr_left fun q _ => by
    rw [qSign_eq_sign]; cases SignType.sign (Polynomial.polyEval q x) <;> rfl

/-- The exact degree-6 polynomial $1/4 - T_2(3, \sigma) / 6$ for the $m = 3$ Sturm example. -/
noncomputable def m3SturmPoly : ℝ[X] :=
  Polynomial.C (-1 / 12 : ℝ) + Polynomial.C (2 / 3) * Polynomial.X +
    Polynomial.C (-1 / 3) * Polynomial.X ^ 2 + Polynomial.C (-2 / 3) * Polynomial.X ^ 4 +
    Polynomial.C (4 / 3) * Polynomial.X ^ 5 + Polynomial.C (-2 / 3) * Polynomial.X ^ 6

/-- `m3SturmPoly` evaluates to $1/4 - T_2(3, \sigma) / 6$. -/
theorem m3SturmPoly_eval (σ : ℝ) : m3SturmPoly.eval σ = 1 / 4 - T2Val 3 σ / 6 := by
  rw [T2Val_eq_sum (by omega : 2 ≤ 3)]
  simp only [m3SturmPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    t2Coeff, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]; norm_num; ring

private lemma m3SturmPoly_eq_ratList :
    m3SturmPoly = (Polynomial.ratListToPoly
      [mkRat (-1) 12, mkRat 2 3, mkRat (-1) 3, 0, mkRat (-2) 3, mkRat 4 3, mkRat (-2) 3]).map
        (Rat.castHom ℝ) := by
  simp only [m3SturmPoly, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_zero, map_zero, Rat.coe_castHom]; norm_num; ring

/-- Sturm sign-variation count $V_{3/5} = 3$ for $p_0(\sigma) = 1/4 - T_2(3, \sigma)/6$. -/
theorem m3SturmPoly_signVariations_left :
    TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq m3SturmPoly m3SturmPoly.derivative)
      (3 / 5 : ℝ) = 3 := by
  rw [m3SturmPoly_eq_ratList, show (3 / 5 : ℝ) = ((mkRat 3 5 : ℚ) : ℝ) by norm_num,
    ← polySignVarAt_sturm_eq]; decide

/-- Sturm sign-variation count $V_1 = 3$ for $p_0(\sigma) = 1/4 - T_2(3, \sigma)/6$. -/
theorem m3SturmPoly_signVariations_right :
    TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq m3SturmPoly m3SturmPoly.derivative)
      (1 : ℝ) = 3 := by
  rw [m3SturmPoly_eq_ratList, show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
    ← polySignVarAt_sturm_eq]; decide

/-- Worked $m = 3$ Sturm verification (`secc.tex:150-204`): $T_2(3, \sigma)/6 \le 1/4$ on
$[3/5, 1]$, proved directly from `sturm_theorem` via $V_{3/5} = V_1 = 3$. -/
theorem T2_m3_le_quarter_of_sturm :
    ∀ σ ∈ Set.Icc (3 / 5 : ℝ) 1, T2Val 3 σ / 6 ≤ 1 / 4 := by
  have hV :
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq m3SturmPoly m3SturmPoly.derivative)
        (3 / 5 : ℝ) : ℤ) -
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq m3SturmPoly m3SturmPoly.derivative)
        (1 : ℝ) = 0 := by
    rw [m3SturmPoly_signVariations_left, m3SturmPoly_signVariations_right]; norm_num
  have ha : m3SturmPoly.eval (3 / 5 : ℝ) = 34283 / 187500 := by simp [m3SturmPoly]; norm_num
  have hb : m3SturmPoly.eval (1 : ℝ) = 1 / 4 := by simp [m3SturmPoly]; norm_num
  have hnn := poly_nonneg_on_Icc_of_sturm m3SturmPoly (by norm_num : (3 / 5 : ℝ) < 1)
    (by rw [ha]; norm_num) (by rw [hb]; norm_num) hV (Or.inr (by rw [hb]; norm_num))
  intro σ hσ; have h := hnn σ hσ; rw [m3SturmPoly_eval] at h; linarith

/-- The double-divided polynomial $-\sigma^6/9 + 2\sigma^5/9 - \sigma^4/9 - \sigma^2/18 + \sigma/9
+ 7/36$ printed in `secc.tex:153`. -/
noncomputable def m3SeccPrintedPoly : ℝ[X] :=
  Polynomial.C (7 / 36 : ℝ) + Polynomial.C (1 / 9) * Polynomial.X +
    Polynomial.C (-1 / 18) * Polynomial.X ^ 2 + Polynomial.C (-1 / 9) * Polynomial.X ^ 4 +
    Polynomial.C (2 / 9) * Polynomial.X ^ 5 + Polynomial.C (-1 / 9) * Polynomial.X ^ 6

/-- The printed polynomial in `secc.tex:153` equals $1/4 - T_2(3, \sigma) / 36$. -/
theorem m3SeccPrintedPoly_eval (σ : ℝ) :
    m3SeccPrintedPoly.eval σ = 1 / 4 - T2Val 3 σ / 36 := by
  rw [T2Val_eq_sum (by omega : 2 ≤ 3)]
  simp only [m3SeccPrintedPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, t2Coeff, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]; norm_num; ring

/-- Counterexample witness at $\sigma = 0$ for the double-division typo in `secc.tex:153`:
$7/36 \ne -1/12 = 1/4 - T_2(3, 0)/6$. -/
theorem m3SeccPrintedPoly_ne_m3SturmPoly_zero :
    m3SeccPrintedPoly.eval 0 ≠ 1 / 4 - T2Val 3 0 / 6 := by
  rw [← m3SturmPoly_eval]; simp [m3SeccPrintedPoly, m3SturmPoly]; norm_num

/-! ### Section 5: Exact Bernstein Positivity Engine & Finite-$m$ Inequalities -/

/-- General Bernstein-basis positivity on $[a, b]$: any nonnegative combination of degree-$d$
Bernstein basis polynomials on $[a, b]$ is nonnegative throughout $[a, b]$. -/
theorem bernstein_sum_nonneg {d : ℕ} {a b : ℝ} (hab : a < b) (c : Fin (d + 1) → ℝ)
    (hc : ∀ j, 0 ≤ c j) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ ∑ j : Fin (d + 1), c j * (Nat.choose d j : ℝ) *
      ((x - a) / (b - a)) ^ (j : ℕ) * ((b - x) / (b - a)) ^ (d - (j : ℕ)) := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
  have h2 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hab).le
  have h3 : 0 ≤ c j := hc j
  positivity

/-- Elementwise addition of integer coefficient lists. -/
@[expose] def intListAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: intListAdd xs ys
/-- Elementwise subtraction of integer coefficient lists. -/
@[expose] def intListSub (xs ys : List ℤ) : List ℤ := intListAdd xs (ys.map (-·))
/-- Multiply a homogeneous bivariate polynomial $\sum_j b_j u^{d-j} v^j$ by $a u + b v$. -/
@[expose] def mulLinHom (a b : ℤ) (xs : List ℤ) : List ℤ :=
  intListAdd (xs.map (a * ·) ++ [0]) (0 :: xs.map (b * ·))
/-- Homogeneous evaluation $\sum_{j=0}^{d} b_j u^{d-j} v^j$ of a list of length $d + 1$. -/
def evalHom : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0 | b :: bs, u, v => (b : ℝ) * u ^ bs.length + v * evalHom bs u v
/-- Horner evaluation $\sum_{k=0}^d c_k x^k$ of an integer coefficient list. -/
def evalIntPoly : List ℤ → ℝ → ℝ
  | [], _ => 0 | c :: cs, x => (c : ℝ) + x * evalIntPoly cs x
@[simp] theorem evalIntPoly_nil (x : ℝ) : evalIntPoly [] x = 0 := by rfl
@[simp] theorem evalIntPoly_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    evalIntPoly (c :: cs) x = (c : ℝ) + x * evalIntPoly cs x := by rfl
/-- Integer polynomial multiplication on coefficient lists. -/
def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: ps, qs => intListAdd (qs.map (a * ·)) (0 :: intPolyMul ps qs)
/-- Integer polynomial exponentiation on coefficient lists. -/
def intPolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1] | k + 1 => intPolyMul p (intPolyPow p k)
/-- Recursive helper returning `(scaledBernstein, scaledUnitPow)` for `toHomBernstein`. -/
@[expose] def toHomBernsteinAux (p r q : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], []) | [c] => ([c], [1])
  | c :: c' :: cs =>
    let res := toHomBernsteinAux p r q (c' :: cs)
    let powQ' := mulLinHom q q res.2
    (intListAdd (powQ'.map (c * ·)) (mulLinHom p r res.1), powQ')
/-- Compute $q^d$-scaled Bernstein coefficients $[B_0, \dots, B_d]$ of a degree-$d$ integer
polynomial `l` on $[p/q, r/q]$: $q^d l(x) = \sum_{j=0}^d B_j (1-t)^{d-j} t^j$. -/
@[expose] def toHomBernstein (p r q : ℤ) (l : List ℤ) : List ℤ := (toHomBernsteinAux p r q l).1

private lemma evalHom_nonneg {bs : List ℤ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbs : bs.all (fun b => decide (0 ≤ b)) = true) : 0 ≤ evalHom bs u v := by
  induction bs with
  | nil => simp [evalHom]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbs
    have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbs.1
    have := ih hbs.2; rw [evalHom]; positivity

private lemma length_intListAdd_eq {xs ys : List ℤ} (h : xs.length = ys.length) :
    (intListAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [intListAdd]
  | cons _ _ ih => cases ys with
    | nil => simp at h | cons _ _ => simp [intListAdd, ih (by simpa using h)]

private lemma evalHom_intListAdd {xs ys : List ℤ} (h : xs.length = ys.length) (u v : ℝ) :
    evalHom (intListAdd xs ys) u v = evalHom xs u v + evalHom ys u v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [intListAdd, evalHom]
  | cons _ xs ih => cases ys with
    | nil => simp at h
    | cons _ ys =>
      have hlen : xs.length = ys.length := by simpa using h
      simp only [intListAdd, evalHom, length_intListAdd_eq hlen, hlen, ih hlen, Int.cast_add]; ring

private lemma evalHom_map_mul (a : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHom (xs.map (a * ·)) u v = (a : ℝ) * evalHom xs u v := by
  induction xs with
  | nil => simp [evalHom]
  | cons _ _ ih => simp only [List.map_cons, evalHom, List.length_map, ih, Int.cast_mul]; ring

private lemma evalHom_append_zero (xs : List ℤ) (u v : ℝ) :
    evalHom (xs ++ [0]) u v = u * evalHom xs u v := by
  induction xs with
  | nil => simp [evalHom]
  | cons _ _ ih =>
    simp only [List.cons_append, evalHom, List.length_append, List.length_singleton, ih, pow_succ]
    ring

private lemma evalHom_mulLinHom (a b : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHom (mulLinHom a b xs) u v = ((a : ℝ) * u + (b : ℝ) * v) * evalHom xs u v := by
  rw [mulLinHom, evalHom_intListAdd (by simp), evalHom_append_zero, evalHom_map_mul, evalHom,
    evalHom_map_mul]; simp only [Int.cast_zero, zero_mul, zero_add]; ring

private lemma toHomBernsteinAux_spec (p r q : ℤ) (u v x : ℝ) (huv : u + v = 1)
    (hx : (p : ℝ) * u + (r : ℝ) * v = (q : ℝ) * x) :
    ∀ l : List ℤ, l ≠ [] →
      (toHomBernsteinAux p r q l).1.length = l.length ∧
      (toHomBernsteinAux p r q l).2.length = l.length ∧
      evalHom (toHomBernsteinAux p r q l).2 u v = (q : ℝ) ^ (l.length - 1) ∧
      evalHom (toHomBernsteinAux p r q l).1 u v = (q : ℝ) ^ (l.length - 1) * evalIntPoly l x
  | [], h => (h rfl).elim
  | [c], _ => by simp [toHomBernsteinAux, evalHom]
  | c :: c' :: cs, _ => by
    obtain ⟨h1, h2, hpow, hacc⟩ :=
      toHomBernsteinAux_spec p r q u v x huv hx (c' :: cs) (List.cons_ne_nil _ _)
    have hp : (mulLinHom q q (toHomBernsteinAux p r q (c' :: cs)).2).length =
        (c' :: cs).length + 1 := by simp [mulLinHom, length_intListAdd_eq, h2]
    have ha : (mulLinHom p r (toHomBernsteinAux p r q (c' :: cs)).1).length =
        (c' :: cs).length + 1 := by simp [mulLinHom, length_intListAdd_eq, h1]
    have heq : ((mulLinHom q q (toHomBernsteinAux p r q (c' :: cs)).2).map (c * ·)).length =
        (mulLinHom p r (toHomBernsteinAux p r q (c' :: cs)).1).length := by
      rw [List.length_map, hp, ha]
    have hquv : (q : ℝ) * u + (q : ℝ) * v = (q : ℝ) := by rw [← mul_add, huv, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [toHomBernsteinAux]; rw [length_intListAdd_eq heq, List.length_map, hp]; rfl
    · simp only [toHomBernsteinAux]; rw [hp]; rfl
    · simp only [toHomBernsteinAux, evalHom_mulLinHom, hpow, hquv, List.length_cons,
        Nat.add_sub_cancel, pow_succ']
    · simp only [toHomBernsteinAux]
      rw [evalHom_intListAdd heq, evalHom_map_mul, evalHom_mulLinHom, evalHom_mulLinHom,
        hpow, hacc, hquv, hx]
      simp only [evalIntPoly, List.length_cons, Nat.add_sub_cancel, pow_succ']; ring

/-- Soundness of the integer homogeneous Bernstein verifier: if `toHomBernstein p r q l` has all
nonnegative entries (checkable by `decide`), then `evalIntPoly l x ≥ 0` on $[p/q, r/q]$. -/
theorem evalIntPoly_nonneg_of_bernstein {p r q : ℤ} (hq : 0 < q) (hpr : p < r)
    (l : List ℤ) (hl : l ≠ [])
    (hcert : (toHomBernstein p r q l).all (fun b => decide (0 ≤ b)) = true)
    {x : ℝ} (hx : x ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q)) : 0 ≤ evalIntPoly l x := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hprR : (0 : ℝ) < (r : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hpr)
  set u : ℝ := ((r : ℝ) - (q : ℝ) * x) / ((r : ℝ) - (p : ℝ))
  set v : ℝ := ((q : ℝ) * x - (p : ℝ)) / ((r : ℝ) - (p : ℝ))
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ((le_div_iff₀' hqR).mp hx.2)) hprR.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ((div_le_iff₀' hqR).mp hx.1)) hprR.le
  have huv : u + v = 1 := by simp only [u, v]; field_simp [hprR.ne']; ring
  have hlin : (p : ℝ) * u + (r : ℝ) * v = (q : ℝ) * x := by
    simp only [u, v]; field_simp [hprR.ne']; ring
  have hnn : 0 ≤ evalHom (toHomBernstein p r q l) u v := evalHom_nonneg hu hv hcert
  rw [toHomBernstein, (toHomBernsteinAux_spec p r q u v x huv hlin l hl).2.2.2] at hnn
  exact nonneg_of_mul_nonneg_right hnn (pow_pos hqR _)

private lemma evalIntPoly_intListAdd (xs ys : List ℤ) (x : ℝ) :
    evalIntPoly (intListAdd xs ys) x = evalIntPoly xs x + evalIntPoly ys x := by
  induction xs generalizing ys with
  | nil => simp [intListAdd]
  | cons _ _ ih => cases ys with
    | nil => simp [intListAdd]
    | cons _ _ => simp only [intListAdd, evalIntPoly, ih, Int.cast_add]; ring

private lemma evalIntPoly_map_mul (a : ℤ) (xs : List ℤ) (x : ℝ) :
    evalIntPoly (xs.map (a * ·)) x = (a : ℝ) * evalIntPoly xs x := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, evalIntPoly, ih, Int.cast_mul]; ring

private lemma evalIntPoly_intListSub (xs ys : List ℤ) (x : ℝ) :
    evalIntPoly (intListSub xs ys) x = evalIntPoly xs x - evalIntPoly ys x := by
  have hneg : ys.map (-·) = ys.map ((-1 : ℤ) * ·) := List.map_congr_left fun _ _ => by ring
  rw [intListSub, evalIntPoly_intListAdd, hneg, evalIntPoly_map_mul]; push_cast; ring

private lemma evalIntPoly_intPolyMul (xs ys : List ℤ) (x : ℝ) :
    evalIntPoly (intPolyMul xs ys) x = evalIntPoly xs x * evalIntPoly ys x := by
  induction xs with
  | nil => simp [intPolyMul]
  | cons _ _ ih =>
    simp only [intPolyMul, evalIntPoly_intListAdd, evalIntPoly_map_mul, evalIntPoly, ih,
      Int.cast_zero, zero_add]; ring

private lemma evalIntPoly_intPolyPow (p : List ℤ) (k : ℕ) (x : ℝ) :
    evalIntPoly (intPolyPow p k) x = (evalIntPoly p x) ^ k := by
  induction k with
  | zero => simp [intPolyPow]
  | succ _ ih => simp [intPolyPow, evalIntPoly_intPolyMul, ih, pow_succ']

private lemma evalIntPoly_map_range (f : ℕ → ℤ) (N : ℕ) (x : ℝ) :
    evalIntPoly ((List.range N).map f) x = ∑ k ∈ Finset.range N, (f k : ℝ) * x ^ k := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalIntPoly, ih (f ∘ Nat.succ),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, Function.comp_apply]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring

private lemma intListSub_ne_nil_of_right {xs ys : List ℤ} (hy : ys ≠ []) :
    intListSub xs ys ≠ [] := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons _ _ => cases xs <;> simp [intListSub, intListAdd]

private def case1Diff (coeff : ℕ → ℕ → ℤ) (m : ℕ) : List ℤ :=
  intListSub ((intPolyPow [(m : ℤ), -1] (2 * m)).map (((m : ℤ) * ((m : ℤ) - 1)) * ·))
    (((List.range (2 * m + 1)).map (coeff m)).map (((m : ℤ) ^ (2 * m)) * ·))

private def quarterDiff (coeff : ℕ → ℕ → ℤ) (m : ℕ) : List ℤ :=
  intListSub [(m : ℤ) * ((m : ℤ) - 1)] (((List.range (2 * m + 1)).map (coeff m)).map (4 * ·))

private lemma case1Diff_nonneg_on (val : ℕ → ℝ → ℝ) (coeff : ℕ → ℕ → ℤ) (m : ℕ) (hm : 2 ≤ m)
    (hval : ∀ σ, val m σ = ∑ k ∈ Finset.range (2 * m + 1), (coeff m k : ℝ) * σ ^ k)
    (hcert : (toHomBernstein 0 3 5 (case1Diff coeff m)).all (fun b => decide (0 ≤ b)) = true)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ (1 - σ / (m : ℝ)) ^ (2 * m) := by
  have hev := evalIntPoly_nonneg_of_bernstein (p := 0) (r := 3) (q := 5) (by omega) (by omega)
    (case1Diff coeff m) (intListSub_ne_nil_of_right (by simp [List.range_succ_eq_map])) hcert
    (by simpa using hσ)
  rw [case1Diff, evalIntPoly_intListSub, evalIntPoly_map_mul, evalIntPoly_map_mul,
    evalIntPoly_intPolyPow, evalIntPoly_map_range, ← hval,
    show evalIntPoly [(m : ℤ), -1] σ = (m : ℝ) - σ by simp; ring] at hev
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [div_le_iff₀ (mul_pos hm0 hm1),
    show (1 - σ / (m : ℝ)) ^ (2 * m) * ((m : ℝ) * ((m : ℝ) - 1)) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - σ) ^ (2 * m)) / (m : ℝ) ^ (2 * m) by
        rw [show 1 - σ / (m : ℝ) = ((m : ℝ) - σ) / (m : ℝ) by field_simp [hm0.ne'], div_pow]; ring,
    le_div_iff₀ (pow_pos hm0 _)]
  push_cast at hev; linarith

private lemma quarterDiff_nonneg_on (val : ℕ → ℝ → ℝ) (coeff : ℕ → ℕ → ℤ)
    {p r q : ℤ} (hq : 0 < q) (hpr : p < r) (m : ℕ) (hm : 2 ≤ m)
    (hval : ∀ σ, val m σ = ∑ k ∈ Finset.range (2 * m + 1), (coeff m k : ℝ) * σ ^ k)
    (hcert : (toHomBernstein p r q (quarterDiff coeff m)).all (fun b => decide (0 ≤ b)) = true)
    {σ : ℝ} (hσ : σ ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q)) :
    val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / 4 := by
  have hev := evalIntPoly_nonneg_of_bernstein hq hpr (quarterDiff coeff m)
    (intListSub_ne_nil_of_right (by simp [List.range_succ_eq_map])) hcert hσ
  rw [quarterDiff, evalIntPoly_intListSub, evalIntPoly_map_mul, evalIntPoly_map_range, ← hval,
    show evalIntPoly [(m : ℤ) * ((m : ℤ) - 1)] σ = (m : ℝ) * ((m : ℝ) - 1) by simp] at hev
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [div_le_iff₀ (mul_pos hm0 hm1)]; push_cast at hev; linarith

private lemma cert_case1_T1 : ([2, 3, 4, 5, 6].all fun m =>
    (toHomBernstein 0 3 5 (case1Diff t1Coeff m)).all (fun b => decide (0 ≤ b))) = true := by decide
private lemma cert_case1_T2 : ([2, 3, 4, 5, 6].all fun m =>
    (toHomBernstein 0 3 5 (case1Diff t2Coeff m)).all (fun b => decide (0 ≤ b))) = true := by decide
private lemma cert_case2_T1 : ([2, 3, 4, 5, 6, 7, 8, 9, 10].all fun m =>
    (toHomBernstein 3 4 5 (quarterDiff t1Coeff m)).all (fun b => decide (0 ≤ b))) = true := by
  decide
private lemma cert_case3a_T1 : ([2, 3, 4, 5, 6, 7, 8, 9, 10].all fun m =>
    (toHomBernstein 4 5 5 (quarterDiff t1Coeff m)).all (fun b => decide (0 ≤ b))) = true := by
  decide
private lemma cert_case3b_T1 : ([11, 12, 13, 14].all fun m =>
    (toHomBernstein 4 5 5 (quarterDiff t1Coeff m)).all (fun b => decide (0 ≤ b))) = true := by
  decide
private lemma cert_case4_T2 : ([2, 3, 4, 5, 6, 7, 8, 9, 10].all fun m =>
    (toHomBernstein 3 5 5 (quarterDiff t2Coeff m)).all (fun b => decide (0 ≤ b))) = true := by
  decide

/-- Small-dimension polynomial bound for $T_1$ (`secb.tex:655`, `secc.tex:11`):
$T_1(m, \sigma)/(m(m-1)) \le (1 - \sigma/n)^{2n}$ for $2 \le m \le n \le 6$ and
$\sigma \in (0, 3/5]$. -/
theorem T1_small_le_rcd {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ 6)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T1Val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ (1 - σ / (n : ℝ)) ^ (2 * n) := by
  have hmem : m ∈ [2, 3, 4, 5, 6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := case1Diff_nonneg_on T1Val t1Coeff m hm (T1Val_eq_sum hm)
    (List.all_eq_true.mp cert_case1_T1 m hmem) ⟨hσ.1.le, hσ.2⟩
  have hσm : σ ≤ (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [hσ.2]
  exact h1.trans (one_sub_div_pow_two_mul_le_of_le (by omega) hmn hσm)

/-- Small-dimension polynomial bound for $T_2$ (`secb.tex:655`, `secc.tex:11`):
$T_2(m, \sigma)/(m(m-1)) \le (1 - \sigma/n)^{2n}$ for $2 \le m \le n \le 6$ and
$\sigma \in (0, 3/5]$. -/
theorem T2_small_le_rcd {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ 6)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T2Val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ (1 - σ / (n : ℝ)) ^ (2 * n) := by
  have hmem : m ∈ [2, 3, 4, 5, 6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := case1Diff_nonneg_on T2Val t2Coeff m hm (T2Val_eq_sum hm)
    (List.all_eq_true.mp cert_case1_T2 m hmem) ⟨hσ.1.le, hσ.2⟩
  have hσm : σ ≤ (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [hσ.2]
  exact h1.trans (one_sub_div_pow_two_mul_le_of_le (by omega) hmn hσm)

/-- Small-dimension mid-$\sigma$ polynomial bound for $T_1$ (`secb.tex:656`, `secc.tex:12`):
$T_1(m, \sigma)/(m(m-1)) \le 1/4$ for $2 \le m \le 10$ and $\sigma \in [3/5, 4/5]$. -/
theorem T1_mid_le_quarter {m : ℕ} (hm : 2 ≤ m) (hm10 : m ≤ 10)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    T1Val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / 4 := by
  have hmem : m ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact quarterDiff_nonneg_on T1Val t1Coeff (p := 3) (r := 4) (q := 5) (by omega) (by omega) m hm
    (T1Val_eq_sum hm) (List.all_eq_true.mp cert_case2_T1 m hmem) (by simpa using hσ)

/-- Small-dimension large-$\sigma$ polynomial bound for $T_1$ (`secb.tex:657`, `secc.tex:13`):
$T_1(m, \sigma)/(m(m-1)) \le 1/4$ for $2 \le m \le 14$ and $\sigma \in [4/5, 1)$. -/
theorem T1_large_le_quarter {m : ℕ} (hm : 2 ≤ m) (hm14 : m ≤ 14)
    {σ : ℝ} (hσ : σ ∈ Set.Ico (4 / 5 : ℝ) 1) :
    T1Val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / 4 := by
  have hcert :
      (toHomBernstein 4 5 5 (quarterDiff t1Coeff m)).all (fun b => decide (0 ≤ b)) = true := by
    by_cases h10 : m ≤ 10
    · exact List.all_eq_true.mp cert_case3a_T1 m
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · exact List.all_eq_true.mp cert_case3b_T1 m
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  exact quarterDiff_nonneg_on T1Val t1Coeff (p := 4) (r := 5) (q := 5) (by omega) (by omega) m hm
    (T1Val_eq_sum hm) hcert ⟨by simpa using hσ.1, by norm_num; exact hσ.2.le⟩

/-- Small-dimension mid-to-large-$\sigma$ polynomial bound for $T_2$ (`secb.tex:658`,
`secc.tex:14`): $T_2(m, \sigma)/(m(m-1)) \le 1/4$ for $2 \le m \le 10$ and
$\sigma \in [3/5, 1)$. -/
theorem T2_mid_large_le_quarter {m : ℕ} (hm : 2 ≤ m) (hm10 : m ≤ 10)
    {σ : ℝ} (hσ : σ ∈ Set.Ico (3 / 5 : ℝ) 1) :
    T2Val m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / 4 := by
  have hmem : m ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact quarterDiff_nonneg_on T2Val t2Coeff (p := 3) (r := 5) (q := 5) (by omega) (by omega) m hm
    (T2Val_eq_sum hm) (List.all_eq_true.mp cert_case4_T2 m hmem)
    ⟨by simpa using hσ.1, by norm_num; exact hσ.2.le⟩

end

end Papers.arxiv_2505_23152
