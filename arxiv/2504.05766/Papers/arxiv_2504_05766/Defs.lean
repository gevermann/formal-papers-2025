module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Leppälä, "On raw moments of the
   binomial distribution", arXiv:2504.05766, https://arxiv.org/abs/2504.05766. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Distributions.Binomial

/-!
# Core Definitions for Raw Moments of the Binomial Distribution

This module defines the principal mathematical objects studied in Kalle Leppälä,
*On raw moments of the binomial distribution* (`arXiv:2504.05766`), built on canonical
`Mathlib` and `PaperLib` carriers:
- `binomialRawMoment n k p`: the `k`-th raw moment `𝔼(R^k)` of `R ~ ProbabilityTheory.binomial n p`.
- `stirlingWeight k n p j`: the summand `S(k, j) (n)_j p^j` in the Stirling-number expansion.
- `saddleChi τ`: the positive saddle point `χ(τ) = W₀(-e^(-1/τ)/τ) + 1/τ` (`moments.tex:177`).
- `psiLog β p τ`: the log-asymptote profile `ψ(τ)` (`moments.tex:203-205`).
- `optChi β p` and `optTau β p`: the optimal saddle parameters `χ₀, τ₀` (`moments.tex:96-97`).
- `optPsi β p`: the true asymptotic base `Ψ = exp(ψ(τ₀))`, repairing the missing `p^τ / e` factor
  in equation `(asymptote)` (`moments.tex:93`).
- `literalPsi β p`: the literal formula printed in equation `(asymptote)` (`moments.tex:93`),
  recorded to state its formal disproof in `MainTheorem.lean` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2504_05766

public section

open scoped unitInterval

/-- The `k`-th raw moment `𝔼(R^k)` of a binomial random variable `R ~ B(n, p)`
(`moments.tex:50-55`). -/
noncomputable def binomialRawMoment (n k : ℕ) (p : I) : ℝ :=
  ∫ x, (x : ℝ) ^ k ∂ProbabilityTheory.binomial n p

lemma binomialRawMoment_def (n k : ℕ) (p : I) :
    binomialRawMoment n k p = ∫ x, (x : ℝ) ^ k ∂ProbabilityTheory.binomial n p := by
  rfl

/-- The `j`-th term `S(k, j) · (n)_j · p^j` in the Stirling-number expansion of `𝔼(R^k)`
(`moments.tex:61-65`, `114`). -/
def stirlingWeight (k n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) * p ^ j

lemma stirlingWeight_def (k n : ℕ) (p : ℝ) (j : ℕ) :
    stirlingWeight k n p j = (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) * p ^ j := by
  rfl

/-- Stirling numbers of the second kind `S(k, j)` are positive for `1 ≤ j ≤ k`. -/
lemma stirlingSecond_pos {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    0 < Nat.stirlingSecond k j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj2
    · simp [Nat.stirlingSecond_one_right]
    · rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
      · simp [Nat.stirlingSecond_self]
      · rw [Nat.stirlingSecond_succ_left k j (by omega)]
        have hpos : 0 < Nat.stirlingSecond k j := ih (by omega) (by omega)
        have hmul : 0 < j * Nat.stirlingSecond k j := Nat.mul_pos (by omega) hpos
        omega

@[simp]
lemma stirlingWeight_zero_right (k n : ℕ) (p : ℝ) (hk : 1 ≤ k) :
    stirlingWeight k n p 0 = 0 := by
  rw [stirlingWeight_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Nat.stirlingSecond_succ_zero]

lemma stirlingWeight_nonneg {k n j : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ stirlingWeight k n p j := by
  rw [stirlingWeight_def]
  positivity

lemma stirlingWeight_pos {k n j : ℕ} {p : ℝ} (hj : 1 ≤ j) (hjk : j ≤ k) (hjn : j ≤ n)
    (hp : 0 < p) : 0 < stirlingWeight k n p j := by
  rw [stirlingWeight_def]
  have hS : 0 < Nat.stirlingSecond k j := stirlingSecond_pos hj hjk
  have hD : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr hjn
  positivity

/-- The positive real saddle point `χ(τ) = W₀(-e^(-1/τ)/τ) + 1/τ` for `τ ∈ (0, 1)`, solving
`χ e^χ / (e^χ - 1) = 1 / τ` (`moments.tex:172-178`, `207`). -/
noncomputable def saddleChi (τ : ℝ) : ℝ :=
  Real.lambertW (-Real.exp (-1 / τ) / τ) + 1 / τ

lemma saddleChi_def (τ : ℝ) :
    saddleChi τ = Real.lambertW (-Real.exp (-1 / τ) / τ) + 1 / τ := by
  rfl

/-- The logarithmic exponent function `ψ(τ)` governing `log(S(k, τk) (n)_{τk} p^{τk}) / k - log k`
(`moments.tex:203-205`). -/
noncomputable def psiLog (β p τ : ℝ) : ℝ :=
  τ * Real.log (Real.exp (saddleChi τ) - 1) - Real.log (saddleChi τ)
    + τ * Real.log (β / τ - 1) - β * Real.log (1 - τ / β) + τ * Real.log p - 1

lemma psiLog_def (β p τ : ℝ) :
    psiLog β p τ = τ * Real.log (Real.exp (saddleChi τ) - 1) - Real.log (saddleChi τ)
      + τ * Real.log (β / τ - 1) - β * Real.log (1 - τ / β) + τ * Real.log p - 1 := by
  rfl

/-- The exponentiated profile `exp(ψ(τ))` appearing in the ziggurat lower bound
(`moments.tex:239-259`). -/
noncomputable def psiExp (β p τ : ℝ) : ℝ :=
  Real.exp (psiLog β p τ)

lemma psiExp_def (β p τ : ℝ) :
    psiExp β p τ = Real.exp (psiLog β p τ) := by
  rfl

/-- The optimal saddle-point parameter `χ₀ = 1/β + W₀(e^(-1/β)(1 - p)/(β p))`
(`moments.tex:96`, `223`). -/
noncomputable def optChi (β p : ℝ) : ℝ :=
  1 / β + Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p))

lemma optChi_def (β p : ℝ) :
    optChi β p = 1 / β + Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) := by
  rfl

/-- The optimal ratio parameter `τ₀ = (β / (1 - p)) (1 / (β W₀(...) + 1) - p)`
(`moments.tex:97`, `224`). -/
noncomputable def optTau (β p : ℝ) : ℝ :=
  (β / (1 - p)) *
    (1 / (β * Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) + 1) - p)

lemma optTau_def (β p : ℝ) :
    optTau β p = (β / (1 - p)) *
      (1 / (β * Real.lambertW (Real.exp (-1 / β) * (1 - p) / (β * p)) + 1) - p) := by
  rfl

/-- The repaired asymptotic base `Ψ(β, p) = exp(ψ(τ₀))` for Theorem 1, restoring the `p^τ / e`
factor omitted when exponentiating `psiLog` into `moments.tex:93`. -/
noncomputable def optPsi (β p : ℝ) : ℝ :=
  (β ^ β * (Real.exp (optChi β p) - 1) ^ optTau β p * p ^ optTau β p) /
    (Real.exp 1 * optTau β p ^ optTau β p * (β - optTau β p) ^ (β - optTau β p) * optChi β p)

lemma optPsi_def (β p : ℝ) :
    optPsi β p = (β ^ β * (Real.exp (optChi β p) - 1) ^ optTau β p * p ^ optTau β p) /
      (Real.exp 1 * optTau β p ^ optTau β p * (β - optTau β p) ^ (β - optTau β p) *
        optChi β p) := by
  rfl

/-- The literal expression printed in equation `(asymptote)` (`moments.tex:93`), which omits the
factor `p^τ / e` from `exp(ψ(τ₀))`. Kept for stating the formal disproof in `MainTheorem.lean`. -/
noncomputable def literalPsi (β p : ℝ) : ℝ :=
  (β ^ β * (Real.exp (optChi β p) - 1) ^ optTau β p) /
    (optTau β p ^ optTau β p * (β - optTau β p) ^ (β - optTau β p) * optChi β p)

lemma literalPsi_def (β p : ℝ) :
    literalPsi β p = (β ^ β * (Real.exp (optChi β p) - 1) ^ optTau β p) /
      (optTau β p ^ optTau β p * (β - optTau β p) ^ (β - optTau β p) * optChi β p) := by
  rfl

end

end Papers.arxiv_2504_05766
