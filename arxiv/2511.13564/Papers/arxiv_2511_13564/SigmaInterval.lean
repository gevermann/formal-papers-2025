module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.HalfGraphBoundary
public import Papers.arxiv_2511_13564.SplitHalfGraph
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Achievable Degree-Sum Intervals and Non-$P$-Stability Corollaries

Formalizes the achievable degree-sum interval $I^x = [I^x_0, I^x_1]$ of split-half-graph
realizations (Definition 3.3), the resulting pointwise and infinite-family non-$P$-stability
corollaries (Corollary 3.4), and concrete nontrivial witnesses from Section 3.1 of Péter L. Erdős,
Gábor Lippner, Na'ama Nevo, and Lajos Soukup, *Any fully graphic region of degree sequences can be
sampled rapidly* (`arXiv:2511.13564v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.sigmaIntervalLo`, `Papers.arxiv_2511_13564.sigmaIntervalHi`,
  `Papers.arxiv_2511_13564.sigmaInterval`: the closed interval $I^x = [I^x_0, I^x_1]$ of
  achievable degree sums for split-half-graph realizations.
* `Papers.arxiv_2511_13564.exists_large_partialPP_of_mem_sigmaInterval`,
  `Papers.arxiv_2511_13564.exists_two_rpow_le_partialPP_of_mem_sigmaInterval`: pointwise
  perturbation-quotient lower bounds on `simpleRegion n σ c₁ c₂` when `σ ∈ I^x`.
* `Papers.arxiv_2511_13564.not_isPStable_of_mem_sigmaInterval`: infinite-family non-$P$-stability
  criterion along sequences `σ n ∈ I^{x n}` with super-polynomial $2^{r(n)/2}$.
* `Papers.arxiv_2511_13564.exists_splitHalfGraph_fin10_witness`,
  `Papers.arxiv_2511_13564.exists_not_isPStable_simpleRegion_witness`: concrete nontrivial
  witnesses on `Fin 10` and an infinite family.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, Section 3.1,
lines 1314–1325):
* Interval $I^x = [I^x_0, I^x_1]$ (`\label{eq:Ix}`, lines 1314–1321): `sigmaIntervalLo`,
  `sigmaIntervalHi`, `sigmaInterval`.
* Non-$P$-stability corollary (`\label{cor:sigmaint}`, lines 1323–1324):
  `exists_large_partialPP_of_mem_sigmaInterval`,
  `exists_two_rpow_le_partialPP_of_mem_sigmaInterval`, `not_isPStable_of_mem_sigmaInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Achievable degree-sum intervals and non-$P$-stability corollaries -/

section SigmaInterval

/-- Lower endpoint `I^x_0 = r^2 / 2 + x * (x + 2 * r - 1) + 2 * c₂ * (n - x - r)` of the
split-half-graph degree-sum interval. -/
noncomputable def sigmaIntervalLo (n r c₂ x : ℕ) : ℝ :=
  (r : ℝ) ^ 2 / 2 + (x : ℝ) * ((x : ℝ) + 2 * (r : ℝ) - 1) +
    2 * (c₂ : ℝ) * ((n : ℝ) - (x : ℝ) - (r : ℝ))

/-- Definitional equation for `sigmaIntervalLo`. -/
theorem sigmaIntervalLo_def (n r c₂ x : ℕ) :
    sigmaIntervalLo n r c₂ x =
      (r : ℝ) ^ 2 / 2 + (x : ℝ) * ((x : ℝ) + 2 * (r : ℝ) - 1) +
        2 * (c₂ : ℝ) * ((n : ℝ) - (x : ℝ) - (r : ℝ)) := by rfl

/-- Upper endpoint `I^x_1 = r^2 / 2 + x * (x + 2 * r - 1) + 2 * x * (c₁ - x - r + 1)` of the
split-half-graph degree-sum interval. -/
noncomputable def sigmaIntervalHi (r c₁ x : ℕ) : ℝ :=
  (r : ℝ) ^ 2 / 2 + (x : ℝ) * ((x : ℝ) + 2 * (r : ℝ) - 1) +
    2 * (x : ℝ) * ((c₁ : ℝ) - (x : ℝ) - (r : ℝ) + 1)

/-- Definitional equation for `sigmaIntervalHi`. -/
theorem sigmaIntervalHi_def (r c₁ x : ℕ) :
    sigmaIntervalHi r c₁ x =
      (r : ℝ) ^ 2 / 2 + (x : ℝ) * ((x : ℝ) + 2 * (r : ℝ) - 1) +
        2 * (x : ℝ) * ((c₁ : ℝ) - (x : ℝ) - (r : ℝ) + 1) := by rfl

/-- Closed degree-sum interval `I^x = [I^x_0, I^x_1]` of split-half-graph realizations. -/
noncomputable def sigmaInterval (n r c₁ c₂ x : ℕ) : Set ℝ :=
  Set.Icc (sigmaIntervalLo n r c₂ x) (sigmaIntervalHi r c₁ x)

/-- Definitional equation for `sigmaInterval`. -/
theorem sigmaInterval_def (n r c₁ c₂ x : ℕ) :
    sigmaInterval n r c₁ c₂ x = Set.Icc (sigmaIntervalLo n r c₂ x) (sigmaIntervalHi r c₁ x) := by
  rfl

/-- Membership in `sigmaInterval n r c₁ c₂ x`. -/
@[simp, grind =]
theorem mem_sigmaInterval_iff {n r c₁ c₂ x : ℕ} {s : ℝ} :
    s ∈ sigmaInterval n r c₁ c₂ x ↔ sigmaIntervalLo n r c₂ x ≤ s ∧ s ≤ sigmaIntervalHi r c₁ x := by
  rfl

/-- Natural-number evaluation of `sigmaIntervalLo` when `r = 2 * k`. -/
theorem sigmaIntervalLo_two_mul {n k c₂ x : ℕ} (hx : 1 ≤ x) (hxk : x + 2 * k ≤ n) :
    sigmaIntervalLo n (2 * k) c₂ x =
      ((2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * (c₂ * (n - x - 2 * k)) : ℕ) : ℝ) := by
  rw [sigmaIntervalLo_def, Nat.sub_sub]
  push_cast [Nat.cast_sub (by omega : 1 ≤ x + 4 * k), Nat.cast_sub hxk]
  ring

/-- Natural-number evaluation of `sigmaIntervalHi` when `r = 2 * k`. -/
theorem sigmaIntervalHi_two_mul {k c₁ x : ℕ} (hx : 1 ≤ x) (hxk : x + 2 * k ≤ c₁ + 1) :
    sigmaIntervalHi (2 * k) c₁ x =
      ((2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * (x * (c₁ + 1 - (x + 2 * k))) : ℕ) : ℝ) := by
  rw [sigmaIntervalHi_def]
  push_cast [Nat.cast_sub (by omega : 1 ≤ x + 4 * k), Nat.cast_sub hxk]
  ring

/-- Pointwise interval realization: for even `r` and even `σ` in `sigmaInterval n r c₁ c₂ x`
with `c₂ ≤ x ≤ c₁ + 1 - r`, `simpleRegion n σ c₁ c₂` contains a graphical sequence `D` whose
strict perturbation quotient dominates both `partialPPStrict (halfGraphSeq (r / 2))` and the
non-edge count `(n * (n - 1) - σ) / 2`. -/
theorem exists_large_partialPP_of_mem_sigmaInterval {n σ c₁ c₂ r x : ℕ}
    (heven_r : Even r) (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hc₁ : c₁ < n)
    (hx_lo : c₂ ≤ x) (hx_hi : x + r ≤ c₁ + 1) (heven_σ : Even σ)
    (hσ : (σ : ℝ) ∈ sigmaInterval n r c₁ c₂ x) :
    ∃ D ∈ simpleRegion n σ c₁ c₂, IsGraphical D ∧
      partialPPStrict (halfGraphSeq (r / 2)) ≤ partialPPStrict D ∧
      ((n * (n - 1) - σ : ℕ) : ℝ) / 2 ≤ partialPPStrict D := by
  obtain ⟨k, hk⟩ := heven_r
  have hrk : r = 2 * k := by omega
  subst hrk
  have hk_div : 2 * k / 2 = k := by omega
  rw [hk_div]
  have hx1 : 1 ≤ x := hc₂.trans hx_lo
  have hxk_n : x + 2 * k ≤ n := hx_hi.trans hc₁
  rw [mem_sigmaInterval_iff, sigmaIntervalLo_two_mul hx1 hxk_n,
    sigmaIntervalHi_two_mul hx1 hx_hi] at hσ
  have hlo : 2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * (c₂ * (n - x - 2 * k)) ≤ σ := by
    exact_mod_cast hσ.1
  have hhi : σ ≤ 2 * k ^ 2 + x * (x + 4 * k - 1) + 2 * (x * (c₁ + 1 - (x + 2 * k))) := by
    exact_mod_cast hσ.2
  let base := 2 * k ^ 2 + x * (x + 4 * k - 1)
  have heven_base : Even base := by
    dsimp [base]
    rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨k ^ 2 + m * (2 * m + 4 * k - 1), ?_⟩
      have : 2 * m = m + m := by ring
      rw [this]; ring
    · refine ⟨k ^ 2 + (2 * m + 1) * (m + 2 * k), ?_⟩
      rw [show 2 * m + 1 + 4 * k - 1 = 2 * m + 4 * k by omega]; ring
  obtain ⟨s, rfl⟩ := heven_σ
  obtain ⟨b, hb⟩ := heven_base
  let e := s - b
  have hσ_eq : s + s = base + 2 * e := by omega
  obtain ⟨D, hD_mem, hD_gr, hD_strict, _⟩ := exists_splitHalfGraph_in_simpleRegion
    hc₂ hc₁₂ hc₁ hx_lo hx_hi (e := e) (by omega) (by omega)
  rw [← hσ_eq] at hD_mem
  have hnonedge := nonedge_bound_partialPPStrict hD_gr
  rw [(mem_simpleRegion_iff.mp hD_mem).2.2] at hnonedge
  exact ⟨D, hD_mem, hD_gr, hD_strict, hnonedge⟩

/-- Exponential lower bound in `simpleRegion n σ c₁ c₂` when `6 ≤ r`, `Even r`, and
`(σ : ℝ) ∈ sigmaInterval n r c₁ c₂ x`, giving both `2 ^ (r / 2) ≤ partialPP D` and
`2 ^ ((r + 1) / 2) ≤ partialPP D`. -/
theorem exists_two_rpow_le_partialPP_of_mem_sigmaInterval {n σ c₁ c₂ r x : ℕ}
    (hr : 6 ≤ r) (heven_r : Even r) (hc₂ : 1 ≤ c₂) (hc₁ : c₁ < n)
    (hx_lo : c₂ ≤ x) (hx_hi : x + r ≤ c₁ + 1) (heven_σ : Even σ)
    (hσ : (σ : ℝ) ∈ sigmaInterval n r c₁ c₂ x) :
    ∃ D ∈ simpleRegion n σ c₁ c₂, IsGraphical D ∧
      (2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPPStrict D ∧
      (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤ partialPPStrict D ∧
      (2 : ℝ) ^ ((r : ℝ) / 2) ≤ partialPP D ∧
      (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 2) ≤ partialPP D := by
  have hc₁₂ : c₂ ≤ c₁ := by omega
  obtain ⟨D, hD_mem, hD_gr, hD_strict, _⟩ :=
    exists_large_partialPP_of_mem_sigmaInterval heven_r hc₂ hc₁₂ hc₁ hx_lo hx_hi heven_σ hσ
  obtain ⟨k, hk⟩ := heven_r
  have hrk : r = 2 * k := by omega
  subst hrk
  have hk3 : 3 ≤ k := by omega
  have hk_div : 2 * k / 2 = k := by omega
  rw [hk_div] at hD_strict
  have heven_pow : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2) = (2 : ℝ) ^ k := by
    rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hb1 : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) / 2) ≤ partialPPStrict D := by
    rw [heven_pow]; exact (two_pow_le_partialPPStrict_halfGraphSeq hk3).trans hD_strict
  have hb2 : (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ partialPPStrict D :=
    (two_rpow_odd_le_partialPPStrict_halfGraphSeq hk3).trans hD_strict
  exact ⟨D, hD_mem, hD_gr, hb1, hb2, hb1.trans (partialPPStrict_le_partialPP D),
    hb2.trans (partialPPStrict_le_partialPP D)⟩

/-- Infinite-family non-$P$-stability criterion: if along indices `n ≥ 2` with super-polynomial
`2 ^ (r n / 2)` the degree sum `σ n` lies in `sigmaInterval n (r n) (c₁ n) (c₂ n) (x n)`, then the
family `fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)` is not `$P$-stable`. -/
theorem not_isPStable_of_mem_sigmaInterval (σ c₁ c₂ r x : ℕ → ℕ)
    (h : ∀ d : ℕ, ∃ n : ℕ, 2 ≤ n ∧ 6 ≤ r n ∧ Even (r n) ∧ 1 ≤ c₂ n ∧ c₁ n < n ∧
      c₂ n ≤ x n ∧ x n + r n ≤ c₁ n + 1 ∧ Even (σ n) ∧
      (σ n : ℝ) ∈ sigmaInterval n (r n) (c₁ n) (c₂ n) (x n) ∧
      (n : ℝ) ^ d < (2 : ℝ) ^ ((r n : ℝ) / 2)) :
    ¬ IsPStable (fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)) := by
  rw [isPStable_iff]
  rintro ⟨p, hp⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ i ∈ p.support, |p.coeff i|)
  obtain ⟨n, hn2, hr6, hr_ev, hc₂, hc₁, hx_lo, hx_hi, hσ_ev, hσ_mem, hgrow⟩ :=
    h (M + p.natDegree)
  obtain ⟨D, hD_mem, hD_gr, _, _, hD_pp, _⟩ :=
    exists_two_rpow_le_partialPP_of_mem_sigmaInterval hr6 hr_ev hc₂ hc₁ hx_lo hx_hi hσ_ev hσ_mem
  have hpoly_le : p.eval (n : ℝ) ≤ (n : ℝ) ^ (M + p.natDegree) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have heval : p.eval (n : ℝ) ≤ (∑ i ∈ p.support, |p.coeff i|) * (n : ℝ) ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
      calc p.coeff i * (n : ℝ) ^ i
          ≤ |p.coeff i| * (n : ℝ) ^ i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hn_nn i)
        _ ≤ |p.coeff i| * (n : ℝ) ^ p.natDegree :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hi_le) (abs_nonneg _)
    have hM_le : (M : ℝ) ≤ (n : ℝ) ^ M := by
      have h1 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast M.lt_two_pow_self.le
      have h2 : (2 : ℝ) ^ M ≤ (n : ℝ) ^ M :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn2) M
      exact h1.trans h2
    calc p.eval (n : ℝ)
        ≤ (M : ℝ) * (n : ℝ) ^ p.natDegree :=
          heval.trans (mul_le_mul_of_nonneg_right hM (pow_nonneg hn_nn _))
      _ ≤ (n : ℝ) ^ M * (n : ℝ) ^ p.natDegree :=
          mul_le_mul_of_nonneg_right hM_le (pow_nonneg hn_nn _)
      _ = (n : ℝ) ^ (M + p.natDegree) := (pow_add (n : ℝ) M p.natDegree).symm
  have hle := (isPolyStable_iff _ _).mp hp n D hD_mem hD_gr
  linarith

/-- Concrete non-trivial witness on `Fin 10`: `50 ∈ sigmaInterval 10 6 9 1 2` produces a
graphical degree sequence in `simpleRegion 10 50 9 1` with perturbation quotient at least
`2 ^ (7 / 2) > 8`. -/
theorem exists_splitHalfGraph_fin10_witness :
    Nontrivial (Fin 10) ∧ ∃ D ∈ simpleRegion 10 50 9 1, IsGraphical D ∧
      (8 : ℝ) ≤ partialPPStrict D ∧ (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ partialPP D := by
  refine ⟨inferInstance, ?_⟩
  have hmem : (50 : ℝ) ∈ sigmaInterval 10 6 9 1 2 := by
    norm_num [sigmaInterval, sigmaIntervalLo, sigmaIntervalHi]
  obtain ⟨D, hD_mem, hD_gr, hb1, _, _, hb2⟩ := exists_two_rpow_le_partialPP_of_mem_sigmaInterval
    (n := 10) (σ := 50) (c₁ := 9) (c₂ := 1) (r := 6) (x := 2)
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide) ⟨25, rfl⟩ hmem
  refine ⟨D, hD_mem, hD_gr, ?_, ?_⟩
  · norm_num at hb1; exact hb1
  · norm_num at hb2; exact hb2

/-- Concrete infinite family of non-empty simple regions violating `$P$-stability`, instantiating
`not_isPStable_of_mem_sigmaInterval`. -/
theorem exists_not_isPStable_simpleRegion_witness :
    ∃ σ c₁ c₂ : ℕ → ℕ, ¬ IsPStable (fun n ↦ simpleRegion n (σ n) (c₁ n) (c₂ n)) := by
  let r : ℕ → ℕ := fun n ↦ 2 * (n / 4)
  let c₁ : ℕ → ℕ := fun n ↦ 3 * (n / 4) + 1
  let c₂ : ℕ → ℕ := fun _ ↦ 1
  let x : ℕ → ℕ := fun _ ↦ 2
  let σ : ℕ → ℕ := fun n ↦ 2 * (n / 4) ^ 2 + 12 * (n / 4) + 2
  refine ⟨σ, c₁, c₂, not_isPStable_of_mem_sigmaInterval σ c₁ c₂ r x fun d ↦ ?_⟩
  let k : ℕ := 2 ^ (2 * d + 3)
  have hk8 : 8 ≤ k := (by norm_num : 8 ≤ 2 ^ 3).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨4 * k, by omega, ?_, ?_, le_rfl, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · dsimp [r]; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega
  · dsimp [r]; rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact ⟨k, by ring⟩
  · dsimp [c₁]; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega
  · dsimp [x, r, c₁]; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega
  · dsimp [σ]; rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨k ^ 2 + 6 * k + 1, by ring⟩
  · dsimp [σ, r, c₁, c₂, x]; rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rw [mem_sigmaInterval_iff, sigmaIntervalLo_two_mul (by decide) (by omega),
      sigmaIntervalHi_two_mul (by decide) (by omega)]
    constructor <;> exact_mod_cast (by omega)
  · dsimp [r]; rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hexp : (2 * d + 5) * d < 2 ^ (2 * d + 3) := by
      clear k hk8
      induction d with
      | zero => norm_num
      | succ d ih =>
        rcases d with _ | d
        · norm_num
        · have : 2 ^ (2 * (d + 1 + 1) + 3) = 4 * 2 ^ (2 * (d + 1) + 3) := by ring
          nlinarith
    have hnat : (4 * k) ^ d < 2 ^ k := by
      have h4k : 4 * k = 2 ^ (2 * d + 5) := by dsimp [k]; ring
      rw [h4k, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) hexp
    exact_mod_cast hnat

end SigmaInterval

end Papers.arxiv_2511_13564
