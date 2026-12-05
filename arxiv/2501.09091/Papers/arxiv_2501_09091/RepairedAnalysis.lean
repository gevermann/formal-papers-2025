module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.BinaryFixedPoint
public import Papers.arxiv_2501_09091.Runtime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Approximation Analysis and Lemma 9 (`arXiv:2501.09091`)

This module proves the full approximation guarantee of Section 2's exact recursive algorithm
`solveFixedT` (**Lemma 9**, `lemma:makespan`, `main.tex:897-915`) unconditionally on standard Lean
axioms for all machine counts `m ≥ 1`, precision parameters `q = 1 / ε ≥ 1`, and finite strict
partial orders `(J, prec)`. The full QPTAS wrapper (**Theorem 1**) and non-vacuity witness are
provided in `MainTheorem.lean`.

Because the literal Section 3.2–3.3 analysis contains counterexamples to Proposition 1, Lemma 7,
and Lemma 8 (formalized in `SourceNotes.lean`), we establish **Repaired Lemma 4**
(`lemma_few_discard_repaired`) via the dyadic fixed-point construction and Boundary-Closure
Exactness from `BinaryFixedPoint.lean` together with the backward-scan EDF volume bound from
`EDF.lean`.

## Main definitions

* `RepairedParams`, `mkRepairedParams`: closed-form analysis parameters `(M', ρ, B₀, R, F)` for
  `m * q ≥ 7` and `n > paramK m q n`.
* `recSuperLevel`, `shiftJobsIn`: superlevel schedule and shifted superlevel jobs across recursion
  depths `r ≤ R`.

## Main results

* `repairedParams_spec`: pure natural-number verification that `RepairedParams` fits inside
  `paramK m q n` and `maxDepth m q n` and yields total loss `≤ 6 * T / q`.
* `lemma_few_discard_repaired`: **Repaired Lemma 4 (`lem:few-discard`)** — downward induction on
  recursion depth bounding discarded jobs on every dyadic call `(r, idx₀)`.
* `lemma_makespan_nat`, `lemma_makespan`: **Lemma 9 (`lemma:makespan`, `main.tex:897-915`)** —
  unconditional `(1 + 6 * ε) * T` makespan bound for `solveFixedT` at any power-of-two
  `T = optMakespan`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Closed-form parameters for the repaired analysis (`M = m * q ≥ 7`, `n > k`) -/

section RepairedParameters

/-- Closed-form analysis parameters for `M = m * q ≥ 7` and `x = Nat.log 2 n` when `n > paramK`. -/
structure RepairedParams (M x : ℕ) where
  /-- Shifting modulus `M' = (M + 3) / 4`. -/
  M' : ℕ
  /-- Binary superlevel width `ρ = max 8 (Nat.clog 2 (3 * x + 12 * M))`. -/
  ρ : ℕ
  /-- Coarse-to-fine branching factor `B₀ = 2 ^ ρ`. -/
  B₀ : ℕ
  /-- Number of recursion steps `R = x / (M' * ρ) + 2`. -/
  R : ℕ
  /-- Chain threshold denominator `F = M * R * (M' * ρ) * B₀ ^ M'`. -/
  F : ℕ

/-- Canonical closed-form construction of `RepairedParams M x`. -/
@[expose] def mkRepairedParams (M x : ℕ) : RepairedParams M x :=
  let M' := (M + 3) / 4
  let ρ := max 8 (Nat.clog 2 (3 * x + 12 * M))
  let B₀ := 2 ^ ρ
  let R := x / (M' * ρ) + 2
  let F := M * R * (M' * ρ) * B₀ ^ M'
  ⟨M', ρ, B₀, R, F⟩

/-- Pure natural-number verification of every budget and accuracy inequality for
`mkRepairedParams (m * q) (Nat.log 2 n)` whenever `m * q ≥ 7` and `paramK m q n < n`. -/
theorem repairedParams_spec {m q n : ℕ} (hm : 0 < m) (hq : 0 < q) (hM7 : 7 ≤ m * q)
    (hnk : paramK m q n < n) :
    let M := m * q
    let x := Nat.log 2 n
    let p := mkRepairedParams M x
    2 ≤ p.M' ∧
    M ≤ 4 * p.M' ∧
    2 * p.M' ≤ M - 2 ∧
    8 ≤ p.ρ ∧
    p.B₀ = 2 ^ p.ρ ∧
    0 < p.F ∧
    6 * M * p.R ≤ p.B₀ ∧
    p.R ≤ x / M ∧
    x < (p.R - 1) * (p.M' * p.ρ) ∧
    (4 * p.F + 2) * m * p.B₀ ^ p.M' ≤ paramK m q n ∧
    p.B₀ ^ p.M' ≤ paramK m q n ∧
    2 * m * p.F * p.B₀ ^ p.M' ≤ paramK m q n := by
  intro M x p
  have hM7' : 7 ≤ M := hM7
  have hM_def : M = m * q := rfl
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hnk
  have hpow_gt : paramK m q n < 2 ^ (x + 1) :=
    lt_trans hnk (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hM_le_Mx : M ≤ M * max 1 x :=
    Nat.le_mul_of_pos_right M (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  -- Step 1: `2 * M + 2 ≤ x` and `48 ≤ x`.
  have h2M_le_x : 2 * M + 2 ≤ x := by
    have h4lt : 4 < M * max 1 x := by omega
    have hpow4 : 2 ^ (2 * (M + 1)) < 2 ^ (x + 1) := by
      calc 2 ^ (2 * (M + 1)) = 4 ^ (M + 1) := by rw [pow_mul]; norm_num
        _ < (M * max 1 x) ^ (M + 1) := Nat.pow_lt_pow_left h4lt (by omega)
        _ = paramK m q n := rfl
        _ < 2 ^ (x + 1) := hpow_gt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow4
    omega
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (by omega : 1 ≤ x)
    omega
  have hx_ge48 : 48 ≤ x := by
    have h64lt : 64 < M * x := by nlinarith
    have hpow64 : 2 ^ (6 * (M + 1)) < 2 ^ (x + 1) := by
      calc 2 ^ (6 * (M + 1)) = 64 ^ (M + 1) := by rw [pow_mul]; norm_num
        _ < (M * x) ^ (M + 1) := Nat.pow_lt_pow_left h64lt (by omega)
        _ = paramK m q n := (paramK_eq_of_ge_two hn2).symm
        _ < 2 ^ (x + 1) := hpow_gt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow64
    omega
  -- Step 2: `(M + 1) * (Nat.log 2 x + 2) ≤ x` and `7 * M ≤ x`.
  set Lx := Nat.log 2 x
  have hLx_ge5 : 5 ≤ Lx :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : 2 ^ 5 ≤ x)
  have hM_Lx : (M + 1) * (Lx + 2) ≤ x := by
    have hpowLx : 2 ^ (Lx + 2) ≤ M * x := by
      have h1 : 2 ^ Lx ≤ x := Nat.pow_log_le_self 2 (by omega)
      have h2 : 4 ≤ M := by omega
      calc 2 ^ (Lx + 2) = 4 * 2 ^ Lx := by rw [pow_add]; ring
        _ ≤ M * x := Nat.mul_le_mul h2 h1
    have hpow_tot : 2 ^ ((Lx + 2) * (M + 1)) < 2 ^ (x + 1) := by
      calc 2 ^ ((Lx + 2) * (M + 1)) = (2 ^ (Lx + 2)) ^ (M + 1) := by rw [pow_mul]
        _ ≤ (M * x) ^ (M + 1) := Nat.pow_le_pow_left hpowLx _
        _ = paramK m q n := (paramK_eq_of_ge_two hn2).symm
        _ < 2 ^ (x + 1) := hpow_gt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_tot
    nlinarith
  have h7M_le_x : 7 * M ≤ x := by nlinarith
  -- Step 3: Basic properties of `M'`, `ρ`, `B₀`, `R`, `F`.
  have hM'_def : p.M' = (M + 3) / 4 := rfl
  have hρ_def : p.ρ = max 8 (Nat.clog 2 (3 * x + 12 * M)) := rfl
  have hB₀_eq : p.B₀ = 2 ^ p.ρ := rfl
  have hR_def : p.R = x / (p.M' * p.ρ) + 2 := rfl
  have hM'2 : 2 ≤ p.M' := by rw [hM'_def]; omega
  have h4M' : M ≤ 4 * p.M' := by rw [hM'_def]; omega
  have h2M' : 2 * p.M' ≤ M - 2 := by rw [hM'_def]; omega
  have hρ8 : 8 ≤ p.ρ := le_max_left 8 _
  have hB₀_ge : 3 * x + 12 * M ≤ p.B₀ := by
    calc 3 * x + 12 * M ≤ 2 ^ Nat.clog 2 (3 * x + 12 * M) := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ p.ρ := Nat.pow_le_pow_right (by decide) (le_max_right 8 _)
  have hM'ρ_ge : 2 * M ≤ p.M' * p.ρ := by
    calc 2 * M ≤ 2 * (4 * p.M') := Nat.mul_le_mul_left 2 h4M'
      _ = p.M' * 8 := by ring
      _ ≤ p.M' * p.ρ := Nat.mul_le_mul_left p.M' hρ8
  have hM'ρ_pos : 0 < p.M' * p.ρ := lt_of_lt_of_le (by omega) hM'ρ_ge
  have hR_pos : 1 ≤ p.R := by rw [hR_def]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hF_pos : 0 < p.F := by
    have hFeq : p.F = M * p.R * (p.M' * p.ρ) * p.B₀ ^ p.M' := rfl
    rw [hFeq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hR_pos) hM'ρ_pos)
      (Nat.pow_pos (by rw [hB₀_eq]; exact Nat.two_pow_pos _))
  -- Step 4: `6 * M * R ≤ B₀` and `R ≤ x / M` and `x < (R - 1) * (M' * ρ)`.
  have h6MR : 6 * M * p.R ≤ p.B₀ := by
    have hdiv_le : 6 * M * (x / (p.M' * p.ρ)) ≤ 3 * x := by
      have h1 : (x / (p.M' * p.ρ)) * (p.M' * p.ρ) ≤ x := Nat.div_mul_le_self _ _
      have h2 : 2 * M * (x / (p.M' * p.ρ)) ≤ (x / (p.M' * p.ρ)) * (p.M' * p.ρ) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hM'ρ_ge
      have h3 : 2 * M * (x / (p.M' * p.ρ)) ≤ x := h2.trans h1
      calc 6 * M * (x / (p.M' * p.ρ)) = 3 * (2 * M * (x / (p.M' * p.ρ))) := by ring
        _ ≤ 3 * x := Nat.mul_le_mul_left 3 h3
    rw [hR_def, Nat.mul_add]
    omega
  have hR_le : p.R ≤ x / M := by
    have hdiv1 : x / (p.M' * p.ρ) ≤ x / (2 * M) := Nat.div_le_div_left hM'ρ_ge (by omega)
    have hdiv2 : x / (2 * M) + 2 ≤ x / M := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
      have h1 : (x / (2 * M)) * (2 * M) ≤ x := Nat.div_mul_le_self _ _
      nlinarith
    rw [hR_def]
    omega
  have hx_lt_R : x < (p.R - 1) * (p.M' * p.ρ) := by
    have hRsub : p.R - 1 = x / (p.M' * p.ρ) + 1 := by rw [hR_def]; omega
    rw [hRsub, Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod x (p.M' * p.ρ)
    have hml := Nat.mod_lt x hM'ρ_pos
    rw [mul_comm] at hdm
    omega
  -- Step 5: Upper bounds `B₀ ≤ 10 * x`, `M' * ρ ≤ x`, `R * (M' * ρ) ≤ 3 * x`, and `J_guess ≤ k`.
  have hval_le : 3 * x + 12 * M ≤ 5 * x := by omega
  have hB₀_le : p.B₀ ≤ 10 * x := by
    rw [hB₀_eq, hρ_def]
    rcases le_total 8 (Nat.clog 2 (3 * x + 12 * M)) with hle | hge
    · rw [max_eq_right hle]
      have hlt : 2 ^ Nat.clog 2 (3 * x + 12 * M) < 2 * (3 * x + 12 * M) :=
        nextPowTwo_lt_two_mul (by omega)
      omega
    · rw [max_eq_left hge]
      have h28 : 2 ^ 8 = 256 := by norm_num
      omega
  have hρ_le : p.ρ ≤ 2 * (Lx + 1) := by
    rw [hρ_def]
    refine max_le (by omega) ?_
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hxl : x < 2 ^ (Lx + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    calc 3 * x + 12 * M ≤ 5 * x := hval_le
      _ ≤ x * x := Nat.mul_le_mul_right x (by omega)
      _ ≤ 2 ^ (Lx + 1) * 2 ^ (Lx + 1) := Nat.mul_le_mul hxl.le hxl.le
      _ = 2 ^ (2 * (Lx + 1)) := by rw [← pow_add]; congr 1; ring
  have hM'ρ_le_x : p.M' * p.ρ ≤ x := by
    calc p.M' * p.ρ ≤ p.M' * (2 * (Lx + 1)) := Nat.mul_le_mul_left _ hρ_le
      _ = (2 * p.M') * (Lx + 1) := by ring
      _ ≤ (M + 1) * (Lx + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ x := hM_Lx
  have hRM'ρ_le : p.R * (p.M' * p.ρ) ≤ 3 * x := by
    rw [hR_def, Nat.add_mul]
    have h1 := Nat.div_mul_le_self x (p.M' * p.ρ)
    omega
  have hm_le_M : m ≤ M := Nat.le_mul_of_pos_right m hq
  have hF_le : p.F ≤ 3 * M * x * p.B₀ ^ p.M' := by
    have hFeq : p.F = M * (p.R * (p.M' * p.ρ)) * p.B₀ ^ p.M' := by
      dsimp only [p, mkRepairedParams]; ring
    have hMmul : M * (p.R * (p.M' * p.ρ)) ≤ 3 * M * x := by
      calc M * (p.R * (p.M' * p.ρ)) ≤ M * (3 * x) := Nat.mul_le_mul_left M hRM'ρ_le
        _ = 3 * M * x := by ring
    rw [hFeq]
    exact Nat.mul_le_mul_right _ hMmul
  have hJ_le_k : (4 * p.F + 2) * m * p.B₀ ^ p.M' ≤ paramK m q n := by
    have hB₀_pow_ge1 : 1 ≤ p.B₀ ^ p.M' :=
      Nat.one_le_pow _ _ (by rw [hB₀_eq]; exact Nat.two_pow_pos _)
    have h4F2 : 4 * p.F + 2 ≤ 13 * M * x * p.B₀ ^ p.M' := by
      have hMx_ge2 : 2 ≤ M * x := by
        calc 2 ≤ 7 * 48 := by norm_num
          _ ≤ M * x := Nat.mul_le_mul hM7' hx_ge48
      have h1 : 2 ≤ M * x * p.B₀ ^ p.M' :=
        hMx_ge2.trans (Nat.le_mul_of_pos_right _ hB₀_pow_ge1)
      have h4F : 4 * p.F ≤ 12 * (M * x * p.B₀ ^ p.M') := by
        calc 4 * p.F ≤ 4 * (3 * M * x * p.B₀ ^ p.M') := Nat.mul_le_mul_left 4 hF_le
          _ = 12 * (M * x * p.B₀ ^ p.M') := by ring
      calc 4 * p.F + 2 ≤ 12 * (M * x * p.B₀ ^ p.M') + M * x * p.B₀ ^ p.M' :=
            Nat.add_le_add h4F h1
        _ = 13 * M * x * p.B₀ ^ p.M' := by ring
    have hB₀_2M' : p.B₀ ^ (2 * p.M') ≤ 10 ^ (2 * p.M') * x ^ (2 * p.M') := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hB₀_le _
    have hcoef : 13 * M ^ 2 * 10 ^ (2 * p.M') ≤ M ^ (M + 1) * x ^ 2 := by
      by_cases hM10 : 10 ≤ M
      · have h10 : 10 ^ (2 * p.M') ≤ M ^ (M - 2) :=
          (Nat.pow_le_pow_left hM10 _).trans (Nat.pow_le_pow_right (by omega) h2M')
        have h13 : 13 ≤ M * x ^ 2 := by
          calc 13 ≤ 10 * 48 ^ 2 := by norm_num
            _ ≤ M * x ^ 2 := Nat.mul_le_mul hM10 (Nat.pow_le_pow_left hx_ge48 2)
        calc 13 * M ^ 2 * 10 ^ (2 * p.M')
            ≤ (M * x ^ 2) * M ^ 2 * M ^ (M - 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h13) h10
          _ = M ^ (1 + 2 + (M - 2)) * x ^ 2 := by rw [pow_add, pow_add]; ring
          _ = M ^ (M + 1) * x ^ 2 := by congr 2; omega
      · have hM_cases : M = 7 ∨ M = 8 ∨ M = 9 := by omega
        rw [hM'_def]
        have hx2 : 48 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge48 2
        rcases hM_cases with h | h | h
        · rw [h]; exact le_trans (by norm_num) (Nat.mul_le_mul_left _ hx2)
        · rw [h]; exact le_trans (by norm_num) (Nat.mul_le_mul_left _ hx2)
        · rw [h]; exact le_trans (by norm_num) (Nat.mul_le_mul_left _ hx2)
    have hx_pow : x ^ (2 * p.M' + 1) * x ^ 2 ≤ x ^ (M + 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hk_eq : paramK m q n = M ^ (M + 1) * x ^ (M + 1) := by
      rw [paramK_eq_of_ge_two hn2, mul_pow]
    rw [hk_eq]
    calc (4 * p.F + 2) * m * p.B₀ ^ p.M'
        ≤ (13 * M * x * p.B₀ ^ p.M') * M * p.B₀ ^ p.M' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h4F2 hm_le_M)
      _ = 13 * M ^ 2 * x * p.B₀ ^ (2 * p.M') := by rw [two_mul, pow_add]; ring
      _ ≤ 13 * M ^ 2 * x * (10 ^ (2 * p.M') * x ^ (2 * p.M')) := Nat.mul_le_mul_left _ hB₀_2M'
      _ = (13 * M ^ 2 * 10 ^ (2 * p.M')) * x ^ (2 * p.M' + 1) := by rw [pow_succ]; ring
      _ ≤ (M ^ (M + 1) * x ^ 2) * x ^ (2 * p.M' + 1) := Nat.mul_le_mul_right _ hcoef
      _ = M ^ (M + 1) * (x ^ (2 * p.M' + 1) * x ^ 2) := by ring
      _ ≤ M ^ (M + 1) * x ^ (M + 1) := Nat.mul_le_mul_left _ hx_pow
  have hB₀M'_le_k : p.B₀ ^ p.M' ≤ paramK m q n := by
    have h1 : 1 ≤ (4 * p.F + 2) * m := Nat.mul_pos (by omega) hm
    exact (Nat.le_mul_of_pos_left _ h1).trans hJ_le_k
  have h2mF_le_k : 2 * m * p.F * p.B₀ ^ p.M' ≤ paramK m q n := by
    have h1 : 2 * m * p.F ≤ (4 * p.F + 2) * m := by
      calc 2 * m * p.F = (2 * p.F) * m := by ring
        _ ≤ (4 * p.F + 2) * m := Nat.mul_le_mul_right m (by omega)
    exact (Nat.mul_le_mul_right _ h1).trans hJ_le_k
  exact ⟨hM'2, h4M', h2M', hρ8, hB₀_eq, hF_pos, h6MR, hR_le, hx_lt_R, hJ_le_k, hB₀M'_le_k,
    h2mF_le_k⟩

end RepairedParameters

/-! ### Repaired Lemma 4 (`lem:few-discard`) and Unconditional Lemma 9 (`lemma:makespan`) -/

section RepairedLemma4AndLemma9

/-- Superlevel schedule for recursion depth `r`: `0` at root (`r = 0`), and
`a + (r - 1) * M' + 1` at `r ≥ 1`. -/
@[expose] def recSuperLevel (a M' : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => a + r * M' + 1

/-- Jobs in the shifted superlevels `{a + r' * M' | r ≤ r' < R}` whose `sOpt` slot lies in `Ī`. -/
def shiftJobsIn {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (ρ a M' R : ℕ) (fp : FixedPointG m prec t F sOpt) (r : ℕ) (Ī : TimeInterval) : Finset J :=
  ((Finset.Ico r R).biUnion fun r' => superLevelSet ρ fp (a + r' * M')).filter fun j =>
    Ī.contains (sOpt j)

/-- **Repaired Lemma 4 (`lem:few-discard`, `main.tex:585-626`)**: Downward induction on recursion
depth `r ≤ R` bounding the number of jobs discarded by `solveRec` on any dyadic call `(r, idx₀)`
with `fuel ≥ R - r + 1`. -/
theorem lemma_few_discard_repaired {J : Type*} [Fintype J] [LinearOrder J]
    {m q t : ℕ} (hm : 0 < m) (hq : 0 < q) (hM7 : 7 ≤ m * q)
    {prec : J → J → Prop} [DecidableRel prec] (hord : IsStrictOrder J prec)
    (hnk : paramK m q (Fintype.card J) < Fintype.card J)
    (ht_le : t ≤ Nat.log 2 (Fintype.card J))
    {sOpt : J → ℕ} (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t (mkRepairedParams (m * q) (Nat.log 2 (Fintype.card J))).F sOpt)
    {a : ℕ} (ha : a < (mkRepairedParams (m * q) (Nat.log 2 (Fintype.card J))).M') :
    let n := Fintype.card J
    let p := mkRepairedParams (m * q) (Nat.log 2 n)
    let k := paramK m q n
    ∀ (rem : ℕ) (r : ℕ), rem = p.R - r → r ≤ p.R →
      ∀ (fuel : ℕ), p.R - r + 1 ≤ fuel →
      ∀ (idx₀ : ℕ), recSuperLevel a p.M' r * p.ρ ≤ t →
        idx₀ < 2 ^ (recSuperLevel a p.M' r * p.ρ) →
      ∀ (G_in J_bottom : Finset J),
        let H₀ := recSuperLevel a p.M' r * p.ρ
        let Ī := dyadicSeg t H₀ idx₀
        G_in ⊆ fp.G →
        (∀ g ∈ G_in, Ī.contains (sOpt g)) →
        (∀ g ∈ fp.G, Ī.contains (sOpt g) → fp.birthLevel g < H₀ → g ∈ G_in) →
        J_bottom = ((Finset.univ \ G_in).filter fun j =>
          isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j Ī) →
        let disc := #(G_in ∪ J_bottom) - #(solveRec m prec k fuel Ī G_in sOpt J_bottom).1
        p.B₀ * p.F * disc ≤
          p.B₀ * p.F * #(shiftJobsIn p.ρ a p.M' p.R fp r Ī) +
          (p.R - r) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by
  intro n p k
  have ha' : a < p.M' := ha
  have ht_le' : t ≤ Nat.log 2 n := ht_le
  obtain ⟨hM'2, h4M', h2M', hρ8, hB₀_eq, hF_pos, h6MR, hR_le, hx_lt_R, hJ_le_k, hB₀M'_le_k,
    h2mF_le_k⟩ := repairedParams_spec hm hq hM7 hnk
  have hF_pos' : 0 < p.F := hF_pos
  have hM'2' : 2 ≤ p.M' := hM'2
  have hρ8' : 8 ≤ p.ρ := hρ8
  have hB₀_eq' : p.B₀ = 2 ^ p.ρ := hB₀_eq
  have hB₀_pos : 0 < p.B₀ := by rw [hB₀_eq']; exact Nat.two_pow_pos _
  intro rem
  induction rem with
  | zero =>
    -- `r = p.R`, so `H₀ = (a + (p.R - 1) * M' + 1) * ρ > x ≥ t`, contradicting `H₀ ≤ t`!
    intro r hrem hr _ _ idx₀ hH₀t _ _ _ _ _ _ _ _ _
    have hr_eq : r = p.R := by omega
    subst hr_eq
    have hR_def : p.R = Nat.log 2 n / (p.M' * p.ρ) + 2 := rfl
    have hR_ge1 : 1 ≤ p.R := by rw [hR_def]; exact Nat.succ_le_succ (Nat.zero_le _)
    have hrec_ge : (p.R - 1) * p.M' ≤ recSuperLevel a p.M' p.R := by
      obtain ⟨r', hr'⟩ : ∃ r', p.R = r' + 1 := ⟨p.R - 1, by omega⟩
      rw [hr']
      simp only [recSuperLevel, Nat.add_sub_cancel]
      omega
    have hH₀_gt : Nat.log 2 n < recSuperLevel a p.M' p.R * p.ρ := by
      calc Nat.log 2 n < (p.R - 1) * (p.M' * p.ρ) := hx_lt_R
        _ = ((p.R - 1) * p.M') * p.ρ := by ring
        _ ≤ recSuperLevel a p.M' p.R * p.ρ := Nat.mul_le_mul_right p.ρ hrec_ge
    omega
  | succ rem ih =>
    intro r hrem hr fuel hfuel idx₀ hH₀t hidx₀ G_in J_bottom H₀ Ī
      hGin_sub hGin_in hGin_cov hJbot_eq disc
    have hH₀t' : H₀ ≤ t := hH₀t
    have hr_lt : r < p.R := by omega
    have hĪ_bounds := dyadicSeg_bounds hH₀t hidx₀
    have hĪ_le : Ī.lo ≤ Ī.hi := hĪ_bounds.1.le
    have hdisj_GB : Disjoint G_in J_bottom := by
      rw [hJbot_eq, Finset.disjoint_left]
      intro u huG huB
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp huB).1).2 huG
    have hJbot_in : ∀ j ∈ J_bottom, Ī.contains (sOpt j) := by
      intro j hj
      rw [hJbot_eq, Finset.mem_filter] at hj
      have hwin := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
        (fun _ _ => rfl) (Finset.mem_univ j)
      exact ⟨hj.2.2.1.trans hwin.1, lt_of_lt_of_le hwin.2 hj.2.2.2⟩
    have hOpt_Ī : IsFeasibleOn m prec Ī (G_in ∪ J_bottom) sOpt :=
      ⟨fun u hu => by
         rcases Finset.mem_union.mp hu with huG | huB
         · exact hGin_in u huG
         · exact hJbot_in u huB,
       fun u _ v _ huv => hOpt.prec_le u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
       fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
         (Finset.subset_univ _))).trans (hOpt.card_le τ)⟩
    set H₁ := recSuperLevel a p.M' (r + 1) * p.ρ
    have hsup_step : recSuperLevel a p.M' r < recSuperLevel a p.M' (r + 1) ∧
        recSuperLevel a p.M' (r + 1) - recSuperLevel a p.M' r ≤ p.M' := by
      cases r with
      | zero => simp only [recSuperLevel, Nat.zero_mul, Nat.add_zero]; omega
      | succ r' =>
        simp only [recSuperLevel]
        have : (r' + 1) * p.M' = r' * p.M' + p.M' := by ring
        omega
    have h01 : H₀ ≤ H₁ := Nat.mul_le_mul_right p.ρ hsup_step.1.le
    have hHdiff_le : H₁ - H₀ ≤ p.M' * p.ρ := by
      have h1 : H₁ - H₀ = (recSuperLevel a p.M' (r + 1) - recSuperLevel a p.M' r) * p.ρ := by
        dsimp only [H₁, H₀]; exact (Nat.sub_mul _ _ _).symm
      rw [h1]
      exact Nat.mul_le_mul_right p.ρ hsup_step.2
    have h2diff_le : 2 ^ (H₁ - H₀) ≤ p.B₀ ^ p.M' := by
      rw [hB₀_eq, ← pow_mul, mul_comm p.ρ p.M']
      exact Nat.pow_le_pow_right (by decide) hHdiff_le
    -- Split: base case (`t < H₁` or `2^(t - H₁) < 2 * F`) vs recursive case.
    have hbase_solve : Ī.len ≤ 2 * p.F * p.B₀ ^ p.M' →
        p.B₀ * p.F * disc ≤
          p.B₀ * p.F * #(shiftJobsIn p.ρ a p.M' p.R fp r Ī) +
          (p.R - r) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by
      intro hĪ_len_le
      have hJbot_le_k : #J_bottom ≤ k := by
        have h1 : #J_bottom ≤ #(G_in ∪ J_bottom) := Finset.card_le_card Finset.subset_union_right
        have h2 : #(G_in ∪ J_bottom) ≤ m * Ī.len := hOpt_Ī.card_le_mul_len
        calc #J_bottom ≤ m * Ī.len := h1.trans h2
          _ ≤ m * (2 * p.F * p.B₀ ^ p.M') := Nat.mul_le_mul_left m hĪ_len_le
          _ = 2 * m * p.F * p.B₀ ^ p.M' := by ring
          _ ≤ k := h2mF_le_k
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      have hall := card_solveRec_eq_all_of_card_le hord k fuel' hĪ_le hdisj_GB hJbot_le_k
        (fun _ _ => rfl) hOpt_Ī
      have hdisc0 : disc = 0 := by dsimp only [disc]; rw [hall, Nat.sub_self]
      rw [hdisc0, Nat.mul_zero]
      exact Nat.zero_le _
    by_cases hbase : t < H₁ ∨ 2 ^ (t - H₁) < 2 * p.F
    · refine hbase_solve ?_
      rw [dyadicSeg_len]
      by_cases htH₁ : t < H₁
      · have hlt : t - H₀ ≤ H₁ - H₀ := by omega
        calc 2 ^ (t - H₀) ≤ 2 ^ (H₁ - H₀) := Nat.pow_le_pow_right (by decide) hlt
          _ ≤ p.B₀ ^ p.M' := h2diff_le
          _ ≤ 2 * p.F * p.B₀ ^ p.M' := Nat.le_mul_of_pos_left _ (by omega)
      · have hsmall : 2 ^ (t - H₁) < 2 * p.F := hbase.resolve_left htH₁
        have hpow : 2 ^ (t - H₀) = 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ (t - H₀) = 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := hpow
          _ ≤ p.B₀ ^ p.M' * (2 * p.F) := Nat.mul_le_mul h2diff_le hsmall.le
          _ = 2 * p.F * p.B₀ ^ p.M' := by ring
    · -- Main recursive case: `H₁ ≤ t` and `2 * F ≤ 2 ^ (t - H₁)`.
      push Not at hbase
      obtain ⟨h1t, h2F⟩ := hbase
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      set B := 2 ^ (H₁ - H₀)
      set lam := 2 ^ (t - H₁)
      have hB_pos : 0 < B := Nat.two_pow_pos _
      have hlam_pos : 0 < lam := Nat.two_pow_pos _
      have hB_le_k : B ≤ max 1 k := h2diff_le.trans (hB₀M'_le_k.trans (le_max_right 1 k))
      have hĪ_len_gt1 : 1 < Ī.len := by
        rw [dyadicSeg_len]
        have hle : 2 ^ (t - H₁) ≤ 2 ^ (t - H₀) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hĪ_hi_unif : Ī.hi = Ī.lo + B * lam := dyadicSeg_hi_eq_uniform h01 h1t
      have hĪ_eq_unif : (⟨Ī.lo, Ī.lo + B * lam⟩ : TimeInterval) = Ī := by
        ext
        · rfl
        · exact hĪ_hi_unif.symm
      set P_raw := IntervalPartition.uniform Ī.lo B lam hB_pos
      set G_add := boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom
      set G := G_in ∪ G_add
      have hGadd_sub : G_add ⊆ J_bottom := boundaryClosureAdd_subset fp H₀ H₁ idx₀ J_bottom
      have hGadd_card : #G_add ≤ k := by
        have hbc := card_boundaryClosureAdd_le hOpt fp h01 h1t hidx₀ hdisj_GB hGin_cov hJbot_in
        calc #G_add ≤ (4 * p.F + 2) * m * B := hbc
          _ ≤ (4 * p.F + 2) * m * p.B₀ ^ p.M' := Nat.mul_le_mul_left _ h2diff_le
          _ ≤ k := hJ_le_k
      have hG_sub_Jbar : G ⊆ G_in ∪ J_bottom := Finset.union_subset_union_right hGadd_sub
      have hG_sub_fp : G ⊆ fp.G :=
        Finset.union_subset hGin_sub (boundaryClosureAdd_subset_fpG fp H₀ H₁ idx₀ J_bottom)
      have hval_raw : IsValidGuess m prec ⟨Ī.lo, Ī.lo + B * lam⟩ G sOpt (G_in ∪ J_bottom) := by
        rw [hĪ_eq_unif]
        refine ⟨⟨fun g hg => hOpt_Ī.slot_mem g (hG_sub_Jbar hg),
          fun u hu v hv huv => hOpt_Ī.prec_le u (hG_sub_Jbar hu) v (hG_sub_Jbar hv) huv,
          fun τ => (Finset.card_le_card (Finset.filter_subset_filter _ hG_sub_Jbar)).trans
            (hOpt_Ī.card_le τ)⟩, fun j hj => ?_⟩
        have hwin := earliestSlot_le_and_lt_latestSlot hOpt_Ī hG_sub_Jbar (fun _ _ => rfl)
          (Finset.mem_sdiff.mp hj).1
        omega
      -- Sub-calls on each segment `i : Fin P_raw.numSegs`.
      set subRes : Fin P_raw.numSegs → Finset J × (J → ℕ) := fun i =>
        solveRec m prec k fuel' (P_raw.seg i)
          (G.filter fun g => (P_raw.seg i).contains (sOpt g)) sOpt
          (bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i)
      -- Optimality of `solveRec` over `(G_add, sOpt, P_raw)`!
      have hopt_ge : #(evalGuessWith m prec P_raw G sOpt (G_in ∪ J_bottom) subRes).1 ≤
          #(solveRec m prec k (fuel' + 1) Ī G_in sOpt J_bottom).1 := by
        have hge := card_solveRec_ge_of_guess hord k fuel'
          (I := ⟨Ī.lo, Ī.lo + B * lam⟩) (Nat.le_add_right _ _)
          (by rw [hĪ_eq_unif]; exact hĪ_len_gt1)
          hGadd_sub hGadd_card (fun _ _ => rfl) P_raw
          (by rw [IntervalPartition.numSegs_uniform]; exact hB_le_k) hval_raw
        simpa only [hĪ_eq_unif] using hge
      -- Apply `solveRec_spec` and `combineSubschedules_spec` to decompose `evalGuessWith`.
      have hsub_ih : ∀ i : Fin P_raw.numSegs,
          (G.filter fun g => (P_raw.seg i).contains (sOpt g)) ⊆ (subRes i).1 ∧
          (subRes i).1 ⊆ (G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
            bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i ∧
          (∀ g ∈ G, (P_raw.seg i).contains (sOpt g) → (subRes i).2 g = sOpt g) ∧
          IsFeasibleOn m prec (P_raw.seg i) (subRes i).1 (subRes i).2 := by
        intro i
        have hdisj_i : Disjoint (G.filter fun g => (P_raw.seg i).contains (sOpt g))
            (bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) := by
          rw [Finset.disjoint_left]
          intro u huG huB
          exact (Finset.mem_sdiff.mp (mem_bottomJobsIn.mp huB).1).2 (Finset.mem_filter.mp huG).1
        have hfeas_i : IsFeasibleOn m prec (P_raw.seg i)
            (G.filter fun g => (P_raw.seg i).contains (sOpt g)) sOpt :=
          ⟨fun g hg => (Finset.mem_filter.mp hg).2,
           fun u hu v hv' huv => hval_raw.guess_feasible.prec_le u (Finset.mem_filter.mp hu).1
             v (Finset.mem_filter.mp hv').1 huv,
           fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
             (Finset.filter_subset _ _))).trans (hval_raw.guess_feasible.card_le τ)⟩
        have hsp := solveRec_spec hord k fuel' (P_raw.seg i) _ sOpt _ (P_raw.seg_lo_le_hi i)
          hdisj_i hfeas_i
        exact ⟨hsp.1, hsp.2.1, fun g hg hc => hsp.2.2.1 g (Finset.mem_filter.mpr ⟨hg, hc⟩),
          hsp.2.2.2⟩
      set comb := combineSubschedules prec P_raw G sOpt subRes
      obtain ⟨hGsub_c, hcomb_sub, hGagree_c, hseg_c, hfeas_c, hcard_c⟩ :=
        combineSubschedules_spec hord.toIsTrans hval_raw
          (fun i => (hsub_ih i).1) (fun i => (hsub_ih i).2.1)
          (fun i => (hsub_ih i).2.2.1) (fun i => (hsub_ih i).2.2.2)
      set Jtop := topJobs prec P_raw G sOpt (G_in ∪ J_bottom)
      set busy := fun τ => #(comb.1.filter fun u => comb.2 u = τ)
      set rf := releaseDate prec P_raw G sOpt (G_in ∪ J_bottom)
      set df := deadline prec P_raw G sOpt (G_in ∪ J_bottom)
      set edf := edfRun m prec busy Jtop rf df ⟨Ī.lo, Ī.lo + B * lam⟩
      have hdisj_ce : Disjoint comb.1 edf.1 :=
        (isFeasibleOn_combine_edfRun (Nat.le_add_right _ _) hcomb_sub hfeas_c hseg_c).1
      have hinv_e := edfRun_inv (m := m) (prec := prec) (fun τ => hfeas_c.card_le τ)
        (topSet := Jtop) (r := rf) (d := df) (I := ⟨Ī.lo, Ī.lo + B * lam⟩) (Nat.le_add_right _ _)
      -- Decompose `G_in ∪ J_bottom` as disjoint union of `(G_i ∪ B_i)` across `i` plus `Jtop`.
      have hseg_child_eq : ∀ i : Fin P_raw.numSegs,
          P_raw.seg i = dyadicSeg t H₁ (idx₀ * B + i.val) := fun i => by
        rw [IntervalPartition.seg_uniform]
        exact dyadicSeg_uniform_eq h01 h1t
      have hbase_card : #(G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)) =
          ∑ i : Fin P_raw.numSegs,
            #((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
              bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) := by
        have hunion_eq : G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom) =
            Finset.univ.biUnion fun i : Fin P_raw.numSegs =>
              (G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i := by
          ext u
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter, mem_bottomJobs, mem_bottomJobsIn]
          constructor
          · rintro (huG | ⟨huS, i, hfi⟩)
            · exact ⟨P_raw.findSeg (sOpt u), Or.inl ⟨huG,
                P_raw.seg_findSeg_contains (hval_raw.guess_feasible.slot_mem u huG)⟩⟩
            · exact ⟨i, Or.inr ⟨huS, hfi⟩⟩
          · rintro ⟨i, ⟨huG, _⟩ | ⟨huS, hfi⟩⟩
            · exact Or.inl huG
            · exact Or.inr ⟨huS, i, hfi⟩
        rw [hunion_eq, Finset.card_biUnion]
        intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h₁ h₂
        have hidx1 : fixedSegIdx prec P_raw G sOpt u = i₁ := by
          rcases Finset.mem_union.mp h₁ with hG1 | hB1
          · rw [Finset.mem_filter] at hG1
            rw [fixedSegIdx_of_mem_guess hG1.1]
            exact P_raw.findSeg_eq_of_contains hG1.2
          · exact fixedSegIdx_of_mem_bottomIn hval_raw hB1
        have hidx2 : fixedSegIdx prec P_raw G sOpt u = i₂ := by
          rcases Finset.mem_union.mp h₂ with hG2 | hB2
          · rw [Finset.mem_filter] at hG2
            rw [fixedSegIdx_of_mem_guess hG2.1]
            exact P_raw.findSeg_eq_of_contains hG2.2
          · exact fixedSegIdx_of_mem_bottomIn hval_raw hB2
        exact hne (hidx1.symm.trans hidx2)
      have htot_split : #(G_in ∪ J_bottom) =
          #(G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)) + #Jtop := by
        have hunion : G_in ∪ J_bottom =
            (G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)) ∪ Jtop := by
          ext u
          constructor
          · intro hu
            by_cases huG : u ∈ G
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ huG)
            · by_cases huB : u ∈ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ huB)
              · exact Finset.mem_union_right _
                  (mem_topJobs.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huG⟩, huB⟩)
          · intro hu
            rcases Finset.mem_union.mp hu with hL | hR
            · rcases Finset.mem_union.mp hL with huG | huB
              · exact hG_sub_Jbar huG
              · exact (Finset.mem_sdiff.mp (mem_bottomJobs.mp huB).1).1
            · exact (Finset.mem_sdiff.mp (mem_topJobs.mp hR).1).1
        have hdisj_bt : Disjoint (G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)) Jtop := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          obtain ⟨huS, huNotB⟩ := mem_topJobs.mp hu2
          rcases Finset.mem_union.mp hu1 with huG | huB
          · exact (Finset.mem_sdiff.mp huS).2 huG
          · exact huNotB huB
        conv_lhs => rw [hunion]
        exact Finset.card_union_of_disjoint hdisj_bt
      -- Total discarded bound: `disc ≤ ∑ i, disc_i + #(Jtop \ edf.1)`.
      have hdisc_split : disc ≤
          (∑ i : Fin P_raw.numSegs,
            (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)) +
          #(Jtop \ edf.1) := by
        have heval_card : #(evalGuessWith m prec P_raw G sOpt (G_in ∪ J_bottom) subRes).1 =
            #comb.1 + #edf.1 := by
          rw [evalGuessWith_fst]
          exact Finset.card_union_of_disjoint hdisj_ce
        have hsub_le : ∀ i : Fin P_raw.numSegs,
            #(subRes i).1 ≤ #((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
              bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) :=
          fun i => Finset.card_le_card (hsub_ih i).2.1
        have hsum_sub :
            (∑ i : Fin P_raw.numSegs,
              #((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i)) -
            (∑ i : Fin P_raw.numSegs, #(subRes i).1) =
            ∑ i : Fin P_raw.numSegs,
              (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1) := by
          have hadd : (∑ i : Fin P_raw.numSegs,
              (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)) +
              ∑ i : Fin P_raw.numSegs, #(subRes i).1 =
              ∑ i : Fin P_raw.numSegs,
                #((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                  bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hsub_le i)
          omega
        have htop_disc : #Jtop - #edf.1 = #(Jtop \ edf.1) :=
          (Finset.card_sdiff_of_subset hinv_e.sub_top).symm
        have hsum_le_base : #comb.1 ≤ #(G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)) :=
          Finset.card_le_card hcomb_sub
        have hedf_le_top : #edf.1 ≤ #Jtop := Finset.card_le_card hinv_e.sub_top
        rw [heval_card] at hopt_ge
        dsimp only [disc, comb, edf] at hopt_ge hsum_le_base hedf_le_top ⊢
        rw [htot_split, ← htop_disc, ← hsum_sub, ← hbase_card, ← hcard_c]
        dsimp only [edf]
        omega
      -- Child IH on each `i : Fin P_raw.numSegs`!
      have hidx₀' : idx₀ < 2 ^ H₀ := hidx₀
      have hchild_ih : ∀ i : Fin P_raw.numSegs,
          p.B₀ * p.F *
            (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1) ≤
          p.B₀ * p.F * #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i)) +
          (p.R - (r + 1)) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) *
            (P_raw.seg i).len := by
        intro i
        have hi_lt : i.val < B :=
          lt_of_lt_of_eq i.isLt (IntervalPartition.numSegs_uniform Ī.lo B lam hB_pos)
        have hidx₁ : idx₀ * B + i.val < 2 ^ H₁ := by
          have hpow : 2 ^ H₁ = 2 ^ H₀ * B := by rw [← pow_add]; congr 1; omega
          rw [hpow]
          have h1 : (idx₀ + 1) * B ≤ 2 ^ H₀ * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hGi_sub : (G.filter fun g => (P_raw.seg i).contains (sOpt g)) ⊆ fp.G :=
          (Finset.filter_subset _ _).trans hG_sub_fp
        have hGi_in : ∀ g ∈ G.filter fun g => (P_raw.seg i).contains (sOpt g),
            (dyadicSeg t H₁ (idx₀ * B + i.val)).contains (sOpt g) := fun g hg =>
          hseg_child_eq i ▸ (Finset.mem_filter.mp hg).2
        have hGi_cov : ∀ g ∈ fp.G, (dyadicSeg t H₁ (idx₀ * B + i.val)).contains (sOpt g) →
            fp.birthLevel g < H₁ → g ∈ G.filter fun g => (P_raw.seg i).contains (sOpt g) := by
          intro g hg hgIn hbl
          rw [Finset.mem_filter]
          refine ⟨?_, hseg_child_eq i |>.symm ▸ hgIn⟩
          have hg_in_Ī : Ī.contains (sOpt g) := by
            have hsub := dyadicSeg_sub_ancestor (t := t) (idx₂ := idx₀ * B + i.val) h01 h1t
            have hdiv : (idx₀ * B + i.val) / B = idx₀ := by
              rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
            rw [hdiv] at hsub
            exact ⟨hsub.1.trans hgIn.1, lt_of_lt_of_le hgIn.2 hsub.2⟩
          by_cases hgInG : g ∈ G_in
          · exact Finset.mem_union_left _ hgInG
          · refine Finset.mem_union_right _ ?_
            rw [mem_boundaryClosureAdd]
            refine ⟨?_, hg, Or.inl hbl⟩
            rw [hJbot_eq, Finset.mem_filter]
            refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgInG⟩, ?_⟩
            have hgeH₀ : H₀ ≤ fp.birthLevel g := by
              by_contra hlt; push Not at hlt
              exact hgInG (hGin_cov g hg hg_in_Ī hlt)
            have hbf := fp.birth_forced g hg
            have hshare := dyadicSeg_sub_of_share hgeH₀ hbf.1.le hg_in_Ī hbf.2.2.2.1
            exact isForcedInto_mono_guess (Finset.filter_subset _ _)
              (isForcedInto_mono_seg hshare.2.1 hshare.2.2 hbf.2.2.2.2)
        -- Exact child `bottomJobsIn` equality via Boundary-Closure Exactness!
        have hBi_eq : bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i =
            (Finset.univ \ (G.filter fun g => (P_raw.seg i).contains (sOpt g))).filter fun j =>
              isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t H₁ (idx₀ * B + i.val)) := by
          ext j
          simp only [mem_bottomJobsIn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨hjU, hjNotG⟩, hfj⟩
            have hjBot : j ∈ J_bottom := by
              rcases Finset.mem_union.mp hjU with h | h
              · exact absurd (Finset.mem_union_left _ h) hjNotG
              · exact h
            have hj_forced_Ī : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j Ī := by
              rw [hJbot_eq, Finset.mem_filter] at hjBot; exact hjBot.2
            refine ⟨fun h => hjNotG h.1, ?_⟩
            rw [hseg_child_eq i] at hfj
            have hfj' : isForcedInto prec Ī G sOpt j (dyadicSeg t H₁ (idx₀ * B + i.val)) :=
              (congrArg (fun I => isForcedInto prec I G sOpt j
                (dyadicSeg t H₁ (idx₀ * B + i.val))) hĪ_eq_unif).mp hfj
            exact (forcedBy_boundaryClosure_iff hord.toIsTrans hOpt fp h01 h1t hidx₀
              hGin_sub hGin_cov hJbot_eq hi_lt hj_forced_Ī).mp hfj'
          · rintro ⟨hjNotGi, hfj_fp⟩
            have hwin := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
              (fun _ _ => rfl) (Finset.mem_univ j)
            have hj_in_child : (dyadicSeg t H₁ (idx₀ * B + i.val)).contains (sOpt j) :=
              ⟨hfj_fp.2.1.trans hwin.1, lt_of_lt_of_le hwin.2 hfj_fp.2.2⟩
            have hjNotG : j ∉ G := fun hjG =>
              hjNotGi ⟨hjG, hseg_child_eq i |>.symm ▸ hj_in_child⟩
            have hsub := dyadicSeg_sub_ancestor (t := t) (idx₂ := idx₀ * B + i.val) h01 h1t
            have hdiv : (idx₀ * B + i.val) / B = idx₀ := by
              rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
            rw [hdiv] at hsub
            have hj_forced_Ī : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j Ī :=
              isForcedInto_mono_seg hsub.1 hsub.2 hfj_fp
            have hjNotGin : j ∉ G_in := fun h => hjNotG (Finset.mem_union_left _ h)
            have hjBot : j ∈ J_bottom := by
              rw [hJbot_eq, Finset.mem_filter]
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjNotGin⟩, hj_forced_Ī⟩
            refine ⟨⟨Finset.mem_union_right _ hjBot, hjNotG⟩, ?_⟩
            rw [hseg_child_eq i]
            exact (congrArg (fun I => isForcedInto prec I G sOpt j
              (dyadicSeg t H₁ (idx₀ * B + i.val))) hĪ_eq_unif).mpr
              ((forcedBy_boundaryClosure_iff hord.toIsTrans hOpt fp h01 h1t hidx₀
                hGin_sub hGin_cov hJbot_eq hi_lt hj_forced_Ī).mpr hfj_fp)
        have hcall := ih (r + 1) (by omega) (by omega) fuel' (by omega)
          (idx₀ * B + i.val) h1t hidx₁
          (G.filter fun g => (P_raw.seg i).contains (sOpt g))
          (bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i)
          hGi_sub hGi_in hGi_cov hBi_eq
        have hseg_i : P_raw.seg i =
            dyadicSeg t (recSuperLevel a p.M' (r + 1) * p.ρ) (idx₀ * B + i.val) :=
          hseg_child_eq i
        rw [← hseg_i] at hcall
        exact hcall
      -- Now bound `#(Jtop \ edf.1)`: split into `Jtop2` (shifted) + `D_deg` + `D_nonDeg`!
      set targetS := recSuperLevel a p.M' (r + 1) - 1
      have htargetS_eq : targetS = a + r * p.M' := by
        dsimp only [targetS, recSuperLevel]; omega
      set Jtop2 := Jtop.filter fun j => superLevel p.ρ fp j = targetS
      set Jtop1 := Jtop.filter fun j => superLevel p.ρ fp j < targetS
      have hJtop_level := topJobs_disjoint_fpG_and_level hord.toIsTrans hOpt fp h01 h1t hidx₀
        hGin_sub hGin_cov hJbot_eq
      have hJtop_sub_12 : Jtop ⊆ Jtop1 ∪ Jtop2 := by
        intro j hj
        obtain ⟨_, _, hlt⟩ := hJtop_level j hj
        have hs_lt : superLevel p.ρ fp j < recSuperLevel a p.M' (r + 1) :=
          (superLevel_lt_iff (by omega : 0 < p.ρ) fp j _).mpr hlt
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs_lt) with hlt' | heq'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hlt'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, heq'⟩)
      set D_deg := Jtop1.filter fun j => rf j = df j
      set D_nonDeg := Jtop1.filter fun j => j ∉ edf.1 ∧ rf j < df j
      have hJtop_disc_sub : Jtop \ edf.1 ⊆ Jtop2 ∪ D_deg ∪ D_nonDeg := by
        intro j hj
        obtain ⟨hjT, hjNotE⟩ := Finset.mem_sdiff.mp hj
        rcases Finset.mem_union.mp (hJtop_sub_12 hjT) with hj1 | hj2
        · have hle : rf j ≤ df j := releaseDate_le_deadline hord.toIsTrans hval_raw hjT
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, heq⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj1, hjNotE, hlt⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj2)
      -- Bound `B₀ * F * #(D_deg ∪ D_nonDeg)`!
      have hJtop1_bound :
          p.B₀ * p.F * (#D_deg + #D_nonDeg) ≤
            (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by
        by_cases hJ1_emp : Jtop1 = ∅
        · have h1 : D_deg = ∅ := by simp [D_deg, hJ1_emp]
          have h2 : D_nonDeg = ∅ := by simp [D_nonDeg, hJ1_emp]
          rw [h1, h2]; simp
        · -- `Jtop1` nonempty implies `recSuperLevel a M' r < targetS`!
          obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ1_emp
          have hge₀ : recSuperLevel a p.M' r ≤ superLevel p.ρ fp j₀ := by
            have := (hJtop_level j₀ (Finset.mem_filter.mp hj₀).1).2.1
            exact (Nat.le_div_iff_mul_le (by omega : 0 < p.ρ)).mpr this
          have hlt₀ : superLevel p.ρ fp j₀ < targetS := (Finset.mem_filter.mp hj₀).2
          have hsup_lt : recSuperLevel a p.M' r < targetS := lt_of_le_of_lt hge₀ hlt₀
          set H_buf := targetS * p.ρ
          have hH₀_lt_buf : H₀ < H_buf := Nat.mul_lt_mul_of_pos_right hsup_lt (by omega)
          have hbuf_eq : H₁ = H_buf + p.ρ := by
            dsimp only [H₁, H_buf, targetS]
            have hpos : 1 ≤ recSuperLevel a p.M' (r + 1) := by
              simp [recSuperLevel]
            calc recSuperLevel a p.M' (r + 1) * p.ρ
                = (recSuperLevel a p.M' (r + 1) - 1 + 1) * p.ρ := by rw [Nat.sub_add_cancel hpos]
              _ = (recSuperLevel a p.M' (r + 1) - 1) * p.ρ + p.ρ := by rw [Nat.add_mul, Nat.one_mul]
          set K_coarse := 2 ^ (H_buf - H₀)
          have hK_pos : 0 < K_coarse := Nat.two_pow_pos _
          have hKB : K_coarse * p.B₀ = B := by
            rw [hB₀_eq']
            dsimp only [K_coarse, B]
            rw [← pow_add]; congr 1; omega
          -- Every `j ∈ Jtop1` is NOT forced into any coarse segment of length `B₀ * lam`!
          have hJ1_not_coarse : ∀ j ∈ Jtop1, ∀ c < K_coarse,
              ¬ isForcedInto prec ⟨Ī.lo, Ī.lo + (K_coarse * p.B₀) * lam⟩ G sOpt j
                ⟨Ī.lo + c * (p.B₀ * lam), Ī.lo + (c + 1) * (p.B₀ * lam)⟩ := by
            intro j hj c hc hfc
            have hjT := (Finset.mem_filter.mp hj).1
            have hj_dl_lt : deepestLevel fp j < H_buf := by
              have hlt : deepestLevel fp j / p.ρ < targetS := (Finset.mem_filter.mp hj).2
              exact (Nat.div_lt_iff_lt_mul (by omega : 0 < p.ρ)).mp hlt
            have hjBot : j ∈ J_bottom := by
              have hs := Finset.mem_sdiff.mp (mem_topJobs.mp hjT).1
              rcases Finset.mem_union.mp hs.1 with h | h
              · exact absurd (Finset.mem_union_left _ h) hs.2
              · exact h
            have hj_forced_Ī : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j Ī := by
              rw [hJbot_eq, Finset.mem_filter] at hjBot; exact hjBot.2
            have hseg_c :
                (⟨Ī.lo + c * (p.B₀ * lam), Ī.lo + (c + 1) * (p.B₀ * lam)⟩ : TimeInterval) =
                dyadicSeg t H_buf (idx₀ * K_coarse + c) := by
              have hstep_eq : p.B₀ * lam = 2 ^ (t - H_buf) := by
                rw [hB₀_eq']; dsimp only [lam]; rw [← pow_add]; congr 1; omega
              rw [hstep_eq]
              exact dyadicSeg_uniform_eq hH₀_lt_buf.le (by omega)
            have hfc_fp : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j
                (dyadicSeg t H_buf (idx₀ * K_coarse + c)) := by
              rw [hKB, hĪ_eq_unif, hseg_c] at hfc
              have h1 : earliestSlot prec Ī G sOpt j ≤
                  earliestSlot prec ⟨0, 2 ^ t⟩ fp.G sOpt j := by
                rw [earliestSlot_le_iff]
                exact ⟨hj_forced_Ī.2.1, fun g hg hgj =>
                  le_earliestSlot_iff.mpr (Or.inr ⟨g, hG_sub_fp hg, hgj, le_rfl⟩)⟩
              have h2 : latestSlot prec ⟨0, 2 ^ t⟩ fp.G sOpt j ≤ latestSlot prec Ī G sOpt j := by
                rw [le_latestSlot_iff]
                exact ⟨hj_forced_Ī.2.2, fun g hg hjg =>
                  latestSlot_le_iff.mpr (Or.inr ⟨g, hG_sub_fp hg, hjg, le_rfl⟩)⟩
              exact ⟨hfc.1, hfc.2.1.trans h1, h2.trans hfc.2.2⟩
            have hc_idx : idx₀ * K_coarse + c < 2 ^ H_buf := by
              have hpow : 2 ^ H_buf = 2 ^ H₀ * K_coarse := by
                dsimp only [K_coarse]; rw [← pow_add]; congr 1; omega
              rw [hpow]
              have h1 : (idx₀ + 1) * K_coarse ≤ 2 ^ H₀ * K_coarse :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1
              omega
            exact not_isForcedInto_gt_deepest fp hj_dl_lt (by omega) hc_idx hfc_fp
          -- Transport `lemma_deg` and coarse-grid hit via `B = K_coarse * B₀`.
          set coarsePts := coarseGridPts ⟨Ī.lo, Ī.lo + B * lam⟩ K_coarse (p.B₀ * lam)
          have hcoarse_card : #coarsePts ≤ K_coarse :=
            (card_coarseGridPts_le _ _ _).trans (Nat.sub_le K_coarse 1)
          have hdeg_and_hit :
              p.B₀ * #D_deg ≤ 2 * m * Ī.len ∧
              ∀ j ∈ Jtop1, rf j < df j → ∃ pt ∈ coarsePts, rf j ≤ pt ∧ pt ≤ df j := by
            have hgen : ∀ (B' : ℕ) (hB' : 0 < B') (hEq : B' = K_coarse * p.B₀),
                let P' := IntervalPartition.uniform Ī.lo B' lam hB'
                let J1' := (topJobs prec P' G sOpt (G_in ∪ J_bottom)).filter fun j =>
                  superLevel p.ρ fp j < targetS
                let rf' := releaseDate prec P' G sOpt (G_in ∪ J_bottom)
                let df' := deadline prec P' G sOpt (G_in ∪ J_bottom)
                IsFeasibleOn m prec ⟨Ī.lo, Ī.lo + B' * lam⟩ (G_in ∪ J_bottom) sOpt →
                IsValidGuess m prec ⟨Ī.lo, Ī.lo + B' * lam⟩ G sOpt (G_in ∪ J_bottom) →
                (∀ j ∈ J1', ∀ c < K_coarse,
                  ¬ isForcedInto prec ⟨Ī.lo, Ī.lo + B' * lam⟩ G sOpt j
                    ⟨Ī.lo + c * (p.B₀ * lam), Ī.lo + (c + 1) * (p.B₀ * lam)⟩) →
                p.B₀ * #(J1'.filter fun j => rf' j = df' j) ≤ 2 * m * (B' * lam) ∧
                ∀ j ∈ J1', rf' j < df' j →
                  ∃ pt ∈ coarseGridPts ⟨Ī.lo, Ī.lo + B' * lam⟩ K_coarse (p.B₀ * lam),
                    rf' j ≤ pt ∧ pt ≤ df' j := by
              intro B' hB' hEq
              subst hEq
              intro P' J1' rf' df' hOpt' hval' hnotc'
              refine ⟨?_, ?_⟩
              · have hld := (lemma_deg hord.toIsTrans hK_pos hB₀_pos hlam_pos hG_sub_Jbar
                  (fun _ _ => rfl) hOpt' hval' (Finset.filter_subset _ _) hnotc').2
                rw [TimeInterval.len_add] at hld
                exact hld
              · intro j hj _
                exact exists_coarsePt_between_of_not_forced hord.toIsTrans hK_pos hB₀_pos
                  hlam_pos hval' (Finset.filter_subset _ _ hj) (hnotc' j hj)
            have hres := hgen B hB_pos hKB.symm (by rw [hĪ_eq_unif]; exact hOpt_Ī) hval_raw
              (by intro j hj c hc; rw [← hKB]; exact hJ1_not_coarse j hj c hc)
            have hlen_eq : Ī.len = B * lam := by rw [← hĪ_eq_unif, TimeInterval.len_add]
            exact ⟨by rw [hlen_eq]; exact hres.1, hres.2⟩
          have hdeg_bound : p.B₀ * #D_deg ≤ 2 * m * Ī.len := hdeg_and_hit.1
          have hcoarse_hit : ∀ j ∈ Jtop1, rf j < df j →
              ∃ pt ∈ coarsePts, rf j ≤ pt ∧ pt ≤ df j := hdeg_and_hit.2
          set baseJobs := G ∪ bottomJobs prec P_raw G sOpt (G_in ∪ J_bottom)
          have hdisj_bJ : Disjoint baseJobs Jtop := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            obtain ⟨huS, huNotB⟩ := mem_topJobs.mp hu2
            rcases Finset.mem_union.mp hu1 with huG | huB
            · exact (Finset.mem_sdiff.mp huS).2 huG
            · exact huNotB huB
          have hopt_no_prec : IsFeasibleOn m (fun _ _ => False) ⟨0, 2 ^ t⟩ (baseJobs ∪ Jtop) sOpt :=
            ⟨fun u _ => hOpt.slot_mem u (Finset.mem_univ u), fun _ _ _ _ h => h.elim,
             fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
               (Finset.subset_univ _))).trans (hOpt.card_le τ)⟩
          have hbusy_seg : ∀ i : Fin P_raw.numSegs,
              ∑ τ ∈ (P_raw.seg i).toFinset, busy τ ≤
                #(baseJobs.filter fun u => (P_raw.seg i).contains (sOpt u)) := by
            intro i
            have hsum_eq : ∑ τ ∈ (P_raw.seg i).toFinset, busy τ =
                #(comb.1.filter fun u => (P_raw.seg i).contains (comb.2 u)) := by
              dsimp only [busy]
              rw [← Finset.card_biUnion]
              · congr 1; ext u
                simp only [Finset.mem_biUnion, TimeInterval.mem_toFinset, Finset.mem_filter]
                constructor
                · rintro ⟨τ, hτ, hu, rfl⟩; exact ⟨hu, hτ⟩
                · rintro ⟨hu, hcont⟩; exact ⟨comb.2 u, hcont, hu, rfl⟩
              · intro τ₁ _ τ₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]
                intro u h₁ h₂
                exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
            have hsub_base : (comb.1.filter fun u => (P_raw.seg i).contains (comb.2 u)) ⊆
                (baseJobs.filter fun u => (P_raw.seg i).contains (sOpt u)) := by
              intro u hu
              rw [Finset.mem_filter] at hu ⊢
              have huB : u ∈ baseJobs := hcomb_sub hu.1
              have hseg_u := hseg_c u hu.1
              have hidx_eq : fixedSegIdx prec P_raw G sOpt u = i :=
                (P_raw.existsUnique_seg_contains (by
                  have hb := P_raw.seg_bounds i
                  exact ⟨hb.1.trans hu.2.1, lt_of_lt_of_le hu.2.2 hb.2⟩)).unique hseg_u hu.2
              have hopt_u := opt_mem_fixedSeg hG_sub_Jbar (fun _ _ => rfl)
                (by rw [hĪ_eq_unif]; exact hOpt_Ī) hval_raw huB
              rw [hidx_eq] at hopt_u
              exact ⟨huB, hopt_u⟩
            rw [hsum_eq]
            exact Finset.card_le_card hsub_base
          set L_ch := (H₁ - H₀) * (2 ^ (t - H₀) / p.F)
          have hchain_bound : ∀ (i : Fin P_raw.numSegs) (c : List J),
              c.IsChain prec →
              (∀ z ∈ c, z ∈ edf.1 ∧ (P_raw.seg i).contains (edf.2 z)) →
              c.length ≤ L_ch := by
            intro _ c hcChain hcMem
            refine chain_in_topJobs_length_le hord hF_pos hOpt fp h01 h1t hidx₀ h2F hcChain ?_
            intro z hz
            have hzT : z ∈ Jtop := hinv_e.sub_top (hcMem z hz).1
            obtain ⟨hzNotFp, hge, hlt⟩ := hJtop_level z hzT
            have hzJ : z ∈ G_in ∪ J_bottom := (Finset.mem_sdiff.mp (mem_topJobs.mp hzT).1).1
            exact ⟨hzNotFp, hOpt_Ī.slot_mem z hzJ, hge, hlt⟩
          have hnondeg := card_discarded_nonDeg_le hord hB_pos hlam_pos
            (Finset.filter_subset _ Jtop) hdisj_bJ hopt_no_prec hbusy_seg hinv_e
            (fun _ _ huv => releaseDate_mono_prec hord.toIsTrans huv)
            (fun _ _ huv => deadline_mono_prec hord.toIsTrans huv)
            (fun j _ => releaseDate_mem_pts P_raw G (G_in ∪ J_bottom) sOpt j)
            (fun j _ => deadline_mem_pts P_raw G (G_in ∪ J_bottom) sOpt j)
            (fun j hj => lemma_like_OPT_uniform hB_pos hG_sub_Jbar (fun _ _ => rfl)
              (by rw [hĪ_eq_unif]; exact hOpt_Ī) hval_raw hj)
            hchain_bound hcoarse_hit
          -- Simplify `lam * #D_nonDeg ≤ ...` by cancelling `lam > 0` after multiplying by `B₀ * F`!
          have hĪ_len_eq : Ī.len = B * lam := by
            rw [← hĪ_eq_unif, TimeInterval.len_add]
          have hnd_mul : lam * (p.B₀ * p.F * #D_nonDeg) ≤
              lam * ((4 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len) := by
            have hLch_mul : p.F * L_ch ≤ (p.M' * p.ρ) * Ī.len := by
              rw [dyadicSeg_len]
              calc p.F * ((H₁ - H₀) * (2 ^ (t - H₀) / p.F))
                  = (H₁ - H₀) * (p.F * (2 ^ (t - H₀) / p.F)) := by ring
                _ ≤ (p.M' * p.ρ) * 2 ^ (t - H₀) :=
                    Nat.mul_le_mul hHdiff_le (Nat.mul_div_le _ _)
            have hterm1 : p.B₀ * p.F * (4 * m * lam * #coarsePts) ≤ 4 * m * p.F * Ī.len := by
              calc p.B₀ * p.F * (4 * m * lam * #coarsePts)
                  ≤ p.B₀ * p.F * (4 * m * lam * K_coarse) := by gcongr
                _ = 4 * m * p.F * ((K_coarse * p.B₀) * lam) := by ring
                _ = 4 * m * p.F * Ī.len := by rw [hKB, ← hĪ_len_eq]
            have hterm2 : p.B₀ * p.F * (m * L_ch * (B * lam)) ≤
                lam * (m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀ * Ī.len) := by
              calc p.B₀ * p.F * (m * L_ch * (B * lam))
                  = lam * (m * (p.F * L_ch) * B * p.B₀) := by ring
                _ ≤ lam * (m * ((p.M' * p.ρ) * Ī.len) * p.B₀ ^ p.M' * p.B₀) := by
                    gcongr
                _ = lam * (m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀ * Ī.len) := by ring
            calc lam * (p.B₀ * p.F * #D_nonDeg)
                = p.B₀ * p.F * (lam * #D_nonDeg) := by ring
              _ ≤ p.B₀ * p.F * (lam * (4 * m * lam * #coarsePts) + m * L_ch * (B * lam)) :=
                  Nat.mul_le_mul_left _ hnondeg
              _ = lam * (p.B₀ * p.F * (4 * m * lam * #coarsePts)) +
                    p.B₀ * p.F * (m * L_ch * (B * lam)) := by ring
              _ ≤ lam * (4 * m * p.F * Ī.len) +
                    lam * (m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀ * Ī.len) :=
                  Nat.add_le_add (Nat.mul_le_mul_left lam hterm1) hterm2
              _ = lam * ((4 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len) := by
                  ring
          have hnd_bound : p.B₀ * p.F * #D_nonDeg ≤
              (4 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len :=
            Nat.le_of_mul_le_mul_left hnd_mul hlam_pos
          have hdeg_mul : p.B₀ * p.F * #D_deg ≤ 2 * m * p.F * Ī.len := by
            calc p.B₀ * p.F * #D_deg = p.F * (p.B₀ * #D_deg) := by ring
              _ ≤ p.F * (2 * m * Ī.len) := Nat.mul_le_mul_left p.F hdeg_bound
              _ = 2 * m * p.F * Ī.len := by ring
          calc p.B₀ * p.F * (#D_deg + #D_nonDeg)
              = p.B₀ * p.F * #D_deg + p.B₀ * p.F * #D_nonDeg := by ring
            _ ≤ 2 * m * p.F * Ī.len +
                (4 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len :=
                Nat.add_le_add hdeg_mul hnd_bound
            _ = (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by ring
      -- Combine `Jtop2` + child `shiftJobsIn` into `shiftJobsIn r Ī`!
      have hshift_sum :
          (∑ i : Fin P_raw.numSegs, #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i))) +
            #Jtop2 ≤ #(shiftJobsIn p.ρ a p.M' p.R fp r Ī) := by
        have hdisj_segs : Set.PairwiseDisjoint
            ((Finset.univ : Finset (Fin P_raw.numSegs)) : Set (Fin P_raw.numSegs))
            (fun i => shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i)) := by
          intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro j hj₁ hj₂
          have hc₁ := (Finset.mem_filter.mp hj₁).2
          have hc₂ := (Finset.mem_filter.mp hj₂).2
          have hτ : (⟨Ī.lo, Ī.lo + B * lam⟩ : TimeInterval).contains (sOpt j) := by
            have hb := P_raw.seg_bounds i₁
            exact ⟨hb.1.trans hc₁.1, lt_of_lt_of_le hc₁.2 hb.2⟩
          exact hne ((P_raw.existsUnique_seg_contains hτ).unique hc₁ hc₂)
        have hdisj_top2 : Disjoint
            (Finset.univ.biUnion fun i : Fin P_raw.numSegs =>
              shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i)) Jtop2 := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hj1
          have hjU := (Finset.mem_filter.mp hji).1
          obtain ⟨r', hr', hjS⟩ := Finset.mem_biUnion.mp hjU
          have hr'_ge : r + 1 ≤ r' := (Finset.mem_Ico.mp hr').1
          have hs1 : superLevel p.ρ fp j = a + r' * p.M' := (Finset.mem_filter.mp hjS).2.2
          have hs2 : superLevel p.ρ fp j = a + r * p.M' := by
            rw [← htargetS_eq]; exact (Finset.mem_filter.mp hj2).2
          have : r' * p.M' = r * p.M' := by omega
          have : r' = r := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p.M') this
          omega
        have hsub_all :
            (Finset.univ.biUnion fun i : Fin P_raw.numSegs =>
              shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i)) ∪ Jtop2 ⊆
            shiftJobsIn p.ρ a p.M' p.R fp r Ī := by
          intro j hj
          unfold shiftJobsIn
          rw [Finset.mem_filter]
          rcases Finset.mem_union.mp hj with hj1 | hj2
          · obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hj1
            obtain ⟨hjU, hjSeg⟩ := Finset.mem_filter.mp hji
            obtain ⟨r', hr', hjS⟩ := Finset.mem_biUnion.mp hjU
            rw [Finset.mem_Ico] at hr'
            have hb := P_raw.seg_bounds i
            refine ⟨Finset.mem_biUnion.mpr ⟨r', Finset.mem_Ico.mpr ⟨by omega, hr'.2⟩, hjS⟩, ?_⟩
            rw [← hĪ_eq_unif]
            exact ⟨hb.1.trans hjSeg.1, lt_of_lt_of_le hjSeg.2 hb.2⟩
          · obtain ⟨hjT, hjEq⟩ := Finset.mem_filter.mp hj2
            have hjNotFp := (hJtop_level j hjT).1
            have hjJ : j ∈ G_in ∪ J_bottom := (Finset.mem_sdiff.mp (mem_topJobs.mp hjT).1).1
            refine ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, hr_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjNotFp, hjEq.trans htargetS_eq⟩⟩,
              hOpt_Ī.slot_mem j hjJ⟩
        rw [← Finset.card_biUnion hdisj_segs, ← Finset.card_union_of_disjoint hdisj_top2]
        exact Finset.card_le_card hsub_all
      -- Final algebraic assembly for the inductive step!
      have hsum_len : ∑ i : Fin P_raw.numSegs, (P_raw.seg i).len = Ī.len := by
        rw [P_raw.sum_seg_len, hĪ_eq_unif]
      have htop_disc_card : #(Jtop \ edf.1) ≤ #Jtop2 + (#D_deg + #D_nonDeg) := by
        calc #(Jtop \ edf.1) ≤ #(Jtop2 ∪ D_deg ∪ D_nonDeg) := Finset.card_le_card hJtop_disc_sub
          _ ≤ #(Jtop2 ∪ D_deg) + #D_nonDeg := Finset.card_union_le _ _
          _ ≤ #Jtop2 + #D_deg + #D_nonDeg := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = #Jtop2 + (#D_deg + #D_nonDeg) := by omega
      have hsub_sum :
          p.B₀ * p.F *
            (∑ i : Fin P_raw.numSegs,
              (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                  bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)) ≤
          p.B₀ * p.F * (∑ i : Fin P_raw.numSegs,
              #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i))) +
          (p.R - (r + 1)) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin P_raw.numSegs,
              p.B₀ * p.F *
                (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                    bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)
            ≤ ∑ i : Fin P_raw.numSegs,
                (p.B₀ * p.F * #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i)) +
                  (p.R - (r + 1)) *
                    (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) *
                    (P_raw.seg i).len) := Finset.sum_le_sum fun i _ => hchild_ih i
          _ = p.B₀ * p.F * (∑ i : Fin P_raw.numSegs,
                #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i))) +
              (p.R - (r + 1)) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) *
                (∑ i : Fin P_raw.numSegs, (P_raw.seg i).len) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = _ := by rw [hsum_len]
      have hRr : (p.R - (r + 1)) + 1 = p.R - r := by omega
      calc p.B₀ * p.F * disc
          ≤ p.B₀ * p.F *
              ((∑ i : Fin P_raw.numSegs,
                (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                    bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)) +
               (#Jtop2 + (#D_deg + #D_nonDeg))) :=
            Nat.mul_le_mul_left _ (hdisc_split.trans (Nat.add_le_add_left htop_disc_card _))
        _ = p.B₀ * p.F *
              (∑ i : Fin P_raw.numSegs,
                (#((G.filter fun g => (P_raw.seg i).contains (sOpt g)) ∪
                    bottomJobsIn prec P_raw G sOpt (G_in ∪ J_bottom) i) - #(subRes i).1)) +
            p.B₀ * p.F * #Jtop2 + p.B₀ * p.F * (#D_deg + #D_nonDeg) := by ring
        _ ≤ (p.B₀ * p.F * (∑ i : Fin P_raw.numSegs,
              #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i))) +
             (p.R - (r + 1)) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len) +
            p.B₀ * p.F * #Jtop2 +
            (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len :=
            Nat.add_le_add (Nat.add_le_add_right hsub_sum _) hJtop1_bound
        _ = p.B₀ * p.F *
              ((∑ i : Fin P_raw.numSegs,
                #(shiftJobsIn p.ρ a p.M' p.R fp (r + 1) (P_raw.seg i))) + #Jtop2) +
            ((p.R - (r + 1)) + 1) *
              (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by ring
        _ ≤ p.B₀ * p.F * #(shiftJobsIn p.ρ a p.M' p.R fp r Ī) +
            (p.R - r) * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * Ī.len := by
            rw [hRr]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hshift_sum) _

/-- **Lemma 9 (`lemma:makespan`, `main.tex:897-915`, integer form)**: For ALL `m ≥ 1`, `q ≥ 1`,
every strict partial order `(J, prec)`, and any power-of-two horizon `T = 2^t` with
`optMakespan m prec ≤ 2^t` and `2^t ≤ Fintype.card J` (in particular `2^t = optMakespan m prec`),
Section 2's exact algorithm `solveFixedT m q prec (2^t)` returns a feasible schedule with
`q * makespan unitProc (solveFixedT m q prec (2^t)) ≤ (q + 6) * 2^t`. -/
theorem lemma_makespan_nat {J : Type*} [Fintype J] [LinearOrder J]
    {m q t : ℕ} (hm : 0 < m) (hq : 0 < q)
    {prec : J → J → Prop} [DecidableRel prec] (hord : IsStrictOrder J prec)
    (hopt_le : optMakespan m prec ≤ 2 ^ t) (hTn : 2 ^ t ≤ Fintype.card J) :
    IsFeasible m prec unitProc (solveFixedT m q prec (2 ^ t)) ∧
    q * makespan unitProc (solveFixedT m q prec (2 ^ t)) ≤ (q + 6) * 2 ^ t := by
  obtain ⟨hfeas, hmk_le⟩ := isFeasible_solveFixedT (q := q) hm hord (2 ^ t)
  refine ⟨hfeas, ?_⟩
  set n := Fintype.card J
  set disc := #(Finset.univ \ (solveFixedTPartial m q prec (2 ^ t)).1)
  suffices hdisc : q * disc ≤ 6 * 2 ^ t by
    calc q * makespan unitProc (solveFixedT m q prec (2 ^ t))
        ≤ q * (2 ^ t + disc) := Nat.mul_le_mul_left q hmk_le
      _ = q * 2 ^ t + q * disc := by ring
      _ ≤ q * 2 ^ t + 6 * 2 ^ t := Nat.add_le_add_left hdisc _
      _ = (q + 6) * 2 ^ t := by ring
  -- Obtain an optimal schedule on `[0, 2^t)`.
  obtain ⟨sOpt, hsOpt_feas, hsOpt_mk⟩ := exists_optMakespan hm hord
  have hOpt_on : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt :=
    isFeasibleOn_of_isFeasible hsOpt_feas (hsOpt_mk.le.trans hopt_le) Finset.univ
  have hn_le_mT : n ≤ m * 2 ^ t := by
    have h1 := hOpt_on.card_le_mul_len
    rw [TimeInterval.len_mk, Nat.sub_zero] at h1
    simpa [n] using h1
  -- Case 1: `m * q ≤ 6` — total jobs `n ≤ m * 2^t` already satisfies `q * disc ≤ q * n ≤ 6 * 2^t`!
  by_cases hM6 : m * q ≤ 6
  · have hdisc_le_n : disc ≤ n :=
      (Finset.card_le_card (Finset.sdiff_subset)).trans (by simp [n])
    calc q * disc ≤ q * n := Nat.mul_le_mul_left q hdisc_le_n
      _ ≤ q * (m * 2 ^ t) := Nat.mul_le_mul_left q hn_le_mT
      _ = (m * q) * 2 ^ t := by ring
      _ ≤ 6 * 2 ^ t := Nat.mul_le_mul_right _ hM6
  · push Not at hM6
    -- Case 2: `n ≤ paramK m q n` — root call guesses all jobs at `sOpt` slots, so `disc = 0`!
    by_cases hnk : n ≤ paramK m q n
    · have hall := card_solveRec_eq_all_of_card_le hord (paramK m q n) (Nat.log 2 n / (m * q))
        (Nat.zero_le (2 ^ t)) (σ_in := sOpt) (Finset.disjoint_empty_left Finset.univ)
        (by simpa [n] using hnk) (by simp) (by simpa using hOpt_on)
      have hcard_eq : #(solveFixedTPartial m q prec (2 ^ t)).1 = #(Finset.univ : Finset J) := by
        rw [solveFixedTPartial_eq_solveRec m q prec (2 ^ t) sOpt]
        have hD_eq : maxDepth m q (Fintype.card J) = Nat.log 2 n / (m * q) + 1 := by
          have := maxDepth_sub_one m q (Fintype.card J)
          have h1 := one_le_maxDepth m q (Fintype.card J)
          dsimp only [n]; omega
        rw [hD_eq]
        simpa [n] using hall
      have hdisc0 : disc = 0 := by
        dsimp only [disc]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_eq, Nat.sub_self]
      rw [hdisc0, Nat.mul_zero]
      exact Nat.zero_le _
    · -- Case 3: Main repaired analysis (`m * q ≥ 7` and `paramK m q n < n`).
      push Not at hnk
      let M := m * q
      let x := Nat.log 2 (Fintype.card J)
      let p := mkRepairedParams M x
      have hnk' : paramK m q (Fintype.card J) < Fintype.card J := hnk
      obtain ⟨hM'2, h4M', h2M', hρ8, hB₀_eq, hF_pos, h6MR, hR_le, hx_lt_R, hJ_le_k, hB₀M'_le_k,
        h2mF_le_k⟩ := repairedParams_spec hm hq hM6 hnk'
      have hM'2' : 2 ≤ p.M' := hM'2
      have hB₀_pos : 0 < p.B₀ := by rw [hB₀_eq]; exact Nat.two_pow_pos _
      have ht_le_x : t ≤ x :=
        (Nat.le_log_iff_pow_le (by decide)
          (Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos t) hTn))).mpr hTn
      obtain ⟨fp⟩ := exists_fixedPointG hord hF_pos hOpt_on
      -- Shifting on `superLevelSet p.ρ fp` over modulus `p.M'`.
      obtain ⟨a, ha, hshift_card⟩ := lemma_shift_general (U := Finset.univ)
        (superLevelSet p.ρ fp) (fun _ => Finset.subset_univ _)
        (repaired_prop_unique p.ρ fp).1 (by omega : 0 < p.M') 0 p.R
      have hseg0 : dyadicSeg t 0 0 = ⟨0, 2 ^ t⟩ := dyadicSeg_zero t
      have hshift_eq : shiftJobsIn p.ρ a p.M' p.R fp 0 (dyadicSeg t 0 0) =
          (Finset.range p.R).biUnion fun r' => superLevelSet p.ρ fp (0 + a + r' * p.M') := by
        ext j
        simp only [shiftJobsIn, hseg0, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
          Finset.mem_range, Nat.zero_le, true_and, Nat.zero_add]
        exact and_iff_left_of_imp fun _ => hOpt_on.slot_mem j (Finset.mem_univ j)
      have hroot := lemma_few_discard_repaired hm hq hM6 hord hnk' ht_le_x hOpt_on fp ha
        p.R 0 (Nat.sub_zero p.R).symm (Nat.zero_le _) (maxDepth m q (Fintype.card J))
        (by rw [Nat.sub_zero, le_maxDepth_iff]; exact hR_le) 0 (by simp [recSuperLevel])
        (by simp [recSuperLevel]) ∅ Finset.univ (Finset.empty_subset _) (by simp)
        (by simp [recSuperLevel])
        (by
          ext j
          simp only [Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and,
            recSuperLevel, Nat.zero_mul, hseg0, true_iff]
          exact ⟨Nat.two_pow_pos t, Nat.zero_le _, latestSlot_le_iff.mpr (Or.inl le_rfl)⟩)
      have hdisc_root : #(∅ ∪ (Finset.univ : Finset J)) -
          #(solveRec m prec (paramK m q (Fintype.card J)) (maxDepth m q (Fintype.card J))
            (dyadicSeg t 0 0) ∅ sOpt Finset.univ).1 = disc := by
        rw [Finset.empty_union, hseg0, ← solveFixedTPartial_eq_solveRec m q prec (2 ^ t) sOpt]
        exact (Finset.card_sdiff_of_subset (Finset.subset_univ _)).symm
      simp only [recSuperLevel, Nat.zero_mul] at hroot
      rw [hdisc_root, Nat.sub_zero, hshift_eq, dyadicSeg_len, Nat.sub_zero] at hroot
      -- Multiply `hroot` by `q` and simplify all three terms!
      have hterm_shift : q * #((Finset.range p.R).biUnion fun r' =>
          superLevelSet p.ρ fp (0 + a + r' * p.M')) ≤ 4 * 2 ^ t := by
        have h1 : p.M' * #((Finset.range p.R).biUnion fun r' =>
            superLevelSet p.ρ fp (0 + a + r' * p.M')) ≤ m * 2 ^ t :=
          hshift_card.trans (by simpa [n] using hn_le_mT)
        have h2 : M * #((Finset.range p.R).biUnion fun r' =>
            superLevelSet p.ρ fp (0 + a + r' * p.M')) ≤ 4 * (m * 2 ^ t) := by
          calc M * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M'))
              ≤ (4 * p.M') * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M')) := Nat.mul_le_mul_right _ h4M'
            _ = 4 * (p.M' * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M'))) := by ring
            _ ≤ 4 * (m * 2 ^ t) := Nat.mul_le_mul_left 4 h1
        have h3 : m * (q * #((Finset.range p.R).biUnion fun r' =>
            superLevelSet p.ρ fp (0 + a + r' * p.M'))) ≤ m * (4 * 2 ^ t) := by
          calc m * (q * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M')))
              = M * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M')) := by dsimp only [M]; ring
            _ ≤ 4 * (m * 2 ^ t) := h2
            _ = m * (4 * 2 ^ t) := by ring
        exact Nat.le_of_mul_le_mul_left h3 hm
      have hFeq : p.F = M * p.R * (p.M' * p.ρ) * p.B₀ ^ p.M' := rfl
      have htot_mul : p.B₀ * p.F * (q * disc) ≤ p.B₀ * p.F * (6 * 2 ^ t) := by
        calc p.B₀ * p.F * (q * disc) = q * (p.B₀ * p.F * disc) := by ring
          _ ≤ q * (p.B₀ * p.F * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M')) +
              p.R * (6 * m * p.F + m * (p.M' * p.ρ) * p.B₀ ^ p.M' * p.B₀) * 2 ^ t) :=
              Nat.mul_le_mul_left q hroot
          _ = p.B₀ * p.F * (q * #((Finset.range p.R).biUnion fun r' =>
                superLevelSet p.ρ fp (0 + a + r' * p.M'))) +
              (6 * M * p.R) * p.F * 2 ^ t +
              (M * p.R * (p.M' * p.ρ) * p.B₀ ^ p.M') * p.B₀ * 2 ^ t := by
              dsimp only [M]; ring
          _ ≤ p.B₀ * p.F * (4 * 2 ^ t) + p.B₀ * p.F * 2 ^ t + p.F * p.B₀ * 2 ^ t := by
              rw [← hFeq]
              exact Nat.add_le_add_right
                (Nat.add_le_add (Nat.mul_le_mul_left _ hterm_shift)
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h6MR))) _
          _ = p.B₀ * p.F * (6 * 2 ^ t) := by ring
      exact Nat.le_of_mul_le_mul_left htot_mul (Nat.mul_pos hB₀_pos hF_pos)

/-- **Lemma 9 (`lemma:makespan`, `main.tex:897-915`, real-valued form)**: For ALL `m ≥ 1`,
`q = 1 / ε ≥ 1`, any strict partial order `(J, prec)`, and any power-of-two `T = 2^t` with
`optMakespan m prec ≤ 2^t ≤ Fintype.card J`, Section 2's exact algorithm `solveFixedT` outputs a
feasible schedule with makespan at most `(1 + 6 * (1 / q)) * 2^t`. -/
theorem lemma_makespan {J : Type*} [Fintype J] [LinearOrder J]
    {m q t : ℕ} (hm : 0 < m) (hq : 0 < q)
    {prec : J → J → Prop} [DecidableRel prec] (hord : IsStrictOrder J prec)
    (hopt_le : optMakespan m prec ≤ 2 ^ t) (hTn : 2 ^ t ≤ Fintype.card J) :
    IsFeasible m prec unitProc (solveFixedT m q prec (2 ^ t)) ∧
    (makespan unitProc (solveFixedT m q prec (2 ^ t)) : ℝ) ≤
      (1 + 6 * ((1 : ℝ) / (q : ℝ))) * ((2 ^ t : ℕ) : ℝ) := by
  obtain ⟨hfeas, hnat⟩ := lemma_makespan_nat hm hq hord hopt_le hTn
  refine ⟨hfeas, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hR : (q : ℝ) * (makespan unitProc (solveFixedT m q prec (2 ^ t)) : ℝ) ≤
      ((q : ℝ) + 6) * ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hnat
  have hdiv : (makespan unitProc (solveFixedT m q prec (2 ^ t)) : ℝ) ≤
      ((q : ℝ) + 6) * ((2 ^ t : ℕ) : ℝ) / (q : ℝ) := (le_div_iff₀' hqpos).mpr hR
  calc (makespan unitProc (solveFixedT m q prec (2 ^ t)) : ℝ)
      ≤ ((q : ℝ) + 6) * ((2 ^ t : ℕ) : ℝ) / (q : ℝ) := hdiv
    _ = (1 + 6 * ((1 : ℝ) / (q : ℝ))) * ((2 ^ t : ℕ) : ℝ) := by field_simp

end RepairedLemma4AndLemma9

end Papers.arxiv_2501_09091
