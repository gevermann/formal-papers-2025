module

/- Source paper attribution (adapted work):
   Adapted from: Fenglong Song, Roland Schwan, Yuwen Chen, and Colin N. Jones,
   "Parallel KKT Solver in PIQP for Multistage Optimization", arXiv:2511.00946 (v1),
   https://arxiv.org/abs/2511.00946.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   Papers/arxiv_2511_00946/README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Flop Complexity Analysis, Workload Balancing, and Optimal Partitioning

Formalizes Section 3.3 (`\label{tab:flops_of_segments}`, lines 694–820) of *Parallel KKT Solver
in PIQP for Multistage
Optimization* (`arXiv:2511.00946v1`):

1. **Table 1 flop counts**: exact operation counts for the
   parallel and sequential phases of Cholesky factorization (Algorithm 1) and triangular solve
   (Algorithms 2–3) under uniform stage dimension $n_i = b$ and $n_g = 0$.
2. **Workload balancing and optimal integer partitioning**: derives
   the optimal ratio $\sigma = 19/7$, the continuous ideal segment length
   $\bar{N}_k^* = (N - p + 1) / (p - 1 + \sigma)$, proves that the floor/ceiling choice in
   `\eqref{eq:partition}` yields a feasible partition whenever $2p - 1 \le N$ and achieves the
   global minimum over all feasible $(N_1, N_k) \in \mathbb{N}_+^2$, and includes a concrete
   counterexample (`N = 43, p = 4`) showing why `p - 1 + \sigma` is required instead of the
   printed `p + \sigma` on line 771.
3. **Theoretical speedup $\gamma$ and Table 2**: formalizes
   $\gamma(N, p) = \mathcal{O}_{\mathrm{seq}}(N) / \mathcal{O}_{\mathrm{par}}(N; p)$, proves the
   strict upper bound $\gamma(N, p) < \gamma_{\max}(p) = (7p + 12)/19$ and asymptotic convergence
   $\gamma(N, p) \to \gamma_{\max}(p)$ as $N \to \infty$, and verifies the Table 2 threshold
   values (noting the two $N_{\gamma=2}$ discrepancies at $p \in \{14, 16\}$).

## Main declarations

- `Papers.arxiv_2511_00946.parFactorFirstFlops`,
  `Papers.arxiv_2511_00946.parFactorOtherFlops`,
  `Papers.arxiv_2511_00946.parFactorLastFlops`, `Papers.arxiv_2511_00946.seqFactorFlops`.
- `Papers.arxiv_2511_00946.parSolveFirstFlops`,
  `Papers.arxiv_2511_00946.parSolveOtherFlops`,
  `Papers.arxiv_2511_00946.parSolveLastFlops`, `Papers.arxiv_2511_00946.seqSolveFlops`.
- `Papers.arxiv_2511_00946.seqFactorComplexity`,
  `Papers.arxiv_2511_00946.parFactorComplexity`,
  `Papers.arxiv_2511_00946.idealOtherSegLen`,
  `Papers.arxiv_2511_00946.IsFeasiblePartition`,
  `Papers.arxiv_2511_00946.optOtherSegLen`, `Papers.arxiv_2511_00946.optFirstSegLen`.
- `Papers.arxiv_2511_00946.optPartition_isFeasible`,
  `Papers.arxiv_2511_00946.optPartition_global_min`,
  `Papers.arxiv_2511_00946.printedIdealSegLen_counterexample`.
- `Papers.arxiv_2511_00946.theoreticalSpeedup`, `Papers.arxiv_2511_00946.maxSpeedup`,
  `Papers.arxiv_2511_00946.theoreticalSpeedup_lt_maxSpeedup`,
  `Papers.arxiv_2511_00946.theoreticalSpeedup_tendsto`,
  `Papers.arxiv_2511_00946.table2_gammaMax_rounded`,
  `Papers.arxiv_2511_00946.table2_thresholds_verified`,
  `Papers.arxiv_2511_00946.table2_gamma2_p14_p16_erratum`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 3.3, Table 1 (`\label{tab:flops_of_segments}`, lines 733–748):
    `parFactorFirstFlops`, `parFactorOtherFlops`, `parFactorLastFlops`, `seqFactorFlops`,
    `parSolveFirstFlops`, `parSolveOtherFlops`, `parSolveLastFlops`, `seqSolveFlops`.
  - Section 3.3, Eq. `(13)` (`\label{eq:partition}`, lines 769–782): `balanceRatio`,
    `idealOtherSegLen`, `optFirstSegLen`, `optOtherSegLen`, `optPartition_isFeasible`,
    `optPartition_global_min`.
  - Section 3.3, lines 784–801 & Table 2 (`\label{tab:speedups}`, lines 804–820):
    `seqFactorComplexity`, `parFactorComplexity`, `theoreticalSpeedup`, `maxSpeedup`,
    `theoreticalSpeedup_tendsto`, `table2_gammaMax_rounded`, `table2_thresholds_verified`.

## Formalization Notes

Two verified discrepancies in Section 3.3 of `arXiv:2511.00946v1`:
1. Line 771 prints $\bar{N}_k^* \coloneqq (N - p + 1)/(p + \sigma)$, whereas balancing
   $N_1 = \sigma N_k$ in $N_1 + (p - 1) N_k + p - 1 = N$ requires denominator $p - 1 + \sigma$
   (`printedIdealSegLen_counterexample` exhibits $N = 43, p = 4$ where $p + \sigma$ misses the
   optimal integer partition $N_k^* = 7$).
2. Table 2 (line 813) prints $N_{\gamma=2} = 52$ for $p = 14$ and $N_{\gamma=2} = 58$ for
   $p = 16$; under $N_1, N_k \in \mathbb{N}_+$ in `\eqref{eq:partition}`, the exact minima are
   $53$ and $61$ (`table2_gamma2_p14_p16_erratum`).
-/

@[expose] public section

namespace Papers.arxiv_2511_00946

/-! ### 1. Table 1 Flop Counts -/

section FlopCounts

/-- Factorization flops for the first segment ($k = 1$, $p \ge 2$, $n_g = 0$):
$(7/3 N_1 - 1) b^3$. -/
noncomputable def parFactorFirstFlops (N₁ b : ℝ) : ℝ := ((7 / 3 : ℝ) * N₁ - 1) * b ^ 3

/-- Factorization flops for any interior segment ($1 < k < p$, $n_g = 0$):
$(19/3 N_k - 1) b^3$. -/
noncomputable def parFactorOtherFlops (Nk b : ℝ) : ℝ := ((19 / 3 : ℝ) * Nk - 1) * b ^ 3

/-- Factorization flops for the last segment ($k = p$, $p \ge 2$, $n_g = 0$):
$(19/3 N_p - 4) b^3$. -/
noncomputable def parFactorLastFlops (Np b : ℝ) : ℝ := ((19 / 3 : ℝ) * Np - 4) * b ^ 3

/-- Sequential phase factorization flops ($p \ge 2$, $n_g = 0$):
$(10/3 p - 16/3) b^3$. -/
noncomputable def seqFactorFlops (p b : ℝ) : ℝ := ((10 / 3 : ℝ) * p - 16 / 3) * b ^ 3

/-- Triangular solve flops (forward + backward) for the first segment ($k = 1$, $p \ge 2$,
$n_g = 0$): $(5 N_1 - 2) b^2$. -/
noncomputable def parSolveFirstFlops (N₁ b : ℝ) : ℝ := (5 * N₁ - 2) * b ^ 2

/-- Triangular solve flops (forward + backward) for any interior segment ($1 < k < p$, $n_g = 0$):
$(9 N_k - 2) b^2$. -/
noncomputable def parSolveOtherFlops (Nk b : ℝ) : ℝ := (9 * Nk - 2) * b ^ 2

/-- Triangular solve flops (forward + backward) for the last segment ($k = p$, $p \ge 2$,
$n_g = 0$): $(9 N_p - 4) b^2$. -/
noncomputable def parSolveLastFlops (Np b : ℝ) : ℝ := (9 * Np - 4) * b ^ 2

/-- Sequential phase triangular solve flops ($p \ge 2$, $n_g = 0$):
$(7 p - 11) b^2$. -/
noncomputable def seqSolveFlops (p b : ℝ) : ℝ := (7 * p - 11) * b ^ 2

/-- Operation-by-operation Algorithm 1 flop count for segment 1 ($N_1 \ge 1$, $p \ge 2$, $n_g = 0$):
$N_1$ `potrf` ($b^3/3$), $N_1 - 1$ `trsm` ($b^3$), $N_1 - 1$ `syrk` ($b^3$), and $1$ `trsm` for
$\hat{F}_1$ ($b^3$). -/
theorem alg1_first_seg_flops_eq (N₁ b : ℝ) :
    N₁ * (b ^ 3 / 3) + (N₁ - 1) * b ^ 3 + (N₁ - 1) * b ^ 3 + b ^ 3 =
      parFactorFirstFlops N₁ b := by
  rw [parFactorFirstFlops]; ring

/-- Operation-by-operation Algorithm 1 flop count for interior segment $k$ ($1 < k < p$):
adds $N_k$ `trsm` ($\hat{B}_{ik}^\top$), $N_k$ `syrk` ($\hat{A}_k$), $N_k - 1$ `gemm` ($2b^3$),
and $1$ `gemm` ($\hat{H}_k$, $2b^3$). -/
theorem alg1_other_seg_flops_eq (Nk b : ℝ) :
    (Nk * (b ^ 3 / 3) + (Nk - 1) * b ^ 3 + (Nk - 1) * b ^ 3 + b ^ 3) +
      (Nk * b ^ 3 + Nk * b ^ 3 + (Nk - 1) * (2 * b ^ 3) + 2 * b ^ 3) =
      parFactorOtherFlops Nk b := by
  rw [parFactorOtherFlops]; ring

/-- Operation-by-operation Algorithm 1 flop count for last segment $p$ ($p \ge 2$): omits
$\hat{F}_p$ ($b^3$) and $\hat{H}_p$ ($2b^3$). -/
theorem alg1_last_seg_flops_eq (Np b : ℝ) :
    (Np * (b ^ 3 / 3) + (Np - 1) * b ^ 3 + (Np - 1) * b ^ 3) +
      (Np * b ^ 3 + Np * b ^ 3 + (Np - 1) * (2 * b ^ 3)) =
      parFactorLastFlops Np b := by
  rw [parFactorLastFlops]; ring

/-- Operation-by-operation Algorithm 1 sequential phase flop count ($p \ge 2$, $n_g = 0$):
$p - 1$ iterations of `syrk` ($b^3$) + `potrf` ($b^3/3$), and $p - 2$ iterations ($k < p$) of
`trsm` ($b^3$) + `syrk` ($b^3$). -/
theorem alg1_seq_flops_eq (p b : ℝ) :
    (p - 1) * (b ^ 3 + b ^ 3 / 3) + (p - 2) * (b ^ 3 + b ^ 3) = seqFactorFlops p b := by
  rw [seqFactorFlops]; ring

/-- Operation-by-operation Algorithms 2–3 triangular solve flop count for segment 1 ($p \ge 2$). -/
theorem alg23_first_seg_flops_eq (N₁ b : ℝ) :
    (N₁ * (b ^ 2 / 2) + (N₁ - 1) * (2 * b ^ 2)) +
      (2 * b ^ 2 + N₁ * (b ^ 2 / 2) + (N₁ - 1) * (2 * b ^ 2)) =
      parSolveFirstFlops N₁ b := by
  rw [parSolveFirstFlops]; ring

/-- Operation-by-operation Algorithms 2–3 triangular solve flop count for interior segment $k$. -/
theorem alg23_other_seg_flops_eq (Nk b : ℝ) :
    (Nk * (b ^ 2 / 2) + (Nk - 1) * (2 * b ^ 2) + Nk * (2 * b ^ 2)) +
      (2 * b ^ 2 + Nk * (2 * b ^ 2) + Nk * (b ^ 2 / 2) + (Nk - 1) * (2 * b ^ 2)) =
      parSolveOtherFlops Nk b := by
  rw [parSolveOtherFlops]; ring

/-- Operation-by-operation Algorithms 2–3 triangular solve flop count for last segment $p$. -/
theorem alg23_last_seg_flops_eq (Np b : ℝ) :
    (Np * (b ^ 2 / 2) + (Np - 1) * (2 * b ^ 2) + Np * (2 * b ^ 2)) +
      (Np * (2 * b ^ 2) + Np * (b ^ 2 / 2) + (Np - 1) * (2 * b ^ 2)) =
      parSolveLastFlops Np b := by
  rw [parSolveLastFlops]; ring

/-- Operation-by-operation Algorithms 2–3 sequential phase triangular solve flop count
($p \ge 2$). -/
theorem alg23_seq_flops_eq (p b : ℝ) :
    ((p - 1) * (2 * b ^ 2 + b ^ 2 / 2) + (p - 2) * (2 * b ^ 2)) +
      ((p - 2) * (2 * b ^ 2) + (p - 1) * (b ^ 2 / 2)) =
      seqSolveFlops p b := by
  rw [seqSolveFlops]; ring

end FlopCounts

/-! ### 2. Workload Balancing and Optimal Partitioning -/

section OptimalPartitioning

/-- Sequential KKT factorization complexity
$\mathcal{O}_{\mathrm{seq}}(N) = (\frac{7}{3}N - 2)b^3$ (`ifacconf.tex` line 793). -/
noncomputable def seqFactorComplexity (N b : ℝ) : ℝ := ((7 / 3 : ℝ) * N - 2) * b ^ 3

/-- Parallel KKT factorization complexity
$\mathcal{O}_{\mathrm{par}}(N; p) =
(\max\{\frac{7}{3}N_1, \frac{19}{3}N_k\} + \frac{10}{3}p - \frac{19}{3})b^3$
(`ifacconf.tex` line 786). -/
noncomputable def parFactorComplexity (N₁ Nk p b : ℝ) : ℝ :=
  (max ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk) + (10 / 3 : ℝ) * p - 19 / 3) * b ^ 3

/-- `parFactorComplexity` equals the critical-path parallel segment cost plus sequential cost. -/
theorem parFactorComplexity_eq_max_add_seq (N₁ Nk p b : ℝ) (hb : 0 ≤ b) :
    max (parFactorFirstFlops N₁ b) (parFactorOtherFlops Nk b) + seqFactorFlops p b =
      parFactorComplexity N₁ Nk p b := by
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
  rw [parFactorFirstFlops, parFactorOtherFlops, seqFactorFlops, parFactorComplexity,
    ← max_mul_of_nonneg _ _ hb3, ← add_mul]
  congr 1
  simp only [max_def]
  split_ifs <;> linarith

/-- Workload balance ratio $\sigma = 19/7$ (`ifacconf.tex` line 770). -/
noncomputable def balanceRatio : ℝ := 19 / 7

/-- Balancing $(7/3 N_1 - 1) b^3 = (19/3 N_k - 1) b^3$ holds iff $N_1 / N_k = 19/7$
(for $b \ne 0, N_k \ne 0$). -/
theorem balance_eq_iff_ratio {N₁ Nk b : ℝ} (hb : b ≠ 0) (hNk : Nk ≠ 0) :
    parFactorFirstFlops N₁ b = parFactorOtherFlops Nk b ↔ N₁ / Nk = balanceRatio := by
  have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
  rw [parFactorFirstFlops, parFactorOtherFlops, balanceRatio, mul_left_inj' hb3, div_eq_iff hNk]
  constructor <;> intro h <;> linarith

/-- Partition objective $\max\{\frac{7}{3} N_1, \frac{19}{3} N_k\}$ in `\eqref{eq:partition}`. -/
noncomputable def partitionObj (N₁ Nk : ℕ) : ℝ :=
  max ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk)

/-- Integer partition feasibility predicate for `\eqref{eq:partition}`:
$N_1, N_k \ge 1$ and $N_1 + (p - 1) N_k + (p - 1) = N$. -/
def IsFeasiblePartition (N p N₁ Nk : ℕ) : Prop :=
  1 ≤ N₁ ∧ 1 ≤ Nk ∧ N₁ + (p - 1) * Nk + (p - 1) = N

/-- Ideal continuous segment length $\bar{N}_k^* = (N - p + 1) / (p - 1 + \sigma)$
(corrected from `p + \sigma` on `ifacconf.tex` line 771 so $N_1 = \sigma \bar{N}_k^*$ satisfies
$N_1 + (p - 1) \bar{N}_k^* + p - 1 = N$). -/
noncomputable def idealOtherSegLen (N p : ℕ) : ℝ :=
  ((N : ℝ) - (p : ℝ) + 1) / ((p : ℝ) - 1 + balanceRatio)

/-- Exact rational form of `idealOtherSegLen`:
$(N - p + 1)/(p - 1 + 19/7) = 7(N - p + 1)/(7p + 12)$. -/
theorem idealOtherSegLen_eq_rat (N p : ℕ) :
    idealOtherSegLen N p = 7 * ((N : ℝ) - p + 1) / (7 * p + 12) := by
  rw [idealOtherSegLen, balanceRatio]
  have hden : (p : ℝ) - 1 + 19 / 7 = (7 * p + 12) / 7 := by ring
  rw [hden, div_div_eq_mul_div]
  ring

/-- Computable exact rational floor $\lfloor \bar{N}_k^* \rfloor$ using integer division
`7 * (N + 1 - p) / (7 * p + 12)`. -/
def floorIdealSegLen (N p : ℕ) : ℕ :=
  (7 * (N + 1 - p)) / (7 * p + 12)

/-- Computable exact rational ceiling $\lceil \bar{N}_k^* \rceil$. -/
def ceilIdealSegLen (N p : ℕ) : ℕ :=
  (7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)

theorem floorIdealSegLen_eq_floor {N p : ℕ} (hp : 1 ≤ p) (hNp : p - 1 ≤ N) :
    (floorIdealSegLen N p : ℝ) = ↑⌊idealOtherSegLen N p⌋ := by
  rw [floorIdealSegLen, idealOtherSegLen_eq_rat]
  have hcast : 7 * ((N : ℝ) - p + 1) = ↑(7 * (N + 1 - p)) := by
    have hpN : p ≤ N + 1 := by omega
    rw [Nat.cast_mul, Nat.cast_sub hpN, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, show (7 * (p : ℝ) + 12) = ↑(7 * p + 12) by push_cast; ring]
  have hpos : 0 < 7 * p + 12 := by omega
  have hfl : Int.floor ((↑(7 * (N + 1 - p)) : ℝ) / ↑(7 * p + 12)) =
      ↑(7 * (N + 1 - p) / (7 * p + 12)) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast]
      exact (le_div_iff₀ (by exact_mod_cast hpos)).2 (by
        exact_mod_cast Nat.div_mul_le_self (7 * (N + 1 - p)) (7 * p + 12))
    · rw [Int.cast_natCast, div_lt_iff₀ (by exact_mod_cast hpos)]
      have hlt : 7 * (N + 1 - p) < (7 * (N + 1 - p) / (7 * p + 12) + 1) * (7 * p + 12) := by
        have hmod := Nat.div_add_mod (7 * (N + 1 - p)) (7 * p + 12)
        have hltm := Nat.mod_lt (7 * (N + 1 - p)) hpos
        nlinarith
      exact_mod_cast hlt
  rw [hfl, Int.cast_natCast]

theorem ceilIdealSegLen_eq_ceil {N p : ℕ} (hp : 1 ≤ p) (hNp : p - 1 ≤ N) :
    (ceilIdealSegLen N p : ℝ) = ↑⌈idealOtherSegLen N p⌉ := by
  rw [ceilIdealSegLen, idealOtherSegLen_eq_rat]
  have hcast : 7 * ((N : ℝ) - p + 1) = ↑(7 * (N + 1 - p)) := by
    have hpN : p ≤ N + 1 := by omega
    rw [Nat.cast_mul, Nat.cast_sub hpN, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, show (7 * (p : ℝ) + 12) = ↑(7 * p + 12) by push_cast; ring]
  have hpos : 0 < 7 * p + 12 := by omega
  have hceil : Int.ceil ((↑(7 * (N + 1 - p)) : ℝ) / ↑(7 * p + 12)) =
      ↑((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)) := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [Int.cast_natCast, lt_div_iff₀ (by exact_mod_cast hpos)]
      have h1 : ((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)) * (7 * p + 12) <
          7 * (N + 1 - p) + (7 * p + 12) := by
        have hmod := Nat.div_add_mod (7 * (N + 1 - p) + (7 * p + 12) - 1) (7 * p + 12)
        have hm := Nat.mul_comm (7 * p + 12)
          ((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12))
        omega
      have h1r : (((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12) : ℕ) : ℝ) *
          ↑(7 * p + 12) < ↑(7 * (N + 1 - p)) + ↑(7 * p + 12) := by
        exact_mod_cast h1
      rw [sub_one_mul]
      linarith
    · rw [Int.cast_natCast, div_le_iff₀ (by exact_mod_cast hpos)]
      have hge : 7 * (N + 1 - p) ≤
          ((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)) * (7 * p + 12) := by
        have hmod := Nat.div_add_mod (7 * (N + 1 - p) + (7 * p + 12) - 1) (7 * p + 12)
        have hltm := Nat.mod_lt (7 * (N + 1 - p) + (7 * p + 12) - 1) hpos
        have hm := Nat.mul_comm (7 * p + 12)
          ((7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12))
        omega
      exact_mod_cast hge
  rw [hceil, Int.cast_natCast]

/-- Boolean feasibility test for a candidate `Nk` at `(N, p)`. -/
def isFeasibleOtherLen (N p Nk : ℕ) : Bool :=
  (1 ≤ Nk) && ((p - 1) * Nk + (p - 1) < N)

/-- Exact integer optimal `N_k^*` from `\eqref{eq:partition}` comparing the floor and ceiling of
$\bar{N}_k^*$ (`floorIdealSegLen` vs `ceilIdealSegLen`). -/
def optOtherSegLen (N p : ℕ) : ℕ :=
  let kf := floorIdealSegLen N p
  let kc := ceilIdealSegLen N p
  if isFeasibleOtherLen N p kf then
    if isFeasibleOtherLen N p kc then
      let n1f := N - (p - 1) * kf - (p - 1)
      let n1c := N - (p - 1) * kc - (p - 1)
      if max (7 * n1f) (19 * kf) ≤ max (7 * n1c) (19 * kc) then kf else kc
    else kf
  else kc

/-- Exact integer optimal `N_1^* = N - (p - 1) N_k^* - (p - 1)` from `\eqref{eq:partition}`. -/
def optFirstSegLen (N p : ℕ) : ℕ :=
  N - (p - 1) * optOtherSegLen N p - (p - 1)

theorem partitionObj_le_iff {N₁ Nk N₁' Nk' : ℕ} :
    partitionObj N₁ Nk ≤ partitionObj N₁' Nk' ↔
      max (7 * N₁) (19 * Nk) ≤ max (7 * N₁') (19 * Nk') := by
  rw [partitionObj, partitionObj]
  have h1 : (7 / 3 : ℝ) * N₁ = (7 * (N₁ : ℝ)) / 3 := by ring
  have h2 : (19 / 3 : ℝ) * Nk = (19 * (Nk : ℝ)) / 3 := by ring
  have h3 : (7 / 3 : ℝ) * N₁' = (7 * (N₁' : ℝ)) / 3 := by ring
  have h4 : (19 / 3 : ℝ) * Nk' = (19 * (Nk' : ℝ)) / 3 := by ring
  rw [h1, h2, h3, h4]
  have hpos : (0 : ℝ) < 3 := by norm_num
  have hcmp : ∀ a b : ℕ, (7 * (a : ℝ)) / 3 ≤ (19 * (b : ℝ)) / 3 ↔ 7 * a ≤ 19 * b := by
    intro a b
    rw [div_le_div_iff_of_pos_right hpos]
    norm_cast
  have hlhs : max ((7 * (N₁ : ℝ)) / 3) ((19 * (Nk : ℝ)) / 3) =
      (↑(max (7 * N₁) (19 * Nk)) : ℝ) / 3 := by
    simp only [max_def, hcmp]
    split_ifs <;> push_cast <;> ring
  have hrhs : max ((7 * (N₁' : ℝ)) / 3) ((19 * (Nk' : ℝ)) / 3) =
      (↑(max (7 * N₁') (19 * Nk')) : ℝ) / 3 := by
    simp only [max_def, hcmp]
    split_ifs <;> push_cast <;> ring
  rw [hlhs, hrhs, div_le_div_iff_of_pos_right hpos]
  exact Nat.cast_le

/-- For `2 ≤ p` and `2 * p - 1 ≤ N`, `ceilIdealSegLen N p` is feasible if `floorIdealSegLen = 0`,
and `floorIdealSegLen N p` is feasible whenever `1 ≤ floorIdealSegLen N p`. -/
theorem optPartition_isFeasible {N p : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    IsFeasiblePartition N p (optFirstSegLen N p) (optOtherSegLen N p) := by
  let kf := floorIdealSegLen N p
  let kc := ceilIdealSegLen N p
  have hp1 : 1 ≤ p := by omega
  have hpN : p ≤ N + 1 := by omega
  have hkf_le : (7 * p + 12) * kf ≤ 7 * (N + 1 - p) := by
    simpa [kf, floorIdealSegLen, Nat.mul_comm] using
      Nat.div_mul_le_self (7 * (N + 1 - p)) (7 * p + 12)
  have hkf_feas_of_pos : 1 ≤ kf → isFeasibleOtherLen N p kf = true := by
    intro hpos
    simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hpos, ?_⟩
    have h1 : (p - 1) * ((7 * p + 12) * kf) ≤ (p - 1) * (7 * (N + 1 - p)) :=
      Nat.mul_le_mul_left (p - 1) hkf_le
    have hmul : (7 * p + 12) * ((p - 1) * kf + (p - 1)) < (7 * p + 12) * N := by
      have h2p : 1 ≤ 2 * p := by omega
      zify [hp1, hpN, h2p] at h1 hpos hN ⊢
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    exact (Nat.mul_lt_mul_left (by omega : 0 < 7 * p + 12)).1 hmul
  have hkc_pos : 1 ≤ kc := by
    change 1 ≤ (7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hkf_zero_kc_feas : kf = 0 → isFeasibleOtherLen N p kc = true := by
    intro h0
    have hlt : 7 * (N + 1 - p) < 7 * p + 12 := by
      have : floorIdealSegLen N p = 0 := h0
      rw [floorIdealSegLen, Nat.div_eq_zero_iff] at this
      omega
    have hkc_eq : kc = 1 := by
      change (7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12) = 1
      have h1 : 1 * (7 * p + 12) ≤ 7 * (N + 1 - p) + (7 * p + 12) - 1 := by omega
      have h2 : 7 * (N + 1 - p) + (7 * p + 12) - 1 < (1 + 1) * (7 * p + 12) := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq, hkc_eq]
    omega
  have hfeas_of_true : ∀ k, isFeasibleOtherLen N p k = true →
      IsFeasiblePartition N p (N - (p - 1) * k - (p - 1)) k := by
    intro k hk
    simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨by omega, hk.1, by omega⟩
  dsimp [optFirstSegLen, optOtherSegLen]
  by_cases hf : isFeasibleOtherLen N p kf = true
  · by_cases hc : isFeasibleOtherLen N p kc = true
    · by_cases hcmp : max (7 * (N - (p - 1) * kf - (p - 1))) (19 * kf) ≤
          max (7 * (N - (p - 1) * kc - (p - 1))) (19 * kc)
      · have h1 : isFeasibleOtherLen N p (floorIdealSegLen N p) = true := hf
        have h2 : isFeasibleOtherLen N p (ceilIdealSegLen N p) = true := hc
        simp only [h1, h2, ↓reduceIte]
        change max (7 * (N - (p - 1) * kf - (p - 1))) (19 * kf) ≤
            max (7 * (N - (p - 1) * kc - (p - 1))) (19 * kc) at hcmp
        split_ifs
        · exact hfeas_of_true kf hf
        · contradiction
      · have h1 : isFeasibleOtherLen N p (floorIdealSegLen N p) = true := hf
        have h2 : isFeasibleOtherLen N p (ceilIdealSegLen N p) = true := hc
        simp only [h1, h2, ↓reduceIte]
        split_ifs
        · contradiction
        · exact hfeas_of_true kc hc
    · have h1 : isFeasibleOtherLen N p (floorIdealSegLen N p) = true := hf
      have h2 : ¬isFeasibleOtherLen N p (ceilIdealSegLen N p) = true := hc
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      exact hfeas_of_true kf hf
  · have hkf0 : kf = 0 := by
      by_contra hne
      exact hf (hkf_feas_of_pos (Nat.pos_of_ne_zero hne))
    have hc : isFeasibleOtherLen N p kc = true := hkf_zero_kc_feas hkf0
    have h1 : ¬isFeasibleOtherLen N p (floorIdealSegLen N p) = true := hf
    simp only [h1]
    exact hfeas_of_true kc hc

/-- Global integer optimality of `(optFirstSegLen N p, optOtherSegLen N p)` over ALL feasible
partitions `(N₁, Nk) ∈ ℕ × ℕ` satisfying `IsFeasiblePartition N p N₁ Nk`. -/
theorem optPartition_global_min {N p N₁ Nk : ℕ} (hp : 2 ≤ p)
    (hfeas : IsFeasiblePartition N p N₁ Nk) :
    partitionObj (optFirstSegLen N p) (optOtherSegLen N p) ≤ partitionObj N₁ Nk := by
  have hp1 : 1 ≤ p := by omega
  have hN : 2 * p - 1 ≤ N := by
    rcases hfeas with ⟨h1, hk, heq⟩
    have hmul : (p - 1) * 1 ≤ (p - 1) * Nk := Nat.mul_le_mul_left _ hk
    omega
  have hpN : p ≤ N + 1 := by omega
  have hopt_feas := optPartition_isFeasible hp hN
  rw [partitionObj_le_iff]
  let kf := floorIdealSegLen N p
  let kc := ceilIdealSegLen N p
  have hkf_lt : 7 * (N + 1 - p) < (7 * p + 12) * (kf + 1) := by
    let a := 7 * (N + 1 - p)
    let d := 7 * p + 12
    have hmod := Nat.div_add_mod a d
    have hltm := Nat.mod_lt a (by omega : 0 < d)
    change a < d * (a / d + 1)
    have hmul : d * (a / d + 1) = d * (a / d) + d := by ring
    omega
  have hkf_le : (7 * p + 12) * kf ≤ 7 * (N + 1 - p) := by
    simpa [kf, floorIdealSegLen, Nat.mul_comm] using
      Nat.div_mul_le_self (7 * (N + 1 - p)) (7 * p + 12)
  have hkc_le : (7 * p + 12) * kc ≤ 7 * (N + 1 - p) + (7 * p + 11) := by
    simpa [kc, ceilIdealSegLen, Nat.mul_comm] using
      Nat.div_mul_le_self (7 * (N + 1 - p) + (7 * p + 12) - 1) (7 * p + 12)
  have hkc_ge : 7 * (N + 1 - p) ≤ (7 * p + 12) * kc := by
    let a := 7 * (N + 1 - p) + (7 * p + 12) - 1
    let d := 7 * p + 12
    have hmod := Nat.div_add_mod a d
    have hltm := Nat.mod_lt a (by omega : 0 < d)
    change 7 * (N + 1 - p) ≤ d * (a / d)
    omega
  have hkc_le_kf1 : kc ≤ kf + 1 := by
    by_contra hgt
    have h1 : kf + 2 ≤ kc := by omega
    have h2 : (7 * p + 12) * (kf + 2) ≤ 7 * (N + 1 - p) + (7 * p + 11) :=
      le_trans (Nat.mul_le_mul_left _ h1) hkc_le
    nlinarith
  have hmin_kf : ∀ k, isFeasibleOtherLen N p kf = true → k ≤ kf →
      max (7 * (N - (p - 1) * kf - (p - 1))) (19 * kf) ≤
        max (7 * (N - (p - 1) * k - (p - 1))) (19 * k) := by
    intro k hkf_t hle
    have h_bal : 19 * kf ≤ 7 * (N - (p - 1) * kf - (p - 1)) := by
      simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq] at hkf_t
      have hsub1 : (p - 1) * kf ≤ N := by omega
      have hsub2 : p - 1 ≤ N - (p - 1) * kf := by omega
      zify [hp1, hpN, hsub1, hsub2] at hkf_le ⊢
      nlinarith
    have h_mono : N - (p - 1) * kf - (p - 1) ≤ N - (p - 1) * k - (p - 1) := by
      have := Nat.mul_le_mul_left (p - 1) hle
      omega
    exact max_le (le_trans (Nat.mul_le_mul_left 7 h_mono) (le_max_left _ _))
      (le_trans h_bal (le_trans (Nat.mul_le_mul_left 7 h_mono) (le_max_left _ _)))
  have hmin_kc : ∀ k, IsFeasiblePartition N p (N - (p - 1) * k - (p - 1)) k → kc ≤ k →
      isFeasibleOtherLen N p kc = true ∧
      max (7 * (N - (p - 1) * kc - (p - 1))) (19 * kc) ≤
        max (7 * (N - (p - 1) * k - (p - 1))) (19 * k) := by
    intro k hkf_feas hle
    have hkc_pos : 1 ≤ kc := by
      change 1 ≤ (7 * (N + 1 - p) + (7 * p + 12) - 1) / (7 * p + 12)
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hkc_t : isFeasibleOtherLen N p kc = true := by
      simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hkc_pos, ?_⟩
      have h1 : (p - 1) * kc ≤ (p - 1) * k := Nat.mul_le_mul_left _ hle
      rcases hkf_feas with ⟨hk1, _, _⟩
      have hlt0 : (p - 1) * k + (p - 1) < N := by
        by_contra hge
        have : N - (p - 1) * k - (p - 1) = 0 := by omega
        omega
      omega
    have hkc_ltN : (p - 1) * kc + (p - 1) ≤ N := by
      simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq] at hkc_t
      omega
    have h_bal : 7 * (N - (p - 1) * kc - (p - 1)) ≤ 19 * kc := by
      have hsub1 : (p - 1) * kc ≤ N := by omega
      have hsub2 : p - 1 ≤ N - (p - 1) * kc := by omega
      zify [hp1, hpN, hsub1, hsub2] at hkc_ge ⊢
      nlinarith
    refine ⟨hkc_t, max_le
      (le_trans h_bal (le_trans (Nat.mul_le_mul_left 19 hle) (le_max_right _ _)))
      (le_trans (Nat.mul_le_mul_left 19 hle) (le_max_right _ _))⟩
  have hN1_eq : N₁ = N - (p - 1) * Nk - (p - 1) := by
    rcases hfeas with ⟨_, _, heq⟩; omega
  rw [hN1_eq]
  rcases le_or_gt Nk kf with hle | hgt
  · have hkf_t : isFeasibleOtherLen N p kf = true := by
      simp only [isFeasibleOtherLen, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨le_trans hfeas.2.1 hle, ?_⟩
      have hmul : (p - 1) * ((7 * p + 12) * kf) ≤ (p - 1) * (7 * (N + 1 - p)) :=
        Nat.mul_le_mul_left (p - 1) hkf_le
      have hkf1 : 1 ≤ kf := le_trans hfeas.2.1 hle
      have hlt : (7 * p + 12) * ((p - 1) * kf + (p - 1)) < (7 * p + 12) * N := by
        have h2p : 1 ≤ 2 * p := by omega
        zify [hp1, hpN, h2p] at hmul hkf1 hN ⊢
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
        nlinarith
      exact (Nat.mul_lt_mul_left (by omega : 0 < 7 * p + 12)).1 hlt
    have hle_kf := hmin_kf Nk hkf_t hle
    dsimp [optFirstSegLen, optOtherSegLen]
    have h1 : isFeasibleOtherLen N p (floorIdealSegLen N p) = true := hkf_t
    simp only [h1, ↓reduceIte]
    split_ifs with hc hcmp
    · exact hle_kf
    · exact le_trans (Nat.le_of_not_le hcmp) hle_kf
    · exact hle_kf
  · have hkc_le_Nk : kc ≤ Nk := by omega
    obtain ⟨hc, hle_kc⟩ := hmin_kc Nk (by rw [← hN1_eq]; exact hfeas) hkc_le_Nk
    dsimp [optFirstSegLen, optOtherSegLen]
    have h2 : isFeasibleOtherLen N p (ceilIdealSegLen N p) = true := hc
    simp only [h2, ↓reduceIte]
    split_ifs with hf hcmp
    · exact le_trans hcmp hle_kc
    · exact hle_kc
    · exact hle_kc

/-- Continuous lower bound for any feasible partition:
$\max\{\frac{7}{3} N_1, \frac{19}{3} N_k\} \ge \frac{133 (N - p + 1)}{21 p + 36}$. -/
theorem partitionObj_ge_continuous {N p N₁ Nk : ℕ} (hp : 2 ≤ p)
    (hfeas : IsFeasiblePartition N p N₁ Nk) :
    133 * ((N : ℝ) - p + 1) / (21 * p + 36) ≤ partitionObj N₁ Nk := by
  have hpos : (0 : ℝ) < 21 * p + 36 := by positivity
  rw [partitionObj, div_le_iff₀ hpos]
  have heq : (N₁ : ℝ) + ((p : ℝ) - 1) * Nk + ((p : ℝ) - 1) = N := by
    have hp1 : 1 ≤ p := by omega
    have hnat : N₁ + (p - 1) * Nk + (p - 1) = N := hfeas.2.2
    zify [hp1] at hnat
    exact_mod_cast hnat
  have h1 : (7 / 3 : ℝ) * N₁ ≤ max ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk) := le_max_left _ _
  have h2 : (19 / 3 : ℝ) * Nk ≤ max ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk) := le_max_right _ _
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hcomb : 57 * ((7 / 3 : ℝ) * N₁) + 21 * ((p : ℝ) - 1) * ((19 / 3 : ℝ) * Nk) ≤
      (57 + 21 * ((p : ℝ) - 1)) * max ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk) := by
    nlinarith
  have hid : 57 * ((7 / 3 : ℝ) * N₁) + 21 * ((p : ℝ) - 1) * ((19 / 3 : ℝ) * Nk) =
      133 * ((N : ℝ) - p + 1) := by
    nlinarith
  have hcoef : 57 + 21 * ((p : ℝ) - 1) = 21 * (p : ℝ) + 36 := by ring
  rw [hid, hcoef] at hcomb
  linarith

/-- Erratum counterexample for line 771 (`\bar{N}_k^* \coloneqq (N - p + 1)/(p + \sigma)`):
at `N = 43, p = 4`, the formula with denominator `p + \sigma` yields `280/47 ∈ (5, 6)`, so both its
floor (`5`) and ceiling (`6`) miss the true optimal `N_k^* = 7` (`N_1^* = 19`), giving strictly
suboptimal objective `154/3` or `49` vs `133/3`. -/
theorem printedIdealSegLen_counterexample :
    let printedIdeal : ℝ := ((43 : ℝ) - 4 + 1) / (4 + balanceRatio)
    5 < printedIdeal ∧ printedIdeal < 6 ∧
    IsFeasiblePartition 43 4 19 7 ∧
    partitionObj 19 7 < partitionObj (43 - 3 * 5 - 3) 5 ∧
    partitionObj 19 7 < partitionObj (43 - 3 * 6 - 3) 6 := by
  dsimp only
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [balanceRatio]; norm_num
  · rw [balanceRatio]; norm_num
  · rw [partitionObj, partitionObj]; norm_num
  · rw [partitionObj, partitionObj]; norm_num

end OptimalPartitioning

/-! ### 3. Theoretical Speedup $\gamma(N, p)$ and Table 2 -/

section SpeedupsAndTable2

/-- Theoretical factorization speedup
$\gamma(N, p) = \mathcal{O}_{\mathrm{seq}}(N) / \mathcal{O}_{\mathrm{par}}(N; p)$
(`ifacconf.tex` line 798), independent of $b > 0$. -/
noncomputable def theoreticalSpeedup (N p : ℕ) : ℝ :=
  seqFactorComplexity N 1 / parFactorComplexity (optFirstSegLen N p) (optOtherSegLen N p) p 1

/-- Scale invariance of theoretical speedup for any block size `b > 0`. -/
theorem theoreticalSpeedup_scale_invariant (N p : ℕ) {b : ℝ} (hb : 0 < b) :
    seqFactorComplexity N b / parFactorComplexity (optFirstSegLen N p) (optOtherSegLen N p) p b =
      theoreticalSpeedup N p := by
  have hb3 : b ^ 3 ≠ 0 := (pow_pos hb 3).ne'
  rw [theoreticalSpeedup, seqFactorComplexity, parFactorComplexity, seqFactorComplexity,
    parFactorComplexity]
  simp only [one_pow, mul_one]
  rw [mul_div_mul_right _ _ hb3]

/-- Asymptotic maximum speedup $\gamma_{\max}(p) = (7p + 12)/19$ for $p$ threads. -/
noncomputable def maxSpeedup (p : ℕ) : ℝ := (7 * (p : ℝ) + 12) / 19

private lemma cont_den_pos {N p : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    0 < 133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hNp : (2 : ℝ) * p - 1 ≤ N := by
    have hc : (2 * (p : ℝ) - 1) = ↑(2 * p - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    rw [hc]; exact_mod_cast hN
  have hdenp : (0 : ℝ) < 21 * p + 36 := by positivity
  have hnum : 0 < 133 * ((N : ℝ) - p + 1) + ((10 / 3 : ℝ) * p - 19 / 3) * (21 * p + 36) := by
    nlinarith
  have hrel : 133 * ((N : ℝ) - p + 1) / (21 * p + 36) + ((10 / 3 : ℝ) * p - 19 / 3) =
      (133 * ((N : ℝ) - p + 1) + ((10 / 3 : ℝ) * p - 19 / 3) * (21 * p + 36)) /
        (21 * p + 36) := by
    field_simp
  linarith [div_pos hnum hdenp]

/-- Continuous upper bound on theoretical speedup for any `N ≥ 2 * p - 1`, `p ≥ 2`. -/
theorem theoreticalSpeedup_le_continuous {N p : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    theoreticalSpeedup N p ≤
      ((7 / 3 : ℝ) * N - 2) /
        (133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3) := by
  have hfeas := optPartition_isFeasible hp hN
  have hge := partitionObj_ge_continuous hp hfeas
  have hden1 := cont_den_pos hp hN
  have hseq : 0 ≤ (7 / 3 : ℝ) * N - 2 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hNp : (2 : ℝ) * p - 1 ≤ N := by
      have hc : (2 * (p : ℝ) - 1) = ↑(2 * p - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      rw [hc]; exact_mod_cast hN
    linarith
  rw [theoreticalSpeedup, seqFactorComplexity, parFactorComplexity]
  simp only [one_pow, mul_one]
  refine div_le_div_of_nonneg_left hseq hden1 ?_
  change 133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3 ≤
    partitionObj (optFirstSegLen N p) (optOtherSegLen N p) + (10 / 3 : ℝ) * p - 19 / 3
  linarith

/-- Strict bound $\gamma(N, p) < \gamma_{\max}(p)$ for every $p \ge 2$ and $N \ge 2p - 1$. -/
theorem theoreticalSpeedup_lt_maxSpeedup {N p : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    theoreticalSpeedup N p < maxSpeedup p := by
  have hle := theoreticalSpeedup_le_continuous hp hN
  refine lt_of_le_of_lt hle ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden1 := cont_den_pos hp hN
  rw [maxSpeedup, div_lt_div_iff₀ hden1 (by norm_num : (0 : ℝ) < 19)]
  have h7 : (7 * (p : ℝ) + 12) * (133 * ((N : ℝ) - p + 1) / (21 * p + 36)) =
      133 * ((N : ℝ) - p + 1) / 3 := by
    have : 21 * (p : ℝ) + 36 = 3 * (7 * p + 12) := by ring
    rw [this]
    have hne : 7 * (p : ℝ) + 12 ≠ 0 := by linarith
    field_simp
  have hdiff : (7 * (p : ℝ) + 12) *
      (133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3) -
      19 * ((7 / 3 : ℝ) * N - 2) =
      (7 * (p : ℝ) + 12) * ((10 / 3 : ℝ) * p - 19 / 3) + 38 - 133 * ((p : ℝ) - 1) / 3 := by
    rw [mul_sub, mul_add, h7]
    ring
  have hpos : 0 < (7 * (p : ℝ) + 12) * ((10 / 3 : ℝ) * p - 19 / 3) + 38 -
      133 * ((p : ℝ) - 1) / 3 := by
    nlinarith
  linarith

/-- Asymptotic convergence $\lim_{N \to \infty} \gamma(N, p) = \gamma_{\max}(p)$
for any $p \ge 2$. -/
theorem theoreticalSpeedup_tendsto {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun N : ℕ ↦ theoreticalSpeedup N p) Filter.atTop (nhds (maxSpeedup p)) := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hdenp : (0 : ℝ) < 21 * p + 36 := by positivity
  have h_upper : ∀ᶠ N : ℕ in Filter.atTop,
      theoreticalSpeedup N p ≤
        ((7 / 3 : ℝ) * N - 2) /
          (133 * ((N : ℝ) - p + 1) / (21 * p + 36) + ((10 / 3 : ℝ) * p - 19 / 3)) := by
    rw [Filter.eventually_atTop]
    refine ⟨2 * p - 1, fun N hN ↦ ?_⟩
    simpa [sub_eq_add_neg, add_assoc] using theoreticalSpeedup_le_continuous hp hN
  have h_lower : ∀ᶠ N : ℕ in Filter.atTop,
      ((7 / 3 : ℝ) * N - 2) /
          (133 * ((N : ℝ) - p + 1) / (21 * p + 36) + ((19 / 3 : ℝ) * p + (10 / 3 : ℝ) * p)) ≤
        theoreticalSpeedup N p := by
    rw [Filter.eventually_atTop]
    refine ⟨3 * p + 10, fun N hN ↦ ?_⟩
    have hN2p : 2 * p - 1 ≤ N := by omega
    have hpN : p ≤ N + 1 := by omega
    have hfeas_opt := optPartition_isFeasible hp hN2p
    let kf := floorIdealSegLen N p
    have hkf_pos : 1 ≤ kf := by
      change 1 ≤ (7 * (N + 1 - p)) / (7 * p + 12)
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hdiv : (7 * p + 12) * kf ≤ 7 * (N + 1 - p) := by
      simpa [kf, floorIdealSegLen, Nat.mul_comm] using
        Nat.div_mul_le_self (7 * (N + 1 - p)) (7 * p + 12)
    have hsub_le : (p - 1) * kf + (p - 1) ≤ N := by
      have h1 : (p - 1) * ((7 * p + 12) * kf) ≤ (p - 1) * (7 * (N + 1 - p)) :=
        Nat.mul_le_mul_left (p - 1) hdiv
      have hmul : (7 * p + 12) * ((p - 1) * kf + (p - 1)) < (7 * p + 12) * N := by
        zify [hp1, hpN] at h1 hkf_pos hN2p ⊢
        have hp2z : (2 : ℤ) ≤ p := by exact_mod_cast hp
        nlinarith
      exact ((Nat.mul_lt_mul_left (by omega : 0 < 7 * p + 12)).1 hmul).le
    have hkf_feas : IsFeasiblePartition N p (N - (p - 1) * kf - (p - 1)) kf :=
      ⟨Nat.sub_pos_of_lt (by
          have : (p - 1) * kf + (p - 1) < N := by
            have h1 : (p - 1) * ((7 * p + 12) * kf) ≤ (p - 1) * (7 * (N + 1 - p)) :=
              Nat.mul_le_mul_left (p - 1) hdiv
            have hmul : (7 * p + 12) * ((p - 1) * kf + (p - 1)) < (7 * p + 12) * N := by
              zify [hp1, hpN] at h1 hN2p ⊢
              have hp2z : (2 : ℤ) ≤ p := by exact_mod_cast hp
              nlinarith
            exact (Nat.mul_lt_mul_left (by omega : 0 < 7 * p + 12)).1 hmul
          omega),
        hkf_pos, by omega⟩
    have hmin := optPartition_global_min hp hkf_feas
    have hkf_le : (kf : ℝ) ≤ 7 * ((N : ℝ) - p + 1) / (7 * p + 12) := by
      rw [le_div_iff₀ (by linarith)]
      have hcast : (↑(7 * (N + 1 - p)) : ℝ) = 7 * ((N : ℝ) - p + 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hpN, Nat.cast_add, Nat.cast_one]; ring
      rw [← hcast]
      exact_mod_cast (by linarith : kf * (7 * p + 12) ≤ 7 * (N + 1 - p))
    have hkf_gt : 7 * (N + 1 - p) < (7 * p + 12) * (kf + 1) := by
      let a := 7 * (N + 1 - p)
      let d := 7 * p + 12
      have hmod := Nat.div_add_mod a d
      have hltm := Nat.mod_lt a (by omega : 0 < d)
      change a < d * (a / d + 1)
      have hmul : d * (a / d + 1) = d * (a / d) + d := by ring
      omega
    have hkf_ge : 7 * ((N : ℝ) - p + 1) / (7 * p + 12) - 1 < (kf : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
      have hcast : (↑(7 * (N + 1 - p)) : ℝ) = 7 * ((N : ℝ) - p + 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hpN, Nat.cast_add, Nat.cast_one]; ring
      rw [← hcast]
      exact_mod_cast (by linarith : 7 * (N + 1 - p) < (kf + 1) * (7 * p + 12))
    have hN1_bound : (7 / 3 : ℝ) * ↑(N - (p - 1) * kf - (p - 1)) ≤
        133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (7 / 3 : ℝ) * (p - 1) := by
      have heq : (↑(N - (p - 1) * kf - (p - 1)) : ℝ) =
          (N : ℝ) - ((p : ℝ) - 1) * kf - ((p : ℝ) - 1) := by
        have hsub : (p - 1) * kf + (p - 1) ≤ N := hsub_le
        have h1 : (p - 1) * kf ≤ N := by omega
        have h2 : p - 1 ≤ N - (p - 1) * kf := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
      rw [heq]
      have h133 : 133 * ((N : ℝ) - p + 1) / (21 * p + 36) =
          (7 / 3 : ℝ) * ((N : ℝ) - p + 1 - (p - 1) * (7 * ((N : ℝ) - p + 1) / (7 * p + 12))) := by
        have hne : (7 * (p : ℝ) + 12) ≠ 0 := by linarith
        have hne2 : (21 * (p : ℝ) + 36) ≠ 0 := by linarith
        field_simp
        ring
      rw [h133]
      nlinarith
    have hNk_bound : (19 / 3 : ℝ) * kf ≤ 133 * ((N : ℝ) - p + 1) / (21 * p + 36) := by
      have : 133 * ((N : ℝ) - p + 1) / (21 * p + 36) =
          (19 / 3 : ℝ) * (7 * ((N : ℝ) - p + 1) / (7 * p + 12)) := by
        have hne : (7 * (p : ℝ) + 12) ≠ 0 := by linarith
        have hne2 : (21 * (p : ℝ) + 36) ≠ 0 := by linarith
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hkf_le (by norm_num)
    have hobj_kf : partitionObj (N - (p - 1) * kf - (p - 1)) kf ≤
        133 * ((N : ℝ) - p + 1) / (21 * p + 36) + (7 / 3 : ℝ) * (p - 1) := by
      rw [partitionObj]
      exact max_le hN1_bound (by linarith)
    have hpar_le : parFactorComplexity (optFirstSegLen N p) (optOtherSegLen N p) p 1 ≤
        133 * ((N : ℝ) - p + 1) / (21 * p + 36) + ((19 / 3 : ℝ) * p + (10 / 3 : ℝ) * p) := by
      rw [parFactorComplexity]
      simp only [one_pow, mul_one]
      change partitionObj (optFirstSegLen N p) (optOtherSegLen N p) + (10 / 3 : ℝ) * p - 19 / 3 ≤ _
      linarith
    have hpar_pos : 0 < parFactorComplexity (optFirstSegLen N p) (optOtherSegLen N p) p 1 := by
      rw [parFactorComplexity]
      simp only [one_pow, mul_one]
      have hge := partitionObj_ge_continuous hp hfeas_opt
      have hNge : (2 : ℝ) * p - 1 ≤ N := by
        have hc : (2 * (p : ℝ) - 1) = ↑(2 * p - 1) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        rw [hc]; exact_mod_cast hN2p
      have hnum : 0 < 133 * ((N : ℝ) - p + 1) + ((10 / 3 : ℝ) * p - 19 / 3) * (21 * p + 36) := by
        nlinarith
      have hrel : 133 * ((N : ℝ) - p + 1) / (21 * p + 36) + ((10 / 3 : ℝ) * p - 19 / 3) =
          (133 * ((N : ℝ) - p + 1) + ((10 / 3 : ℝ) * p - 19 / 3) * (21 * p + 36)) /
            (21 * p + 36) := by
        field_simp
      change 0 < partitionObj (optFirstSegLen N p) (optOtherSegLen N p) + (10 / 3 : ℝ) * p - 19 / 3
      linarith [div_pos hnum hdenp]
    have hseq_nn : 0 ≤ (7 / 3 : ℝ) * N - 2 := by
      have : (3 : ℝ) * p + 10 ≤ N := by exact_mod_cast hN
      linarith
    rw [theoreticalSpeedup, seqFactorComplexity]
    simp only [one_pow, mul_one]
    exact div_le_div_of_nonneg_left hseq_nn hpar_pos hpar_le
  have htend : ∀ c : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ((7 / 3 : ℝ) * N - 2) /
          (133 * ((N : ℝ) - p + 1) / (21 * p + 36) + c))
        Filter.atTop (nhds (maxSpeedup p)) := by
    intro c
    let num : ℕ → ℝ := fun N ↦ (7 / 3 : ℝ) - 2 / (N : ℝ)
    let den : ℕ → ℝ := fun N ↦
      133 / (21 * p + 36) + (133 * (-(p : ℝ) + 1) / (21 * p + 36) + c) / (N : ℝ)
    have hnum : Filter.Tendsto num Filter.atTop (nhds (7 / 3 : ℝ)) := by
      have ht : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [num] using (tendsto_const_nhds (x := (7 / 3 : ℝ))).sub ht
    have hden : Filter.Tendsto den Filter.atTop (nhds (133 / (21 * (p : ℝ) + 36))) := by
      have ht : Filter.Tendsto
          (fun N : ℕ ↦ (133 * (-(p : ℝ) + 1) / (21 * p + 36) + c) / (N : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [den] using (tendsto_const_nhds (x := 133 / (21 * (p : ℝ) + 36))).add ht
    have hlim : (7 / 3 : ℝ) / (133 / (21 * (p : ℝ) + 36)) = maxSpeedup p := by
      rw [maxSpeedup]
      have hne : (21 * (p : ℝ) + 36) ≠ 0 := by linarith
      field_simp
      ring
    have hdiv := hnum.div hden (by positivity)
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun N hN1 ↦ ?_⟩
    have hNn0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    change num N / den N = _
    dsimp [num, den]
    field_simp
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (htend ((19 / 3 : ℝ) * p + (10 / 3 : ℝ) * p))
    (htend ((10 / 3 : ℝ) * p - 19 / 3)) h_lower h_upper

/-- Exact integer-scaled numerator of `theoreticalSpeedup N p` (times `3`): `7 * N - 6`. -/
def speedupNum (N : ℕ) : ℕ := 7 * N - 6

/-- Exact integer-scaled denominator of `theoreticalSpeedup N p` (times `3`):
`max (7 * N₁*) (19 * N_k*) + 10 * p - 19`. -/
def speedupDen (N p : ℕ) : ℕ :=
  max (7 * optFirstSegLen N p) (19 * optOtherSegLen N p) + 10 * p - 19

theorem theoreticalSpeedup_eq_nat_div {N p : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    theoreticalSpeedup N p = (speedupNum N : ℝ) / (speedupDen N p : ℝ) := by
  rw [theoreticalSpeedup, seqFactorComplexity, parFactorComplexity, speedupNum, speedupDen]
  simp only [one_pow, mul_one]
  have h1 : 6 ≤ 7 * N := by omega
  have h2 : 19 ≤ max (7 * optFirstSegLen N p) (19 * optOtherSegLen N p) + 10 * p := by omega
  have hnum : (7 / 3 : ℝ) * N - 2 = (↑(7 * N - 6) : ℝ) / 3 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have hden : max ((7 / 3 : ℝ) * optFirstSegLen N p) ((19 / 3 : ℝ) * optOtherSegLen N p) +
      (10 / 3 : ℝ) * p - 19 / 3 =
      (↑(max (7 * optFirstSegLen N p) (19 * optOtherSegLen N p) + 10 * p - 19) : ℝ) / 3 := by
    rw [Nat.cast_sub h2, Nat.cast_add]
    have hpos : (0 : ℝ) < 3 := by norm_num
    have hcmp : (7 / 3 : ℝ) * optFirstSegLen N p ≤ (19 / 3 : ℝ) * optOtherSegLen N p ↔
        7 * optFirstSegLen N p ≤ 19 * optOtherSegLen N p := by
      have ha : (7 / 3 : ℝ) * optFirstSegLen N p = (7 * (optFirstSegLen N p : ℝ)) / 3 := by ring
      have hb : (19 / 3 : ℝ) * optOtherSegLen N p = (19 * (optOtherSegLen N p : ℝ)) / 3 := by ring
      rw [ha, hb, div_le_div_iff_of_pos_right hpos]
      norm_cast
    simp only [max_def, hcmp]
    split_ifs <;> push_cast <;> ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]

/-- Table 2 (`\label{tab:speedups}`, line 811): verification of all 8 reported $\gamma_{\max}$
values (rounded to 2 decimal places) for $p \in \{2, 4, 6, 8, 10, 12, 14, 16\}$. -/
theorem table2_gammaMax_rounded :
    |(maxSpeedup 2 - 1.37)| < 0.005 ∧
    |(maxSpeedup 4 - 2.11)| < 0.005 ∧
    |(maxSpeedup 6 - 2.84)| < 0.005 ∧
    |(maxSpeedup 8 - 3.58)| < 0.005 ∧
    |(maxSpeedup 10 - 4.32)| < 0.005 ∧
    |(maxSpeedup 12 - 5.05)| < 0.005 ∧
    |(maxSpeedup 14 - 5.79)| < 0.005 ∧
    |(maxSpeedup 16 - 6.53)| < 0.005 := by
  unfold maxSpeedup
  norm_num

private lemma theoreticalSpeedup_lt_of_le_cont {N N₀ p : ℕ} {thresh : ℝ}
    (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) (hNN₀ : N ≤ N₀)
    (hle : ((7 / 3 : ℝ) * N₀ - 2) <
      thresh * (133 * ((N₀ : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3))
    (hslope : 133 * thresh / (21 * p + 36) ≤ 7 / 3) :
    theoreticalSpeedup N p < thresh := by
  refine lt_of_le_of_lt (theoreticalSpeedup_le_continuous hp hN) ?_
  have hNle : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN₀
  have hden1 := cont_den_pos hp hN
  rw [div_lt_iff₀ hden1]
  have hdiff : ((7 / 3 : ℝ) - 133 * thresh / (21 * p + 36)) * (N : ℝ) ≤
      ((7 / 3 : ℝ) - 133 * thresh / (21 * p + 36)) * (N₀ : ℝ) :=
    mul_le_mul_of_nonneg_left hNle (sub_nonneg.2 hslope)
  have hid1 : (7 / 3 : ℝ) * N - thresh * (133 * ((N : ℝ) - p + 1) / (21 * p + 36) +
      (10 / 3 : ℝ) * p - 19 / 3) =
      ((7 / 3 : ℝ) - 133 * thresh / (21 * p + 36)) * N -
      thresh * (133 * (-(p : ℝ) + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3) := by ring
  have hid2 : (7 / 3 : ℝ) * N₀ - thresh * (133 * ((N₀ : ℝ) - p + 1) / (21 * p + 36) +
      (10 / 3 : ℝ) * p - 19 / 3) =
      ((7 / 3 : ℝ) - 133 * thresh / (21 * p + 36)) * N₀ -
      thresh * (133 * (-(p : ℝ) + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3) := by ring
  linarith

private lemma nat_speedup_range_lt (p lo hi a b : ℕ) (hp : 2 ≤ p) (hlo1 : 1 ≤ lo) (hb : 0 < b)
    (h : (List.range (hi - lo)).all
      (fun d ↦ decide (speedupNum (lo + d) * b < a * speedupDen (lo + d) p)) = true) :
    ∀ N, lo ≤ N → N < hi → theoreticalSpeedup N p < (a : ℝ) / (b : ℝ) := by
  intro N hlo hhi
  rw [theoreticalSpeedup_eq_nat_div hp (by omega)]
  have hd : N - lo < hi - lo := by omega
  have hmem : N - lo ∈ List.range (hi - lo) := List.mem_range.2 hd
  have hdec := of_decide_eq_true (List.all_eq_true.1 h (N - lo) hmem)
  have hN : lo + (N - lo) = N := by omega
  rw [hN] at hdec
  have hden_pos : (0 : ℝ) < speedupDen N p := by
    have : 0 < speedupDen N p := by rw [speedupDen]; omega
    exact_mod_cast this
  rw [div_lt_div_iff₀ hden_pos (by exact_mod_cast hb)]
  exact_mod_cast hdec

/-- Horizon `Nmin` is the minimal feasible horizon (`≥ 2p - 1`) whose optimal speedup reaches
`thresh`. -/
def IsMinHorizonFor (Nmin p : ℕ) (thresh : ℚ) : Prop :=
  (thresh : ℝ) ≤ theoreticalSpeedup Nmin p ∧
    ∀ N, 2 * p - 1 ≤ N → N < Nmin → theoreticalSpeedup N p < (thresh : ℝ)

private lemma prove_min_horizon (Ncont Nmin p a b : ℕ) (thresh : ℚ)
    (hp : 2 ≤ p) (_hNmin : 2 * p - 1 ≤ Nmin) (hcont_le : 2 * p - 1 ≤ Ncont)
    (_hle_cont : Ncont ≤ Nmin) (hb : 0 < b)
    (ht_eq : (thresh : ℝ) = (a : ℝ) / (b : ℝ))
    (hslope : 133 * (thresh : ℝ) / (21 * p + 36) ≤ 7 / 3)
    (hcont_lt : ((7 / 3 : ℝ) * Ncont - 2) <
      (thresh : ℝ) * (133 * ((Ncont : ℝ) - p + 1) / (21 * p + 36) + (10 / 3 : ℝ) * p - 19 / 3))
    (hgap : (List.range (Nmin - Ncont)).all
      (fun d ↦ decide (speedupNum (Ncont + d) * b < a * speedupDen (Ncont + d) p)) = true)
    (hat : decide (a * speedupDen Nmin p ≤ speedupNum Nmin * b) = true) :
    IsMinHorizonFor Nmin p thresh := by
  refine ⟨?_, fun N hN hlt ↦ ?_⟩
  · rw [ht_eq, theoreticalSpeedup_eq_nat_div hp (by omega)]
    have hden_pos : (0 : ℝ) < speedupDen Nmin p := by
      have : 0 < speedupDen Nmin p := by rw [speedupDen]; omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by exact_mod_cast hb) hden_pos]
    exact_mod_cast of_decide_eq_true hat
  · by_cases hNc : N ≤ Ncont
    · exact theoreticalSpeedup_lt_of_le_cont hp hN hNc hcont_lt hslope
    · rw [ht_eq]
      exact nat_speedup_range_lt p Ncont Nmin a b hp (by omega) hb hgap N (by omega) hlt

private lemma prove_min_horizon_direct (Nmin p a b : ℕ) (thresh : ℚ)
    (hp : 2 ≤ p) (hNmin : 2 * p - 1 ≤ Nmin) (hb : 0 < b)
    (ht_eq : (thresh : ℝ) = (a : ℝ) / (b : ℝ))
    (hgap : (List.range (Nmin - (2 * p - 1))).all
      (fun d ↦ decide (speedupNum (2 * p - 1 + d) * b < a * speedupDen (2 * p - 1 + d) p)) = true)
    (hat : decide (a * speedupDen Nmin p ≤ speedupNum Nmin * b) = true) :
    IsMinHorizonFor Nmin p thresh := by
  refine ⟨?_, fun N hN hlt ↦ ?_⟩
  · rw [ht_eq, theoreticalSpeedup_eq_nat_div hp (by omega)]
    have hden_pos : (0 : ℝ) < speedupDen Nmin p := by
      have : 0 < speedupDen Nmin p := by rw [speedupDen]; omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by exact_mod_cast hb) hden_pos]
    exact_mod_cast of_decide_eq_true hat
  · rw [ht_eq]
    exact nat_speedup_range_lt p (2 * p - 1) Nmin a b hp (by omega) hb hgap N hN hlt

/-- Exact verification of Table 2 (`\label{tab:speedups}`, lines 804–820) minimal horizons:
- `N_{γ=2}` for $p \in \{4, 6, 8, 10, 12\}$ equals `83, 35, 35, 41, 46`;
- `N_{γ=3}` for $p \in \{8, 10, 12, 14, 16\}$ equals `133, 101, 93, 102, 102`;
- `N_{γ=4}` for $p \in \{10, 12, 14, 16\}$ equals `536, 244, 201, 190`;
- `N_{0.9 γ_max}` for $p \in \{2, 4, 6, 8, 10, 12, 14, 16\}$ equals
  `5, 43, 120, 239, 384, 573, 813, 1060`. -/
theorem table2_thresholds_verified :
    IsMinHorizonFor 83 4 2 ∧
    IsMinHorizonFor 35 6 2 ∧
    IsMinHorizonFor 35 8 2 ∧
    IsMinHorizonFor 41 10 2 ∧
    IsMinHorizonFor 46 12 2 ∧
    IsMinHorizonFor 133 8 3 ∧
    IsMinHorizonFor 101 10 3 ∧
    IsMinHorizonFor 93 12 3 ∧
    IsMinHorizonFor 102 14 3 ∧
    IsMinHorizonFor 102 16 3 ∧
    IsMinHorizonFor 536 10 4 ∧
    IsMinHorizonFor 244 12 4 ∧
    IsMinHorizonFor 201 14 4 ∧
    IsMinHorizonFor 190 16 4 ∧
    IsMinHorizonFor 5 2 ((9 / 10 : ℚ) * ((7 * 2 + 12) / 19)) ∧
    IsMinHorizonFor 43 4 ((9 / 10 : ℚ) * ((7 * 4 + 12) / 19)) ∧
    IsMinHorizonFor 120 6 ((9 / 10 : ℚ) * ((7 * 6 + 12) / 19)) ∧
    IsMinHorizonFor 239 8 ((9 / 10 : ℚ) * ((7 * 8 + 12) / 19)) ∧
    IsMinHorizonFor 384 10 ((9 / 10 : ℚ) * ((7 * 10 + 12) / 19)) ∧
    IsMinHorizonFor 573 12 ((9 / 10 : ℚ) * ((7 * 12 + 12) / 19)) ∧
    IsMinHorizonFor 813 14 ((9 / 10 : ℚ) * ((7 * 14 + 12) / 19)) ∧
    IsMinHorizonFor 1060 16 ((9 / 10 : ℚ) * ((7 * 16 + 12) / 19)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prove_min_horizon 80 83 4 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 30 35 6 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 32 35 8 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 36 41 10 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 41 46 12 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 130 133 8 3 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 96 101 10 3 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 92 93 12 3 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 95 102 14 3 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 100 102 16 3 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 530 536 10 4 1 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 239 244 12 4 1 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 197 201 14 4 1 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 186 190 16 4 1 4 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon_direct 5 2 117 95 ((9 / 10 : ℚ) * ((7 * 2 + 12) / 19))
      (by omega) (by omega) (by omega) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 38 43 4 36 19 ((9 / 10 : ℚ) * ((7 * 4 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 113 120 6 243 95 ((9 / 10 : ℚ) * ((7 * 6 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 226 239 8 306 95 ((9 / 10 : ℚ) * ((7 * 8 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 377 384 10 369 95 ((9 / 10 : ℚ) * ((7 * 10 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 565 573 12 432 95 ((9 / 10 : ℚ) * ((7 * 12 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 792 813 14 99 19 ((9 / 10 : ℚ) * ((7 * 14 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 1056 1060 16 558 95 ((9 / 10 : ℚ) * ((7 * 16 + 12) / 19))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

/-- Erratum verification for Table 2 (`\label{tab:speedups}`, line 813):
under the feasibility constraint $N_1, N_k \in \mathbb{N}_+$ in `\eqref{eq:partition}`, the printed
values $N = 52$ ($p = 14$) and $N = 58$ ($p = 16$) achieve speedup strictly less than $2$ for every
feasible $(N_1, N_k)$, and the exact minimal horizons for $\gamma \ge 2$ are $53$ and $61$. -/
theorem table2_gamma2_p14_p16_erratum :
    (∀ N₁ Nk, IsFeasiblePartition 52 14 N₁ Nk →
      seqFactorComplexity 52 1 / parFactorComplexity N₁ Nk 14 1 < 2) ∧
    (∀ N₁ Nk, IsFeasiblePartition 58 16 N₁ Nk →
      seqFactorComplexity 58 1 / parFactorComplexity N₁ Nk 16 1 < 2) ∧
    IsMinHorizonFor 53 14 2 ∧
    IsMinHorizonFor 61 16 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N₁ Nk hfeas
    rcases hfeas with ⟨h1, hk, heq⟩
    have hpar_ge : 190 / 3 ≤ parFactorComplexity N₁ Nk 14 1 := by
      have : Nk ≤ 2 := by omega
      have hN1 : 13 ≤ N₁ := by omega
      rw [parFactorComplexity]
      simp only [one_pow, mul_one]
      have : (7 / 3 : ℝ) * 13 ≤ (7 / 3 : ℝ) * N₁ := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN1) (by norm_num)
      linarith [le_max_left ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk)]
    rw [seqFactorComplexity]; simp only [one_pow, mul_one]
    rw [div_lt_iff₀ (by linarith)]
    norm_num at *
    linarith
  · intro N₁ Nk hfeas
    rcases hfeas with ⟨h1, hk, heq⟩
    have hpar_ge : 232 / 3 ≤ parFactorComplexity N₁ Nk 16 1 := by
      have : Nk ≤ 2 := by omega
      have hN1 : 13 ≤ N₁ := by omega
      rw [parFactorComplexity]
      simp only [one_pow, mul_one]
      have : (7 / 3 : ℝ) * 13 ≤ (7 / 3 : ℝ) * N₁ := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN1) (by norm_num)
      linarith [le_max_left ((7 / 3 : ℝ) * N₁) ((19 / 3 : ℝ) * Nk)]
    rw [seqFactorComplexity]; simp only [one_pow, mul_one]
    rw [div_lt_iff₀ (by linarith)]
    norm_num at *
    linarith
  · exact prove_min_horizon 47 53 14 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact prove_min_horizon 52 61 16 2 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

end SpeedupsAndTable2

end Papers.arxiv_2511_00946
