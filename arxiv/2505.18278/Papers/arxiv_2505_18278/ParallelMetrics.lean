module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabab Alkhalifa, Fatima Alkhomayes, Boushra
   Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib, "A Comparative Review of
   Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the
   Traveling Salesman Problem", arXiv:2505.18278, https://arxiv.org/abs/2505.18278. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18278.TSPComplexity
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Parallel Performance, Scalability, and Optimality Metrics

Formalizes the general parallel TSP evaluation metrics in Section 4.1 of `arXiv:2505.18278`:

- **Eq. (2)** (§4.1.1, `main.tex:395-400`): Speedup $S = T(n, 1) / T(n, p)$.
- **Eq. (3)** (§4.1.2, `main.tex:415-419`): Strong scaling efficiency
  $E_s = T(n, 1) / (P \cdot T(n, P))$.
- **Eq. (4)** (§4.1.2, `main.tex:422-426`): Weak scaling efficiency $E_w = T(n, P) / T(n/P, 1)$.
- **Eq. (5)** (§4.1.3, `main.tex:449-455`): Optimality gap $((Z - Z^*) / Z^*) \times 100\%$, linked
  directly to `optimalTourCost` and `heldKarp`.
- **Eq. (8)** (§4.1.5, `main.tex:505-511`): Parallel efficiency
  $PE = S / P = T(n, 1) / (P \cdot T(n, P))$, its identity with $E_s$, perfect-scaling halving
  under processor doubling, and Amdahl/overhead degradation bounds.
-/

public section

namespace Papers.arxiv_2505_18278

/-! ## Eq. (2): Parallel Speedup (§4.1.1, L395–400) -/

/-- **Eq. (2)** (§4.1.1, `main.tex:395-398`): parallel speedup $S = T(n, 1) / T(n, p)$. -/
@[expose] noncomputable def speedup (T : ℕ → ℕ → ℝ) (n p : ℕ) : ℝ :=
  T n 1 / T n p

theorem speedup_one (T : ℕ → ℕ → ℝ) (n : ℕ) (hT : T n 1 ≠ 0) :
    speedup T n 1 = 1 :=
  div_self hT

theorem speedup_pos {T : ℕ → ℕ → ℝ} {n p : ℕ} (h1 : 0 < T n 1) (hp : 0 < T n p) :
    0 < speedup T n p :=
  div_pos h1 hp

/-- Ideal linear speedup $S = p$ holds iff parallel runtime scales as $T(n, p) = T(n, 1) / p$
(§4.1.1, `main.tex:400`). -/
theorem speedup_eq_linear_iff {T : ℕ → ℕ → ℝ} {n p : ℕ} (hp : 0 < p) (hTp : 0 < T n p) :
    speedup T n p = (p : ℝ) ↔ T n p = T n 1 / (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hTpne : T n p ≠ 0 := ne_of_gt hTp
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
  unfold speedup
  constructor
  · intro h
    have hmul : T n 1 = (p : ℝ) * T n p := (div_eq_iff hTpne).mp h
    rw [hmul, mul_div_cancel_left₀ _ hpne]
  · intro h
    rw [div_eq_iff hTpne, h, mul_div_cancel₀ _ hpne]

theorem speedup_le_linear_iff {T : ℕ → ℕ → ℝ} {n p : ℕ} (hTp : 0 < T n p) :
    speedup T n p ≤ (p : ℝ) ↔ T n 1 ≤ (p : ℝ) * T n p :=
  div_le_iff₀ hTp

theorem speedup_lt_linear_iff {T : ℕ → ℕ → ℝ} {n p : ℕ} (hTp : 0 < T n p) :
    speedup T n p < (p : ℝ) ↔ T n 1 < (p : ℝ) * T n p :=
  div_lt_iff₀ hTp

theorem speedup_anti_right {T : ℕ → ℕ → ℝ} {n p₁ p₂ : ℕ}
    (h1 : 0 ≤ T n 1) (hp₁ : 0 < T n p₁) (hle : T n p₁ ≤ T n p₂) :
    speedup T n p₂ ≤ speedup T n p₁ :=
  div_le_div_of_nonneg_left h1 hp₁ hle

/-! ## Eqs. (3) & (8): Strong Scaling Efficiency and Parallel Efficiency (§4.1.2, §4.1.5) -/

/-- **Eq. (3)** (§4.1.2, `main.tex:415-418`): strong scaling efficiency
$E_s = T(n, 1) / (P \cdot T(n, P))$. -/
@[expose] noncomputable def strongScalingEfficiency (T : ℕ → ℕ → ℝ) (n P : ℕ) : ℝ :=
  T n 1 / ((P : ℝ) * T n P)

/-- **Eq. (8)** (§4.1.5, `main.tex:505-508`): parallel efficiency $PE = S / P$. -/
@[expose] noncomputable def parallelEfficiency (T : ℕ → ℕ → ℝ) (n P : ℕ) : ℝ :=
  speedup T n P / (P : ℝ)

/-- **Eq. (8) & Eq. (3) identity** (`main.tex:416,506`):
$PE = S / P = T(n, 1) / (P \cdot T(n, P)) = E_s$. -/
theorem parallelEfficiency_eq_strongScaling (T : ℕ → ℕ → ℝ) (n P : ℕ) :
    parallelEfficiency T n P = strongScalingEfficiency T n P := by
  unfold parallelEfficiency speedup strongScalingEfficiency
  rw [div_div, mul_comm (T n P) (P : ℝ)]

theorem parallelEfficiency_one (T : ℕ → ℕ → ℝ) (n : ℕ) (hT : T n 1 ≠ 0) :
    parallelEfficiency T n 1 = 1 := by
  rw [parallelEfficiency, speedup_one T n hT]
  simp

theorem parallelEfficiency_pos {T : ℕ → ℕ → ℝ} {n P : ℕ}
    (hP : 0 < P) (h1 : 0 < T n 1) (hTP : 0 < T n P) :
    0 < parallelEfficiency T n P := by
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  exact div_pos (speedup_pos h1 hTP) hPR

theorem parallelEfficiency_eq_one_iff_speedup {T : ℕ → ℕ → ℝ} {n P : ℕ} (hP : 0 < P) :
    parallelEfficiency T n P = 1 ↔ speedup T n P = (P : ℝ) := by
  have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
  unfold parallelEfficiency
  rw [div_eq_one_iff_eq hPne]

theorem parallelEfficiency_eq_one_iff_time {T : ℕ → ℕ → ℝ} {n P : ℕ}
    (hP : 0 < P) (hTP : 0 < T n P) :
    parallelEfficiency T n P = 1 ↔ T n P = T n 1 / (P : ℝ) :=
  (parallelEfficiency_eq_one_iff_speedup hP).trans (speedup_eq_linear_iff hP hTP)

theorem parallelEfficiency_lt_one_iff_speedup {T : ℕ → ℕ → ℝ} {n P : ℕ} (hP : 0 < P) :
    parallelEfficiency T n P < 1 ↔ speedup T n P < (P : ℝ) := by
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  unfold parallelEfficiency
  rw [div_lt_one hPR]

theorem parallelEfficiency_le_one_iff_speedup {T : ℕ → ℕ → ℝ} {n P : ℕ} (hP : 0 < P) :
    parallelEfficiency T n P ≤ 1 ↔ speedup T n P ≤ (P : ℝ) := by
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  unfold parallelEfficiency
  rw [div_le_one hPR]

/-- **Perfect scaling under processor doubling** (§4.1.5, `main.tex:510`): when $PE = 1$ at both
$P$ and $2P$ processors, doubling the number of processors halves the execution time. -/
theorem time_double_processors_of_perfect_scaling {T : ℕ → ℕ → ℝ} {n P : ℕ}
    (hP : 0 < P) (hTP : 0 < T n P) (hT2P : 0 < T n (2 * P))
    (hPE1 : parallelEfficiency T n P = 1) (hPE2 : parallelEfficiency T n (2 * P) = 1) :
    T n (2 * P) = T n P / 2 := by
  have h1 : T n P = T n 1 / (P : ℝ) := (parallelEfficiency_eq_one_iff_time hP hTP).mp hPE1
  have h2 : T n (2 * P) = T n 1 / ((2 * P : ℕ) : ℝ) :=
    (parallelEfficiency_eq_one_iff_time (by omega) hT2P).mp hPE2
  rw [h2, h1, Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (P : ℝ) 2]

/-- **Amdahl speedup ceiling**: if $T(n, 1) = T_{\mathrm{seq}} + T_{\mathrm{par}}$ and
$T(n, P) \ge T_{\mathrm{seq}} + T_{\mathrm{par}} / P$, speedup is bounded by
$(T_{\mathrm{seq}} + T_{\mathrm{par}}) / T_{\mathrm{seq}}$ independently of $P$. -/
theorem amdahl_speedup_le {T : ℕ → ℕ → ℝ} {n P : ℕ} {T_seq T_par : ℝ}
    (hseq : 0 < T_seq) (hpar : 0 ≤ T_par)
    (h1 : T n 1 = T_seq + T_par) (hP_lb : T_seq + T_par / (P : ℝ) ≤ T n P) :
    speedup T n P ≤ (T_seq + T_par) / T_seq := by
  have hTP : T_seq ≤ T n P := by
    have hdiv : 0 ≤ T_par / (P : ℝ) := div_nonneg hpar (Nat.cast_nonneg P)
    linarith
  unfold speedup
  rw [h1]
  exact div_le_div_of_nonneg_left (by linarith) hseq hTP

/-- **Amdahl / synchronization efficiency ceiling**: under the same decomposition,
$PE \le (T_{\mathrm{seq}} + T_{\mathrm{par}}) / (P \cdot T_{\mathrm{seq}})$. -/
theorem amdahl_parallelEfficiency_le {T : ℕ → ℕ → ℝ} {n P : ℕ} {T_seq T_par : ℝ}
    (hP : 0 < P) (hseq : 0 < T_seq) (hpar : 0 ≤ T_par)
    (h1 : T n 1 = T_seq + T_par) (hP_lb : T_seq + T_par / (P : ℝ) ≤ T n P) :
    parallelEfficiency T n P ≤ (T_seq + T_par) / ((P : ℝ) * T_seq) := by
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hs := amdahl_speedup_le hseq hpar h1 hP_lb
  unfold parallelEfficiency
  calc
    speedup T n P / (P : ℝ) ≤ ((T_seq + T_par) / T_seq) / (P : ℝ) :=
      div_le_div_of_nonneg_right hs (le_of_lt hPR)
    _ = (T_seq + T_par) / ((P : ℝ) * T_seq) := by rw [div_div, mul_comm T_seq (P : ℝ)]

/-- **Sub-unit parallel efficiency under sequential bottleneck or overhead** (§4.1.2, §4.1.5,
`main.tex:419,510`): whenever $P \ge 2$ and either $T_{\mathrm{seq}} > 0$ or $T_{\mathrm{oh}} > 0$,
parallel efficiency is strictly less than $1$. -/
theorem amdahl_parallelEfficiency_lt_one {T : ℕ → ℕ → ℝ} {n P : ℕ} {T_seq T_par T_oh : ℝ}
    (hP : 2 ≤ P) (hseq : 0 ≤ T_seq) (hpar : 0 ≤ T_par) (hoh : 0 ≤ T_oh)
    (hbottleneck : 0 < T_seq ∨ 0 < T_oh)
    (h1 : T n 1 = T_seq + T_par) (hP_lb : T_seq + T_par / (P : ℝ) + T_oh ≤ T n P) :
    parallelEfficiency T n P < 1 := by
  have hP_pos : 0 < P := by omega
  have hPR : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hTP_pos : 0 < T n P := by
    have hdiv : 0 ≤ T_par / (P : ℝ) := div_nonneg hpar (le_of_lt hP0)
    rcases hbottleneck with hs | ho <;> linarith
  rw [parallelEfficiency_lt_one_iff_speedup hP_pos, speedup_lt_linear_iff hTP_pos, h1]
  have hmul : (P : ℝ) * (T_seq + T_par / (P : ℝ) + T_oh) ≤ (P : ℝ) * T n P :=
    mul_le_mul_of_nonneg_left hP_lb (le_of_lt hP0)
  have hcancel : (P : ℝ) * (T_par / (P : ℝ)) = T_par := mul_div_cancel₀ T_par (ne_of_gt hP0)
  have hexpand : (P : ℝ) * (T_seq + T_par / (P : ℝ) + T_oh) =
      (P : ℝ) * T_seq + T_par + (P : ℝ) * T_oh := by
    calc
      (P : ℝ) * (T_seq + T_par / (P : ℝ) + T_oh)
        = (P : ℝ) * T_seq + (P : ℝ) * (T_par / (P : ℝ)) + (P : ℝ) * T_oh := by ring
      _ = (P : ℝ) * T_seq + T_par + (P : ℝ) * T_oh := by rw [hcancel]
  rcases hbottleneck with hs | ho
  · have h1' : T_seq < (P : ℝ) * T_seq := by nlinarith
    have h2' : 0 ≤ (P : ℝ) * T_oh := mul_nonneg (le_of_lt hP0) hoh
    linarith
  · have h1' : T_seq ≤ (P : ℝ) * T_seq := by nlinarith
    have h2' : 0 < (P : ℝ) * T_oh := mul_pos hP0 ho
    linarith

/-! ## Eq. (4): Weak Scaling Efficiency (§4.1.2, L422–426) -/

/-- **Eq. (4)** (§4.1.2, `main.tex:422-425`): weak scaling efficiency
$E_w = T(n, P) / T(n/P, 1)$. -/
@[expose] noncomputable def weakScalingEfficiency (T : ℕ → ℕ → ℝ) (n P : ℕ) : ℝ :=
  T n P / T (n / P) 1

theorem weakScalingEfficiency_one (T : ℕ → ℕ → ℝ) (n : ℕ) (hT : T n 1 ≠ 0) :
    weakScalingEfficiency T n 1 = 1 := by
  simp [weakScalingEfficiency, hT]

/-- For scaled problem size $n = P \cdot n'$, perfect weak scaling ($E_w = 1$) holds iff
parallel runtime on $P \cdot n'$ equals single-processor runtime on $n'$ (`main.tex:423-426`). -/
theorem weakScalingEfficiency_mul_eq_one_iff {T : ℕ → ℕ → ℝ} {n' P : ℕ}
    (hP : 0 < P) (hTn' : T n' 1 ≠ 0) :
    weakScalingEfficiency T (P * n') P = 1 ↔ T (P * n') P = T n' 1 := by
  unfold weakScalingEfficiency
  rw [Nat.mul_div_right n' hP, div_eq_one_iff_eq hTn']

/-- Reciprocal identity linking Eq. (3) and Eq. (4) under linear serial work
$T(P \cdot n', 1) = P \cdot T(n', 1)$: $E_s(P \cdot n', P) \cdot E_w(P \cdot n', P) = 1$. -/
theorem strong_mul_weakScalingEfficiency_of_linear_work {T : ℕ → ℕ → ℝ} {n' P : ℕ}
    (hP : 0 < P) (hTn' : T n' 1 ≠ 0) (hTP : T (P * n') P ≠ 0)
    (hlin : T (P * n') 1 = (P : ℝ) * T n' 1) :
    strongScalingEfficiency T (P * n') P * weakScalingEfficiency T (P * n') P = 1 := by
  have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
  unfold strongScalingEfficiency weakScalingEfficiency
  rw [Nat.mul_div_right n' hP, hlin]
  field_simp

theorem weakScalingEfficiency_eq_one_iff_strong_of_linear_work {T : ℕ → ℕ → ℝ} {n' P : ℕ}
    (hP : 0 < P) (hTn' : T n' 1 ≠ 0) (hTP : T (P * n') P ≠ 0)
    (hlin : T (P * n') 1 = (P : ℝ) * T n' 1) :
    weakScalingEfficiency T (P * n') P = 1 ↔ strongScalingEfficiency T (P * n') P = 1 := by
  have hprod := strong_mul_weakScalingEfficiency_of_linear_work hP hTn' hTP hlin
  constructor
  · intro hw
    simpa [hw] using hprod
  · intro hs
    simpa [hs] using hprod

/-! ## Eq. (5): Solution Optimality Gap (§4.1.3, L449–455) -/

/-- **Eq. (5)** (§4.1.3, `main.tex:449-452`): percentage optimality gap
$((Z - Z^*) / Z^*) \times 100$. -/
@[expose] noncomputable def optimalityGap (Z Z_star : ℝ) : ℝ :=
  ((Z - Z_star) / Z_star) * 100

theorem optimalityGap_self (Z_star : ℝ) : optimalityGap Z_star Z_star = 0 := by
  simp [optimalityGap]

theorem optimalityGap_nonneg {Z Z_star : ℝ} (hpos : 0 < Z_star) (hle : Z_star ≤ Z) :
    0 ≤ optimalityGap Z Z_star := by
  unfold optimalityGap
  have hsub : 0 ≤ Z - Z_star := sub_nonneg.mpr hle
  positivity

theorem optimalityGap_pos {Z Z_star : ℝ} (hpos : 0 < Z_star) (hlt : Z_star < Z) :
    0 < optimalityGap Z Z_star := by
  unfold optimalityGap
  have hsub : 0 < Z - Z_star := sub_pos.mpr hlt
  positivity

theorem optimalityGap_eq_zero_iff {Z Z_star : ℝ} (hpos : 0 < Z_star) :
    optimalityGap Z Z_star = 0 ↔ Z = Z_star := by
  have hne : Z_star ≠ 0 := ne_of_gt hpos
  unfold optimalityGap
  constructor
  · intro h
    have hdiv : (Z - Z_star) / Z_star = 0 := by linarith
    have hsub : Z - Z_star = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith
  · intro h
    subst h
    simp

@[gcongr]
theorem optimalityGap_mono_left {Z₁ Z₂ Z_star : ℝ} (hpos : 0 < Z_star) (hle : Z₁ ≤ Z₂) :
    optimalityGap Z₁ Z_star ≤ optimalityGap Z₂ Z_star := by
  unfold optimalityGap
  have h1 : (Z₁ - Z_star) / Z_star ≤ (Z₂ - Z_star) / Z_star :=
    div_le_div_of_nonneg_right (sub_le_sub_right hle Z_star) (le_of_lt hpos)
  linarith

theorem optimalityGap_scale {Z Z_star c : ℝ} (hc : c ≠ 0) :
    optimalityGap (c * Z) (c * Z_star) = optimalityGap Z Z_star := by
  unfold optimalityGap
  rw [← mul_sub, mul_div_mul_left _ _ hc]

/-- Every feasible permutation tour has nonnegative optimality gap relative to `optimalTourCost`. -/
theorem optimalityGap_tourCost_nonneg {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hpos : 0 < optimalTourCost C) (π : Equiv.Perm (Fin n)) :
    0 ≤ optimalityGap (tourCost C π) (optimalTourCost C) :=
  optimalityGap_nonneg hpos (optimalTourCost_le C π)

/-- A permutation tour attains `0%` optimality gap iff it is globally optimal. -/
theorem optimalityGap_tourCost_eq_zero_iff {n : ℕ} [NeZero n] {C : Fin n → Fin n → ℝ}
    (hpos : 0 < optimalTourCost C) (π : Equiv.Perm (Fin n)) :
    optimalityGap (tourCost C π) (optimalTourCost C) = 0 ↔ tourCost C π = optimalTourCost C :=
  optimalityGap_eq_zero_iff hpos

/-- **Zero optimality gap of exact Held–Karp** (§4.1.3, `main.tex:454`): Held–Karp guarantees the
globally optimal tour cost, so its optimality gap is identically zero. -/
theorem optimalityGap_heldKarp_eq_zero {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℕ) :
    optimalityGap ((heldKarp d : ℕ) : ℝ) (optimalTourCost (fun i j => (d i j : ℝ))) = 0 := by
  rw [optimalTourCost_nat_eq_heldKarp, optimalityGap_self]

end Papers.arxiv_2505_18278
