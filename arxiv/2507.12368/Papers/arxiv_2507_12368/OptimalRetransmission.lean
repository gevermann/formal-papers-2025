module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_12368.InfiniteUserLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Optimal Number of Retransmissions (Section 5)

This module formalizes Section 5 (`\label{sec6}`, lines 427–510) of Foss, Kim, and Turlikov
(`arXiv:2507.12368v1`), analyzing the optimal number of retransmissions $K \ge 0$ in the
infinite-user regime and its continuous relaxation.

## Main definitions

* `Papers.arxiv_2507_12368.optimalRetransmissionRegion`: the optimal region in
  the $(\varepsilon, \lambda)$ plane where $V_\infty(K; \lambda, \varepsilon)$ is maximized at $K$.
* `Papers.arxiv_2507_12368.continuousRelaxationG`: the continuous auxiliary
  function $g(x)$ (line 451) interpolating $V_\infty(K; \lambda, \varepsilon)$ at $x = K + 1$.
* `Papers.arxiv_2507_12368.optimalAuxConst`,
  `Papers.arxiv_2507_12368.optimalAuxF`,
  `Papers.arxiv_2507_12368.optimalAuxFDeriv`, and
  `Papers.arxiv_2507_12368.optimalAuxFSecondDeriv`: the constant $A > 0$
  (line 474), the stationarity function $F(x)$ (`\eqref{F}`, line 470), and its derivatives
  $F'(x)$ (`\eqref{dF}`, line 487) and $F''(x)$.
* `Papers.arxiv_2507_12368.newtonStep` and
  `Papers.arxiv_2507_12368.newtonSeq`: the Newton-Raphson iteration
  $x_{n+1} = x_n - F(x_n)/F'(x_n)$ (line 482).

## Main results

* `Papers.arxiv_2507_12368.optimalRetransmissionRegion_contains_near_one`: for
  every $K \ge 0$ and all $\varepsilon \in (0, 1)$ sufficiently close to $1$, the point
  $(\varepsilon, \frac{1}{K+1})$ belongs to `optimalRetransmissionRegion K` (line 434).
* `Papers.arxiv_2507_12368.theorem2IndividualFormula_eq_continuousRelaxationG` and
  `Papers.arxiv_2507_12368.isMaxOn_theorem2IndividualFormula_iff_continuousRelaxationG`:
  identity $V_\infty(K; \lambda, \varepsilon) =
  \frac{1-\varepsilon}{1-\varepsilon e^{-\lambda}} g(K+1)$
  and equivalence of integer maximizers on $\mathbb{N}$ (line 454).
* `Papers.arxiv_2507_12368.hasDerivAt_continuousRelaxationG`: exact derivative
  $g'(x) = -\lambda(1 - e^{-\lambda}) e^{-x\lambda} F(x)$ (lines 456–460).
* `Papers.arxiv_2507_12368.existsUnique_optimalAuxF_root` and
  `Papers.arxiv_2507_12368.continuousRelaxationG_isMaxOn_root`: existence and
  uniqueness of the positive root $x^* > 0$ of $F(x) = 0$ (`\eqref{Fx0}`), which is the unique
  global maximizer of $g(x)$ on $\mathbb{R}$.
* `Papers.arxiv_2507_12368.optimalAuxFDeriv_gt_one` and
  `Papers.arxiv_2507_12368.optimalAuxFSecondDeriv_neg`: strict sign constancy
  $F'(x) > 1$ and $F''(x) < 0$ (line 479).
* `Papers.arxiv_2507_12368.tendsto_newtonSeq`: global convergence of the
  Newton-Raphson iterates $x_n \to x^*$ for every initial value $x_0 \in \mathbb{R}$ (in
  particular $x_0 \ge 0$, line 480).
* `Papers.arxiv_2507_12368.newtonStep_quadratic_error`,
  `Papers.arxiv_2507_12368.newtonStep_inv_lam_quadratic_error`, and
  `Papers.arxiv_2507_12368.newtonSeq_quadratic_step`: explicit quadratic error bound
  $|x_{n+1} - x^*| \le C(\lambda, \varepsilon)(x_n - x^*)^2$ for all $x_0 \ge 0$ and at
  $x_0 = 1/\lambda$ (lines 490–505).

## Source correspondence

* Section 5 (`\label{sec6}`, lines 427–510): optimal regions, near-one optimality at
  $\lambda = 1/(K+1)$, continuous relaxation $g(x)$, stationarity equation
  `\eqref{Fx0}`–`\eqref{F}`, derivative `\eqref{dF}`, global Newton-Raphson convergence,
  and quadratic step error bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_12368

open Filter Topology Set
open scoped Topology

section OptimalRegions

/-- The optimal region in the $(\varepsilon, \lambda)$ plane (Section 5, line 432): the set of
pairs $(\varepsilon, \lambda)$ with $\varepsilon \in (0, 1)$ and $\lambda > 0$ for which the
infinite-user delivery probability $V_\infty(K'; \lambda, \varepsilon)$ is maximized at $K' = K$. -/
def optimalRetransmissionRegion (K : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧
    IsMaxOn (fun K' : ℕ => theorem2IndividualFormula K' p.2 p.1) Set.univ K}

/-- Defining equation of `optimalRetransmissionRegion`. -/
theorem optimalRetransmissionRegion_def (K : ℕ) :
    optimalRetransmissionRegion K =
      {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧
        IsMaxOn (fun K' : ℕ => theorem2IndividualFormula K' p.2 p.1) Set.univ K} := by rfl

/-- Membership characterization of `optimalRetransmissionRegion`. -/
theorem mem_optimalRetransmissionRegion_iff (K : ℕ) (ε lam : ℝ) :
    (ε, lam) ∈ optimalRetransmissionRegion K ↔
      0 < ε ∧ ε < 1 ∧ 0 < lam ∧
        ∀ K' : ℕ, theorem2IndividualFormula K' lam ε ≤ theorem2IndividualFormula K lam ε := by
  simp only [optimalRetransmissionRegion_def, mem_ofPred_eq, IsMaxOn, IsMaxFilter,
    eventually_principal, mem_univ, forall_true_left]

/-- By Remark 4, `(ε, λ)` lies in the optimal region for `V_∞` if and only if it maximizes the
system delivery probability `W_∞ = λ V_∞` at `K`. -/
theorem mem_optimalRetransmissionRegion_iff_system (K : ℕ) (ε lam : ℝ) :
    (ε, lam) ∈ optimalRetransmissionRegion K ↔
      0 < ε ∧ ε < 1 ∧ 0 < lam ∧
        IsMaxOn (fun K' : ℕ => theorem2SystemFormula K' lam ε) Set.univ K := by
  simp only [optimalRetransmissionRegion_def, mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hlam => ?_
  exact (remark4_same_maximizers lam hlam ε K).symm

private theorem seq_pos_lt_succ (K m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    (m : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ m <
      ((m + 1 : ℕ) : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ (m + 1) := by
  set lam : ℝ := 1 / ((K : ℝ) + 1)
  set E : ℝ := Real.exp (-lam)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hmK_real : (m : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmK
  have hx_ne : -(1 / ((m : ℝ) + 1)) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact one_div_ne_zero hm1_pos.ne'
  have hexp_lt : -(1 / ((m : ℝ) + 1)) + 1 < Real.exp (-(1 / ((m : ℝ) + 1))) :=
    Real.add_one_lt_exp hx_ne
  have hle_lam : -(1 / ((m : ℝ) + 1)) ≤ -lam := by
    apply neg_le_neg
    exact one_div_le_one_div_of_le hm1_pos hmK_real
  have hexp_le : Real.exp (-(1 / ((m : ℝ) + 1))) ≤ E := Real.exp_le_exp.mpr hle_lam
  have hfrac : (m : ℝ) / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) + 1 := by
    field_simp [hm1_pos.ne']
    ring
  have hlt_E : (m : ℝ) / ((m : ℝ) + 1) < E := by linarith
  have hmul : (m : ℝ) < ((m : ℝ) + 1) * E := by
    rw [mul_comm]
    exact (div_lt_iff₀ hm1_pos).mp hlt_E
  have hEp : 0 < E ^ m := pow_pos (Real.exp_pos _) m
  calc
    (m : ℝ) * E ^ m < (((m : ℝ) + 1) * E) * E ^ m := mul_lt_mul_of_pos_right hmul hEp
    _ = ((m + 1 : ℕ) : ℝ) * E ^ (m + 1) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

private theorem seq_pos_succ_lt (K m : ℕ) (hm : K + 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ (m + 1) <
      (m : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ m := by
  set lam : ℝ := 1 / ((K : ℝ) + 1)
  set E : ℝ := Real.exp (-lam)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hKm_real : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hx_ne : 1 / (m : ℝ) ≠ 0 := one_div_ne_zero hm_pos.ne'
  have hexp_lt : 1 / (m : ℝ) + 1 < Real.exp (1 / (m : ℝ)) := Real.add_one_lt_exp hx_ne
  have hle_lam : 1 / (m : ℝ) ≤ lam := one_div_le_one_div_of_le hK1_pos hKm_real
  have hexp_le : Real.exp (1 / (m : ℝ)) ≤ Real.exp lam := Real.exp_le_exp.mpr hle_lam
  have hfrac : ((m : ℝ) + 1) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
    field_simp [hm_pos.ne']
    ring
  have hlt_exp : ((m : ℝ) + 1) / (m : ℝ) < Real.exp lam := by linarith
  have hmul : (m : ℝ) + 1 < (m : ℝ) * Real.exp lam := by
    rw [mul_comm]
    exact (div_lt_iff₀ hm_pos).mp hlt_exp
  have hEp1 : 0 < E ^ (m + 1) := pow_pos (Real.exp_pos _) (m + 1)
  have hcancel : Real.exp lam * E ^ (m + 1) = E ^ m := by
    dsimp only [E]
    rw [pow_succ', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc
    ((m + 1 : ℕ) : ℝ) * E ^ (m + 1) = ((m : ℝ) + 1) * E ^ (m + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
    _ < ((m : ℝ) * Real.exp lam) * E ^ (m + 1) := mul_lt_mul_of_pos_right hmul hEp1
    _ = (m : ℝ) * (Real.exp lam * E ^ (m + 1)) := by ring
    _ = (m : ℝ) * E ^ m := by rw [hcancel]

private theorem seq_pos_le_K_aux (K : ℕ) :
    ∀ d m : ℕ, 1 ≤ m → m + d ≤ K →
      (m : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ m ≤
        ((m + d : ℕ) : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ (m + d)
  | 0, m, _, _ => by simp
  | d + 1, m, hm1, hmd => by
      have h1 : m + d ≤ K := by omega
      have h2 : 1 ≤ m + d := by omega
      have hstep := seq_pos_lt_succ K (m + d) h2 h1
      have hrew : m + (d + 1) = (m + d) + 1 := by omega
      rw [hrew]
      exact (seq_pos_le_K_aux K d m hm1 h1).trans hstep.le

private theorem seq_pos_le_K (K m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    (m : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ m ≤
      (K : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ K := by
  have h := seq_pos_le_K_aux K (K - m) m hm1 (by omega)
  have hrew : m + (K - m) = K := Nat.add_sub_of_le hmK
  rwa [hrew] at h

private theorem seq_pos_ge_K2 (K m : ℕ) (hm : K + 2 ≤ m) :
    (m : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ m ≤
      ((K + 2 : ℕ) : ℝ) * (Real.exp (-(1 / ((K : ℝ) + 1)))) ^ (K + 2) := by
  obtain ⟨d, hd⟩ : ∃ d, m = K + 2 + d := ⟨m - (K + 2), (Nat.add_sub_of_le hm).symm⟩
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : K + 2 ≤ K + 2 + d := Nat.le_add_right (K + 2) d
      have h2 : K + 1 ≤ K + 2 + d := by omega
      have hstep := seq_pos_succ_lt K (K + 2 + d) h2
      exact hstep.le.trans (ih h1)

/-- **Section 5 Proposition** (line 434): for every $K \ge 0$, for all $\varepsilon \in (0, 1)$
sufficiently close to $1$, the point $(\varepsilon, \lambda = \frac{1}{K+1})$ lies in the optimal
retransmission region for $K$. -/
theorem optimalRetransmissionRegion_contains_near_one (K : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, ε₀ < ε → ε < 1 → (ε, 1 / ((K : ℝ) + 1)) ∈ optimalRetransmissionRegion K := by
  set lam : ℝ := 1 / ((K : ℝ) + 1)
  set E : ℝ := Real.exp (-lam)
  let a : ℕ → ℝ := fun m => (m : ℝ) * E ^ m
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlam_pos : 0 < lam := one_div_pos.mpr hK1_pos
  have hE_pos : 0 < E := Real.exp_pos (-lam)
  have hE_lt1 : E < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mE_pos : 0 < 1 - E := by linarith
  have haK_lt : a K < a (K + 1) := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · dsimp only [a]
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, zero_add, pow_one, one_mul]
      exact hE_pos
    · exact seq_pos_lt_succ K K hKpos le_rfl
  have haK2_lt : a (K + 2) < a (K + 1) := seq_pos_succ_lt K (K + 1) le_rfl
  set M : ℝ := max (a K) (a (K + 2))
  have hM_lt : M < a (K + 1) := max_lt haK_lt haK2_lt
  set δ : ℝ := (1 - E) * (a (K + 1) - M)
  have hδ_pos : 0 < δ := mul_pos h1mE_pos (by linarith)
  set ε₀ : ℝ := max (1 / 2) (1 - (1 - E) * δ / 2)
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hε₀_lt1 : ε₀ < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < (1 - E) * δ / 2 := by positivity
    linarith
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun ε hε_gt hε_lt1 => ?_⟩
  have hε_pos : 0 < ε := hε₀_pos.trans hε_gt
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_lt : 1 - ε < (1 - E) * δ / 2 := by
    have : 1 - (1 - E) * δ / 2 < ε := lt_of_le_of_lt (le_max_right _ _) hε_gt
    linarith
  rw [mem_optimalRetransmissionRegion_iff]
  refine ⟨hε_pos, hε_lt1, hlam_pos, fun K' => ?_⟩
  rcases eq_or_ne K' K with rfl | hne
  · exact le_rfl
  · have haK'_le : a (K' + 1) ≤ M := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 1 ≤ K' + 1 := Nat.succ_pos K'
        have h2 : K' + 1 ≤ K := Nat.succ_le_of_lt hlt
        exact (seq_pos_le_K K (K' + 1) h1 h2).trans (le_max_left _ _)
      · have h1 : K + 2 ≤ K' + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hgt)
        exact (seq_pos_ge_K2 K (K' + 1) h1).trans (le_max_right _ _)
    have hεE_pos : 0 < ε * E := mul_pos hε_pos hE_pos
    have hεE_lt1 : ε * E < 1 := by
      calc
        ε * E < 1 * 1 := mul_lt_mul'' hε_lt1 hE_lt1 hε_pos.le hE_pos.le
        _ = 1 := one_mul 1
    have h1mεE_pos : 0 < 1 - ε * E := by linarith
    have h1mE_le_1mεE : 1 - E ≤ 1 - ε * E := by
      have : ε * E ≤ 1 * E := mul_le_mul_of_nonneg_right hε_lt1.le hE_pos.le
      linarith
    have hc_pos : 0 < (1 - ε) / (1 - ε * E) := div_pos h1mε_pos h1mεE_pos
    have hc_le : (1 - ε) / (1 - ε * E) ≤ (1 - ε) / (1 - E) :=
      div_le_div_of_nonneg_left h1mε_pos.le h1mE_pos h1mE_le_1mεE
    have hpow_K : Real.exp (-(K + 1 : ℝ) * lam) = E ^ (K + 1) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpow_K' : Real.exp (-(K' + 1 : ℝ) * lam) = E ^ (K' + 1) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hlb :
        ((1 - ε) / (1 - ε * E)) * ((1 - E) * a (K + 1)) <
          theorem2IndividualFormula K lam ε := by
      rw [theorem2IndividualFormula_def]
      change ((1 - ε) / (1 - ε * E)) * ((1 - E) * a (K + 1)) <
        ((1 - ε) / (1 - ε * E)) * Real.exp (-(K + 1 : ℝ) * lam) *
          ((1 - E) * (K + 1 : ℝ) +
            ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1)))
      rw [hpow_K]
      have hterm_pos : 0 < ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1)) := by
        have hpow_lt1 : (ε * E) ^ (K + 1) < 1 :=
          pow_lt_one₀ hεE_pos.le hεE_lt1 (Nat.succ_ne_zero K)
        have : 0 < 1 - (ε * E) ^ (K + 1) := by linarith
        positivity
      have hextra :
          0 < E ^ (K + 1) * (((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1))) :=
        mul_pos (pow_pos hE_pos (K + 1)) hterm_pos
      have heq_rhs :
          ((1 - ε) / (1 - ε * E)) * E ^ (K + 1) *
              ((1 - E) * (K + 1 : ℝ) +
                ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1))) =
            ((1 - ε) / (1 - ε * E)) *
              ((1 - E) * a (K + 1) +
                E ^ (K + 1) * (((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K + 1)))) := by
        dsimp only [a]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [heq_rhs]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hextra) hc_pos
    have hub :
        theorem2IndividualFormula K' lam ε ≤
          ((1 - ε) / (1 - ε * E)) * ((1 - E) * M + (1 - ε) / (1 - E)) := by
      rw [theorem2IndividualFormula_def]
      change ((1 - ε) / (1 - ε * E)) * Real.exp (-(K' + 1 : ℝ) * lam) *
          ((1 - E) * (K' + 1 : ℝ) +
            ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1))) ≤
        ((1 - ε) / (1 - ε * E)) * ((1 - E) * M + (1 - ε) / (1 - E))
      rw [hpow_K']
      have heq_lhs :
          ((1 - ε) / (1 - ε * E)) * E ^ (K' + 1) *
              ((1 - E) * (K' + 1 : ℝ) +
                ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1))) =
            ((1 - ε) / (1 - ε * E)) *
              ((1 - E) * a (K' + 1) +
                E ^ (K' + 1) * (((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1)))) := by
        dsimp only [a]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [heq_lhs]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      refine add_le_add (mul_le_mul_of_nonneg_left haK'_le h1mE_pos.le) ?_
      have hEK'_le1 : E ^ (K' + 1) ≤ 1 := pow_le_one₀ hE_pos.le hE_lt1.le
      have h1m_nonneg : 0 ≤ 1 - (ε * E) ^ (K' + 1) :=
        sub_nonneg.mpr (pow_le_one₀ hεE_pos.le hεE_lt1.le)
      have h1m_le1 : 1 - (ε * E) ^ (K' + 1) ≤ 1 := by
        have : 0 ≤ (ε * E) ^ (K' + 1) := pow_nonneg hεE_pos.le _
        linarith
      have hprod_le :
          ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1)) ≤ (1 - ε) / (1 - E) := by
        have h0_2 : 0 ≤ (1 - ε) / (1 - E) := div_nonneg h1mε_pos.le h1mE_pos.le
        calc
          ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1)) ≤
              ((1 - ε) / (1 - E)) * 1 * 1 := by
            refine mul_le_mul ?_ h1m_le1 h1m_nonneg (mul_nonneg h0_2 zero_le_one)
            exact mul_le_mul hc_le hE_lt1.le hE_pos.le h0_2
          _ = (1 - ε) / (1 - E) := by ring
      have h0_3 : 0 ≤ ((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1)) :=
        mul_nonneg (mul_nonneg hc_pos.le hE_pos.le) h1m_nonneg
      calc
        E ^ (K' + 1) * (((1 - ε) / (1 - ε * E)) * E * (1 - (ε * E) ^ (K' + 1))) ≤
            1 * ((1 - ε) / (1 - E)) :=
          mul_le_mul hEK'_le1 hprod_le h0_3 zero_le_one
        _ = (1 - ε) / (1 - E) := one_mul _
    have hmid :
        ((1 - ε) / (1 - ε * E)) * ((1 - E) * M + (1 - ε) / (1 - E)) <
          ((1 - ε) / (1 - ε * E)) * ((1 - E) * a (K + 1)) := by
      refine mul_lt_mul_of_pos_left ?_ hc_pos
      have hdiv_lt : (1 - ε) / (1 - E) < δ / 2 := (div_lt_iff₀ h1mE_pos).mpr (by linarith)
      have : δ / 2 < δ := by linarith
      dsimp only [δ] at hdiv_lt this
      linarith
    exact ((hub.trans_lt hmid).trans hlb).le

end OptimalRegions

section ContinuousRelaxationAndNewton

/-- Continuous relaxation $g(x)$ of $V_\infty$ (Section 5, line 451):
$$g(x) = e^{-x\lambda} \left((1 - e^{-\lambda}) x +
  e^{-\lambda} \frac{1 - \varepsilon}{1 - \varepsilon e^{-\lambda}}
  \left(1 - (\varepsilon e^{-\lambda})^x\right)\right).$$ -/
def continuousRelaxationG (lam ε x : ℝ) : ℝ :=
  Real.exp (-x * lam) *
    ((1 - Real.exp (-lam)) * x +
      Real.exp (-lam) * ((1 - ε) / (1 - ε * Real.exp (-lam))) *
        (1 - (ε * Real.exp (-lam)) ^ x))

/-- Defining equation of `continuousRelaxationG`. -/
theorem continuousRelaxationG_def (lam ε x : ℝ) :
    continuousRelaxationG lam ε x =
      Real.exp (-x * lam) *
        ((1 - Real.exp (-lam)) * x +
          Real.exp (-lam) * ((1 - ε) / (1 - ε * Real.exp (-lam))) *
            (1 - (ε * Real.exp (-lam)) ^ x)) := by rfl

/-- Connection between $V_\infty(K; \lambda, \varepsilon)$ and $g(K + 1)$ (line 454):
$$V_\infty(K; \lambda, \varepsilon) =
  \frac{1 - \varepsilon}{1 - \varepsilon e^{-\lambda}} g(K + 1).$$ -/
theorem theorem2IndividualFormula_eq_continuousRelaxationG (K : ℕ) (lam ε : ℝ) (hε₀ : 0 ≤ ε) :
    theorem2IndividualFormula K lam ε =
      ((1 - ε) / (1 - ε * Real.exp (-lam))) * continuousRelaxationG lam ε (K + 1 : ℝ) := by
  rw [theorem2IndividualFormula_def, continuousRelaxationG_def]
  have hb_nonneg : 0 ≤ ε * Real.exp (-lam) := mul_nonneg hε₀ (Real.exp_pos (-lam)).le
  have hrpow : (ε * Real.exp (-lam)) ^ (K + 1 : ℝ) = (ε * Real.exp (-lam)) ^ (K + 1) := by
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [← hcast, Real.rpow_natCast]
  rw [hrpow]
  ring

/-- Maximizers of $V_\infty(K; \lambda, \varepsilon)$ over $K \in \mathbb{N}$ coincide with
maximizers of $K \mapsto g(K + 1)$ whenever $\lambda > 0$ and $\varepsilon \in [0, 1)$. -/
theorem isMaxOn_theorem2IndividualFormula_iff_continuousRelaxationG {lam ε : ℝ}
    (hlam : 0 < lam) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (K₀ : ℕ) :
    IsMaxOn (fun K : ℕ => theorem2IndividualFormula K lam ε) Set.univ K₀ ↔
      IsMaxOn (fun K : ℕ => continuousRelaxationG lam ε (K + 1 : ℝ)) Set.univ K₀ := by
  have hE_pos : 0 < Real.exp (-lam) := Real.exp_pos (-lam)
  have hE_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mεE_pos : 0 < 1 - ε * Real.exp (-lam) := by
    have : ε * Real.exp (-lam) ≤ 1 * Real.exp (-lam) :=
      mul_le_mul_of_nonneg_right hε₁.le hE_pos.le
    linarith
  have hc_pos : 0 < (1 - ε) / (1 - ε * Real.exp (-lam)) := div_pos h1mε_pos h1mεE_pos
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_univ, forall_true_left]
  refine forall_congr' fun K => ?_
  rw [theorem2IndividualFormula_eq_continuousRelaxationG K lam ε hε₀,
    theorem2IndividualFormula_eq_continuousRelaxationG K₀ lam ε hε₀]
  exact mul_le_mul_iff_right₀ hc_pos

/-- Auxiliary positive constant $A(\lambda, \varepsilon)$ (Section 5, line 474):
$$A = \frac{1 - \varepsilon}{1 - \varepsilon e^{-\lambda}} \cdot
  \frac{e^{-\lambda}}{1 - e^{-\lambda}}.$$ -/
def optimalAuxConst (lam ε : ℝ) : ℝ :=
  ((1 - ε) / (1 - ε * Real.exp (-lam))) * (Real.exp (-lam) / (1 - Real.exp (-lam)))

/-- Defining equation of `optimalAuxConst`. -/
theorem optimalAuxConst_def (lam ε : ℝ) :
    optimalAuxConst lam ε =
      ((1 - ε) / (1 - ε * Real.exp (-lam))) * (Real.exp (-lam) / (1 - Real.exp (-lam))) := by rfl

theorem optimalAuxConst_pos {lam ε : ℝ} (hlam : 0 < lam) (hε₁ : ε < 1) :
    0 < optimalAuxConst lam ε := by
  rw [optimalAuxConst_def]
  have hE_pos : 0 < Real.exp (-lam) := Real.exp_pos (-lam)
  have hE_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mE_pos : 0 < 1 - Real.exp (-lam) := by linarith
  have h1mεE_pos : 0 < 1 - ε * Real.exp (-lam) := by
    have : ε * Real.exp (-lam) ≤ 1 * Real.exp (-lam) :=
      mul_le_mul_of_nonneg_right hε₁.le hE_pos.le
    linarith
  exact mul_pos (div_pos h1mε_pos h1mεE_pos) (div_pos hE_pos h1mE_pos)

/-- Stationarity function $F(x)$ (`\eqref{F}`, Section 5, line 470):
$$F(x) = x - \frac{1}{\lambda} +
  A\left(1 - \left(1 - \lambda^{-1}\log(\varepsilon e^{-\lambda})\right)
  (\varepsilon e^{-\lambda})^x\right).$$ -/
def optimalAuxF (lam ε x : ℝ) : ℝ :=
  x - 1 / lam + optimalAuxConst lam ε *
    (1 - (1 - lam⁻¹ * Real.log (ε * Real.exp (-lam))) * (ε * Real.exp (-lam)) ^ x)

/-- Defining equation of `optimalAuxF`. -/
theorem optimalAuxF_def (lam ε x : ℝ) :
    optimalAuxF lam ε x =
      x - 1 / lam + optimalAuxConst lam ε *
        (1 - (1 - lam⁻¹ * Real.log (ε * Real.exp (-lam))) * (ε * Real.exp (-lam)) ^ x) := by rfl

/-- First derivative $F'(x)$ (`\eqref{dF}`, Section 5, line 487):
$$F'(x) = 1 + A\left(2 - \frac{\log \varepsilon}{\lambda}\right)
  (\lambda - \log \varepsilon) (\varepsilon e^{-\lambda})^x.$$ -/
def optimalAuxFDeriv (lam ε x : ℝ) : ℝ :=
  1 + optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) *
    (ε * Real.exp (-lam)) ^ x

/-- Defining equation of `optimalAuxFDeriv`. -/
theorem optimalAuxFDeriv_def (lam ε x : ℝ) :
    optimalAuxFDeriv lam ε x =
      1 + optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) *
        (ε * Real.exp (-lam)) ^ x := by rfl

/-- Second derivative $F''(x)$ (Section 5, line 479):
$$F''(x) = -A\left(2 - \frac{\log \varepsilon}{\lambda}\right)
  (\lambda - \log \varepsilon)^2 (\varepsilon e^{-\lambda})^x.$$ -/
def optimalAuxFSecondDeriv (lam ε x : ℝ) : ℝ :=
  -optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
    (ε * Real.exp (-lam)) ^ x

/-- Defining equation of `optimalAuxFSecondDeriv`. -/
theorem optimalAuxFSecondDeriv_def (lam ε x : ℝ) :
    optimalAuxFSecondDeriv lam ε x =
      -optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
        (ε * Real.exp (-lam)) ^ x := by rfl

private theorem log_eps_mul_exp_neg {lam ε : ℝ} (hε₀ : 0 < ε) :
    Real.log (ε * Real.exp (-lam)) = Real.log ε - lam := by
  rw [Real.log_mul hε₀.ne' (Real.exp_pos (-lam)).ne', Real.log_exp]
  ring

private theorem one_sub_inv_mul_log {lam ε : ℝ} (hlam : lam ≠ 0) (hε₀ : 0 < ε) :
    1 - lam⁻¹ * Real.log (ε * Real.exp (-lam)) = 2 - Real.log ε / lam := by
  rw [log_eps_mul_exp_neg hε₀]
  field_simp [hlam]
  ring

/-- Derivative of the continuous relaxation $g(x)$ (Section 5, lines 456–460):
$$g'(x) = -\lambda(1 - e^{-\lambda}) e^{-x\lambda} F(x).$$ -/
theorem hasDerivAt_continuousRelaxationG {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (x : ℝ) :
    HasDerivAt (continuousRelaxationG lam ε)
      (-lam * (1 - Real.exp (-lam)) * Real.exp (-x * lam) * optimalAuxF lam ε x) x := by
  set E : ℝ := Real.exp (-lam)
  set b : ℝ := ε * E
  set A : ℝ := optimalAuxConst lam ε
  have hE_pos : 0 < E := Real.exp_pos (-lam)
  have hE_lt1 : E < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mE_pos : 0 < 1 - E := by linarith
  have hb_pos : 0 < b := mul_pos hε₀ hE_pos
  have hfactor :
      continuousRelaxationG lam ε =
        fun t : ℝ => (1 - E) * (Real.exp (-t * lam) * (t + A * (1 - b ^ t))) := by
    ext t
    rw [continuousRelaxationG_def]
    have hA_mul : E * ((1 - ε) / (1 - ε * E)) = A * (1 - E) := by
      dsimp only [A]
      rw [optimalAuxConst_def]
      change E * ((1 - ε) / (1 - ε * E)) =
        (((1 - ε) / (1 - ε * E)) * (E / (1 - E))) * (1 - E)
      field_simp [h1mE_pos.ne']
    change Real.exp (-t * lam) * ((1 - E) * t + E * ((1 - ε) / (1 - ε * E)) * (1 - b ^ t)) =
      (1 - E) * (Real.exp (-t * lam) * (t + A * (1 - b ^ t)))
    rw [hA_mul]
    ring
  rw [hfactor]
  have hd_lin : HasDerivAt (fun t : ℝ => -t * lam) (-lam) x := by
    simpa using (hasDerivAt_id x).neg.mul_const lam
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-t * lam)) (Real.exp (-x * lam) * (-lam)) x :=
    hd_lin.exp
  have hd_rpow : HasDerivAt (fun t : ℝ => b ^ t) (b ^ x * Real.log b) x :=
    (Real.hasStrictDerivAt_const_rpow hb_pos x).hasDerivAt
  have hd_inner : HasDerivAt (fun t : ℝ => t + A * (1 - b ^ t))
      (1 + A * -(b ^ x * Real.log b)) x :=
    (hasDerivAt_id x).add ((hd_rpow.const_sub 1).const_mul A)
  have hd_prod := hd_exp.mul hd_inner
  have hd_full := hd_prod.const_mul (1 - E)
  convert hd_full using 1
  rw [optimalAuxF_def]
  change -lam * (1 - E) * Real.exp (-x * lam) *
      (x - 1 / lam + A * (1 - (1 - lam⁻¹ * Real.log b) * b ^ x)) =
    (1 - E) * (Real.exp (-x * lam) * (-lam) * (x + A * (1 - b ^ x)) +
      Real.exp (-x * lam) * (1 + A * -(b ^ x * Real.log b)))
  field_simp [hlam.ne']
  ring

/-- Derivative of $F(x)$ (`\eqref{dF}`, Section 5, line 487). -/
theorem hasDerivAt_optimalAuxF {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (x : ℝ) :
    HasDerivAt (optimalAuxF lam ε) (optimalAuxFDeriv lam ε x) x := by
  set b : ℝ := ε * Real.exp (-lam)
  set A : ℝ := optimalAuxConst lam ε
  set c : ℝ := 1 - lam⁻¹ * Real.log b
  have hb_pos : 0 < b := mul_pos hε₀ (Real.exp_pos (-lam))
  have hF_eq : optimalAuxF lam ε = fun t : ℝ => (t - 1 / lam) + A * (1 - c * b ^ t) := by
    ext t
    rw [optimalAuxF_def]
  rw [hF_eq]
  have hd1 : HasDerivAt (fun t : ℝ => t - 1 / lam) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 / lam)
  have hd_rpow : HasDerivAt (fun t : ℝ => b ^ t) (b ^ x * Real.log b) x :=
    (Real.hasStrictDerivAt_const_rpow hb_pos x).hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => A * (1 - c * b ^ t))
      (A * -(c * (b ^ x * Real.log b))) x :=
    ((hd_rpow.const_mul c).const_sub 1).const_mul A
  convert hd1.add hd2 using 1
  rw [optimalAuxFDeriv_def]
  have hc_eq : c = 2 - Real.log ε / lam := one_sub_inv_mul_log hlam.ne' hε₀
  have hlogb : Real.log b = -(lam - Real.log ε) := by
    dsimp only [b]
    rw [log_eps_mul_exp_neg hε₀]
    ring
  change 1 + A * (2 - Real.log ε / lam) * (lam - Real.log ε) * b ^ x =
    1 + A * -(c * (b ^ x * Real.log b))
  rw [hc_eq, hlogb]
  ring

/-- Derivative of $F'(x)$, giving $F''(x)$ (Section 5, line 479). -/
theorem hasDerivAt_optimalAuxFDeriv {lam ε : ℝ} (hε₀ : 0 < ε) (x : ℝ) :
    HasDerivAt (optimalAuxFDeriv lam ε) (optimalAuxFSecondDeriv lam ε x) x := by
  set b : ℝ := ε * Real.exp (-lam)
  set A : ℝ := optimalAuxConst lam ε
  set k : ℝ := A * (2 - Real.log ε / lam) * (lam - Real.log ε)
  have hb_pos : 0 < b := mul_pos hε₀ (Real.exp_pos (-lam))
  have hdF_eq : optimalAuxFDeriv lam ε = fun t : ℝ => 1 + k * b ^ t := by
    ext t
    rw [optimalAuxFDeriv_def]
  rw [hdF_eq]
  have hd_rpow : HasDerivAt (fun t : ℝ => b ^ t) (b ^ x * Real.log b) x :=
    (Real.hasStrictDerivAt_const_rpow hb_pos x).hasDerivAt
  have hd_full := (hd_rpow.const_mul k).const_add 1
  convert hd_full using 1
  rw [optimalAuxFSecondDeriv_def]
  have hlogb : Real.log b = -(lam - Real.log ε) := by
    dsimp only [b]
    rw [log_eps_mul_exp_neg hε₀]
    ring
  change -A * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 * b ^ x =
    k * (b ^ x * Real.log b)
  rw [hlogb]
  dsimp only [k]
  ring

/-- $F'(x) > 1$ for all $x \in \mathbb{R}$ when $\lambda > 0$ and $\varepsilon \in (0, 1)$. -/
theorem optimalAuxFDeriv_gt_one {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (x : ℝ) : 1 < optimalAuxFDeriv lam ε x := by
  rw [optimalAuxFDeriv_def]
  have hA : 0 < optimalAuxConst lam ε := optimalAuxConst_pos hlam hε₁
  have hlogε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have h1 : 0 < 2 - Real.log ε / lam := by
    have : Real.log ε / lam < 0 := div_neg_of_neg_of_pos hlogε hlam
    linarith
  have h2 : 0 < lam - Real.log ε := by linarith
  have hb : 0 < (ε * Real.exp (-lam)) ^ x :=
    Real.rpow_pos_of_pos (mul_pos hε₀ (Real.exp_pos (-lam))) x
  have hprod : 0 < optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) *
      (ε * Real.exp (-lam)) ^ x := by positivity
  linarith

/-- $F''(x) < 0$ for all $x \in \mathbb{R}$ when $\lambda > 0$ and $\varepsilon \in (0, 1)$. -/
theorem optimalAuxFSecondDeriv_neg {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (x : ℝ) : optimalAuxFSecondDeriv lam ε x < 0 := by
  rw [optimalAuxFSecondDeriv_def]
  have hA : 0 < optimalAuxConst lam ε := optimalAuxConst_pos hlam hε₁
  have hlogε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have h1 : 0 < 2 - Real.log ε / lam := by
    have : Real.log ε / lam < 0 := div_neg_of_neg_of_pos hlogε hlam
    linarith
  have h2 : 0 < (lam - Real.log ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hb : 0 < (ε * Real.exp (-lam)) ^ x :=
    Real.rpow_pos_of_pos (mul_pos hε₀ (Real.exp_pos (-lam))) x
  have hpos : 0 < optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
      (ε * Real.exp (-lam)) ^ x := by positivity
  linarith

/-- $F(0) < 0$ (in fact $F(0) < -1/\lambda < 0$) (Section 5, line 476). -/
theorem optimalAuxF_zero_neg {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    optimalAuxF lam ε 0 < 0 := by
  rw [optimalAuxF_def, Real.rpow_zero, mul_one, one_sub_inv_mul_log hlam.ne' hε₀]
  have hA : 0 < optimalAuxConst lam ε := optimalAuxConst_pos hlam hε₁
  have hlogε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have h1 : 0 < 1 / lam := one_div_pos.mpr hlam
  have h2 : 1 - (2 - Real.log ε / lam) < 0 := by
    have : Real.log ε / lam < 0 := div_neg_of_neg_of_pos hlogε hlam
    linarith
  have h3 : optimalAuxConst lam ε * (1 - (2 - Real.log ε / lam)) < 0 :=
    mul_neg_of_pos_of_neg hA h2
  linarith

/-- $F(x)$ is strictly increasing on $\mathbb{R}$ (Section 5, line 476). -/
theorem optimalAuxF_strictMono {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    StrictMono (optimalAuxF lam ε) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_optimalAuxF hlam hε₀ x).deriv]
    exact zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ x)

/-- $F'(x)$ is strictly decreasing on $\mathbb{R}$ (Section 5, line 479). -/
theorem optimalAuxFDeriv_strictAnti {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    StrictAnti (optimalAuxFDeriv lam ε) :=
  strictAnti_of_deriv_neg fun x => by
    rw [(hasDerivAt_optimalAuxFDeriv hε₀ x).deriv]
    exact optimalAuxFSecondDeriv_neg hlam hε₀ hε₁ x

/-- Linear growth lower bound $F(0) + x \le F(x)$ for $x \ge 0$, from $F'(t) > 1$. -/
theorem optimalAuxF_linear_lower_bound {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    optimalAuxF lam ε 0 + x ≤ optimalAuxF lam ε x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hcont : ContinuousOn (optimalAuxF lam ε) (Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_optimalAuxF hlam hε₀ t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (optimalAuxF lam ε)
      (optimalAuxFDeriv lam ε) hx_pos hcont fun t _ => hasDerivAt_optimalAuxF hlam hε₀ t
    have hc_gt : 1 < optimalAuxFDeriv lam ε c := optimalAuxFDeriv_gt_one hlam hε₀ hε₁ c
    rw [hc] at hc_gt
    have hmul : 1 * (x - 0) < optimalAuxF lam ε x - optimalAuxF lam ε 0 :=
      (lt_div_iff₀ (by linarith)).mp hc_gt
    linarith

/-- $F(x) \to \infty$ as $x \to \infty$ (Section 5, line 476). -/
theorem optimalAuxF_tendsto_atTop {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (optimalAuxF lam ε) atTop atTop := by
  have hlin : Tendsto (fun x : ℝ => optimalAuxF lam ε 0 + x) atTop atTop :=
    tendsto_atTop_add_const_left atTop (optimalAuxF lam ε 0) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact optimalAuxF_linear_lower_bound hlam hε₀ hε₁ hx

/-- **Section 5 Root Existence and Uniqueness** (`\eqref{Fx0}`, line 477): for $\lambda > 0$ and
$\varepsilon \in (0, 1)$, the equation $F(x) = 0$ has a unique solution $x^*$ on $(0, \infty)$. -/
theorem existsUnique_optimalAuxF_root {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃! x : ℝ, 0 < x ∧ optimalAuxF lam ε x = 0 := by
  set R : ℝ := max 1 (1 - optimalAuxF lam ε 0)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF0 : optimalAuxF lam ε 0 < 0 := optimalAuxF_zero_neg hlam hε₀ hε₁
  have hFR : 0 < optimalAuxF lam ε R := by
    have hlb := optimalAuxF_linear_lower_bound hlam hε₀ hε₁ hR_pos.le
    have hR_ge : 1 - optimalAuxF lam ε 0 ≤ R := le_max_right _ _
    linarith
  have hcont : ContinuousOn (optimalAuxF lam ε) (Icc 0 R) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_optimalAuxF hlam hε₀ t).continuousAt).continuousOn
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hR_pos.le hcont
    ⟨hF0.le, hFR.le⟩
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨x, ⟨hx_pos, hx_eq⟩, fun y ⟨_, hy_eq⟩ => ?_⟩
  exact (optimalAuxF_strictMono hlam hε₀ hε₁).injective (hy_eq.trans hx_eq.symm)

/-- The unique positive root $x^*$ of $F(x) = 0$ is the unique global maximizer of the continuous
relaxation $g(x)$ on $\mathbb{R}$ (Section 5, lines 454–466). -/
theorem continuousRelaxationG_isMaxOn_root {lam ε xStar : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar : optimalAuxF lam ε xStar = 0) :
    IsMaxOn (continuousRelaxationG lam ε) Set.univ xStar ∧
      ∀ x : ℝ, x ≠ xStar → continuousRelaxationG lam ε x < continuousRelaxationG lam ε xStar := by
  have hE_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mE_pos : 0 < 1 - Real.exp (-lam) := by linarith
  have hmono := optimalAuxF_strictMono hlam hε₀ hε₁
  have hcont_g : Continuous (continuousRelaxationG lam ε) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_continuousRelaxationG hlam hε₀ t).continuousAt
  have hstrict : ∀ x : ℝ, x ≠ xStar →
      continuousRelaxationG lam ε x < continuousRelaxationG lam ε xStar := by
    intro x hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (continuousRelaxationG lam ε)
        (fun t => -lam * (1 - Real.exp (-lam)) * Real.exp (-t * lam) * optimalAuxF lam ε t)
        hlt hcont_g.continuousOn fun t _ => hasDerivAt_continuousRelaxationG hlam hε₀ t
      have hFc : optimalAuxF lam ε c < 0 := by
        rw [← hxStar]
        exact hmono hc_mem.2
      have hderiv_pos :
          0 < -lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) * optimalAuxF lam ε c := by
        have hpos1 : 0 < lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) := by positivity
        have heq :
            -lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) * optimalAuxF lam ε c =
              (lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam)) * (-optimalAuxF lam ε c) := by
          ring
        rw [heq]
        exact mul_pos hpos1 (neg_pos.mpr hFc)
      rw [hc] at hderiv_pos
      have hmul : 0 < continuousRelaxationG lam ε xStar - continuousRelaxationG lam ε x :=
        (div_pos_iff_of_pos_right (by linarith)).mp hderiv_pos
      linarith
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (continuousRelaxationG lam ε)
        (fun t => -lam * (1 - Real.exp (-lam)) * Real.exp (-t * lam) * optimalAuxF lam ε t)
        hgt hcont_g.continuousOn fun t _ => hasDerivAt_continuousRelaxationG hlam hε₀ t
      have hFc : 0 < optimalAuxF lam ε c := by
        rw [← hxStar]
        exact hmono hc_mem.1
      have hderiv_neg :
          -lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) * optimalAuxF lam ε c < 0 := by
        have hpos1 : 0 < lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) := by positivity
        have heq :
            -lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam) * optimalAuxF lam ε c =
              -((lam * (1 - Real.exp (-lam)) * Real.exp (-c * lam)) * optimalAuxF lam ε c) := by
          ring
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos hpos1 hFc)
      rw [hc] at hderiv_neg
      by_contra hle
      have hnonneg :
          0 ≤ (continuousRelaxationG lam ε x - continuousRelaxationG lam ε xStar) / (x - xStar) :=
        div_nonneg (by linarith) (by linarith)
      linarith
  refine ⟨?_, hstrict⟩
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_univ, forall_true_left]
  intro x
  rcases eq_or_ne x xStar with rfl | hne
  · exact le_rfl
  · exact (hstrict x hne).le

/-- Single Newton-Raphson iteration step $T(x) = x - \frac{F(x)}{F'(x)}$ (Section 5, line 482). -/
def newtonStep (lam ε x : ℝ) : ℝ :=
  x - optimalAuxF lam ε x / optimalAuxFDeriv lam ε x

/-- Defining equation of `newtonStep`. -/
theorem newtonStep_def (lam ε x : ℝ) :
    newtonStep lam ε x = x - optimalAuxF lam ε x / optimalAuxFDeriv lam ε x := by rfl

/-- Newton-Raphson sequence $x_{n+1} = x_n - \frac{F(x_n)}{F'(x_n)}$ starting from $x_0$
(Section 5, line 482). -/
def newtonSeq (lam ε x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => newtonStep lam ε (newtonSeq lam ε x₀ n)

/-- Zero-step equation of `newtonSeq`. -/
theorem newtonSeq_zero (lam ε x₀ : ℝ) : newtonSeq lam ε x₀ 0 = x₀ := by rfl

/-- Recurrence equation of `newtonSeq`. -/
theorem newtonSeq_succ (lam ε x₀ : ℝ) (n : ℕ) :
    newtonSeq lam ε x₀ (n + 1) = newtonStep lam ε (newtonSeq lam ε x₀ n) := by rfl

private theorem continuous_newtonStep {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Continuous (newtonStep lam ε) := by
  have hF : Continuous (optimalAuxF lam ε) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_optimalAuxF hlam hε₀ t).continuousAt
  have hdF : Continuous (optimalAuxFDeriv lam ε) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_optimalAuxFDeriv hε₀ t).continuousAt
  have hne : ∀ t : ℝ, optimalAuxFDeriv lam ε t ≠ 0 := fun t =>
    (zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ t)).ne'
  have hfn :
      newtonStep lam ε = fun t : ℝ => t - optimalAuxF lam ε t / optimalAuxFDeriv lam ε t := by
    ext t
    rw [newtonStep_def]
  rw [hfn]
  exact continuous_id.sub (hF.div hdF hne)

private theorem newtonStep_le_root {lam ε xStar : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar : optimalAuxF lam ε xStar = 0) (x : ℝ) :
    newtonStep lam ε x ≤ xStar := by
  rw [newtonStep_def]
  have hd_pos : 0 < optimalAuxFDeriv lam ε x :=
    zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ x)
  have hd_anti := optimalAuxFDeriv_strictAnti hlam hε₀ hε₁
  have hcont : Continuous (optimalAuxF lam ε) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_optimalAuxF hlam hε₀ t).continuousAt
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (optimalAuxF lam ε)
      (optimalAuxFDeriv lam ε) hlt hcont.continuousOn fun t _ => hasDerivAt_optimalAuxF hlam hε₀ t
    have hFx : optimalAuxF lam ε x = -optimalAuxFDeriv lam ε ξ * (xStar - x) := by
      rw [hxStar, zero_sub] at hξ
      have : optimalAuxFDeriv lam ε ξ * (xStar - x) = -optimalAuxF lam ε x :=
        (eq_div_iff (by linarith)).mp hξ
      linarith
    have hdiff :
        x - optimalAuxF lam ε x / optimalAuxFDeriv lam ε x - xStar =
          ((optimalAuxFDeriv lam ε ξ - optimalAuxFDeriv lam ε x) / optimalAuxFDeriv lam ε x) *
            (xStar - x) := by
      rw [hFx]
      field_simp [hd_pos.ne']
      ring
    have hnum_neg : optimalAuxFDeriv lam ε ξ - optimalAuxFDeriv lam ε x < 0 :=
      sub_neg.mpr (hd_anti hξ_mem.1)
    have hneg :
        ((optimalAuxFDeriv lam ε ξ - optimalAuxFDeriv lam ε x) / optimalAuxFDeriv lam ε x) *
          (xStar - x) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg hd_pos) (by linarith)
    linarith
  · rw [hxStar, zero_div, sub_zero]
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (optimalAuxF lam ε)
      (optimalAuxFDeriv lam ε) hgt hcont.continuousOn fun t _ => hasDerivAt_optimalAuxF hlam hε₀ t
    have hFx : optimalAuxF lam ε x = optimalAuxFDeriv lam ε ξ * (x - xStar) := by
      rw [hxStar, sub_zero] at hξ
      exact ((eq_div_iff (by linarith)).mp hξ).symm
    have hdiff :
        x - optimalAuxF lam ε x / optimalAuxFDeriv lam ε x - xStar =
          ((optimalAuxFDeriv lam ε x - optimalAuxFDeriv lam ε ξ) / optimalAuxFDeriv lam ε x) *
            (x - xStar) := by
      rw [hFx]
      field_simp [hd_pos.ne']
      ring
    have hnum_neg : optimalAuxFDeriv lam ε x - optimalAuxFDeriv lam ε ξ < 0 :=
      sub_neg.mpr (hd_anti hξ_mem.2)
    have hneg :
        ((optimalAuxFDeriv lam ε x - optimalAuxFDeriv lam ε ξ) / optimalAuxFDeriv lam ε x) *
          (x - xStar) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg hd_pos) (by linarith)
    linarith

private theorem le_newtonStep_of_le_root {lam ε xStar : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar : optimalAuxF lam ε xStar = 0) {x : ℝ} (hx : x ≤ xStar) :
    x ≤ newtonStep lam ε x := by
  rw [newtonStep_def]
  have hFx : optimalAuxF lam ε x ≤ 0 := by
    rw [← hxStar]
    exact (optimalAuxF_strictMono hlam hε₀ hε₁).monotone hx
  have hd_pos : 0 < optimalAuxFDeriv lam ε x :=
    zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ x)
  have hdiv_nonpos : optimalAuxF lam ε x / optimalAuxFDeriv lam ε x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hFx hd_pos.le
  linarith

/-- **Section 5 Global Newton-Raphson Convergence** (lines 480–488): for any $\lambda > 0$,
$\varepsilon \in (0, 1)$, and any initial value $x_0 \in \mathbb{R}$ (in particular $x_0 \ge 0$),
the Newton-Raphson sequence $x_{n+1} = x_n - F(x_n)/F'(x_n)$ converges to the unique positive root
$x^*$ of $F(x) = 0$. -/
theorem tendsto_newtonSeq {lam ε xStar : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hxStar : optimalAuxF lam ε xStar = 0) (x₀ : ℝ) :
    Tendsto (newtonSeq lam ε x₀) atTop (𝓝 xStar) := by
  let y : ℕ → ℝ := fun n => newtonSeq lam ε x₀ (n + 1)
  have hy_le : ∀ n : ℕ, y n ≤ xStar := by
    intro n
    dsimp only [y]
    rw [newtonSeq_succ]
    exact newtonStep_le_root hlam hε₀ hε₁ hxStar _
  have hy_mono : Monotone y := by
    refine monotone_nat_of_le_succ fun n => ?_
    change newtonSeq lam ε x₀ (n + 1) ≤ newtonSeq lam ε x₀ (n + 2)
    rw [newtonSeq_succ]
    exact le_newtonStep_of_le_root hlam hε₀ hε₁ hxStar (hy_le n)
  have hbdd : BddAbove (range y) := ⟨xStar, by rintro _ ⟨n, rfl⟩; exact hy_le n⟩
  have hlim_y : Tendsto y atTop (𝓝 (⨆ n, y n)) := tendsto_atTop_ciSup hy_mono hbdd
  set L : ℝ := ⨆ n, y n
  have hlim_succ : Tendsto (fun n => y (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim_y
  have hlim_step : Tendsto (fun n => newtonStep lam ε (y n)) atTop (𝓝 (newtonStep lam ε L)) :=
    ((continuous_newtonStep hlam hε₀ hε₁).tendsto L).comp hlim_y
  have heq_step : (fun n => y (n + 1)) = (fun n => newtonStep lam ε (y n)) := by
    ext n
    dsimp only [y]
    rw [newtonSeq_succ]
  rw [heq_step] at hlim_succ
  have hfix : newtonStep lam ε L = L := tendsto_nhds_unique hlim_step hlim_succ
  have hFL : optimalAuxF lam ε L = 0 := by
    rw [newtonStep_def] at hfix
    have hd_pos : 0 < optimalAuxFDeriv lam ε L :=
      zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ L)
    have hdiv0 : optimalAuxF lam ε L / optimalAuxFDeriv lam ε L = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hd_pos.ne'
  have hL_eq : L = xStar :=
    (optimalAuxF_strictMono hlam hε₀ hε₁).injective (hFL.trans hxStar.symm)
  rw [hL_eq] at hlim_y
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_y

/-- Explicit quadratic error bound for the first Newton-Raphson step (Section 5, lines 490–494):
for any $x_0 \ge 0$,
$$|x_1 - x^*| \le
  A\left(2 - \frac{\log \varepsilon}{\lambda}\right)(\lambda - \log \varepsilon)^2
  (x_0 - x^*)^2.$$ -/
theorem newtonStep_quadratic_error {lam ε xStar x₀ : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar_pos : 0 < xStar) (hxStar : optimalAuxF lam ε xStar = 0)
    (hx₀ : 0 ≤ x₀) :
    |newtonStep lam ε x₀ - xStar| ≤
      optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
        (x₀ - xStar) ^ 2 := by
  set C : ℝ := optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2
  set b : ℝ := ε * Real.exp (-lam)
  have hA : 0 < optimalAuxConst lam ε := optimalAuxConst_pos hlam hε₁
  have hlogε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have h1 : 0 < 2 - Real.log ε / lam := by
    have : Real.log ε / lam < 0 := div_neg_of_neg_of_pos hlogε hlam
    linarith
  have h2 : 0 < (lam - Real.log ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hC_pos : 0 < C := by positivity
  have hb_pos : 0 < b := mul_pos hε₀ (Real.exp_pos (-lam))
  have hb_lt1 : b < 1 := by
    have hE_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc
      ε * Real.exp (-lam) < 1 * 1 := mul_lt_mul'' hε₁ hE_lt1 hε₀.le (Real.exp_pos (-lam)).le
      _ = 1 := one_mul 1
  have hF_cont : Continuous (optimalAuxF lam ε) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_optimalAuxF hlam hε₀ t).continuousAt
  have hdF_cont : Continuous (optimalAuxFDeriv lam ε) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_optimalAuxFDeriv hε₀ t).continuousAt
  have hd_gt1 : 1 < optimalAuxFDeriv lam ε x₀ := optimalAuxFDeriv_gt_one hlam hε₀ hε₁ x₀
  have hd_pos : 0 < optimalAuxFDeriv lam ε x₀ := zero_lt_one.trans hd_gt1
  have hbound_d2 : ∀ η : ℝ, 0 ≤ η → |optimalAuxFSecondDeriv lam ε η| ≤ C := by
    intro η hη
    rw [optimalAuxFSecondDeriv_def]
    have hbp : 0 < b ^ η := Real.rpow_pos_of_pos hb_pos η
    have hb_le1 : b ^ η ≤ 1 := Real.rpow_le_one hb_pos.le hb_lt1.le hη
    have habs :
        |-optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 * b ^ η| =
          C * b ^ η := by
      have heq :
          -optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 * b ^ η =
            -(C * b ^ η) := by
        dsimp only [C]
        ring
      rw [heq, abs_neg, abs_of_pos (mul_pos hC_pos hbp)]
    rw [habs]
    calc
      C * b ^ η ≤ C * 1 := mul_le_mul_of_nonneg_left hb_le1 hC_pos.le
      _ = C := mul_one C
  rw [newtonStep_def]
  rcases lt_trichotomy x₀ xStar with hlt | rfl | hgt
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (optimalAuxF lam ε)
      (optimalAuxFDeriv lam ε) hlt hF_cont.continuousOn fun t _ => hasDerivAt_optimalAuxF hlam hε₀ t
    obtain ⟨η, hη_mem, hη⟩ := exists_hasDerivAt_eq_slope (optimalAuxFDeriv lam ε)
      (optimalAuxFSecondDeriv lam ε) hξ_mem.1 hdF_cont.continuousOn fun t _ =>
        hasDerivAt_optimalAuxFDeriv hε₀ t
    have hFx : optimalAuxF lam ε x₀ = -optimalAuxFDeriv lam ε ξ * (xStar - x₀) := by
      rw [hxStar, zero_sub] at hξ
      have : optimalAuxFDeriv lam ε ξ * (xStar - x₀) = -optimalAuxF lam ε x₀ :=
        (eq_div_iff (by linarith)).mp hξ
      linarith
    have hd_diff : optimalAuxFDeriv lam ε ξ - optimalAuxFDeriv lam ε x₀ =
        optimalAuxFSecondDeriv lam ε η * (ξ - x₀) := by
      exact ((eq_div_iff (by linarith [hξ_mem.1])).mp hη).symm
    have hdiff :
        x₀ - optimalAuxF lam ε x₀ / optimalAuxFDeriv lam ε x₀ - xStar =
          (optimalAuxFSecondDeriv lam ε η * (ξ - x₀) * (xStar - x₀)) /
            optimalAuxFDeriv lam ε x₀ := by
      rw [hFx, ← hd_diff]
      field_simp [hd_pos.ne']
      ring
    have hη_nonneg : 0 ≤ η := hx₀.trans hη_mem.1.le
    have hξ_sub_pos : 0 < ξ - x₀ := by linarith [hξ_mem.1]
    have hξ_sub_le : ξ - x₀ ≤ xStar - x₀ := by linarith [hξ_mem.2]
    have hx_sub_pos : 0 < xStar - x₀ := by linarith
    rw [hdiff, abs_div, abs_of_pos hd_pos, abs_mul, abs_mul,
      abs_of_pos hξ_sub_pos, abs_of_pos hx_sub_pos]
    calc
      |optimalAuxFSecondDeriv lam ε η| * (ξ - x₀) * (xStar - x₀) / optimalAuxFDeriv lam ε x₀ ≤
          C * (xStar - x₀) * (xStar - x₀) / 1 := by
        refine div_le_div₀ (by positivity) ?_ zero_lt_one hd_gt1.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound_d2 η hη_nonneg) hξ_sub_le hξ_sub_pos.le hC_pos.le)
          hx_sub_pos.le
      _ = C * (x₀ - xStar) ^ 2 := by ring
  · rw [hxStar, zero_div, sub_zero, sub_self, abs_zero]
    positivity
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (optimalAuxF lam ε)
      (optimalAuxFDeriv lam ε) hgt hF_cont.continuousOn fun t _ => hasDerivAt_optimalAuxF hlam hε₀ t
    obtain ⟨η, hη_mem, hη⟩ := exists_hasDerivAt_eq_slope (optimalAuxFDeriv lam ε)
      (optimalAuxFSecondDeriv lam ε) hξ_mem.2 hdF_cont.continuousOn fun t _ =>
        hasDerivAt_optimalAuxFDeriv hε₀ t
    have hFx : optimalAuxF lam ε x₀ = optimalAuxFDeriv lam ε ξ * (x₀ - xStar) := by
      rw [hxStar, sub_zero] at hξ
      exact ((eq_div_iff (by linarith)).mp hξ).symm
    have hd_diff : optimalAuxFDeriv lam ε x₀ - optimalAuxFDeriv lam ε ξ =
        optimalAuxFSecondDeriv lam ε η * (x₀ - ξ) := by
      exact ((eq_div_iff (by linarith [hξ_mem.2])).mp hη).symm
    have hdiff :
        x₀ - optimalAuxF lam ε x₀ / optimalAuxFDeriv lam ε x₀ - xStar =
          (optimalAuxFSecondDeriv lam ε η * (x₀ - ξ) * (x₀ - xStar)) /
            optimalAuxFDeriv lam ε x₀ := by
      rw [hFx, ← hd_diff]
      field_simp [hd_pos.ne']
      ring
    have hη_nonneg : 0 ≤ η := hxStar_pos.le.trans (hξ_mem.1.le.trans hη_mem.1.le)
    have hξ_sub_pos : 0 < x₀ - ξ := by linarith [hξ_mem.2]
    have hξ_sub_le : x₀ - ξ ≤ x₀ - xStar := by linarith [hξ_mem.1]
    have hx_sub_pos : 0 < x₀ - xStar := by linarith
    rw [hdiff, abs_div, abs_of_pos hd_pos, abs_mul, abs_mul,
      abs_of_pos hξ_sub_pos, abs_of_pos hx_sub_pos]
    calc
      |optimalAuxFSecondDeriv lam ε η| * (x₀ - ξ) * (x₀ - xStar) / optimalAuxFDeriv lam ε x₀ ≤
          C * (x₀ - xStar) * (x₀ - xStar) / 1 := by
        refine div_le_div₀ (by positivity) ?_ zero_lt_one hd_gt1.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound_d2 η hη_nonneg) hξ_sub_le hξ_sub_pos.le hC_pos.le)
          hx_sub_pos.le
      _ = C * (x₀ - xStar) ^ 2 := by ring

/-- Quadratic error bound at the paper's recommended starting point $x_0 = 1/\lambda$
(Section 5, lines 496–505). -/
theorem newtonStep_inv_lam_quadratic_error {lam ε xStar : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar_pos : 0 < xStar) (hxStar : optimalAuxF lam ε xStar = 0) :
    |(1 / lam - optimalAuxF lam ε (1 / lam) / optimalAuxFDeriv lam ε (1 / lam)) - xStar| ≤
      optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
        (1 / lam - xStar) ^ 2 := by
  rw [← newtonStep_def]
  exact newtonStep_quadratic_error hlam hε₀ hε₁ hxStar_pos hxStar (one_div_nonneg.mpr hlam.le)

private theorem optimalAuxConst_lt_inv {lam ε : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    optimalAuxConst lam ε < 1 / lam := by
  rw [optimalAuxConst_def]
  have hE_pos : 0 < Real.exp (-lam) := Real.exp_pos (-lam)
  have hE_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mE_pos : 0 < 1 - Real.exp (-lam) := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mεE_pos : 0 < 1 - ε * Real.exp (-lam) := by
    have : ε * Real.exp (-lam) ≤ 1 * Real.exp (-lam) :=
      mul_le_mul_of_nonneg_right hε₁.le hE_pos.le
    linarith
  have hfac1 : (1 - ε) / (1 - ε * Real.exp (-lam)) < 1 := by
    rw [div_lt_one h1mεE_pos]
    have : ε * Real.exp (-lam) < ε := mul_lt_of_lt_one_right hε₀ hE_lt1
    linarith
  have hfac2 : Real.exp (-lam) / (1 - Real.exp (-lam)) < 1 / lam := by
    rw [div_lt_div_iff₀ h1mE_pos hlam]
    have hexp_gt : lam + 1 < Real.exp lam := Real.add_one_lt_exp hlam.ne'
    have hmul : Real.exp (-lam) * Real.exp lam = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlt_one_sub : Real.exp (-lam) * lam < 1 - Real.exp (-lam) := by
      have h1 : Real.exp (-lam) * (lam + 1) < Real.exp (-lam) * Real.exp lam :=
        mul_lt_mul_of_pos_left hexp_gt hE_pos
      rw [hmul] at h1
      linarith
    linarith
  have hfac2_pos : 0 < Real.exp (-lam) / (1 - Real.exp (-lam)) := div_pos hE_pos h1mE_pos
  calc
    ((1 - ε) / (1 - ε * Real.exp (-lam))) * (Real.exp (-lam) / (1 - Real.exp (-lam)))
      < 1 * (Real.exp (-lam) / (1 - Real.exp (-lam))) :=
        mul_lt_mul_of_pos_right hfac1 hfac2_pos
    _ = Real.exp (-lam) / (1 - Real.exp (-lam)) := one_mul _
    _ < 1 / lam := hfac2

private theorem newtonStep_pos_of_nonneg {lam ε x₀ : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hx₀ : 0 ≤ x₀) : 0 < newtonStep lam ε x₀ := by
  rw [newtonStep_def]
  have hd_pos : 0 < optimalAuxFDeriv lam ε x₀ :=
    zero_lt_one.trans (optimalAuxFDeriv_gt_one hlam hε₀ hε₁ x₀)
  rw [sub_pos, div_lt_iff₀ hd_pos]
  rw [optimalAuxF_def, optimalAuxFDeriv_def, one_sub_inv_mul_log hlam.ne' hε₀]
  have hA_pos : 0 < optimalAuxConst lam ε := optimalAuxConst_pos hlam hε₁
  have hA_lt : optimalAuxConst lam ε < 1 / lam := optimalAuxConst_lt_inv hlam hε₀ hε₁
  have hlogε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have hc_pos : 0 < 2 - Real.log ε / lam := by
    have : Real.log ε / lam < 0 := div_neg_of_neg_of_pos hlogε hlam
    linarith
  have hd_diff_pos : 0 < lam - Real.log ε := by linarith
  have hb_pos : 0 < (ε * Real.exp (-lam)) ^ x₀ :=
    Real.rpow_pos_of_pos (mul_pos hε₀ (Real.exp_pos (-lam))) x₀
  have htail_pos :
      0 < optimalAuxConst lam ε * (2 - Real.log ε / lam) * (ε * Real.exp (-lam)) ^ x₀ *
        (1 + (lam - Real.log ε) * x₀) := by
    have : 0 < 1 + (lam - Real.log ε) * x₀ := by nlinarith
    positivity
  have hid :
      (1 + optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) *
          (ε * Real.exp (-lam)) ^ x₀) * x₀ -
        (x₀ - 1 / lam + optimalAuxConst lam ε *
          (1 - (2 - Real.log ε / lam) * (ε * Real.exp (-lam)) ^ x₀)) =
        (1 / lam - optimalAuxConst lam ε) +
          optimalAuxConst lam ε * (2 - Real.log ε / lam) * (ε * Real.exp (-lam)) ^ x₀ *
            (1 + (lam - Real.log ε) * x₀) := by
    ring
  linarith

/-- Quadratic error bound along every step of the Newton-Raphson iteration `newtonSeq`
(Section 5, lines 490–505). -/
theorem newtonSeq_quadratic_step {lam ε xStar x₀ : ℝ} (hlam : 0 < lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hxStar_pos : 0 < xStar) (hxStar : optimalAuxF lam ε xStar = 0)
    (hx₀ : 0 ≤ x₀) (n : ℕ) :
    |newtonSeq lam ε x₀ (n + 1) - xStar| ≤
      optimalAuxConst lam ε * (2 - Real.log ε / lam) * (lam - Real.log ε) ^ 2 *
        (newtonSeq lam ε x₀ n - xStar) ^ 2 := by
  have hnonneg :
      ∀ m : ℕ, 0 ≤ newtonSeq lam ε x₀ m ∧ (1 ≤ m → newtonSeq lam ε x₀ m ≤ xStar) := by
    intro m
    induction m with
    | zero => exact ⟨hx₀, fun h => by omega⟩
    | succ k ih =>
        refine ⟨?_, fun _ => ?_⟩
        · cases k with
          | zero =>
              rw [newtonSeq_succ, newtonSeq_zero]
              exact (newtonStep_pos_of_nonneg hlam hε₀ hε₁ hx₀).le
          | succ j =>
              rw [newtonSeq_succ]
              exact ih.1.trans (le_newtonStep_of_le_root hlam hε₀ hε₁ hxStar (ih.2 (by omega)))
        · rw [newtonSeq_succ]
          exact newtonStep_le_root hlam hε₀ hε₁ hxStar (newtonSeq lam ε x₀ k)
  rw [newtonSeq_succ]
  exact newtonStep_quadratic_error hlam hε₀ hε₁ hxStar_pos hxStar (hnonneg n).1

end ContinuousRelaxationAndNewton

end Papers.arxiv_2507_12368
