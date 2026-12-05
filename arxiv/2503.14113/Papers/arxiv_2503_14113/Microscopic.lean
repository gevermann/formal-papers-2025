module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2503_14113.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.ODE.Gronwall

/-!
# Microscopic Multi-Agent Dynamics and Full-Control Lyapunov Decay

Microscopic conservation laws, leader-follower uniform-weight reduction, and full-control Lyapunov
decay and convergence results for the multi-agent consensus dynamics.

## Main declarations

- **Uncontrolled mean conservation**:
  - `Papers.arxiv_2503_14113.sum_interactionField_eq_zero`
  - `Papers.arxiv_2503_14113.hasDerivAt_sum_microControlledSol_zero`
  - `Papers.arxiv_2503_14113.sum_microControlledSol_zero_eq`
  - `Papers.arxiv_2503_14113.mean_microControlledSol_zero_eq`
  - `Papers.arxiv_2503_14113.consensus_eq_initial_mean_of_tendsto`
- **Leader-follower uniform-weight reduction**:
  - `Papers.arxiv_2503_14113.isLeaderFollowerMicroSol_iff_isMicroFeedbackSol`
- **Full-control microscopic Lyapunov decay and convergence**:
  - `Papers.arxiv_2503_14113.hasDerivAt_microLyapunov_full_control`
  - `Papers.arxiv_2503_14113.microLyapunov_deriv_nonpos`
  - `Papers.arxiv_2503_14113.microLyapunov_deriv_eq_zero_iff`
  - `Papers.arxiv_2503_14113.prop_micro_full_control`
  - `Papers.arxiv_2503_14113.microLyapunov_antitone`
  - `Papers.arxiv_2503_14113.hasDerivAt_microLyapunov_le_neg_mul`
  - `Papers.arxiv_2503_14113.microLyapunov_le_mul_exp`
  - `Papers.arxiv_2503_14113.tendsto_microLyapunov_zero`
  - `Papers.arxiv_2503_14113.tendsto_microFeedbackSol_consensusState`

## Source correspondence

Formalizes the microscopic results from `main.tex`
(`arXiv:2503.14113`):
- Section 2: Remark on conservation of the mean state for
  uncontrolled dynamics (`u = 0`) under a symmetric interaction kernel
- Section 3: Remark recovering the closed-loop full microscopic
  dynamics from the leader-follower model with uniform weights `1 / N`
- Section 4.1: Proposition `\ref{prop:micro_full_control}` on the
  microscopic full-control Lyapunov derivative and decay, together with monotonicity and global
  exponential convergence under uniformly positive kernels

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter (Tendsto atTop)

namespace Papers.arxiv_2503_14113

/-! ### 1. Uncontrolled mean conservation -/

section UncontrolledConservation

/-- For a symmetric interaction kernel `P`, the pairwise interaction forces sum to `0` across
all agents. -/
theorem sum_interactionField_eq_zero {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    (N : ℕ) (x : Fin N → ℝ) :
    ∑ i : Fin N, interactionField P N x i = 0 := by
  simp only [interactionField_apply]
  rw [← Finset.mul_sum]
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) * (x j - x i)
  have hS : S = -S := by
    calc S = ∑ j : Fin N, ∑ i : Fin N, P (x i) (x j) * (x j - x i) := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, -(P (x i) (x j) * (x j - x i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP.symm (x j) (x i)]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have hS0 : S = 0 := by linarith
  rw [hS0, mul_zero]

/-- Along an uncontrolled trajectory (`u = 0`) with a symmetric kernel `P`, the sum of agent
positions has zero time derivative everywhere. -/
theorem hasDerivAt_sum_microControlledSol_zero {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {N : ℕ} {b : Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsMicroControlledSol P N b 0 x) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ ∑ i : Fin N, x s i) 0 t := by
  intro t
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin N, x s i)
        (∑ i : Fin N, (interactionField P N (x t) i + b i * (0 : ℝ → ℝ) t)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hx.hasDerivAt t i
  have hzero : ∑ i : Fin N, (interactionField P N (x t) i + b i * (0 : ℝ → ℝ) t) = 0 := by
    simp only [Pi.zero_apply, mul_zero, add_zero]
    exact sum_interactionField_eq_zero hP N (x t)
  exact hzero ▸ hsum

/-- Along an uncontrolled trajectory (`u = 0`) with a symmetric kernel `P`, the sum of agent
positions is conserved in time. -/
theorem sum_microControlledSol_zero_eq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {N : ℕ} {b : Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsMicroControlledSol P N b 0 x) (t : ℝ) :
    ∑ i : Fin N, x t i = ∑ i : Fin N, x 0 i := by
  have hderiv := hasDerivAt_sum_microControlledSol_zero hP hx
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Along an uncontrolled trajectory (`u = 0`) with a symmetric kernel `P`, the mean agent
position `(1 / N) * ∑ i, x t i` is conserved in time. -/
theorem mean_microControlledSol_zero_eq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {N : ℕ} {b : Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsMicroControlledSol P N b 0 x) (t : ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, x t i = (1 / (N : ℝ)) * ∑ i : Fin N, x 0 i := by
  rw [sum_microControlledSol_zero_eq hP hx t]

/-- If an uncontrolled trajectory (`u = 0`) with a symmetric kernel `P` converges as `t → atTop`
to `consensusState N c` for `0 < N`, then the consensus point `c` necessarily equals the initial
mean `(1 / N) * ∑ i, x 0 i`. -/
theorem consensus_eq_initial_mean_of_tendsto {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {N : ℕ} (hN : 0 < N) {b : Fin N → ℝ} {c : ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsMicroControlledSol P N b 0 x)
    (htend : Tendsto x atTop (nhds (consensusState N c))) :
    c = (1 / (N : ℝ)) * ∑ i : Fin N, x 0 i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_tend :
      Tendsto (fun t ↦ ∑ i : Fin N, x t i) atTop
        (nhds (∑ i : Fin N, consensusState N c i)) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) ?_
    intro i s hi ih
    simpa [Finset.sum_insert hi] using ((tendsto_pi_nhds.mp htend) i).add ih
  have hmean_tend :
      Tendsto (fun t ↦ (1 / (N : ℝ)) * ∑ i : Fin N, x t i) atTop
        (nhds ((1 / (N : ℝ)) * ∑ i : Fin N, consensusState N c i)) :=
    hsum_tend.const_mul _
  have hmean_const :
      Tendsto (fun t ↦ (1 / (N : ℝ)) * ∑ i : Fin N, x t i) atTop
        (nhds ((1 / (N : ℝ)) * ∑ i : Fin N, x 0 i)) := by
    simpa only [mean_microControlledSol_zero_eq hP hx] using tendsto_const_nhds
  have heq :
      (1 / (N : ℝ)) * ∑ i : Fin N, consensusState N c i = (1 / (N : ℝ)) * ∑ i : Fin N, x 0 i :=
    tendsto_nhds_unique hmean_tend hmean_const
  simpa [consensusState_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hN0] using heq

end UncontrolledConservation

/-! ### 2. Leader-follower uniform-weight reduction -/

section LeaderFollowerReduction

private lemma uniform_sum_interaction {P : ℝ → ℝ → ℝ} {N : ℕ}
    {IF JL : Finset (Fin N)} (hdisj : Disjoint IF JL) (hcover : IF ∪ JL = Finset.univ)
    (y : Fin N → ℝ) (i : Fin N) :
    (1 / (N : ℝ)) * ∑ j ∈ IF, P (y i) (y j) * (y j - y i) +
        (1 / (N : ℝ)) * ∑ j ∈ JL, P (y i) (y j) * (y j - y i) =
      interactionField P N y i := by
  rw [← mul_add, ← Finset.sum_union hdisj, hcover, interactionField_apply]

private lemma uniform_sum_feedback {N : ℕ} (hN : 0 < N)
    {IF JL : Finset (Fin N)} (hdisj : Disjoint IF JL) (hcover : IF ∪ JL = Finset.univ)
    (k c : ℝ) (y : Fin N → ℝ) :
    k * ((1 / (N : ℝ)) * ∑ j ∈ IF, (y j - c) + (1 / (N : ℝ)) * ∑ j ∈ JL, (y j - c)) =
      meanFeedback N k c y := by
  rw [← mul_add, ← Finset.sum_union hdisj, hcover, meanFeedback_eq_sum_sub hN]

/-- With uniform weights `ωF = ωL = 1 / N` on a disjoint cover `IF ∪ JL = Finset.univ` of
`Fin N`, the leader-follower dynamics coincide with the full-system feedback dynamics with input
weights `1` on leaders `JL` and `0` on followers `IF`. -/
theorem isLeaderFollowerMicroSol_iff_isMicroFeedbackSol (P : ℝ → ℝ → ℝ) {N : ℕ}
    (IF JL : Finset (Fin N)) (hdisj : Disjoint IF JL) (hcover : IF ∪ JL = Finset.univ)
    (k c : ℝ) (x : ℝ → Fin N → ℝ) :
    IsLeaderFollowerMicroSol P IF JL (1 / (N : ℝ)) (1 / (N : ℝ)) k c x ↔
      IsMicroFeedbackSol P N (fun i ↦ if i ∈ JL then 1 else 0) k c x := by
  rw [isLeaderFollowerMicroSol_iff, isMicroFeedbackSol_iff]
  constructor
  · rintro ⟨hF, hL⟩ t i
    have hi_univ : i ∈ IF ∪ JL := hcover.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hi_univ with hiF | hiL
    · have hiL : i ∉ JL := Finset.disjoint_left.mp hdisj hiF
      have hode := hF t i hiF
      rw [uniform_sum_interaction hdisj hcover (x t) i] at hode
      simpa [hiL] using hode
    · have hode := hL t i hiL
      rw [uniform_sum_interaction hdisj hcover (x t) i,
        uniform_sum_feedback (Fin.pos i) hdisj hcover k c (x t)] at hode
      simpa [hiL] using hode
  · intro h
    refine ⟨fun t i hiF ↦ ?_, fun t i hiL ↦ ?_⟩
    · have hiL : i ∉ JL := Finset.disjoint_left.mp hdisj hiF
      have hode := h t i
      rw [uniform_sum_interaction hdisj hcover (x t) i]
      simpa [hiL] using hode
    · have hode := h t i
      rw [uniform_sum_interaction hdisj hcover (x t) i,
        uniform_sum_feedback (Fin.pos i) hdisj hcover k c (x t)]
      simpa [hiL] using hode

end LeaderFollowerReduction

/-! ### 3. Full-control microscopic Lyapunov decay and convergence -/

section FullControlLyapunov

private lemma two_mul_sum_sub_mul_interaction {P : ℝ → ℝ → ℝ}
    (hP : IsSymmetricKernel P) (N : ℕ) (y : Fin N → ℝ) (c : ℝ) :
    2 * ∑ i : Fin N, (y i - c) * ∑ j : Fin N, P (y i) (y j) * (y j - y i) =
      -∑ i : Fin N, ∑ j : Fin N, P (y i) (y j) * (y j - y i) ^ 2 := by
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N, (y i - c) * (P (y i) (y j) * (y j - y i))
  have hS_symm :
      S = ∑ i : Fin N, ∑ j : Fin N, (y j - c) * (P (y i) (y j) * (y i - y j)) := by
    calc S = ∑ j : Fin N, ∑ i : Fin N, (y i - c) * (P (y i) (y j) * (y j - y i)) :=
          Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, (y j - c) * (P (y i) (y j) * (y i - y j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP.symm (y j) (y i)]
  have h2S : 2 * S = -∑ i : Fin N, ∑ j : Fin N, P (y i) (y j) * (y j - y i) ^ 2 := by
    calc 2 * S = S + S := two_mul S
      _ = (∑ i : Fin N, ∑ j : Fin N, (y i - c) * (P (y i) (y j) * (y j - y i))) +
            ∑ i : Fin N, ∑ j : Fin N, (y j - c) * (P (y i) (y j) * (y i - y j)) := by
          nth_rw 2 [hS_symm]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            ((y i - c) * (P (y i) (y j) * (y j - y i)) +
              (y j - c) * (P (y i) (y j) * (y i - y j))) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, -(P (y i) (y j) * (y j - y i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = -∑ i : Fin N, ∑ j : Fin N, P (y i) (y j) * (y j - y i) ^ 2 := by
          simp_rw [Finset.sum_neg_distrib]
  simpa only [S, Finset.mul_sum] using h2S

/-- Along a closed-loop full-control trajectory (`b = fun _ ↦ 1`) with symmetric kernel `P`,
the microscopic Lyapunov functional `microLyapunov N c (x t)` has time derivative
`-(1 / N ^ 2) * ∑ i, ∑ j, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
  (2 * k / N ^ 2) * (∑ i, (x t i - c)) ^ 2` at every `t : ℝ`. -/
theorem hasDerivAt_microLyapunov_full_control {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {N : ℕ} {k c : ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) (t : ℝ) :
    HasDerivAt (fun s ↦ microLyapunov N c (x s))
      (-(1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
        (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2) t := by
  by_cases hN : N = 0
  · subst hN
    simpa [microLyapunov_def] using hasDerivAt_const t (0 : ℝ)
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hcoord :
        ∀ i : Fin N,
          HasDerivAt (fun s ↦ (x s i - c) ^ 2)
            (2 * (x t i - c) * (interactionField P N (x t) i + meanFeedback N k c (x t))) t := by
      intro i
      have hi :
          HasDerivAt (fun s ↦ (x s i - c) ^ 2)
            (2 * (x t i - c) * (interactionField P N (x t) i + meanFeedback N k c (x t))) t := by
        convert ((hx.hasDerivAt t i).sub_const c).fun_pow 2 using 1
        simp only [Nat.add_one_sub_one, pow_one]
        ring
      exact hi
    have hL :
        HasDerivAt (fun s ↦ microLyapunov N c (x s))
          ((1 / (N : ℝ)) *
            ∑ i : Fin N,
              2 * (x t i - c) * (interactionField P N (x t) i + meanFeedback N k c (x t))) t := by
      simpa only [microLyapunov_def] using (HasDerivAt.fun_sum fun i _ ↦ hcoord i).const_mul
        (1 / (N : ℝ))
    have hval :
        (1 / (N : ℝ)) *
            ∑ i : Fin N,
              2 * (x t i - c) * (interactionField P N (x t) i + meanFeedback N k c (x t)) =
          -(1 / (N : ℝ) ^ 2) *
              ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
            (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 := by
      have hterm1 :
          (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (x t i - c) * interactionField P N (x t) i =
            -(1 / (N : ℝ) ^ 2) *
              ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 := by
        simp_rw [interactionField_apply]
        calc (1 / (N : ℝ)) *
              ∑ i : Fin N, 2 * (x t i - c) *
                ((1 / (N : ℝ)) * ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i))
            = (1 / (N : ℝ)) *
                ∑ i : Fin N, (2 * (1 / (N : ℝ))) *
                  ((x t i - c) * ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i)) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ = (1 / (N : ℝ) ^ 2) *
                (2 * ∑ i : Fin N, (x t i - c) *
                  ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i)) := by
              rw [← Finset.mul_sum]
              ring
          _ = (1 / (N : ℝ) ^ 2) *
                (-∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2) := by
              rw [two_mul_sum_sub_mul_interaction hP N (x t) c]
          _ = -(1 / (N : ℝ) ^ 2) *
                ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 := by
              ring
      have hterm2 :
          (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (x t i - c) * meanFeedback N k c (x t) =
            (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 := by
        calc (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (x t i - c) * meanFeedback N k c (x t)
            = (1 / (N : ℝ)) *
                (2 * (∑ i : Fin N, (x t i - c)) * meanFeedback N k c (x t)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 := by
              rw [meanFeedback_eq_sum_sub hNpos]
              ring
      calc (1 / (N : ℝ)) *
            ∑ i : Fin N,
              2 * (x t i - c) * (interactionField P N (x t) i + meanFeedback N k c (x t))
          = (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (x t i - c) * interactionField P N (x t) i +
              (1 / (N : ℝ)) * ∑ i : Fin N, 2 * (x t i - c) * meanFeedback N k c (x t) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            ring
        _ = -(1 / (N : ℝ) ^ 2) *
              ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
            (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 := by
            rw [hterm1, hterm2]
    exact hval ▸ hL

/-- Under a symmetric, nonnegative-off-diagonal-positive kernel `P` and nonpositive feedback
gain `k ≤ 0`, the time derivative of `microLyapunov N c (x t)` along a closed-loop full-control
trajectory is everywhere nonpositive. -/
theorem microLyapunov_deriv_nonpos {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {N : ℕ} {k c : ℝ} (hk : k ≤ 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) (t : ℝ) :
    deriv (fun s ↦ microLyapunov N c (x s)) t ≤ 0 := by
  rw [(hasDerivAt_microLyapunov_full_control hPs hx t).deriv]
  have h1 :
      0 ≤ (1 / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hPp.nonneg (x t i) (x t j)) (sq_nonneg _)
  have h2 : (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      (sq_nonneg _)
  linarith

/-- For `N > 0`, symmetric off-diagonal-positive kernel `P`, and negative gain `k < 0`, the
time derivative of `microLyapunov N c (x t)` along a closed-loop full-control trajectory vanishes
at time `t` if and only if `x t = consensusState N c`. -/
theorem microLyapunov_deriv_eq_zero_iff {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {N : ℕ} (hN : 0 < N) {k c : ℝ} (hk : k < 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) (t : ℝ) :
    deriv (fun s ↦ microLyapunov N c (x s)) t = 0 ↔ x t = consensusState N c := by
  rw [(hasDerivAt_microLyapunov_full_control hPs hx t).deriv]
  set A : ℝ :=
    (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2
  set B : ℝ := ((-2 * k) / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2
  have hA_nonneg : 0 ≤ A := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hPp.nonneg (x t i) (x t j)) (sq_nonneg _)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have h_eq :
      -(1 / (N : ℝ) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
        (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x t i - c)) ^ 2 = -(A + B) := by
    simp only [A, B]
    ring
  rw [h_eq, neg_eq_zero, add_eq_zero_iff_of_nonneg hA_nonneg hB_nonneg]
  constructor
  · rintro ⟨hA0, hB0⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
    have hcoef_pos : (0 : ℝ) < (-2 * k) / (N : ℝ) ^ 2 := div_pos (by linarith) (by positivity)
    have hsum_sq : (∑ i : Fin N, (x t i - c)) ^ 2 = 0 :=
      (mul_eq_zero.mp hB0).resolve_left hcoef_pos.ne'
    have hsum : ∑ i : Fin N, (x t i - c) = 0 := sq_eq_zero_iff.mp hsum_sq
    have hpair_sum :
        ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 = 0 :=
      (mul_eq_zero.mp hA0).resolve_left hinv_pos.ne'
    have hpair : ∀ i j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hpair_sum
      · intro i j
        have hi := hpair_sum i (Finset.mem_univ i)
        rw [Finset.sum_eq_zero_iff_of_nonneg] at hi
        · exact hi j (Finset.mem_univ j)
        · intro j' _
          exact mul_nonneg (hPp.nonneg (x t i) (x t j')) (sq_nonneg _)
      · intro i _
        exact Finset.sum_nonneg fun j' _ ↦
          mul_nonneg (hPp.nonneg (x t i) (x t j')) (sq_nonneg _)
    have hall_eq : ∀ i j : Fin N, x t j = x t i := by
      intro i j
      by_contra hne
      have hP_pos : 0 < P (x t i) (x t j) := hPp.pos_of_ne (Ne.symm hne)
      have hsq_pos : 0 < (x t j - x t i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hmul_pos : 0 < P (x t i) (x t j) * (x t j - x t i) ^ 2 := mul_pos hP_pos hsq_pos
      linarith [hpair i j]
    ext i
    rw [consensusState_apply]
    have hconst : ∑ j : Fin N, (x t j - c) = (N : ℝ) * (x t i - c) := by
      calc ∑ j : Fin N, (x t j - c) = ∑ _j : Fin N, (x t i - c) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hall_eq i j]
        _ = (N : ℝ) * (x t i - c) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at hconst
    have hdiff0 : x t i - c = 0 := (mul_eq_zero.mp hconst.symm).resolve_left hNpos.ne'
    exact sub_eq_zero.mp hdiff0
  · intro hcons
    have hxi : ∀ i : Fin N, x t i = c := fun i ↦ by rw [hcons, consensusState_apply]
    simp [A, B, hxi]

/-- For `N > 0`, symmetric off-diagonal-positive kernel `P`, and negative gain `k < 0`, the
microscopic Lyapunov functional along a closed-loop full-control trajectory has strictly negative
derivative at every time `t` where `x t ≠ consensusState N c`, witnessed both by `HasDerivAt`
and `deriv`. -/
theorem prop_micro_full_control {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {N : ℕ} (hN : 0 < N) {k c : ℝ} (hk : k < 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x)
    {t : ℝ} (hxt : x t ≠ consensusState N c) :
    (∃ L' < 0, HasDerivAt (fun s ↦ microLyapunov N c (x s)) L' t) ∧
      deriv (fun s ↦ microLyapunov N c (x s)) t < 0 := by
  have hle : deriv (fun s ↦ microLyapunov N c (x s)) t ≤ 0 :=
    microLyapunov_deriv_nonpos hPs hPp hk.le hx t
  have hne : deriv (fun s ↦ microLyapunov N c (x s)) t ≠ 0 :=
    mt (microLyapunov_deriv_eq_zero_iff hPs hPp hN hk hx t).mp hxt
  have hlt : deriv (fun s ↦ microLyapunov N c (x s)) t < 0 := lt_of_le_of_ne hle hne
  exact ⟨⟨_, hlt, (hasDerivAt_microLyapunov_full_control hPs hx t).differentiableAt.hasDerivAt⟩,
    hlt⟩

/-- Under a symmetric, nonnegative-off-diagonal-positive kernel `P` and nonpositive feedback
gain `k ≤ 0`, `microLyapunov N c (x t)` is antitone in `t` along any closed-loop full-control
trajectory. -/
theorem microLyapunov_antitone {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {N : ℕ} {k c : ℝ} (hk : k ≤ 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) :
    Antitone (fun t ↦ microLyapunov N c (x t)) :=
  antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_microLyapunov_full_control hPs hx t).differentiableAt)
    (microLyapunov_deriv_nonpos hPs hPp hk hx)

private lemma sum_sum_sq_sub_eq_aux (N : ℕ) (a : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (a j - a i) ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, a i ^ 2 - 2 * (∑ i : Fin N, a i) ^ 2 := by
  have hterm : ∀ i j : Fin N, (a j - a i) ^ 2 = a j ^ 2 + a i ^ 2 - 2 * a j * a i := by
    intro i j
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sum_sum_sq_sub_eq (N : ℕ) (y : Fin N → ℝ) (c : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (y j - y i) ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, (y i - c) ^ 2 - 2 * (∑ i : Fin N, (y i - c)) ^ 2 := by
  have hdiff : ∀ i j : Fin N, y j - y i = (y j - c) - (y i - c) := fun i j ↦ by ring
  simp_rw [hdiff]
  exact sum_sum_sq_sub_eq_aux N (fun i ↦ y i - c)

/-- Under a symmetric interaction kernel `P` uniformly bounded below by `pMin`, any derivative `L'`
of `microLyapunov N c (x s)` along a closed-loop full-control trajectory satisfies the differential
inequality `L' ≤ -(min (2 * pMin) (-2 * k)) * microLyapunov N c (x t)`. -/
theorem hasDerivAt_microLyapunov_le_neg_mul {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    {N : ℕ} {pMin k c : ℝ} (hPmin : ∀ u v, pMin ≤ P u v)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x)
    {t L' : ℝ} (hL' : HasDerivAt (fun s ↦ microLyapunov N c (x s)) L' t) :
    L' ≤ -(min (2 * pMin) (-2 * k)) * microLyapunov N c (x t) := by
  rw [hL'.unique (hasDerivAt_microLyapunov_full_control hPs hx t)]
  by_cases hN : N = 0
  · subst hN
    simp [microLyapunov_def]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    set S2 : ℝ := ∑ i : Fin N, (x t i - c) ^ 2
    set S1 : ℝ := ∑ i : Fin N, (x t i - c)
    have hlower :
        pMin * ∑ i : Fin N, ∑ j : Fin N, (x t j - x t i) ^ 2 ≤
          ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hPmin (x t i) (x t j)) (sq_nonneg _)
    have hmul_lower :
        -(1 / (N : ℝ) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 ≤
          -(1 / (N : ℝ) ^ 2) * (pMin * ∑ i : Fin N, ∑ j : Fin N, (x t j - x t i) ^ 2) := by
      have hinv_nonneg : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hlower hinv_nonneg]
    have hquad :
        -(1 / (N : ℝ) ^ 2) * (pMin * ∑ i : Fin N, ∑ j : Fin N, (x t j - x t i) ^ 2) +
            (2 * k / (N : ℝ) ^ 2) * S1 ^ 2 =
          -2 * pMin * ((1 / (N : ℝ)) * S2) + (2 * (pMin + k) / (N : ℝ) ^ 2) * S1 ^ 2 := by
      rw [sum_sum_sq_sub_eq N (x t) c]
      field_simp
      ring
    have hstep :
        -(1 / (N : ℝ) ^ 2) *
              ∑ i : Fin N, ∑ j : Fin N, P (x t i) (x t j) * (x t j - x t i) ^ 2 +
            (2 * k / (N : ℝ) ^ 2) * S1 ^ 2 ≤
          -2 * pMin * ((1 / (N : ℝ)) * S2) + (2 * (pMin + k) / (N : ℝ) ^ 2) * S1 ^ 2 := by
      linarith [hmul_lower, hquad]
    have hcs : S1 ^ 2 ≤ (N : ℝ) * S2 := by
      simpa only [S1, S2, Finset.card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ x t i - c))
    rw [microLyapunov_def]
    rcases le_total (pMin + k) 0 with hpk | hpk
    · have hmin : min (2 * pMin) (-2 * k) = 2 * pMin := min_eq_left (by linarith)
      have hrem : (2 * (pMin + k) / (N : ℝ) ^ 2) * S1 ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _)
      rw [hmin]
      linarith
    · have hmin : min (2 * pMin) (-2 * k) = -2 * k := min_eq_right (by linarith)
      have hcoef : 0 ≤ 2 * (pMin + k) / (N : ℝ) ^ 2 :=
        div_nonneg (by linarith) (by positivity)
      have hrem :
          (2 * (pMin + k) / (N : ℝ) ^ 2) * S1 ^ 2 ≤ 2 * (pMin + k) * ((1 / (N : ℝ)) * S2) := by
        calc (2 * (pMin + k) / (N : ℝ) ^ 2) * S1 ^ 2
            ≤ (2 * (pMin + k) / (N : ℝ) ^ 2) * ((N : ℝ) * S2) :=
              mul_le_mul_of_nonneg_left hcs hcoef
          _ = 2 * (pMin + k) * ((1 / (N : ℝ)) * S2) := by
              field_simp
      rw [hmin]
      linarith

/-- Under a symmetric interaction kernel `P` uniformly bounded below by `pMin`, along any
closed-loop full-control trajectory the Lyapunov functional satisfies the exponential bound
`microLyapunov N c (x t) ≤ microLyapunov N c (x 0) * Real.exp (-(min (2 * pMin) (-2 * k)) * t)`
for all `t ≥ 0`. -/
theorem microLyapunov_le_mul_exp {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    {N : ℕ} {pMin k c : ℝ} (hPmin : ∀ u v, pMin ≤ P u v)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x)
    {t : ℝ} (ht : 0 ≤ t) :
    microLyapunov N c (x t) ≤
      microLyapunov N c (x 0) * Real.exp (-(min (2 * pMin) (-2 * k)) * t) := by
  have h :=
    TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (g := fun s ↦ microLyapunov N c (x s))
      (g' := fun s ↦
        -(1 / (N : ℝ) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N, P (x s i) (x s j) * (x s j - x s i) ^ 2 +
          (2 * k / (N : ℝ) ^ 2) * (∑ i : Fin N, (x s i - c)) ^ 2)
      (T := 0) (lam := min (2 * pMin) (-2 * k))
      (fun s _ ↦ hasDerivAt_microLyapunov_full_control hPs hx s)
      (fun s _ ↦ hasDerivAt_microLyapunov_le_neg_mul hPs hPmin hx
        (hasDerivAt_microLyapunov_full_control hPs hx s))
      ht
  simpa only [sub_zero, neg_mul] using h

/-- Under a symmetric interaction kernel `P` uniformly bounded below by `pMin > 0` and negative
feedback gain `k < 0`, the microscopic Lyapunov functional along any closed-loop full-control
trajectory converges to `0` as `t → atTop`. -/
theorem tendsto_microLyapunov_zero {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    {N : ℕ} {pMin k c : ℝ} (hp : 0 < pMin) (hPmin : ∀ u v, pMin ≤ P u v) (hk : k < 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) :
    Tendsto (fun t ↦ microLyapunov N c (x t)) atTop (nhds 0) := by
  set lam : ℝ := min (2 * pMin) (-2 * k)
  have hlam : 0 < lam := lt_min (by linarith) (by linarith)
  have hlin : Tendsto (fun t : ℝ ↦ -lam * t) atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hupper :
      Tendsto (fun t : ℝ ↦ microLyapunov N c (x 0) * Real.exp (-lam * t)) atTop (nhds 0) := by
    simpa only [mul_zero] using hexp.const_mul (microLyapunov N c (x 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun t ↦ microLyapunov_nonneg N c (x t)
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    exact microLyapunov_le_mul_exp hPs hPmin hx ht

/-- Under a symmetric interaction kernel `P` uniformly bounded below by `pMin > 0` and negative
feedback gain `k < 0`, every closed-loop full-control trajectory `x` converges globally to the
consensus state `consensusState N c` as `t → atTop`. -/
theorem tendsto_microFeedbackSol_consensusState {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    {N : ℕ} {pMin k c : ℝ} (hp : 0 < pMin) (hPmin : ∀ u v, pMin ≤ P u v) (hk : k < 0)
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N (fun _ ↦ 1) k c x) :
    Tendsto x atTop (nhds (consensusState N c)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [consensusState_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hlyap : Tendsto (fun t ↦ microLyapunov N c (x t)) atTop (nhds 0) :=
    tendsto_microLyapunov_zero hPs hp hPmin hk hx
  have hbound : Tendsto (fun t ↦ (N : ℝ) * microLyapunov N c (x t)) atTop (nhds 0) := by
    simpa only [mul_zero] using hlyap.const_mul (N : ℝ)
  have hsq : Tendsto (fun t ↦ (x t i - c) ^ 2) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · exact Filter.Eventually.of_forall fun t ↦ sq_nonneg (x t i - c)
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hsingle : (x t i - c) ^ 2 ≤ ∑ j : Fin N, (x t j - c) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j - c)) (Finset.mem_univ i)
      calc (x t i - c) ^ 2 ≤ ∑ j : Fin N, (x t j - c) ^ 2 := hsingle
        _ = (N : ℝ) * microLyapunov N c (x t) := by
            rw [microLyapunov_def]
            field_simp [hNpos.ne']
  rw [← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  filter_upwards [(Metric.tendsto_nhds.mp hsq) (ε ^ 2) hε2] with t ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rw [abs_of_nonneg (sq_nonneg _)] at ht
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' ht hε.le)

end FullControlLyapunov

end Papers.arxiv_2503_14113
