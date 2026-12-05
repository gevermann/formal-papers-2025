module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2506_01052.Defs
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Structural, Mixing, Gradient-Splitting, and Lipschitz Properties of Linear TD(0)

Establishes the foundational deterministic properties of discounted MDPs and linear TD(0)
semi-gradients in Lee and Orabona (`arXiv:2506.01052v3`, `arxiv.tex`):
* Stochasticity of the policy-induced transition matrix $P^\mu$, $\gamma$-contraction of the
  Bellman evaluation operator $T^\mu$, and the fixed-point identity $T^\mu V^\mu = V^\mu$
  (`arxiv.tex`, §3.1 / `\label{sec:mdp}`).
* Total-variation distance bridge to `MeasureTheory.tvDist`, Dobrushin one-step TV contraction,
  and geometric mixing of an irreducible, aperiodic induced chain $P^\mu$
  (`arxiv.tex`, §3.1, Theorem 3.3 / `\label{thm:markov_chain_mixing_0}`).
* Equivalence between the projected Bellman equation $V_{\theta^*} = \Pi_D T^\mu V_{\theta^*}$
  and $\bar{g}(\theta^*) = 0$, together with existence and uniqueness of $\theta^*$
  (`arxiv.tex`, §3.2 / `\label{sec:td0}`).
* The Liu--Olshevsky gradient-splitting identity
  $\langle -\bar{g}(\theta), \theta - \theta^* \rangle = f(\theta) - f(\theta^*)$ and convexity
  of the potential $f$ (`arxiv.tex`, §4 / `\label{lem:gradient_splitting}`).
* Linear growth bound on $g(\theta, o)$ (`arxiv.tex`, §5 / `\label{lem:gradient_bound}`),
  $2\phi_\infty^2$-Lipschitz continuity of $g(\cdot, o)$ and $\bar{g}$ (`arxiv.tex`, App. E /
  `\label{lem:2lipschitz}`), local Lipschitz continuity of the bias inner product $\Xi(\cdot, o)$
  (`arxiv.tex`, §5, App. D / `\label{lem:lipschitz_TD}`), and the Appendix I mixing-time bound
  $\tau(1/\sqrt{T}) \le \log^2 T + 1$ (`arxiv.tex`, App. I / `\label{sec:mixing_discussion}`).

## Main declarations

* `isStochasticMatrix_inducedMatrix`, `contractingWith_bellmanOp`,
  `existsUnique_bellmanOp_fixedPoint`, `bellmanOp_policyValue_eq`: Bellman contraction and value
  function fixed-point equation.
* `half_tvDist_toMeasure_eq`, `tvDist_half_le_one`, `tvDist_half_vecMul_le_dobrushinCoeff_mul`,
  `exists_ergodic_geometric_mixing`: total-variation bridge, Dobrushin contraction, unique
  stationary distribution $\pi > 0$, and geometric TV mixing.
* `isProjectedBellmanFixedPoint_iff_stationarySemiGrad_eq_zero`,
  `existsUnique_projectedBellmanFixedPoint`: existence and uniqueness of $\theta^*$.
* `gradient_splitting`, `tdPotential_nonneg`, `tdPotential_convex`: gradient-splitting identity
  and convexity of $f$.
* `norm_tdSemiGrad_le`, `norm_tdSemiGrad_sub_le`, `norm_stationarySemiGrad_sub_le`,
  `abs_biasInner_sub_le`: semi-gradient growth and Lipschitz bounds.
* `mixingTime_le_log_sq_add_one`: mixing-time bound under $\sqrt{T} \ge C$ and
  $\log T \ge 1 / \log(1 / \alpha)$ (App. I).

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* §3.1–3.2: `isStochasticMatrix_inducedMatrix`, `contractingWith_bellmanOp`,
  `existsUnique_bellmanOp_fixedPoint`, `bellmanOp_policyValue_eq`, `half_tvDist_toMeasure_eq`,
  `tvDist_half_le_one`, `tvDist_half_vecMul_le_dobrushinCoeff_mul`,
  `exists_ergodic_geometric_mixing`, `isProjectedBellmanFixedPoint_iff_stationarySemiGrad_eq_zero`,
  `existsUnique_projectedBellmanFixedPoint`.
* §4, §5, App. D–E: `gradient_splitting`,
  `norm_tdSemiGrad_le`, `norm_tdSemiGrad_sub_le`, `norm_stationarySemiGrad_sub_le`,
  `abs_biasInner_sub_le`.
* App. I (`\label{sec:mixing_discussion}`, `arxiv.tex:1737-1748`): `mixingTime_le_log_sq_add_one`.

## Formalization notes

See `Papers/arxiv_2506_01052/README.md`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace
open Finset ProbabilityTheory

/-! ### 1. Induced Transition Matrix, Bellman Contraction, and Geometric Mixing -/

section TotalVariation
variable {S : Type*} [Fintype S]

private lemma isStochasticMatrix_pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (n : ℕ) : IsStochasticMatrix (P ^ n) := by
  induction n with
  | zero => simpa using (isStochasticMatrix_one : IsStochasticMatrix (1 : Matrix S S ℝ))
  | succ n ih => rw [pow_succ]; exact ih.mul hP

private lemma isProbDist_pow_row [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (n : ℕ) (s₀ : S) : IsProbDist ((P ^ n) s₀) :=
  ⟨(isStochasticMatrix_pow hP n).1 s₀, (isStochasticMatrix_pow hP n).2 s₀⟩

/-- Bridge between half of `MeasureTheory.tvDist` on induced probability measures and
$\frac{1}{2} \sum_{s \in S} |p(s) - q(s)|$. -/
theorem half_tvDist_toMeasure_eq [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist hp.toPMF.toMeasure hq.toPMF.toMeasure =
      (1 / 2 : ℝ) * ∑ s : S, |p s - q s| := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton s),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton s),
    hp.toReal_toPMF_apply s, hq.toReal_toPMF_apply s]

/-- Half of the $\ell^1$ distance between two finite probability distributions is at most $1$. -/
theorem tvDist_half_le_one {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (1 / 2 : ℝ) * ∑ s : S, |p s - q s| ≤ 1 := by
  have hsum : ∑ s : S, |p s - q s| ≤ 2 := by
    calc ∑ s : S, |p s - q s|
        ≤ ∑ s : S, (|p s| + |q s|) := sum_le_sum fun s _ ↦ abs_sub _ _
      _ = ∑ s : S, (p s + q s) := by
          refine sum_congr rfl fun s _ ↦ ?_
          rw [abs_of_nonneg (hp.nonneg s), abs_of_nonneg (hq.nonneg s)]
      _ = ∑ s : S, p s + ∑ s : S, q s := sum_add_distrib
      _ = 2 := by rw [hp.sum_eq_one, hq.sum_eq_one]; norm_num
  linarith

private lemma half_sum_abs_vecMul_sub_le_spanSeminorm [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (B : ℝ)
    (hB : ∀ u : S → ℝ, Matrix.spanSeminorm u ≤ 1 → Matrix.spanSeminorm (Q *ᵥ u) ≤ B) :
    (1 / 2 : ℝ) * ∑ s : S, |(p ᵥ* Q) s - (q ᵥ* Q) s| ≤
      B * ((1 / 2 : ℝ) * ∑ s : S, |p s - q s|) := by
  classical
  let d' : S → ℝ := fun s ↦ (p ᵥ* Q) s - (q ᵥ* Q) s
  have hsum_vecMul : ∀ r : S → ℝ, ∑ s : S, (r ᵥ* Q) s = ∑ i : S, r i := fun r ↦ by
    calc ∑ s : S, (r ᵥ* Q) s
        = ∑ s : S, ∑ i : S, r i * Q i s := rfl
      _ = ∑ i : S, ∑ s : S, r i * Q i s := sum_comm
      _ = ∑ i : S, r i * ∑ s : S, Q i s := sum_congr rfl fun i _ ↦ (mul_sum ..).symm
      _ = ∑ i : S, r i := sum_congr rfl fun i _ ↦ by rw [hQ.2 i, mul_one]
  have hd'_sum : ∑ s : S, d' s = 0 := by
    simp only [d', sum_sub_distrib, hsum_vecMul, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  let u : S → ℝ := fun s ↦ if 0 ≤ d' s then 1 else 0
  have hu_span : Matrix.spanSeminorm u ≤ 1 := by
    rw [Matrix.spanSeminorm_le_iff]
    intro x y
    dsimp [u]
    split_ifs <;> norm_num
  have hhalf_eq : (1 / 2 : ℝ) * ∑ s : S, |d' s| = ∑ s : S, d' s * u s := by
    have hpt : ∀ s : S, |d' s| = 2 * (d' s * u s) - d' s := by
      intro s
      dsimp [u]
      split_ifs with hs
      · rw [abs_of_nonneg hs]; ring
      · rw [abs_of_neg (lt_of_not_ge hs)]; ring
    calc (1 / 2 : ℝ) * ∑ s : S, |d' s|
        = (1 / 2 : ℝ) * ∑ s : S, (2 * (d' s * u s) - d' s) := by simp_rw [hpt]
      _ = (1 / 2 : ℝ) * (2 * ∑ s : S, d' s * u s - ∑ s : S, d' s) := by
          rw [sum_sub_distrib, ← mul_sum]
      _ = ∑ s : S, d' s * u s := by rw [hd'_sum]; ring
  let v : S → ℝ := Q *ᵥ u
  have hdual : ∑ s : S, d' s * u s = ∑ i : S, (p i - q i) * v i := by
    calc ∑ s : S, d' s * u s
        = ∑ s : S, (p ᵥ* Q) s * u s - ∑ s : S, (q ᵥ* Q) s * u s := by
          simp only [d', sub_mul, sum_sub_distrib]
      _ = ((p ᵥ* Q) ⬝ᵥ u) - ((q ᵥ* Q) ⬝ᵥ u) := rfl
      _ = (p ⬝ᵥ v) - (q ⬝ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      _ = ∑ i : S, (p i - q i) * v i := by
          simp only [dotProduct, ← sum_sub_distrib, sub_mul]
  let M : ℝ := univ.sup' univ_nonempty v
  let m : ℝ := univ.inf' univ_nonempty v
  let c : ℝ := (M + m) / 2
  have hshift : ∑ i : S, (p i - q i) * v i = ∑ i : S, (p i - q i) * (v i - c) := by
    have hzero : ∑ i : S, (p i - q i) * c = 0 := by
      rw [← sum_mul, sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self, zero_mul]
    rw [← sub_zero (∑ i : S, (p i - q i) * v i), ← hzero, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ by ring
  have hv_bd : ∀ i : S, |v i - c| ≤ (1 / 2 : ℝ) * Matrix.spanSeminorm v := by
    intro i
    have hle : v i ≤ M := le_sup' v (mem_univ i)
    have hge : m ≤ v i := inf'_le v (mem_univ i)
    have hsp : Matrix.spanSeminorm v = M - m := Matrix.spanSeminorm_def v
    rw [hsp]
    exact abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hspan_v : Matrix.spanSeminorm v ≤ B := hB u hu_span
  have htv_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : S, |p i - q i| :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc (1 / 2 : ℝ) * ∑ s : S, |(p ᵥ* Q) s - (q ᵥ* Q) s|
      = ∑ i : S, (p i - q i) * (v i - c) := by rw [← hshift, ← hdual, ← hhalf_eq]
    _ ≤ |∑ i : S, (p i - q i) * (v i - c)| := le_abs_self _
    _ ≤ ∑ i : S, |(p i - q i) * (v i - c)| := abs_sum_le_sum_abs _ _
    _ = ∑ i : S, |p i - q i| * |v i - c| := by simp_rw [abs_mul]
    _ ≤ ∑ i : S, |p i - q i| * ((1 / 2 : ℝ) * Matrix.spanSeminorm v) := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv_bd i) (abs_nonneg _)
    _ = Matrix.spanSeminorm v * ((1 / 2 : ℝ) * ∑ i : S, |p i - q i|) := by
        rw [← sum_mul]; ring
    _ ≤ B * ((1 / 2 : ℝ) * ∑ i : S, |p i - q i|) :=
        mul_le_mul_of_nonneg_right hspan_v htv_nn

/-- One-step total-variation contraction under a row-stochastic matrix in terms of
`Matrix.dobrushinCoeff`. -/
theorem tvDist_half_vecMul_le_dobrushinCoeff_mul [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (1 / 2 : ℝ) * ∑ s : S, |(p ᵥ* P) s - (q ᵥ* P) s| ≤
      P.dobrushinCoeff * ((1 / 2 : ℝ) * ∑ s : S, |p s - q s|) := by
  classical
  have hP_row : P ∈ Matrix.rowStochastic ℝ S := (isStochasticMatrix_iff_mem_rowStochastic P).mp hP
  refine half_sum_abs_vecMul_sub_le_spanSeminorm hP hp hq P.dobrushinCoeff fun u hu ↦ ?_
  exact ((Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hP_row u).trans
    (mul_le_mul_of_nonneg_left hu (Matrix.dobrushinCoeff_nonneg hP_row))).trans_eq (mul_one _)

end TotalVariation

section MDPProperties
variable {S A : Type*} [Fintype S] [Fintype A]

/-- The policy-induced transition matrix $P^\mu$ is row-stochastic. -/
theorem isStochasticMatrix_inducedMatrix {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) :
    IsStochasticMatrix (inducedMatrix mdp μ) := by
  rw [isValidMDP_def] at hmdp
  rw [isValidPolicy_def] at hμ
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · simp only [inducedMatrix_apply]
    exact sum_nonneg fun a _ ↦ mul_nonneg (hμ.1 s a) (hmdp.2.2.1 s a s')
  · simp only [inducedMatrix_apply]
    calc ∑ s' : S, ∑ a : A, μ s a * mdp.trans s a s'
        = ∑ a : A, ∑ s' : S, μ s a * mdp.trans s a s' := sum_comm
      _ = ∑ a : A, μ s a * ∑ s' : S, mdp.trans s a s' :=
          sum_congr rfl fun a _ ↦ (mul_sum ..).symm
      _ = ∑ a : A, μ s a := sum_congr rfl fun a _ ↦ by rw [hmdp.2.2.2 s a, mul_one]
      _ = 1 := hμ.2 s

/-- On a finite state space, the Bellman operator $T^\mu$ is a $\gamma$-contraction in
the supremum norm on $S \to \mathbb{R}$. -/
theorem contractingWith_bellmanOp {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) :
    ContractingWith ⟨mdp.gamma, (isValidMDP_def mdp ▸ hmdp).1.le⟩ (bellmanOp mdp μ) := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isValidMDP_def] at hmdp
  refine ⟨hmdp.2.1, LipschitzWith.of_dist_le_mul fun V V' ↦ ?_⟩
  change dist (bellmanOp mdp μ V) (bellmanOp mdp μ V') ≤ mdp.gamma * dist V V'
  rw [dist_pi_le_iff (mul_nonneg hmdp.1.le dist_nonneg)]
  intro s
  rw [Real.dist_eq, bellmanOp_apply, bellmanOp_apply, ← sum_sub_distrib]
  have hterm : ∀ s' : S,
      inducedMatrix mdp μ s s' * (inducedReward mdp μ s s' + mdp.gamma * V s') -
        inducedMatrix mdp μ s s' * (inducedReward mdp μ s s' + mdp.gamma * V' s') =
      inducedMatrix mdp μ s s' * (mdp.gamma * (V s' - V' s')) := fun s' ↦ by ring
  simp_rw [hterm]
  calc |∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * (V s' - V' s'))|
      ≤ ∑ s' : S, |inducedMatrix mdp μ s s' * (mdp.gamma * (V s' - V' s'))| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * |V s' - V' s'|) := by
        refine sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP.1 s s'), abs_mul, abs_of_pos hmdp.1]
    _ ≤ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * dist V V') := by
        refine sum_le_sum fun s' _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hP.1 s s')
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist V V' s') hmdp.1.le
    _ = mdp.gamma * dist V V' := by
        rw [← sum_mul, hP.2 s, one_mul]

/-- Existence and uniqueness of the policy value function $V^\mu$ as the fixed point of $T^\mu$. -/
theorem existsUnique_bellmanOp_fixedPoint {mdp : DiscountedMDP S A}
    (hmdp : IsValidMDP mdp) {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) :
    ∃! V : S → ℝ, bellmanOp mdp μ V = V := by
  have hc := contractingWith_bellmanOp hmdp hμ
  exact ⟨ContractingWith.fixedPoint (bellmanOp mdp μ) hc,
    ContractingWith.fixedPoint_isFixedPt hc,
    fun V hV ↦ ContractingWith.fixedPoint_unique hc hV⟩

/-- The policy value function $V^\mu$ satisfies the Bellman fixed-point equation
$T^\mu V^\mu = V^\mu$ (`arxiv.tex:325-331`). -/
theorem bellmanOp_policyValue_eq [DecidableEq S] {mdp : DiscountedMDP S A}
    (hmdp : IsValidMDP mdp) {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) :
    bellmanOp mdp μ (policyValue mdp μ) = policyValue mdp μ := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isValidMDP_def] at hmdp
  set P := inducedMatrix mdp μ
  set rBar := expectedStepReward mdp μ
  let B : ℝ := ∑ y : S, |rBar y|
  have hpow_bd : ∀ (t : ℕ) (s : S), |((P ^ t) *ᵥ rBar) s| ≤ B := by
    intro t s
    have hPt := isStochasticMatrix_pow hP t
    calc |((P ^ t) *ᵥ rBar) s|
        = |∑ s' : S, (P ^ t) s s' * rBar s'| := rfl
      _ ≤ ∑ s' : S, |(P ^ t) s s' * rBar s'| := abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, (P ^ t) s s' * |rBar s'| := by
          refine sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hPt.1 s s')]
      _ ≤ ∑ s' : S, (P ^ t) s s' * B := by
          refine sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (hPt.1 s s')
          exact single_le_sum (fun y _ ↦ abs_nonneg (rBar y)) (mem_univ s')
      _ = B := by rw [← sum_mul, hPt.2 s, one_mul]
  have hsumm : ∀ s : S, Summable fun t : ℕ ↦ mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s := by
    intro s
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hmdp.1.le hmdp.2.1).mul_right B) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hmdp.1]
    exact mul_le_mul_of_nonneg_left (hpow_bd t s) (pow_nonneg hmdp.1.le t)
  ext s
  rw [bellmanOp_apply, policyValue_def]
  have hsplit :
      ∑ s' : S, P s s' * (inducedReward mdp μ s s' + mdp.gamma * policyValue mdp μ s') =
        rBar s + mdp.gamma * ∑ s' : S, P s s' * policyValue mdp μ s' := by
    simp only [mul_add, sum_add_distrib, rBar, expectedStepReward_apply]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun s' _ ↦ by ring
  rw [hsplit]
  have htail :
      mdp.gamma * ∑ s' : S, P s s' * policyValue mdp μ s' =
        ∑' t : ℕ, mdp.gamma ^ (t + 1) * ((P ^ (t + 1)) *ᵥ rBar) s := by
    have hmul : ∀ s' : S,
        P s s' * policyValue mdp μ s' =
          ∑' t : ℕ, P s s' * (mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s') := by
      intro s'
      rw [policyValue_def]
      exact ((hsumm s').tsum_mul_left (P s s')).symm
    simp_rw [hmul]
    have hfin : (∑ s' : S, ∑' t : ℕ, P s s' * (mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s')) =
        ∑' t : ℕ, ∑ s' : S, P s s' * (mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s') :=
      (Summable.tsum_finsetSum fun s' _ ↦ (hsumm s').mul_left (P s s')).symm
    rw [hfin]
    have hsum_t :
        Summable fun t : ℕ ↦ ∑ s' : S, P s s' * (mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s') :=
      summable_sum fun s' _ ↦ (hsumm s').mul_left (P s s')
    rw [← hsum_t.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    calc mdp.gamma * ∑ s' : S, P s s' * (mdp.gamma ^ t * ((P ^ t) *ᵥ rBar) s')
        = (mdp.gamma * mdp.gamma ^ t) * ∑ s' : S, P s s' * ((P ^ t) *ᵥ rBar) s' := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun s' _ ↦ by ring
      _ = mdp.gamma ^ (t + 1) * ((P *ᵥ ((P ^ t) *ᵥ rBar)) s) := by
          rw [← pow_succ']; rfl
      _ = mdp.gamma ^ (t + 1) * (((P ^ (t + 1)) *ᵥ rBar) s) := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [htail]
  have hzero : rBar s = mdp.gamma ^ 0 * ((P ^ 0) *ᵥ rBar) s := by
    simp [pow_zero, Matrix.one_mulVec]
  conv_lhs => arg 1; rw [hzero]
  exact ((hsumm s).tsum_eq_zero_add).symm

/-- Geometric total-variation mixing for an ergodic policy-induced Markov chain
(`arxiv.tex`). -/
theorem exists_ergodic_geometric_mixing [DecidableEq S] [Nonempty S]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp) {μ : StationaryPolicy S A}
    (hμ : IsValidPolicy μ) (herg : IsErgodicChain (inducedMatrix mdp μ)) :
    ∃ (π : S → ℝ), IsProbDist π ∧ IsStationaryMeasure (inducedMatrix mdp μ) π ∧
      (∀ s : S, 0 < π s) ∧
      (∀ π' : S → ℝ, IsProbDist π' → IsStationaryMeasure (inducedMatrix mdp μ) π' → π' = π) ∧
      ∃ C : ℝ, (1 < C ∧ C ≤ 2) ∧ ∃ α : ℝ, (1 / 2 ≤ α ∧ α < 1) ∧
        ∀ (s₀ : S) (t : ℕ),
          (1 / 2 : ℝ) * ∑ s : S, |((inducedMatrix mdp μ ^ t) s₀ s) - π s| ≤ C * α ^ t := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isErgodicChain_def] at herg
  set P := inducedMatrix mdp μ
  have hP_irr : P.IsIrreducible := herg.1
  have hP1 : P *ᵥ (1 : S → ℝ) = (1 : ℝ) • (1 : S → ℝ) := by
    ext s; simp [Matrix.mulVec, dotProduct, hP.2 s]
  obtain ⟨r, u, v, _, hu_pos, hv_pos, hPu, hvP, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hP_irr
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have h1_ne : (1 : S → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h x₀)
  have hr1 : (1 : ℝ) = r :=
    hP_irr.eq_of_mulVec_eq_smul_of_nonneg hu_pos hPu (fun _ ↦ zero_le_one) h1_ne hP1
  rw [← hr1, one_smul] at hvP
  let sv : ℝ := ∑ s : S, v s
  have hsv_pos : 0 < sv := sum_pos (fun s _ ↦ hv_pos s) univ_nonempty
  let π : S → ℝ := sv⁻¹ • v
  have hπ_pos : ∀ s : S, 0 < π s := fun s ↦ mul_pos (inv_pos.mpr hsv_pos) (hv_pos s)
  have hπ_prob : IsProbDist π := by
    refine ⟨fun s ↦ (hπ_pos s).le, ?_⟩
    simp only [π, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hsv_pos.ne'
  have hπ_stat : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]
    dsimp [π]
    rw [Matrix.smul_vecMul, hvP]
  have hπ_uniq : ∀ π' : S → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π := by
    intro π' hπ'_prob hπ'_stat
    have hPT_π : Pᵀ *ᵥ π = (1 : ℝ) • π := by
      rw [Matrix.mulVec_transpose, one_smul]
      exact (isStationaryMeasure_iff P π).mp hπ_stat
    have hPT_π' : Pᵀ *ᵥ π' = (1 : ℝ) • π' := by
      rw [Matrix.mulVec_transpose, one_smul]
      exact (isStationaryMeasure_iff P π').mp hπ'_stat
    obtain ⟨c, hc⟩ := hP_irr.transpose.exists_eq_smul_of_mulVec_eq_smul hπ_pos hPT_π hPT_π'
    have hc1 : c = 1 := by
      have hs : ∑ s : S, π' s = c * ∑ s : S, π s := by
        simp only [hc, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [hπ'_prob.sum_eq_one, hπ_prob.sum_eq_one, mul_one] at hs
      exact hs.symm
    rw [hc, hc1, one_smul]
  choose a ha1 ha_pos using fun i : S ↦ hP_irr.hasAccess i x₀
  choose b hb1 hb_pos using fun j : S ↦ hP_irr.hasAccess x₀ j
  obtain ⟨N, hN⟩ := herg.2 x₀
  let Amax : ℕ := univ.sup a
  let Bmax : ℕ := univ.sup b
  let M : ℕ := Amax + N + Bmax + 1
  have hM_pos : 0 < M := by omega
  have hPM_pos : ∀ i j : S, 0 < (P ^ M) i j := by
    intro i j
    have hai : a i ≤ Amax := le_sup (f := a) (mem_univ i)
    have hbj : b j ≤ Bmax := le_sup (f := b) (mem_univ j)
    let k : ℕ := (Amax - a i) + N + (Bmax - b j) + 1
    have hkN : N ≤ k := by omega
    have hsum_exp : a i + k + b j = M := by omega
    rw [← hsum_exp]
    exact Matrix.pow_apply_add_pos_of_pos hP.1
      (Matrix.pow_apply_add_pos_of_pos hP.1 (ha_pos i) (hN k hkN)) (hb_pos j)
  let Q : Matrix S S ℝ := P ^ M
  have hQ_stoch : IsStochasticMatrix Q := isStochasticMatrix_pow hP M
  have hQ_row : Q ∈ Matrix.rowStochastic ℝ S :=
    (isStochasticMatrix_iff_mem_rowStochastic Q).mp hQ_stoch
  let θ : ℝ := Q.dobrushinCoeff
  have hθ_nn : 0 ≤ θ := Matrix.dobrushinCoeff_nonneg hQ_row
  have hθ_lt : θ < 1 := by
    have hmin_pos :
        0 < univ.inf' univ_nonempty
          (fun xy : S × S ↦ ∑ z : S, min (Q xy.1 z) (Q xy.2 z)) := by
      rw [lt_inf'_iff]
      intro xy _
      exact sum_pos (fun z _ ↦ lt_min (hPM_pos xy.1 z) (hPM_pos xy.2 z)) univ_nonempty
    dsimp [θ]
    rw [Matrix.dobrushinCoeff_def]
    linarith
  have hπ_stat_Q : ∀ q : ℕ, π ᵥ* (Q ^ q) = π := by
    have hstat_P : ∀ k : ℕ, π ᵥ* (P ^ k) = π := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih,
        (isStationaryMeasure_iff P π).mp hπ_stat]
    intro q
    dsimp [Q]
    rw [← pow_mul]
    exact hstat_P (M * q)
  have hmix_theta : ∀ (s₀ : S) (t : ℕ),
      (1 / 2 : ℝ) * ∑ s : S, |((P ^ t) s₀ s) - π s| ≤ θ ^ (t / M) := by
    intro s₀ t
    let r : ℕ := t % M
    let q : ℕ := t / M
    have ht_eq : r + M * q = t := Nat.mod_add_div t M
    have hrow_eq : ((P ^ r) s₀) ᵥ* (Q ^ q) = (P ^ t) s₀ := by
      ext j
      dsimp [Q]
      rw [← pow_mul, ← ht_eq, pow_add, Matrix.mul_apply]
      rfl
    have hstep := half_sum_abs_vecMul_sub_le_spanSeminorm (isStochasticMatrix_pow hQ_stoch q)
      (isProbDist_pow_row hP r s₀) hπ_prob (θ ^ q) fun u hu ↦
        ((Matrix.spanSeminorm_pow_mulVec_le hQ_row q u).trans
          (mul_le_mul_of_nonneg_left hu (pow_nonneg hθ_nn q))).trans_eq (mul_one _)
    rw [hrow_eq, hπ_stat_Q q] at hstep
    exact hstep.trans (mul_le_of_le_one_right (pow_nonneg hθ_nn q)
      (tvDist_half_le_one (isProbDist_pow_row hP r s₀) hπ_prob))
  let C : ℝ := 2
  let α : ℝ := max ((1 / 2 : ℝ) ^ (1 / (M : ℝ))) (θ ^ (1 / (M : ℝ)))
  have hM_real_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hinvM_pos : 0 < 1 / (M : ℝ) := one_div_pos.mpr (by linarith)
  have hinvM_le : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM_real_ge (by linarith)
  have hhalf_le_rpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (M : ℝ)) := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (1 / (M : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hinvM_le
  have hhalf_rpow_lt : (1 / 2 : ℝ) ^ (1 / (M : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hinvM_pos
  have hθ_rpow_lt : θ ^ (1 / (M : ℝ)) < 1 :=
    Real.rpow_lt_one hθ_nn hθ_lt hinvM_pos
  have hα_ge : 1 / 2 ≤ α := hhalf_le_rpow.trans (le_max_left _ _)
  have hα_lt : α < 1 := max_lt hhalf_rpow_lt hθ_rpow_lt
  have hα_nn : 0 ≤ α := by linarith
  have hhalf_le_αM : (1 / 2 : ℝ) ≤ α ^ M := by
    have hrpow : ((1 / 2 : ℝ) ^ (1 / (M : ℝ))) ^ M = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith),
        Real.rpow_one]
    rw [← hrpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _) M
  have hθ_le_αM : θ ≤ α ^ M := by
    have hrpow : (θ ^ (1 / (M : ℝ))) ^ M = θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_nn, one_div_mul_cancel (by linarith),
        Real.rpow_one]
    rw [← hrpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hθ_nn _) (le_max_right _ _) M
  refine ⟨π, hπ_prob, hπ_stat, hπ_pos, hπ_uniq, C, ⟨by norm_num, by norm_num⟩,
    α, ⟨hα_ge, hα_lt⟩, fun s₀ t ↦ ?_⟩
  have hexp_le : t ≤ M + M * (t / M) := by
    have hmod : t % M < M := Nat.mod_lt t hM_pos
    have hdiv := Nat.div_add_mod t M
    omega
  calc (1 / 2 : ℝ) * ∑ s : S, |((P ^ t) s₀ s) - π s|
      ≤ θ ^ (t / M) := hmix_theta s₀ t
    _ ≤ (α ^ M) ^ (t / M) := pow_le_pow_left₀ hθ_nn hθ_le_αM (t / M)
    _ = 2 * (1 / 2 : ℝ) * α ^ (M * (t / M)) := by rw [← pow_mul]; ring
    _ ≤ 2 * α ^ M * α ^ (M * (t / M)) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα_nn _)
        linarith
    _ = C * α ^ (M + M * (t / M)) := by dsimp [C]; rw [mul_assoc, ← pow_add]
    _ ≤ C * α ^ t := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact pow_le_pow_of_le_one hα_nn hα_lt.le hexp_le

end MDPProperties

/-! ### 2. Weighted Norms, Projected Bellman Equation, and Gradient Splitting -/

section LinearTDProperties
variable {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}

lemma dNormSq_nonneg {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s) (V : S → ℝ) :
    0 ≤ dNormSq π V := by
  rw [dNormSq_apply]
  exact sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (sq_nonneg _)

lemma dirichletNormSq_nonneg {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s) {P : Matrix S S ℝ}
    (hP : ∀ s s' : S, 0 ≤ P s s') (V : S → ℝ) :
    0 ≤ dirichletNormSq π P V := by
  rw [dirichletNormSq_apply]
  refine mul_nonneg (by norm_num) (sum_nonneg fun s _ ↦ sum_nonneg fun s' _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (hπ s) (hP s s')) (sq_nonneg _)

/-- Nonnegativity of the Liu--Olshevsky potential $f(\theta) \ge 0$. -/
theorem tdPotential_nonneg {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tdPotential mdp μ π ϕ θStar θ := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isValidMDP_def] at hmdp
  rw [tdPotential_apply]
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (by linarith [hmdp.2.1]) (dNormSq_nonneg hπ _)
  · exact mul_nonneg hmdp.1.le (dirichletNormSq_nonneg hπ hP.1 _)

lemma tdPotential_self (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    tdPotential mdp μ π ϕ θStar θStar = 0 := by
  simp [tdPotential_apply, dNormSq_apply, dirichletNormSq_apply]

/-- Convexity of the potential function $f(\theta)$. -/
theorem tdPotential_convex {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ) {π : S → ℝ} (hπ : ∀ s : S, 0 ≤ π s)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (tdPotential mdp μ π ϕ θStar) := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isValidMDP_def] at hmdp
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : ∀ s : S,
      linearValue ϕ (a • θ₁ + b • θ₂) s - linearValue ϕ θStar s =
        a * (linearValue ϕ θ₁ s - linearValue ϕ θStar s) +
          b * (linearValue ϕ θ₂ s - linearValue ϕ θStar s) := by
    intro s
    simp only [linearValue_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    calc a * inner ℝ θ₁ (ϕ s) + b * inner ℝ θ₂ (ϕ s) - inner ℝ θStar (ϕ s)
        = a * inner ℝ θ₁ (ϕ s) + b * inner ℝ θ₂ (ϕ s) - (a + b) * inner ℝ θStar (ϕ s) := by
          rw [hab, one_mul]
      _ = a * (inner ℝ θ₁ (ϕ s) - inner ℝ θStar (ϕ s)) +
            b * (inner ℝ θ₂ (ϕ s) - inner ℝ θStar (ϕ s)) := by ring
  have hsq : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    intro x y
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
        (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) + a * b * (x - y) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith
  have hd : dNormSq π (fun s ↦ linearValue ϕ (a • θ₁ + b • θ₂) s - linearValue ϕ θStar s) ≤
      a * dNormSq π (fun s ↦ linearValue ϕ θ₁ s - linearValue ϕ θStar s) +
        b * dNormSq π (fun s ↦ linearValue ϕ θ₂ s - linearValue ϕ θStar s) := by
    simp only [dNormSq_apply, hlin, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    calc π s * (a * (linearValue ϕ θ₁ s - linearValue ϕ θStar s) +
            b * (linearValue ϕ θ₂ s - linearValue ϕ θStar s)) ^ 2
        ≤ π s * (a * (linearValue ϕ θ₁ s - linearValue ϕ θStar s) ^ 2 +
            b * (linearValue ϕ θ₂ s - linearValue ϕ θStar s) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq _ _) (hπ s)
      _ = a * (π s * (linearValue ϕ θ₁ s - linearValue ϕ θStar s) ^ 2) +
            b * (π s * (linearValue ϕ θ₂ s - linearValue ϕ θStar s) ^ 2) := by ring
  have hdir : dirichletNormSq π (inducedMatrix mdp μ)
        (fun s ↦ linearValue ϕ (a • θ₁ + b • θ₂) s - linearValue ϕ θStar s) ≤
      a * dirichletNormSq π (inducedMatrix mdp μ)
          (fun s ↦ linearValue ϕ θ₁ s - linearValue ϕ θStar s) +
        b * dirichletNormSq π (inducedMatrix mdp μ)
          (fun s ↦ linearValue ϕ θ₂ s - linearValue ϕ θStar s) := by
    simp only [dirichletNormSq_apply, hlin, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦ ?_
    have hdiff : (a * (linearValue ϕ θ₁ s' - linearValue ϕ θStar s') +
          b * (linearValue ϕ θ₂ s' - linearValue ϕ θStar s')) -
        (a * (linearValue ϕ θ₁ s - linearValue ϕ θStar s) +
          b * (linearValue ϕ θ₂ s - linearValue ϕ θStar s)) =
        a * ((linearValue ϕ θ₁ s' - linearValue ϕ θStar s') -
              (linearValue ϕ θ₁ s - linearValue ϕ θStar s)) +
          b * ((linearValue ϕ θ₂ s' - linearValue ϕ θStar s') -
                (linearValue ϕ θ₂ s - linearValue ϕ θStar s)) := by ring
    rw [hdiff]
    calc 1 / 2 * (π s * inducedMatrix mdp μ s s' * _ ^ 2)
        ≤ 1 / 2 * (π s * inducedMatrix mdp μ s s' * (a * _ ^ 2 + b * _ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsq _ _) (mul_nonneg (hπ s) (hP.1 s s')))
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = a * (1 / 2 * (π s * inducedMatrix mdp μ s s' * _ ^ 2)) +
            b * (1 / 2 * (π s * inducedMatrix mdp μ s s' * _ ^ 2)) := by ring
  simp only [tdPotential_apply, smul_eq_mul]
  have h1 : 0 ≤ 1 - mdp.gamma := by linarith [hmdp.2.1]
  have h2 : 0 ≤ mdp.gamma := hmdp.1.le
  nlinarith

/-- Inner-product identity relating $\bar{g}(\theta)$ to the Bellman residual in
$\langle\cdot,\cdot\rangle_D$. -/
theorem inner_stationarySemiGrad_eq_dInner {mdp : DiscountedMDP S A}
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin d))
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    inner ℝ θ (stationarySemiGrad mdp μ π ϕ θ') =
      dInner π (linearValue ϕ θ)
        (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s - linearValue ϕ θ' s) := by
  simp only [stationarySemiGrad_apply, tdSemiGrad_apply, inner_sum, inner_smul_right,
    linearValue_apply, dInner_apply, bellmanOp_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ s' : S,
      π s * inducedMatrix mdp μ s s' *
        ((inducedReward mdp μ s s' + mdp.gamma * inner ℝ θ' (ϕ s') - inner ℝ θ' (ϕ s)) *
          inner ℝ θ (ϕ s)) =
      π s * (inner ℝ θ (ϕ s) *
        (inducedMatrix mdp μ s s' *
          (inducedReward mdp μ s s' + mdp.gamma * inner ℝ θ' (ϕ s')))) -
      π s * (inner ℝ θ (ϕ s) * (inducedMatrix mdp μ s s' * inner ℝ θ' (ϕ s))) := fun s' ↦ by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [hP.2 s, one_mul]
  ring

/-- Equivalence between the projected Bellman fixed-point condition and $\bar{g}(\theta^*) = 0$. -/
theorem isProjectedBellmanFixedPoint_iff_stationarySemiGrad_eq_zero
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) :
    IsProjectedBellmanFixedPoint mdp μ π ϕ θStar ↔
      stationarySemiGrad mdp μ π ϕ θStar = 0 := by
  rw [isProjectedBellmanFixedPoint_def]
  constructor
  · intro h
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    rw [inner_stationarySemiGrad_eq_dInner hP]
    exact h (stationarySemiGrad mdp μ π ϕ θStar)
  · intro h θ
    rw [← inner_stationarySemiGrad_eq_dInner hP, h, inner_zero_right]

/-- Existence and uniqueness of the projected Bellman fixed point $\theta^*$ under ergodicity
and independent features (`arxiv.tex`). -/
theorem existsUnique_projectedBellmanFixedPoint
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hμ : IsValidPolicy μ)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (hπ_pos : ∀ s : S, 0 < π s)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ} (hϕ : HasIndependentFeatures ϕ ϕInf) :
    ∃! θStar : EuclideanSpace ℝ (Fin d), IsProjectedBellmanFixedPoint mdp μ π ϕ θStar := by
  have hP := isStochasticMatrix_inducedMatrix hmdp hμ
  rw [isValidMDP_def] at hmdp
  rw [hasIndependentFeatures_def] at hϕ
  let G : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun w ↦ ∑ s : S, (π s * w s) • ϕ s
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, mul_add, add_smul, sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [smul_smul]; ring_nf }
  have hG_inner : ∀ (θ : EuclideanSpace ℝ (Fin d)) (w : S → ℝ),
      inner ℝ θ (G w) = dInner π (linearValue ϕ θ) w := by
    intro θ w
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
      dInner_apply, linearValue_apply]
    refine sum_congr rfl fun s _ ↦ by ring
  let Vlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (S → ℝ) :=
    { toFun := linearValue ϕ
      map_add' := fun θ₁ θ₂ ↦ by
        ext s; simp [linearValue_apply, inner_add_left]
      map_smul' := fun c θ ↦ by
        ext s; simp [linearValue_apply, inner_smul_left] }
  have hVlin_inj : Function.Injective Vlin := by
    intro θ₁ θ₂ h
    have hmul : (featureMatrix ϕ).mulVec (fun i ↦ θ₁ i) =
        (featureMatrix ϕ).mulVec (fun i ↦ θ₂ i) := by
      ext s
      have hs := congrFun h s
      simp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk, linearValue_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hs
      simpa [Matrix.mulVec, dotProduct, featureMatrix_apply, mul_comm] using hs
    have heq := hϕ.2.1 hmul
    ext i
    exact congrFun heq i
  let Aop : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := G.comp Vlin
  have hA_inj : Function.Injective Aop := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro θ hθ
    have h0 : inner ℝ θ (Aop θ) = 0 := by
      rw [LinearMap.mem_ker] at hθ
      rw [hθ, inner_zero_right]
    rw [LinearMap.comp_apply, hG_inner] at h0
    have hsum : ∑ s : S, π s * (linearValue ϕ θ s) ^ 2 = 0 := by
      simpa [dInner_apply, Vlin, LinearMap.coe_mk, AddHom.coe_mk, sq] using h0
    have hall : ∀ s : S, linearValue ϕ θ s = 0 := by
      intro s
      have hterm := (sum_eq_zero_iff_of_nonneg fun s' _ ↦
        mul_nonneg (hπ_pos s').le (sq_nonneg _)).mp hsum s (mem_univ s)
      rcases mul_eq_zero.mp hterm with hπ0 | hv0
      · exact False.elim ((hπ_pos s).ne' hπ0)
      · exact sq_eq_zero_iff.mp hv0
    have hV0 : Vlin θ = Vlin 0 := by
      ext s
      simp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hall s, linearValue_apply, inner_zero_left]
    exact hVlin_inj hV0
  let Aequiv := LinearEquiv.ofInjectiveEndo Aop hA_inj
  let rBar : S → ℝ := fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * inducedReward mdp μ s s'
  let Bop : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun θ ↦ Aequiv.symm (G (fun s ↦
        ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')))
      map_add' := fun θ₁ θ₂ ↦ by
        rw [← map_add, ← map_add]
        congr 2; ext s
        simp only [Pi.add_apply, linearValue_apply, inner_add_left, mul_add, sum_add_distrib]
      map_smul' := fun c θ ↦ by
        rw [RingHom.id_apply, ← map_smul, ← map_smul]
        congr 2; ext s
        simp only [Pi.smul_apply, smul_eq_mul, linearValue_apply, inner_smul_left,
          RCLike.conj_to_real, mul_sum]
        refine sum_congr rfl fun s' _ ↦ by ring }
  have hB_spec : ∀ (θ θ' : EuclideanSpace ℝ (Fin d)),
      dInner π (linearValue ϕ θ) (linearValue ϕ (Bop θ')) =
        dInner π (linearValue ϕ θ)
          (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) := by
    intro θ θ'
    have hA_eq : Aop (Bop θ') =
        G (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) :=
      Aequiv.apply_symm_apply _
    calc dInner π (linearValue ϕ θ) (linearValue ϕ (Bop θ'))
        = inner ℝ θ (Aop (Bop θ')) := (hG_inner θ (Vlin (Bop θ'))).symm
      _ = inner ℝ θ (G (fun s ↦
            ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s'))) := by
          rw [hA_eq]
      _ = dInner π (linearValue ϕ θ)
            (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) :=
          hG_inner θ _
  have hB_one : ∀ θ : EuclideanSpace ℝ (Fin d), Bop θ = θ → θ = 0 := by
    intro θ hfix
    have hnorm : dNormSq π (linearValue ϕ θ) =
        dInner π (linearValue ϕ θ)
          (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')) := by
      have hself : dNormSq π (linearValue ϕ θ) =
          dInner π (linearValue ϕ θ) (linearValue ϕ θ) := by
        simp only [dNormSq_apply, dInner_apply, sq]
      rw [hself]
      conv_lhs => arg 3; rw [← hfix]
      exact hB_spec θ θ
    have hcs : (dInner π (linearValue ϕ θ)
          (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s'))) ^ 2 ≤
        dNormSq π (linearValue ϕ θ) *
          dNormSq π (fun s ↦
            ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')) := by
      simp only [dInner_apply, dNormSq_apply]
      have hrewrite :
          (∑ s : S, π s * (linearValue ϕ θ s *
            ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s'))) ^ 2 =
          (∑ s : S, (Real.sqrt (π s) * linearValue ϕ θ s) *
            (Real.sqrt (π s) *
              ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s'))) ^ 2 := by
        congr 1
        refine sum_congr rfl fun s _ ↦ ?_
        calc π s * (linearValue ϕ θ s * _)
            = (Real.sqrt (π s) * Real.sqrt (π s)) * (linearValue ϕ θ s * _) := by
              rw [Real.mul_self_sqrt (hπ_pos s).le]
          _ = (Real.sqrt (π s) * linearValue ϕ θ s) * (Real.sqrt (π s) * _) := by ring
      rw [hrewrite]
      calc (∑ s : S, (Real.sqrt (π s) * linearValue ϕ θ s) *
              (Real.sqrt (π s) * _)) ^ 2
          ≤ (∑ s : S, (Real.sqrt (π s) * linearValue ϕ θ s) ^ 2) *
              (∑ s : S, (Real.sqrt (π s) * _) ^ 2) :=
            sum_mul_sq_le_sq_mul_sq univ _ _
        _ = (∑ s : S, π s * linearValue ϕ θ s ^ 2) * (∑ s : S, π s * _ ^ 2) := by
            congr 1 <;> refine sum_congr rfl fun s _ ↦ by
              rw [mul_pow, Real.sq_sqrt (hπ_pos s).le]
    have hP_le : dNormSq π (fun s ↦
          ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')) ≤
        mdp.gamma ^ 2 * dNormSq π (linearValue ϕ θ) := by
      simp only [dNormSq_apply, mul_sum]
      calc ∑ s : S, π s *
              (∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')) ^ 2
          ≤ ∑ s : S, π s *
              (∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s') ^ 2) := by
            refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_pos s).le
            have hcs2 : (∑ s' : S, Real.sqrt (inducedMatrix mdp μ s s') *
                (Real.sqrt (inducedMatrix mdp μ s s') *
                  (mdp.gamma * linearValue ϕ θ s'))) ^ 2 ≤
                (∑ s' : S, Real.sqrt (inducedMatrix mdp μ s s') ^ 2) *
                  (∑ s' : S, (Real.sqrt (inducedMatrix mdp μ s s') *
                    (mdp.gamma * linearValue ϕ θ s')) ^ 2) :=
              sum_mul_sq_le_sq_mul_sq univ _ _
            have h1 : (∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')) ^ 2 =
                (∑ s' : S, Real.sqrt (inducedMatrix mdp μ s s') *
                  (Real.sqrt (inducedMatrix mdp μ s s') *
                    (mdp.gamma * linearValue ϕ θ s'))) ^ 2 := by
              congr 1; refine sum_congr rfl fun s' _ ↦ ?_
              calc inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s')
                  = (Real.sqrt (inducedMatrix mdp μ s s') *
                      Real.sqrt (inducedMatrix mdp μ s s')) *
                      (mdp.gamma * linearValue ϕ θ s') := by
                    rw [Real.mul_self_sqrt (hP.1 s s')]
                _ = Real.sqrt (inducedMatrix mdp μ s s') *
                      (Real.sqrt (inducedMatrix mdp μ s s') *
                        (mdp.gamma * linearValue ϕ θ s')) := by ring
            have h2 : ∑ s' : S, Real.sqrt (inducedMatrix mdp μ s s') ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (hP.1 s _)]; exact hP.2 s
            rw [h1]
            refine hcs2.trans ?_
            rw [h2, one_mul]
            refine sum_le_sum fun s' _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt (hP.1 s s')]
        _ = ∑ s : S, mdp.gamma ^ 2 * (π s * linearValue ϕ θ s ^ 2) := by
            calc ∑ s : S, π s *
                    ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ s') ^ 2
                = ∑ s : S, ∑ s' : S,
                    mdp.gamma ^ 2 * (π s * inducedMatrix mdp μ s s' * linearValue ϕ θ s' ^ 2) := by
                  refine sum_congr rfl fun s _ ↦ ?_
                  rw [mul_sum]; refine sum_congr rfl fun s' _ ↦ by ring
              _ = mdp.gamma ^ 2 * ∑ s' : S, (∑ s : S, π s * inducedMatrix mdp μ s s') *
                    linearValue ϕ θ s' ^ 2 := by
                  rw [sum_comm, mul_sum]
                  refine sum_congr rfl fun s' _ ↦ ?_
                  rw [← mul_sum, sum_mul]
              _ = mdp.gamma ^ 2 * ∑ s' : S, π s' * linearValue ϕ θ s' ^ 2 := by
                  congr 1; refine sum_congr rfl fun s' _ ↦ by
                    rw [show ∑ s : S, π s * inducedMatrix mdp μ s s' =
                      (π ᵥ* inducedMatrix mdp μ) s' from rfl,
                      (isStationaryMeasure_iff _ π).mp hπ_stat]
              _ = ∑ s : S, mdp.gamma ^ 2 * (π s * linearValue ϕ θ s ^ 2) := mul_sum _ _ _
    have hnn : 0 ≤ dNormSq π (linearValue ϕ θ) := dNormSq_nonneg (fun s ↦ (hπ_pos s).le) _
    have hgam : mdp.gamma ^ 2 < 1 := by nlinarith [hmdp.1, hmdp.2.1]
    have hsq_le : dNormSq π (linearValue ϕ θ) ^ 2 ≤
        (mdp.gamma ^ 2 * dNormSq π (linearValue ϕ θ)) * dNormSq π (linearValue ϕ θ) := by
      calc dNormSq π (linearValue ϕ θ) ^ 2
          = (dInner π (linearValue ϕ θ) _) ^ 2 := by rw [← hnorm]
        _ ≤ dNormSq π (linearValue ϕ θ) * dNormSq π _ := hcs
        _ ≤ dNormSq π (linearValue ϕ θ) * (mdp.gamma ^ 2 * dNormSq π (linearValue ϕ θ)) :=
            mul_le_mul_of_nonneg_left hP_le hnn
        _ = (mdp.gamma ^ 2 * dNormSq π (linearValue ϕ θ)) * dNormSq π (linearValue ϕ θ) := by ring
    have hd0 : dNormSq π (linearValue ϕ θ) = 0 := by
      by_contra hne
      have hpos : 0 < dNormSq π (linearValue ϕ θ) := lt_of_le_of_ne hnn (Ne.symm hne)
      have hle1 : dNormSq π (linearValue ϕ θ) ≤ mdp.gamma ^ 2 * dNormSq π (linearValue ϕ θ) := by
        nlinarith
      nlinarith
    have hall : ∀ s : S, linearValue ϕ θ s = 0 := by
      rw [dNormSq_apply] at hd0
      intro s
      have hterm := (sum_eq_zero_iff_of_nonneg fun s' _ ↦
        mul_nonneg (hπ_pos s').le (sq_nonneg _)).mp hd0 s (mem_univ s)
      rcases mul_eq_zero.mp hterm with hπ0 | hv0
      · exact False.elim ((hπ_pos s).ne' hπ0)
      · exact sq_eq_zero_iff.mp hv0
    refine hVlin_inj ?_
    ext s
    simp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hall s, linearValue_apply, inner_zero_left]
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.id - Bop
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro θ hθ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hθ
    exact hB_one θ hθ.symm
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  obtain ⟨θStar, hθStar⟩ := hL_surj (Aequiv.symm (G rBar))
  have hiff : ∀ θ' : EuclideanSpace ℝ (Fin d),
      IsProjectedBellmanFixedPoint mdp μ π ϕ θ' ↔ L θ' = Aequiv.symm (G rBar) := by
    intro θ'
    rw [isProjectedBellmanFixedPoint_iff_stationarySemiGrad_eq_zero hP]
    constructor
    · intro hg0
      have hG0 : G (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s - linearValue ϕ θ' s) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), hG_inner, ← inner_stationarySemiGrad_eq_dInner hP,
          hg0, inner_zero_right]
      have h1 : G (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s) = G (linearValue ϕ θ') := by
        have hsum_fn : (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s) =
            (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s - linearValue ϕ θ' s) +
              linearValue ϕ θ' := by ext s; simp
        rw [hsum_fn, map_add, hG0, zero_add]
      have h2 : (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s) =
          rBar + (fun s ↦ ∑ s' : S,
            inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) := by
        ext s
        simp only [Pi.add_apply, rBar, bellmanOp_apply, mul_add, sum_add_distrib]
      rw [h2, map_add] at h1
      have hA_eq : Aop (Bop θ') =
          G (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) :=
        Aequiv.apply_symm_apply _
      have hsplit : Aop θ' = Aop (Bop θ') + G rBar := by
        change G (linearValue ϕ θ') = Aop (Bop θ') + G rBar
        rw [hA_eq, ← h1, add_comm]
      have hA_apply : Aequiv.symm (Aop θ') = θ' := Aequiv.symm_apply_apply θ'
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add]
      calc θ' = Aequiv.symm (Aop θ') := hA_apply.symm
        _ = Aequiv.symm (Aop (Bop θ') + G rBar) := by rw [hsplit]
        _ = Aequiv.symm (Aop (Bop θ')) + Aequiv.symm (G rBar) := map_add _ _ _
        _ = Aequiv.symm (Aequiv (Bop θ')) + Aequiv.symm (G rBar) := rfl
        _ = Bop θ' + Aequiv.symm (G rBar) := by rw [Aequiv.symm_apply_apply]
        _ = Aequiv.symm (G rBar) + Bop θ' := add_comm _ _
    · intro hL
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add] at hL
      have hA_apply : Aequiv θ' = Aequiv (Aequiv.symm (G rBar) + Bop θ') := congrArg Aequiv hL
      change Aop θ' = Aop (Aequiv.symm (G rBar) + Bop θ') at hA_apply
      rw [map_add] at hA_apply
      have h1 : Aop (Bop θ') =
          G (fun s ↦ ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) :=
        Aequiv.apply_symm_apply _
      have h2 : Aop (Aequiv.symm (G rBar)) = G rBar := Aequiv.apply_symm_apply _
      rw [h1, h2, ← map_add] at hA_apply
      have hbell : rBar + (fun s ↦ ∑ s' : S,
            inducedMatrix mdp μ s s' * (mdp.gamma * linearValue ϕ θ' s')) =
          fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s := by
        ext s
        simp only [Pi.add_apply, rBar, bellmanOp_apply, mul_add, sum_add_distrib]
      rw [hbell] at hA_apply
      have hsub : (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s - linearValue ϕ θ' s) =
          (fun s ↦ bellmanOp mdp μ (linearValue ϕ θ') s) - linearValue ϕ θ' := rfl
      have hVeq : G (linearValue ϕ θ') = Aop θ' := rfl
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_stationarySemiGrad_eq_dInner hP, ← hG_inner,
        hsub, map_sub, ← hA_apply, hVeq, sub_self, inner_zero_right]
  refine ⟨θStar, (hiff θStar).mpr hθStar, fun θ' hθ' ↦ ?_⟩
  have hsub : L (θ' - θStar) = L 0 := by
    rw [map_sub, (hiff θ').mp hθ', hθStar, sub_self, map_zero]
  exact sub_eq_zero.mp (hL_inj hsub)

/-- Liu--Olshevsky gradient-splitting identity
(`arxiv.tex`):
$\langle -\bar{g}(\theta), \theta - \theta^* \rangle = f(\theta) - f(\theta^*)$. -/
theorem gradient_splitting {mdp : DiscountedMDP S A}
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (ϕ : S → EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    (θ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (-stationarySemiGrad mdp μ π ϕ θ) (θ - θStar) =
      tdPotential mdp μ π ϕ θStar θ - tdPotential mdp μ π ϕ θStar θStar := by
  rw [tdPotential_self, sub_zero]
  have hg0 : stationarySemiGrad mdp μ π ϕ θStar = 0 :=
    (isProjectedBellmanFixedPoint_iff_stationarySemiGrad_eq_zero hP π ϕ θStar).mp hθStar
  have hdiff : -stationarySemiGrad mdp μ π ϕ θ =
      stationarySemiGrad mdp μ π ϕ θStar - stationarySemiGrad mdp μ π ϕ θ := by
    rw [hg0, zero_sub]
  rw [hdiff, real_inner_comm]
  let u : S → ℝ := fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s
  have hlin : ∀ s : S, linearValue ϕ (θ - θStar) s = u s := by
    intro s
    simp [u, linearValue_apply, inner_sub_left]
  have hinner :
      inner ℝ (θ - θStar)
          (stationarySemiGrad mdp μ π ϕ θStar - stationarySemiGrad mdp μ π ϕ θ) =
        ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s - mdp.gamma * u s') * u s := by
    rw [inner_sub_right, inner_stationarySemiGrad_eq_dInner hP,
      inner_stationarySemiGrad_eq_dInner hP]
    simp only [dInner_apply, hlin, bellmanOp_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    have hdiff_s :
        (∑ s' : S, inducedMatrix mdp μ s s' *
            (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θStar s')) -
          (∑ s' : S, inducedMatrix mdp μ s s' *
            (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θ s')) =
        -(∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * u s')) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun s' _ ↦ ?_
      dsimp [u]; ring
    calc π s * (u s * ((∑ s' : S, inducedMatrix mdp μ s s' *
              (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θStar s')) -
            linearValue ϕ θStar s)) -
          π s * (u s * ((∑ s' : S, inducedMatrix mdp μ s s' *
              (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θ s')) -
            linearValue ϕ θ s))
        = π s * u s * (((∑ s' : S, inducedMatrix mdp μ s s' *
              (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θStar s')) -
            (∑ s' : S, inducedMatrix mdp μ s s' *
              (inducedReward mdp μ s s' + mdp.gamma * linearValue ϕ θ s'))) + u s) := by
          dsimp [u]; ring
      _ = π s * u s * (u s - ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * u s')) := by
          rw [hdiff_s]; ring
      _ = π s * u s * ((∑ s' : S, inducedMatrix mdp μ s s') * u s -
            ∑ s' : S, inducedMatrix mdp μ s s' * (mdp.gamma * u s')) := by
          rw [hP.2 s, one_mul]
      _ = ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s - mdp.gamma * u s') * u s := by
          rw [sum_mul, ← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun s' _ ↦ by ring
  have hsum_s' : ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * u s' ^ 2 = dNormSq π u := by
    rw [sum_comm, dNormSq_apply]
    refine sum_congr rfl fun s' _ ↦ ?_
    rw [← sum_mul]
    congr 1
    rw [show ∑ s : S, π s * inducedMatrix mdp μ s s' = (π ᵥ* inducedMatrix mdp μ) s' from rfl,
      (isStationaryMeasure_iff _ π).mp hπ_stat]
  have hsum_s : ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * u s ^ 2 = dNormSq π u := by
    rw [dNormSq_apply]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_mul, ← mul_sum, hP.2 s, mul_one]
  have hdir : dirichletNormSq π (inducedMatrix mdp μ) u =
      dNormSq π u - ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s * u s') := by
    rw [dirichletNormSq_apply]
    have hexp : ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s' - u s) ^ 2 =
        (∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * u s' ^ 2) +
          (∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * u s ^ 2) -
          2 * ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s * u s') := by
      have hterm : ∀ s s' : S,
          π s * inducedMatrix mdp μ s s' * (u s' - u s) ^ 2 =
            π s * inducedMatrix mdp μ s s' * u s' ^ 2 +
              π s * inducedMatrix mdp μ s s' * u s ^ 2 -
              2 * (π s * inducedMatrix mdp μ s s' * (u s * u s')) := fun s s' ↦ by ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hexp, hsum_s', hsum_s]
    ring
  rw [hinner, tdPotential_apply]
  change _ = (1 - mdp.gamma) * dNormSq π u + mdp.gamma * dirichletNormSq π (inducedMatrix mdp μ) u
  have hexp2 : ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s - mdp.gamma * u s') * u s =
      (∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * u s ^ 2) -
        mdp.gamma * ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (u s * u s') := by
    have hterm : ∀ s s' : S,
        π s * inducedMatrix mdp μ s s' * (u s - mdp.gamma * u s') * u s =
          π s * inducedMatrix mdp μ s s' * u s ^ 2 -
            mdp.gamma * (π s * inducedMatrix mdp μ s s' * (u s * u s')) := fun s s' ↦ by ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  rw [hexp2, hsum_s, hdir]
  ring

/-! ### 3. Semi-Gradient Norm Bound and Lipschitz Lemmas -/

/-- Sample semi-gradient norm bound (`arxiv.tex`):
$\|g(\theta, o)\|_2 \le r_\infty \phi_\infty + 2\phi_\infty^2 \|\theta\|_2$. -/
theorem norm_tdSemiGrad_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} {rInf ϕInf : ℝ}
    (hr : IsRewardBounded mdp μ rInf) {ϕ : S → EuclideanSpace ℝ (Fin d)}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ : EuclideanSpace ℝ (Fin d)) (o : S × S) :
    ‖tdSemiGrad mdp μ ϕ θ o‖ ≤ tdGradBoundSeq rInf ϕInf θ := by
  rw [isValidMDP_def] at hmdp
  rw [isRewardBounded_def] at hr
  rw [tdSemiGrad_apply, tdGradBoundSeq_apply, norm_smul, Real.norm_eq_abs]
  have hcoeff :
      |inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1| ≤
        rInf + 2 * ϕInf * ‖θ‖ := by
    have hr_abs : |inducedReward mdp μ o.1 o.2| ≤ rInf := hr.2 o.1 o.2
    have hv1 : |linearValue ϕ θ o.1| ≤ ϕInf * ‖θ‖ := by
      rw [linearValue_apply]
      calc |inner ℝ θ (ϕ o.1)| ≤ ‖θ‖ * ‖ϕ o.1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ‖ * ϕInf := mul_le_mul_of_nonneg_left (hϕ_bd o.1) (norm_nonneg _)
        _ = ϕInf * ‖θ‖ := mul_comm _ _
    have hv2 : |linearValue ϕ θ o.2| ≤ ϕInf * ‖θ‖ := by
      rw [linearValue_apply]
      calc |inner ℝ θ (ϕ o.2)| ≤ ‖θ‖ * ‖ϕ o.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ‖ * ϕInf := mul_le_mul_of_nonneg_left (hϕ_bd o.2) (norm_nonneg _)
        _ = ϕInf * ‖θ‖ := mul_comm _ _
    have htri :
        |inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1| ≤
          |inducedReward mdp μ o.1 o.2| + mdp.gamma * |linearValue ϕ θ o.2| +
            |linearValue ϕ θ o.1| := by
      calc |inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1|
          ≤ |inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2| +
              |linearValue ϕ θ o.1| := abs_sub _ _
        _ ≤ (|inducedReward mdp μ o.1 o.2| + |mdp.gamma * linearValue ϕ θ o.2|) +
              |linearValue ϕ θ o.1| := add_le_add (abs_add_le _ _) le_rfl
        _ = |inducedReward mdp μ o.1 o.2| + mdp.gamma * |linearValue ϕ θ o.2| +
              |linearValue ϕ θ o.1| := by rw [abs_mul, abs_of_pos hmdp.1]
    have h1 : mdp.gamma * |linearValue ϕ θ o.2| ≤ 1 * (ϕInf * ‖θ‖) :=
      mul_le_mul hmdp.2.1.le hv2 (abs_nonneg _) zero_le_one
    linarith
  calc |inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1| *
          ‖ϕ o.1‖
      ≤ (rInf + 2 * ϕInf * ‖θ‖) * ϕInf :=
        mul_le_mul hcoeff (hϕ_bd o.1) (norm_nonneg _)
          (add_nonneg hr.1 (mul_nonneg (mul_nonneg (by norm_num) hϕ_pos) (norm_nonneg _)))
    _ = rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ‖ := by ring

/-- Lipschitz continuity of sample TD(0) semi-gradient
(`arxiv.tex`):
$\|g(\theta, o) - g(\theta', o)\|_2 \le 2\phi_\infty^2 \|\theta - \theta'\|_2$. -/
theorem norm_tdSemiGrad_sub_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    (μ : StationaryPolicy S A) {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ θ' : EuclideanSpace ℝ (Fin d)) (o : S × S) :
    ‖tdSemiGrad mdp μ ϕ θ o - tdSemiGrad mdp μ ϕ θ' o‖ ≤ 2 * ϕInf ^ 2 * ‖θ - θ'‖ := by
  rw [isValidMDP_def] at hmdp
  rw [tdSemiGrad_apply, tdSemiGrad_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hdiff :
      (inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ o.2 - linearValue ϕ θ o.1) -
        (inducedReward mdp μ o.1 o.2 + mdp.gamma * linearValue ϕ θ' o.2 - linearValue ϕ θ' o.1) =
      mdp.gamma * inner ℝ (θ - θ') (ϕ o.2) - inner ℝ (θ - θ') (ϕ o.1) := by
    simp only [linearValue_apply, inner_sub_left]
    ring
  rw [hdiff]
  have h1 : |inner ℝ (θ - θ') (ϕ o.1)| ≤ ϕInf * ‖θ - θ'‖ := by
    calc |inner ℝ (θ - θ') (ϕ o.1)| ≤ ‖θ - θ'‖ * ‖ϕ o.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖θ - θ'‖ * ϕInf := mul_le_mul_of_nonneg_left (hϕ_bd o.1) (norm_nonneg _)
      _ = ϕInf * ‖θ - θ'‖ := mul_comm _ _
  have h2 : |inner ℝ (θ - θ') (ϕ o.2)| ≤ ϕInf * ‖θ - θ'‖ := by
    calc |inner ℝ (θ - θ') (ϕ o.2)| ≤ ‖θ - θ'‖ * ‖ϕ o.2‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖θ - θ'‖ * ϕInf := mul_le_mul_of_nonneg_left (hϕ_bd o.2) (norm_nonneg _)
      _ = ϕInf * ‖θ - θ'‖ := mul_comm _ _
  have htri : |mdp.gamma * inner ℝ (θ - θ') (ϕ o.2) - inner ℝ (θ - θ') (ϕ o.1)| ≤
      mdp.gamma * |inner ℝ (θ - θ') (ϕ o.2)| + |inner ℝ (θ - θ') (ϕ o.1)| := by
    calc |mdp.gamma * inner ℝ (θ - θ') (ϕ o.2) - inner ℝ (θ - θ') (ϕ o.1)|
        ≤ |mdp.gamma * inner ℝ (θ - θ') (ϕ o.2)| + |inner ℝ (θ - θ') (ϕ o.1)| := abs_sub _ _
      _ = mdp.gamma * |inner ℝ (θ - θ') (ϕ o.2)| + |inner ℝ (θ - θ') (ϕ o.1)| := by
          rw [abs_mul, abs_of_pos hmdp.1]
  have hg : mdp.gamma * |inner ℝ (θ - θ') (ϕ o.2)| ≤ 1 * (ϕInf * ‖θ - θ'‖) :=
    mul_le_mul hmdp.2.1.le h2 (abs_nonneg _) zero_le_one
  have habs : |mdp.gamma * inner ℝ (θ - θ') (ϕ o.2) - inner ℝ (θ - θ') (ϕ o.1)| ≤
      2 * ϕInf * ‖θ - θ'‖ := by
    linarith
  calc |mdp.gamma * inner ℝ (θ - θ') (ϕ o.2) - inner ℝ (θ - θ') (ϕ o.1)| * ‖ϕ o.1‖
      ≤ (2 * ϕInf * ‖θ - θ'‖) * ϕInf :=
        mul_le_mul habs (hϕ_bd o.1) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hϕ_pos) (norm_nonneg _))
    _ = 2 * ϕInf ^ 2 * ‖θ - θ'‖ := by ring

/-- Lipschitz continuity of stationary TD(0) mean field
(`arxiv.tex`):
$\|\bar{g}(\theta) - \bar{g}(\theta')\|_2 \le 2\phi_\infty^2 \|\theta - \theta'\|_2$. -/
theorem norm_stationarySemiGrad_sub_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖stationarySemiGrad mdp μ π ϕ θ - stationarySemiGrad mdp μ π ϕ θ'‖ ≤
      2 * ϕInf ^ 2 * ‖θ - θ'‖ := by
  rw [stationarySemiGrad_apply, stationarySemiGrad_apply, ← sum_sub_distrib]
  calc ‖∑ s : S, ((∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s')) -
          (∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ' (s, s')))‖
      ≤ ∑ s : S, ‖(∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s')) -
          (∑ s' : S, (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ' (s, s'))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ s : S, ∑ s' : S,
          ‖(π s * inducedMatrix mdp μ s s') • (tdSemiGrad mdp μ ϕ θ (s, s') -
            tdSemiGrad mdp μ ϕ θ' (s, s'))‖ := by
        refine sum_le_sum fun s _ ↦ ?_
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
        rw [smul_sub]
    _ = ∑ s : S, ∑ s' : S,
          (π s * inducedMatrix mdp μ s s') *
            ‖tdSemiGrad mdp μ ϕ θ (s, s') - tdSemiGrad mdp μ ϕ θ' (s, s')‖ := by
        refine sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))]
    _ ≤ ∑ s : S, ∑ s' : S,
          (π s * inducedMatrix mdp μ s s') * (2 * ϕInf ^ 2 * ‖θ - θ'‖) := by
        refine sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (norm_tdSemiGrad_sub_le hmdp μ hϕ_pos hϕ_bd θ θ' (s, s'))
          (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))
    _ = 2 * ϕInf ^ 2 * ‖θ - θ'‖ := by
        calc ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') * (2 * ϕInf ^ 2 * ‖θ - θ'‖)
            = ∑ s : S, π s * (∑ s' : S, inducedMatrix mdp μ s s') * (2 * ϕInf ^ 2 * ‖θ - θ'‖) := by
              refine sum_congr rfl fun s _ ↦ ?_
              rw [← sum_mul, ← mul_sum]
          _ = (∑ s : S, π s) * (2 * ϕInf ^ 2 * ‖θ - θ'‖) := by
              rw [← sum_mul]
              congr 1
              refine sum_congr rfl fun s _ ↦ ?_
              rw [hP.2 s, mul_one]
          _ = 2 * ϕInf ^ 2 * ‖θ - θ'‖ := by rw [hπ_prob.sum_eq_one, one_mul]

/-- Local Lipschitz bound for
$\Xi(\theta, o) = \langle g(\theta, o) - \bar{g}(\theta), \theta - \theta^* \rangle$
(`arxiv.tex`). -/
theorem abs_biasInner_sub_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} {ϕInf : ℝ}
    (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θStar θk θk' : EuclideanSpace ℝ (Fin d)) (o : S × S) {Gk : ℝ}
    (hGk : ∀ o' : S × S, ‖tdSemiGrad mdp μ ϕ θk o'‖ ≤ Gk) :
    |inner ℝ (tdSemiGrad mdp μ ϕ θk o - stationarySemiGrad mdp μ π ϕ θk) (θk - θStar) -
        inner ℝ (tdSemiGrad mdp μ ϕ θk' o - stationarySemiGrad mdp μ π ϕ θk') (θk' - θStar)| ≤
      (2 * Gk + 4 * ϕInf ^ 2 * ‖θk' - θStar‖) * ‖θk - θk'‖ := by
  generalize hdk_def : tdSemiGrad mdp μ ϕ θk o - stationarySemiGrad mdp μ π ϕ θk = dk
  generalize hdk'_def : tdSemiGrad mdp μ ϕ θk' o - stationarySemiGrad mdp μ π ϕ θk' = dk'
  have hbar_bd : ‖stationarySemiGrad mdp μ π ϕ θk‖ ≤ Gk := by
    rw [stationarySemiGrad_apply]
    calc ‖∑ s : S, ∑ s' : S,
            (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θk (s, s')‖
        ≤ ∑ s : S, ∑ s' : S,
            (π s * inducedMatrix mdp μ s s') * ‖tdSemiGrad mdp μ ϕ θk (s, s')‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun s _ ↦ ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))]
      _ ≤ ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') * Gk := by
          refine sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hGk (s, s'))
            (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))
      _ = Gk := by
          calc ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') * Gk
              = ∑ s : S, π s * (∑ s' : S, inducedMatrix mdp μ s s') * Gk := by
                refine sum_congr rfl fun s _ ↦ ?_; rw [← sum_mul, ← mul_sum]
            _ = (∑ s : S, π s) * Gk := by
                rw [← sum_mul]
                congr 1
                refine sum_congr rfl fun s _ ↦ ?_
                rw [hP.2 s, mul_one]
            _ = Gk := by rw [hπ_prob.sum_eq_one, one_mul]
  have hdk_bd : ‖dk‖ ≤ 2 * Gk := by
    rw [← hdk_def]
    calc ‖tdSemiGrad mdp μ ϕ θk o - stationarySemiGrad mdp μ π ϕ θk‖
        ≤ ‖tdSemiGrad mdp μ ϕ θk o‖ + ‖stationarySemiGrad mdp μ π ϕ θk‖ := norm_sub_le _ _
      _ ≤ Gk + Gk := add_le_add (hGk o) hbar_bd
      _ = 2 * Gk := by ring
  have hdiff_d : ‖dk - dk'‖ ≤ 4 * ϕInf ^ 2 * ‖θk - θk'‖ := by
    rw [← hdk_def, ← hdk'_def]
    have heq :
        (tdSemiGrad mdp μ ϕ θk o - stationarySemiGrad mdp μ π ϕ θk) -
          (tdSemiGrad mdp μ ϕ θk' o - stationarySemiGrad mdp μ π ϕ θk') =
        (tdSemiGrad mdp μ ϕ θk o - tdSemiGrad mdp μ ϕ θk' o) -
          (stationarySemiGrad mdp μ π ϕ θk - stationarySemiGrad mdp μ π ϕ θk') := by abel
    rw [heq]
    calc ‖(tdSemiGrad mdp μ ϕ θk o - tdSemiGrad mdp μ ϕ θk' o) -
            (stationarySemiGrad mdp μ π ϕ θk - stationarySemiGrad mdp μ π ϕ θk')‖
        ≤ ‖tdSemiGrad mdp μ ϕ θk o - tdSemiGrad mdp μ ϕ θk' o‖ +
            ‖stationarySemiGrad mdp μ π ϕ θk - stationarySemiGrad mdp μ π ϕ θk'‖ :=
          norm_sub_le _ _
      _ ≤ 2 * ϕInf ^ 2 * ‖θk - θk'‖ + 2 * ϕInf ^ 2 * ‖θk - θk'‖ :=
          add_le_add (norm_tdSemiGrad_sub_le hmdp μ hϕ_pos hϕ_bd θk θk' o)
            (norm_stationarySemiGrad_sub_le hmdp hP hπ_prob hϕ_pos hϕ_bd θk θk')
      _ = 4 * ϕInf ^ 2 * ‖θk - θk'‖ := by ring
  have hsplit : inner ℝ dk (θk - θStar) - inner ℝ dk' (θk' - θStar) =
      inner ℝ dk (θk - θk') + inner ℝ (dk - dk') (θk' - θStar) := by
    have h1 : θk - θStar = (θk - θk') + (θk' - θStar) := by abel
    rw [h1, inner_add_right, inner_sub_left]
    ring
  rw [hsplit]
  calc |inner ℝ dk (θk - θk') + inner ℝ (dk - dk') (θk' - θStar)|
      ≤ |inner ℝ dk (θk - θk')| + |inner ℝ (dk - dk') (θk' - θStar)| := abs_add_le _ _
    _ ≤ ‖dk‖ * ‖θk - θk'‖ + ‖dk - dk'‖ * ‖θk' - θStar‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (2 * Gk) * ‖θk - θk'‖ + (4 * ϕInf ^ 2 * ‖θk' - θStar‖) * ‖θk - θk'‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right hdk_bd (norm_nonneg _)) ?_
        calc ‖dk - dk'‖ * ‖θk' - θStar‖
            ≤ (4 * ϕInf ^ 2 * ‖θk - θk'‖) * ‖θk' - θStar‖ :=
              mul_le_mul_of_nonneg_right hdiff_d (norm_nonneg _)
          _ = (4 * ϕInf ^ 2 * ‖θk' - θStar‖) * ‖θk - θk'‖ := by ring
    _ = (2 * Gk + 4 * ϕInf ^ 2 * ‖θk' - θStar‖) * ‖θk - θk'‖ := by ring

end LinearTDProperties

/-! ### 4. Mixing Time Bound (App. I) -/

section MixingTimeBound

/-- Mixing-time bound from `arxiv.tex:1737-1748` (App. I):
under $1 < C \le 2$, $1/2 \le \alpha < 1$, $\sqrt{T} \ge C$, and
$\log T \ge 1 / \log(1/\alpha)$, we have $\tau(1/\sqrt{T}) \le \log^2 T + 1$. -/
theorem mixingTime_le_log_sq_add_one {C α : ℝ} {T : ℕ}
    (hC : 1 < C ∧ C ≤ 2) (hα : 1 / 2 ≤ α ∧ α < 1)
    (hT : 1 ≤ T) (hC_sqrt : C ≤ Real.sqrt (T : ℝ))
    (hlog : 1 / Real.log (1 / α) ≤ Real.log (T : ℝ)) :
    (mixingTime C α (1 / Real.sqrt (T : ℝ)) : ℝ) ≤ Real.log (T : ℝ) ^ 2 + 1 := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hinvα_gt : 1 < 1 / α := (one_lt_div hα_pos).mpr hα.2
  have hlog_invα_pos : 0 < Real.log (1 / α) := Real.log_pos hinvα_gt
  have hsqrt_gt : 1 < Real.sqrt (T : ℝ) := hC.1.trans_le hC_sqrt
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := zero_lt_one.trans hsqrt_gt
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT)
  have hT_gt : 1 < (T : ℝ) := by
    nlinarith [Real.sq_sqrt hT_pos.le]
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT_gt
  have hCsqrt_gt : 1 < C * Real.sqrt (T : ℝ) := by nlinarith [hC.1]
  have hCsqrt_pos : 0 < C * Real.sqrt (T : ℝ) := zero_lt_one.trans hCsqrt_gt
  have hCsqrt_le_T : C * Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
    calc C * Real.sqrt (T : ℝ)
        ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) := mul_le_mul_of_nonneg_right hC_sqrt hsqrt_pos.le
      _ = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  have hlog_num_le : Real.log (C * Real.sqrt (T : ℝ)) ≤ Real.log (T : ℝ) :=
    Real.log_le_log hCsqrt_pos hCsqrt_le_T
  let x : ℝ := Real.log (C * Real.sqrt (T : ℝ)) / Real.log (1 / α)
  have hx_pos : 0 < x := div_pos (Real.log_pos hCsqrt_gt) hlog_invα_pos
  have hx_le : x ≤ Real.log (T : ℝ) ^ 2 := by
    calc x = Real.log (C * Real.sqrt (T : ℝ)) * (1 / Real.log (1 / α)) := div_eq_mul_one_div _ _
      _ ≤ Real.log (T : ℝ) * (1 / Real.log (1 / α)) :=
          mul_le_mul_of_nonneg_right hlog_num_le (one_div_nonneg.mpr hlog_invα_pos.le)
      _ ≤ Real.log (T : ℝ) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlog hlogT_pos.le
      _ = Real.log (T : ℝ) ^ 2 := (sq _).symm
  let n : ℕ := ⌈x⌉₊
  have hn_ge : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn_lt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hmem : n ∈ {t : ℕ | C * α ^ t ≤ 1 / Real.sqrt (T : ℝ)} := by
    change C * α ^ n ≤ 1 / Real.sqrt (T : ℝ)
    have hmul_log : Real.log (C * Real.sqrt (T : ℝ)) ≤ (n : ℝ) * Real.log (1 / α) := by
      have h1 := mul_le_mul_of_nonneg_right hn_ge hlog_invα_pos.le
      rwa [div_mul_cancel₀ _ hlog_invα_pos.ne'] at h1
    rw [← Real.log_pow] at hmul_log
    have hpow_pos : 0 < (1 / α) ^ n := pow_pos (one_div_pos.mpr hα_pos) n
    have hle_pow : C * Real.sqrt (T : ℝ) ≤ (1 / α) ^ n :=
      (Real.log_le_log_iff hCsqrt_pos hpow_pos).mp hmul_log
    rw [one_div, inv_pow] at hle_pow
    have hαn_pos : 0 < α ^ n := pow_pos hα_pos n
    have hmul := mul_le_mul_of_nonneg_right hle_pow hαn_pos.le
    rw [inv_mul_cancel₀ hαn_pos.ne'] at hmul
    rw [le_div_iff₀ hsqrt_pos]
    linarith [show (C * Real.sqrt (T : ℝ)) * α ^ n = C * α ^ n * Real.sqrt (T : ℝ) by ring]
  have hmix_le : (mixingTime C α (1 / Real.sqrt (T : ℝ)) : ℝ) ≤ (n : ℝ) := by
    rw [mixingTime_def]
    exact_mod_cast Nat.sInf_le hmem
  linarith

end MixingTimeBound

end Papers.arxiv_2506_01052
