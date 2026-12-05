module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08800.Model
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bellman Operators, Dynamic Programming, and Optimal Stationary Markov Policies

This module formalizes Subsection 2.2 (Theorem 2) and Appendix A
(`\label{qpkr}`, Steps 1–5 and Conclusion) of Sylvain Delattre and Nicolas Fournier,
*Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm*
(`arXiv:2501.08800`):

1. **Argmax sets and greedy policies**: `argmaxSet`, `IsArgmaxSupported`, and existence of
   argmax-supported stationary Markov policies.
2. **Bellman contraction operators**: `FiniteMDP.bellmanOp` ($\mathcal{T}$) and
   `FiniteMDP.policyBellmanOp` ($T_\pi$), contraction in the $\ell^\infty$ metric with factor
   $\gamma < 1$, and uniqueness of their fixed points.
3. **Finite-horizon backward induction**: $V_\Pi^N(x) \le \mathcal{T}^N(\mathbf{0})(x)$ for every
   general history-dependent policy $\Pi$, horizon $N$, and state $x$.
4. **Theorem 2**: characterization of $V^*$, $Q^*$, and optimal stationary
   Markov policies $\pi^*$ supported on $\mathrm{arg\,max} Q^*(x, \cdot)$, together with the
   Bellman evaluation and optimality equations.

## Main declarations

* `Papers.arxiv_2501_08800.argmaxSet`, `Papers.arxiv_2501_08800.IsArgmaxSupported`,
  `Papers.arxiv_2501_08800.exists_smPolicy_isArgmaxSupported`.
* `Papers.arxiv_2501_08800.FiniteMDP.bellmanOp`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyBellmanOp`,
  `Papers.arxiv_2501_08800.FiniteMDP.contractingWith_bellmanOp`,
  `Papers.arxiv_2501_08800.FiniteMDP.contractingWith_policyBellmanOp`.
* `Papers.arxiv_2501_08800.FiniteMDP.truncValuePolicy_le_bellmanOp_iterate`,
  `Papers.arxiv_2501_08800.FiniteMDP.optValue_eq_bellmanOp_fixedPoint`.
* `Papers.arxiv_2501_08800.FiniteMDP.valueSM_eq_optValue_of_isArgmaxSupported`,
  `Papers.arxiv_2501_08800.FiniteMDP.exists_optimal_smPolicy`,
  `Papers.arxiv_2501_08800.FiniteMDP.qValueSM_le_optQValue`,
  `Papers.arxiv_2501_08800.FiniteMDP.valueSM_bellman_identities`,
  `Papers.arxiv_2501_08800.FiniteMDP.qValueSM_bellman_identities`,
  `Papers.arxiv_2501_08800.FiniteMDP.qValueSM_eq_optQValue_of_isArgmaxSupported`,
  `Papers.arxiv_2501_08800.FiniteMDP.optValue_eq_max_optQValue`,
  `Papers.arxiv_2501_08800.FiniteMDP.optQValue_bellman`,
  `Papers.arxiv_2501_08800.FiniteMDP.optimal_policy_characterization`.

## Source correspondence

* Subsection 2.2 (`\label{opol}`, Theorem 2 `\label{known}`, `\eqref{trruc}`) in
  `3revision.tex` (lines 339–367).
* Appendix A (`\label{qpkr}`, Proof of Theorem 2, Steps 1–5 and Conclusion) in `3revision.tex`
  (lines 1582–1712).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Argmax sets and argmax-supported stationary Markov policies -/

section ArgmaxSets

/-- The finite set $\mathrm{arg\,max}_{a \in \iota} f(a)$ of maximizers of a real-valued
function `f` on a finite type `ι`. -/
def argmaxSet {ι : Type*} [Fintype ι] (f : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun a ↦ ∀ b : ι, f b ≤ f a

/-- Membership characterization for `argmaxSet`. -/
@[simp, grind =] lemma mem_argmaxSet_iff {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (a : ι) :
    a ∈ argmaxSet f ↔ ∀ b : ι, f b ≤ f a := by
  classical
  simp [argmaxSet]

/-- On a finite nonempty type, `argmaxSet f` is nonempty. -/
lemma argmaxSet_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (argmaxSet f).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, (mem_argmaxSet_iff f a).2 fun b ↦ ha b (Finset.mem_univ b)⟩

/-- Every element of `argmaxSet f` attains the maximum value `Finset.univ.sup' _ f`. -/
lemma eq_sup'_of_mem_argmaxSet {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {a : ι}
    (ha : a ∈ argmaxSet f) :
    f a = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm (Finset.le_sup' f (Finset.mem_univ a)) ?_
  exact Finset.sup'_le _ _ fun b _ ↦ (mem_argmaxSet_iff f a).1 ha b

/-- `a ∈ argmaxSet f` if and only if `f a` equals the maximum of `f`. -/
lemma mem_argmaxSet_iff_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    a ∈ argmaxSet f ↔ f a = Finset.univ.sup' Finset.univ_nonempty f := by
  refine ⟨eq_sup'_of_mem_argmaxSet, fun h ↦ (mem_argmaxSet_iff f a).2 fun b ↦ ?_⟩
  rw [h]
  exact Finset.le_sup' f (Finset.mem_univ b)

private lemma pmf_sum_subset_eq_one_iff {ι : Type*} [Finite ι] (p : PMF ι) (s : Finset ι) :
    ∑ a ∈ s, p a = 1 ↔ ∀ a : ι, p a ≠ 0 → a ∈ s := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hsum1 : ∑ a : ι, p a = 1 := (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe
  have htot : ∑ a ∈ s, p a + ∑ a ∈ sᶜ, p a = 1 := by
    rw [Finset.sum_add_sum_compl, hsum1]
  constructor
  · intro hs a ha
    have hcompl : ∑ b ∈ sᶜ, p b = 0 := by
      have h1 : (1 : ℝ≥0∞) + ∑ b ∈ sᶜ, p b = 1 + 0 := by simpa [hs] using htot
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
    by_contra hnot
    have hmem : a ∈ sᶜ := Finset.mem_compl.2 hnot
    exact ha ((Finset.sum_eq_zero_iff.1 hcompl) a hmem)
  · intro hsupp
    have hcompl : ∑ b ∈ sᶜ, p b = 0 := Finset.sum_eq_zero fun b hb ↦ by
      by_contra hne
      exact Finset.mem_compl.1 hb (hsupp b hne)
    rw [hcompl, add_zero] at htot
    exact htot

/-- Averaging `f` against a `PMF` whose total mass lies on `argmaxSet f` yields the maximum of
`f`. -/
lemma sum_mul_eq_sup'_of_support_subset_argmaxSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (p : PMF ι) (hp : ∑ a ∈ argmaxSet f, p a = 1) :
    ∑ a : ι, f a * (p a).toReal = Finset.univ.sup' Finset.univ_nonempty f := by
  have hsupp := (pmf_sum_subset_eq_one_iff p (argmaxSet f)).1 hp
  calc ∑ a : ι, f a * (p a).toReal
      = ∑ a : ι, (Finset.univ.sup' Finset.univ_nonempty f) * (p a).toReal := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hpa : p a = 0
        · simp [hpa]
        · rw [eq_sup'_of_mem_argmaxSet (hsupp a hpa)]
    _ = (Finset.univ.sup' Finset.univ_nonempty f) * ∑ a : ι, (p a).toReal := by
        rw [Finset.mul_sum]
    _ = Finset.univ.sup' Finset.univ_nonempty f := by
        rw [PMF.sum_toReal_eq_one, mul_one]

/-- A stationary Markov policy `π` puts probability `1` on
$\mathrm{arg\,max}_{a \in \mathcal{A}_x} q(x, a)$ at every state $x \in \mathcal{X}$. -/
def IsArgmaxSupported {X : Type*} {A : X → Type*} [∀ x, Fintype (A x)]
    (q : StateAction X A → ℝ) (π : SMPolicy X A) : Prop :=
  ∀ x : X, ∑ a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩), π x a = 1

/-- Definitional unfolding of `IsArgmaxSupported`. -/
lemma isArgmaxSupported_def {X : Type*} {A : X → Type*}
    [∀ x, Fintype (A x)]
    (q : StateAction X A → ℝ) (π : SMPolicy X A) :
    IsArgmaxSupported q π ↔ ∀ x : X, ∑ a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩), π x a = 1 :=
  Iff.rfl

/-- Characterization of `IsArgmaxSupported` in terms of `argmaxSet` probability mass. -/
@[simp] lemma isArgmaxSupported_iff {X : Type*} {A : X → Type*}
    [∀ x, Fintype (A x)]
    (q : StateAction X A → ℝ) (π : SMPolicy X A) :
    IsArgmaxSupported q π ↔ ∀ x : X, ∑ a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩), π x a = 1 :=
  Iff.rfl

/-- `IsArgmaxSupported q π` holds iff every action receiving positive probability under `π x`
maximizes `q ⟨x, ·⟩`. -/
lemma isArgmaxSupported_iff_forall_ne_zero {X : Type*} {A : X → Type*}
    [∀ x, Fintype (A x)]
    (q : StateAction X A → ℝ) (π : SMPolicy X A) :
    IsArgmaxSupported q π ↔
      ∀ (x : X) (a : A x), π x a ≠ 0 → a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩) := by
  rw [isArgmaxSupported_def]
  exact forall_congr' fun x ↦ pmf_sum_subset_eq_one_iff (π x) _

/-- For every state-action function `q`, there exists an argmax-supported stationary Markov policy
`π`. -/
theorem exists_smPolicy_isArgmaxSupported {X : Type*} {A : X → Type*}
    [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)] (q : StateAction X A → ℝ) :
    ∃ π : SMPolicy X A, IsArgmaxSupported q π := by
  classical
  refine ⟨fun x ↦ PMF.pure (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).choose, ?_⟩
  rw [isArgmaxSupported_iff_forall_ne_zero]
  intro x a hne
  have ha : a = (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).choose := by
    by_contra h
    exact hne (by simp [PMF.pure_apply, h])
  rw [ha]
  exact (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).choose_spec

end ArgmaxSets

/-! ### Bellman operators and contraction -/

section BellmanOperators

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Optimal Bellman operator
$\mathcal{T}(f)(x) = \max_{a \in \mathcal{A}_x} [r(x, a) + \gamma P f(x, a)]$. -/
def FiniteMDP.bellmanOp (f : X → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun a : A x ↦ M.instantReward ⟨x, a⟩ + M.γ * M.transEval f ⟨x, a⟩

/-- Definitional unfolding of `FiniteMDP.bellmanOp`. -/
lemma FiniteMDP.bellmanOp_def (f : X → ℝ) (x : X) :
    M.bellmanOp f x =
      Finset.univ.sup' Finset.univ_nonempty
        fun a : A x ↦ M.instantReward ⟨x, a⟩ + M.γ * M.transEval f ⟨x, a⟩ := by rfl

/-- Policy evaluation Bellman operator
$T_\pi(f)(x) = r_\pi(x) + \gamma P_\pi f(x)$ for a stationary Markov policy `π`. -/
def FiniteMDP.policyBellmanOp (π : SMPolicy X A) (f : X → ℝ) (x : X) : ℝ :=
  M.policyReward π x + M.γ * M.policyTransEval π f x

/-- Definitional unfolding of `FiniteMDP.policyBellmanOp`. -/
lemma FiniteMDP.policyBellmanOp_def (π : SMPolicy X A) (f : X → ℝ) (x : X) :
    M.policyBellmanOp π f x = M.policyReward π x + M.γ * M.policyTransEval π f x := by rfl

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u v : ι → ℝ) {c : ℝ} (hc : ∀ a ∈ s, |u a - v a| ≤ c) :
    |s.sup' hs u - s.sup' hs v| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le hs u fun a ha ↦ ?_
    have h1 : u a - v a ≤ c := (le_abs_self _).trans (hc a ha)
    have h2 : v a ≤ s.sup' hs v := Finset.le_sup' v ha
    linarith
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le hs v fun a ha ↦ ?_
    have h1 : v a - u a ≤ c := by
      have := (neg_le_abs (u a - v a)).trans (hc a ha)
      linarith
    have h2 : u a ≤ s.sup' hs u := Finset.le_sup' u ha
    linarith

private lemma abs_transEval_sub_le (f g : X → ℝ) (z : StateAction X A) :
    |M.transEval f z - M.transEval g z| ≤ dist f g := by
  rw [FiniteMDP.transEval_def, FiniteMDP.transEval_def, ← Finset.sum_sub_distrib]
  calc |∑ y : X, ((M.P z y).toReal * f y - (M.P z y).toReal * g y)|
      ≤ ∑ y : X, |(M.P z y).toReal * f y - (M.P z y).toReal * g y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : X, (M.P z y).toReal * |f y - g y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ y : X, (M.P z y).toReal * dist f g := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa only [Real.dist_eq] using dist_le_pi_dist f g y
    _ = dist f g := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The Bellman optimality operator `M.bellmanOp` is a `M.γ`-contraction on `X → ℝ` in the
$\ell^\infty$ metric. -/
theorem FiniteMDP.contractingWith_bellmanOp :
    ContractingWith ⟨M.γ, M.γ_nonneg⟩ M.bellmanOp := by
  refine ⟨M.γ_lt_one, lipschitzWith_iff_dist_le_mul.2 fun f g ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg M.γ_nonneg dist_nonneg)).2 fun x ↦ ?_
  rw [Real.dist_eq, FiniteMDP.bellmanOp_def, FiniteMDP.bellmanOp_def]
  refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ fun a _ ↦ ?_
  have hsub :
      (M.instantReward ⟨x, a⟩ + M.γ * M.transEval f ⟨x, a⟩) -
        (M.instantReward ⟨x, a⟩ + M.γ * M.transEval g ⟨x, a⟩) =
        M.γ * (M.transEval f ⟨x, a⟩ - M.transEval g ⟨x, a⟩) := by ring
  rw [hsub, abs_mul, abs_of_nonneg M.γ_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_transEval_sub_le M f g ⟨x, a⟩) M.γ_nonneg

/-- The policy Bellman operator `M.policyBellmanOp π` is a `M.γ`-contraction on `X → ℝ` in the
$\ell^\infty$ metric. -/
theorem FiniteMDP.contractingWith_policyBellmanOp (π : SMPolicy X A) :
    ContractingWith ⟨M.γ, M.γ_nonneg⟩ (M.policyBellmanOp π) := by
  refine ⟨M.γ_lt_one, lipschitzWith_iff_dist_le_mul.2 fun f g ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg M.γ_nonneg dist_nonneg)).2 fun x ↦ ?_
  rw [Real.dist_eq, FiniteMDP.policyBellmanOp_def, FiniteMDP.policyBellmanOp_def]
  have hsub :
      (M.policyReward π x + M.γ * M.policyTransEval π f x) -
        (M.policyReward π x + M.γ * M.policyTransEval π g x) =
        M.γ * (M.policyTransEval π f x - M.policyTransEval π g x) := by ring
  rw [hsub, abs_mul, abs_of_nonneg M.γ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
  rw [FiniteMDP.policyTransEval_def, FiniteMDP.policyTransEval_def, ← Finset.sum_sub_distrib]
  calc |∑ y : X, (M.policyTrans π x y * f y - M.policyTrans π x y * g y)|
      ≤ ∑ y : X, |M.policyTrans π x y * f y - M.policyTrans π x y * g y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : X, M.policyTrans π x y * |f y - g y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (M.policyTrans_nonneg π x y)]
    _ ≤ ∑ y : X, M.policyTrans π x y * dist f g := by
        refine Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left ?_ (M.policyTrans_nonneg π x y)
        simpa only [Real.dist_eq] using dist_le_pi_dist f g y
    _ = dist f g := by
        rw [← Finset.sum_mul, M.sum_policyTrans_eq_one, one_mul]

/-- `M.bellmanOp` admits a unique fixed point on `X → ℝ`. -/
theorem FiniteMDP.existsUnique_fixedPoint_bellmanOp :
    ∃! f : X → ℝ, M.bellmanOp f = f := by
  have hcontr := M.contractingWith_bellmanOp
  refine ⟨hcontr.fixedPoint M.bellmanOp, hcontr.fixedPoint_isFixedPt, fun g hg ↦ ?_⟩
  exact hcontr.fixedPoint_unique hg

/-- Iterates `M.bellmanOp^[N] 0` converge to the unique fixed point of `M.bellmanOp`. -/
theorem FiniteMDP.tendsto_bellmanOp_iterate {f : X → ℝ} (hf : M.bellmanOp f = f) :
    Tendsto (fun N ↦ M.bellmanOp^[N] 0) atTop (𝓝 f) := by
  have hcontr := M.contractingWith_bellmanOp
  have heq : f = hcontr.fixedPoint M.bellmanOp := hcontr.fixedPoint_unique hf
  rw [heq]
  exact hcontr.tendsto_iterate_fixedPoint 0

/-- Existence and uniqueness of the fixed point of `M.policyBellmanOp π`. -/
theorem FiniteMDP.existsUnique_fixedPoint_policyBellmanOp (π : SMPolicy X A) :
    ∃! f : X → ℝ, M.policyBellmanOp π f = f := by
  have hcontr := M.contractingWith_policyBellmanOp π
  refine ⟨hcontr.fixedPoint (M.policyBellmanOp π), hcontr.fixedPoint_isFixedPt, fun g hg ↦ ?_⟩
  exact hcontr.fixedPoint_unique hg

end BellmanOperators

/-! ### Finite-horizon upper bound and characterization of optimal policies -/

section OptimalPolicyProof

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- For any stationary Markov policy `π`, `M.valueSM π` is a fixed point of
`M.policyBellmanOp π`. -/
theorem FiniteMDP.policyBellmanOp_valueSM (π : SMPolicy X A) :
    M.policyBellmanOp π (M.valueSM π) = M.valueSM π := by
  ext x
  rw [FiniteMDP.policyBellmanOp_def]
  exact (M.valueSM_eq_policyBellman π x).symm

/-- Any fixed point of `M.policyBellmanOp π` coincides with `M.valueSM π`. -/
theorem FiniteMDP.eq_valueSM_of_policyBellmanOp_fixedPoint (π : SMPolicy X A)
    {f : X → ℝ} (hf : M.policyBellmanOp π f = f) :
    f = M.valueSM π :=
  (M.contractingWith_policyBellmanOp π).fixedPoint_unique' hf (M.policyBellmanOp_valueSM π)

private lemma integrable_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {ν : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {ν : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure_aux fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integral_eval_zero_state_episodeLaw
    (x : X) (pol : Policy X A) (f : X → ℝ) :
    ∫ w, f (w 0).1.1 ∂(M.episodeLaw x pol) = f x := by
  classical
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  let g : EpisodeStep X A → ℝ := fun p ↦ f p.1.1
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun z : StateAction X A ↦ f z.1)).comp measurable_fst
  have hmap : ∫ w, f (w 0).1.1 ∂(M.episodeLaw x pol) = ∫ p, g p ∂(initMeasure x pol) := by
    rw [← M.episodeLaw_map_eval_zero x pol,
      integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable]
  let π₀ : SMPolicy X A := fun y ↦ pol 0 (Fin.elim0, y)
  have hinit_eq : initMeasure x pol = initFromPMF (initStateActionPMF x π₀) := by
    rw [initMeasure_def, initStateActionPMF_def]
  have hterm : ∀ z : StateAction X A,
      Integrable g (initStateActionPMF x π₀ z • Measure.dirac (z, (0 : ℝ))) := fun z ↦
    (integrable_dirac (f := g) (a := (z, (0 : ℝ))) (by simp)).smul_measure (PMF.apply_ne_top _ _)
  rw [hmap, hinit_eq, initFromPMF_def, integral_finset_sum_measure_aux (fun z _ ↦ hterm z)]
  have hcongr : ∀ z : StateAction X A,
      ∫ p, g p ∂(initStateActionPMF x π₀ z • Measure.dirac (z, (0 : ℝ))) =
        (initStateActionPMF x π₀ z).toReal * f x := fun z ↦ by
    rw [integral_smul_measure, integral_dirac' _ _ hg_meas.stronglyMeasurable, smul_eq_mul]
    dsimp only [g]
    by_cases hzx : z.1 = x
    · rw [hzx]
    · rcases z with ⟨y, a⟩
      dsimp only at hzx ⊢
      rw [initStateActionPMF_apply_of_ne hzx, ENNReal.toReal_zero, zero_mul, zero_mul]
  simp_rw [hcongr, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma trunc_tail_integral_le_bellmanOp_iterate
    (pol : Policy X A) (x : X) (N : ℕ) :
    ∀ k ≤ N,
      ∫ w, (∑ t ∈ Finset.Ico (N - k) N, M.γ ^ t * (w (t + 1)).2) ∂(M.episodeLaw x pol) ≤
        ∫ w, M.γ ^ (N - k) * (M.bellmanOp^[k] 0) (w (N - k)).1.1 ∂(M.episodeLaw x pol) := by
  have _ : IsProbabilityMeasure (M.episodeLaw x pol) := M.isProbabilityMeasure_episodeLaw x pol
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  set μ := M.episodeLaw x pol
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    set m := N - (k + 1)
    have hm_succ : m + 1 = N - k := by omega
    have hm_lt : m < N := by omega
    have hk_le : k ≤ N := by omega
    have hih := ih hk_le
    rw [← hm_succ] at hih
    have hterm_int : ∀ t : ℕ,
        Integrable (fun w : EpisodePath X A ↦ M.γ ^ t * (w (t + 1)).2) μ := fun t ↦
      ((M.memLp_two_and_integral_reward_sq_le_episodeLaw x pol t).1.integrable one_le_two).const_mul
        (M.γ ^ t)
    have hsum_split : ∀ w : EpisodePath X A,
        ∑ t ∈ Finset.Ico m N, M.γ ^ t * (w (t + 1)).2 =
          M.γ ^ m * (w (m + 1)).2 + ∑ t ∈ Finset.Ico (m + 1) N, M.γ ^ t * (w (t + 1)).2 := by
      intro w
      rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt]
    simp_rw [hsum_split]
    rw [integral_add (hterm_int m) (integrable_finset_sum_aux _ fun t _ ↦ hterm_int t)]
    set h : X → ℝ := M.bellmanOp^[k] 0
    let g : EpisodeStep X A → ℝ := fun p ↦ M.γ ^ m * p.2 + M.γ ^ (m + 1) * h p.1.1
    have hg_meas : Measurable g :=
      (measurable_const.mul measurable_snd).add
        (measurable_const.mul ((Measurable.of_discrete (f := fun z : StateAction X A ↦ h z.1)).comp
          measurable_fst))
    have hbound_h : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : X, |h y| ≤ B := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun y : X ↦ |h y|), ?_, fun y ↦ ?_⟩
      · obtain ⟨y₀⟩ := (inferInstance : Nonempty X)
        exact (abs_nonneg (h y₀)).trans
          (Finset.le_sup' (f := fun y : X ↦ |h y|) (Finset.mem_univ y₀))
      · exact Finset.le_sup' (f := fun y : X ↦ |h y|) (Finset.mem_univ y)
    obtain ⟨B, hB0, hB⟩ := hbound_h
    have hh_eval_int :
        Integrable (fun w : EpisodePath X A ↦ M.γ ^ (m + 1) * h (w (m + 1)).1.1) μ := by
      refine Integrable.of_bound
        ((measurable_const.mul ((Measurable.of_discrete (f := fun z : StateAction X A ↦ h z.1)).comp
          (measurable_fst.comp (measurable_pi_apply (m + 1))))).aestronglyMeasurable)
        (M.γ ^ (m + 1) * B) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg M.γ_nonneg _)
    have hstep1 :
        ∫ w, M.γ ^ m * (w (m + 1)).2 ∂μ +
            ∫ w, (∑ t ∈ Finset.Ico (m + 1) N, M.γ ^ t * (w (t + 1)).2) ∂μ ≤
          ∫ w, g (w (m + 1)) ∂μ := by
      have hadd := (integral_add (hterm_int m) hh_eval_int).symm
      exact (add_le_add_right hih _).trans_eq (by simpa only [g] using hadd)
    have hg_slice : ∀ z z' : StateAction X A, Integrable (fun r : ℝ ↦ g (z', r)) (M.S z z'.1) := by
      intro z z'
      have _ : IsProbabilityMeasure (M.S z z'.1) := M.isProb_S z z'.1
      change Integrable (fun r : ℝ ↦ M.γ ^ m * r + M.γ ^ (m + 1) * h z'.1) (M.S z z'.1)
      exact ((M.integrable_id_S z z'.1).const_mul (M.γ ^ m)).add (integrable_const _)
    have hg_bdd : ∃ C : ℝ, ∀ z : StateAction X A, ∀ act : (y : X) → PMF (A y),
        ∫ p, ‖g p‖ ∂(M.stepDistFrom z act) ≤ C := by
      refine ⟨M.γ ^ m * Real.sqrt M.secondMomentBound + M.γ ^ (m + 1) * B, fun z act ↦ ?_⟩
      have hint := (M.integrable_and_integral_stepDistFrom z act hg_meas.norm
        fun z' ↦ (hg_slice z z').norm).2
      rw [hint]
      have hinner : ∀ (y : X) (a : A y),
          ∫ r, ‖g (⟨y, a⟩, r)‖ ∂(M.S z y) ≤
            M.γ ^ m * Real.sqrt M.secondMomentBound + M.γ ^ (m + 1) * B := by
        intro y a
        have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
        have hpt : ∀ r : ℝ,
            ‖g (⟨y, a⟩, r)‖ ≤ M.γ ^ m * |r| + M.γ ^ (m + 1) * B := fun r ↦ by
          dsimp only [g]
          calc ‖M.γ ^ m * r + M.γ ^ (m + 1) * h y‖
              ≤ ‖M.γ ^ m * r‖ + ‖M.γ ^ (m + 1) * h y‖ := norm_add_le _ _
            _ = M.γ ^ m * |r| + M.γ ^ (m + 1) * |h y| := by
                simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg _)]
            _ ≤ M.γ ^ m * |r| + M.γ ^ (m + 1) * B :=
                add_le_add_right (mul_le_mul_of_nonneg_left (hB y) (pow_nonneg M.γ_nonneg _)) _
        have hint_abs : Integrable (fun r : ℝ ↦ M.γ ^ m * |r|) (M.S z y) :=
          (M.integrable_id_S z y).abs.const_mul (M.γ ^ m)
        have hdom : Integrable (fun r : ℝ ↦ M.γ ^ m * |r| + M.γ ^ (m + 1) * B) (M.S z y) :=
          hint_abs.add (integrable_const _)
        calc ∫ r, ‖g (⟨y, a⟩, r)‖ ∂(M.S z y)
            ≤ ∫ r, (M.γ ^ m * |r| + M.γ ^ (m + 1) * B) ∂(M.S z y) :=
              integral_mono (hg_slice z ⟨y, a⟩).norm hdom hpt
          _ = M.γ ^ m * ∫ r, |r| ∂(M.S z y) + M.γ ^ (m + 1) * B := by
              rw [integral_add hint_abs (integrable_const _),
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
          _ ≤ M.γ ^ m * Real.sqrt M.secondMomentBound + M.γ ^ (m + 1) * B :=
              add_le_add_left
                (mul_le_mul_of_nonneg_left (M.integral_abs_S_le_sqrt_secondMomentBound z y)
                  (pow_nonneg M.γ_nonneg _)) _
      calc ∑ y : X, (M.P z y).toReal * ∑ a : A y, (act y a).toReal * ∫ r, ‖g (⟨y, a⟩, r)‖ ∂(M.S z y)
          ≤ ∑ y : X, (M.P z y).toReal *
              ∑ a : A y, (act y a).toReal *
                (M.γ ^ m * Real.sqrt M.secondMomentBound + M.γ ^ (m + 1) * B) := by
            gcongr with y _ a _
            exact hinner y a
        _ = M.γ ^ m * Real.sqrt M.secondMomentBound + M.γ ^ (m + 1) * B := by
            simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
              ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hsucc := (M.integral_eval_succ_episodeLaw x pol m hg_meas hg_slice hg_bdd).2
    have hkernel_eval : ∀ u : (i : Finset.Iic m) → EpisodeStep X A,
        ∫ p, g p ∂(M.policyStepKernel pol m u) =
          M.γ ^ m *
            (M.instantReward (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1 +
              M.γ * M.transEval h (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1) := by
      intro u
      rw [M.policyStepKernel_apply]
      set z := (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1
      rw [(M.integrable_and_integral_stepDistFrom z _ hg_meas (hg_slice z)).2]
      have hslice_eq : ∀ (y : X) (a : A y),
          ∫ r, g (⟨y, a⟩, r) ∂(M.S z y) = M.γ ^ m * M.meanReward z y + M.γ ^ (m + 1) * h y := by
        intro y a
        have _ : IsProbabilityMeasure (M.S z y) := M.isProb_S z y
        have hint_id : Integrable (fun r : ℝ ↦ M.γ ^ m * r) (M.S z y) :=
          (M.integrable_id_S z y).const_mul (M.γ ^ m)
        dsimp only [g]
        rw [integral_add hint_id (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
          FiniteMDP.meanReward_def]
      simp_rw [hslice_eq, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
        mul_add, Finset.sum_add_distrib]
      rw [FiniteMDP.instantReward_def, FiniteMDP.transEval_def,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ by ring
      · refine Finset.sum_congr rfl fun y _ ↦ by rw [pow_succ]; ring
    have hkernel_le : ∀ u : (i : Finset.Iic m) → EpisodeStep X A,
        ∫ p, g p ∂(M.policyStepKernel pol m u) ≤
          M.γ ^ m * (M.bellmanOp^[k + 1] 0) (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1.1 := by
      intro u
      rw [hkernel_eval u, Function.iterate_succ_apply']
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.γ_nonneg _)
      rw [FiniteMDP.bellmanOp_def]
      set z := (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1
      exact Finset.le_sup'
        (f := fun a : A z.1 ↦ M.instantReward ⟨z.1, a⟩ + M.γ * M.transEval h ⟨z.1, a⟩)
        (Finset.mem_univ z.2)
    have _ : IsProbabilityMeasure (μ.map (frestrictLe m)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe m).aemeasurable).2 inferInstance
    let lhsFn : ((i : Finset.Iic m) → EpisodeStep X A) → ℝ := fun u ↦
      M.γ ^ m * (M.instantReward (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1 +
        M.γ * M.transEval h (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1)
    let rhsFn : ((i : Finset.Iic m) → EpisodeStep X A) → ℝ := fun u ↦
      M.γ ^ m * (M.bellmanOp^[k + 1] 0) (u ⟨m, Finset.mem_Iic.2 le_rfl⟩).1.1
    have hlhs_int : Integrable lhsFn (μ.map (frestrictLe m)) := by
      have hmeas : Measurable lhsFn :=
        (Measurable.of_discrete (f := fun z : StateAction X A ↦
          M.γ ^ m * (M.instantReward z + M.γ * M.transEval h z))).comp
          (measurable_fst.comp (measurable_pi_apply (⟨m, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic m)))
      obtain ⟨z₀⟩ := nonempty_stateAction (X := X) (A := A)
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        (Finset.univ.sup' ⟨z₀, Finset.mem_univ z₀⟩ fun z : StateAction X A ↦
          ‖M.γ ^ m * (M.instantReward z + M.γ * M.transEval h z)‖) (ae_of_all _ fun u ↦ ?_)
      exact Finset.le_sup' (f := fun z : StateAction X A ↦
        ‖M.γ ^ m * (M.instantReward z + M.γ * M.transEval h z)‖) (Finset.mem_univ _)
    have hrhs_meas : Measurable rhsFn :=
      (Measurable.of_discrete (f := fun z : StateAction X A ↦
        M.γ ^ m * (M.bellmanOp^[k + 1] 0) z.1)).comp
        (measurable_fst.comp (measurable_pi_apply (⟨m, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic m)))
    have hrhs_int : Integrable rhsFn (μ.map (frestrictLe m)) := by
      obtain ⟨z₀⟩ := nonempty_stateAction (X := X) (A := A)
      refine Integrable.of_bound hrhs_meas.aestronglyMeasurable
        (Finset.univ.sup' ⟨z₀, Finset.mem_univ z₀⟩ fun z : StateAction X A ↦
          ‖M.γ ^ m * (M.bellmanOp^[k + 1] 0) z.1‖) (ae_of_all _ fun u ↦ ?_)
      exact Finset.le_sup' (f := fun z : StateAction X A ↦
        ‖M.γ ^ m * (M.bellmanOp^[k + 1] 0) z.1‖) (Finset.mem_univ _)
    calc ∫ w, M.γ ^ m * (w (m + 1)).2 ∂μ +
            ∫ w, (∑ t ∈ Finset.Ico (m + 1) N, M.γ ^ t * (w (t + 1)).2) ∂μ
        ≤ ∫ w, g (w (m + 1)) ∂μ := hstep1
      _ = ∫ u, (∫ p, g p ∂(M.policyStepKernel pol m u)) ∂(μ.map (frestrictLe m)) := hsucc
      _ = ∫ u, lhsFn u ∂(μ.map (frestrictLe m)) :=
          integral_congr_ae (ae_of_all _ hkernel_eval)
      _ ≤ ∫ u, rhsFn u ∂(μ.map (frestrictLe m)) :=
          integral_mono hlhs_int hrhs_int fun u ↦ by
            dsimp only [lhsFn, rhsFn]
            rw [← hkernel_eval u]
            exact hkernel_le u
      _ = ∫ w, M.γ ^ m * (M.bellmanOp^[k + 1] 0) (w m).1.1 ∂μ := by
          rw [integral_map (measurable_frestrictLe m).aemeasurable hrhs_meas.aestronglyMeasurable]
          rfl

/-- For every general history-dependent policy `pol`, horizon `N`, and state `x`,
$V_\Pi^N(x) \le \mathcal{T}^N(\mathbf{0})(x)$. -/
theorem FiniteMDP.truncValuePolicy_le_bellmanOp_iterate
    (pol : Policy X A) (N : ℕ) (x : X) :
    M.truncValuePolicy pol N x ≤ M.bellmanOp^[N] 0 x := by
  have h := trunc_tail_integral_le_bellmanOp_iterate M pol x N N le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.Ico_zero_eq_range] at h
  rw [FiniteMDP.truncValuePolicy_def]
  simp_rw [FiniteMDP.truncReward_def]
  exact h.trans_eq (integral_eval_zero_state_episodeLaw M x pol (M.bellmanOp^[N] 0))

/-- For any fixed point `f` of `M.bellmanOp`, any general policy `pol`, and any state `x`,
$V_\Pi(x) \le f(x)$. -/
theorem FiniteMDP.valuePolicy_le_fixedPoint {f : X → ℝ} (hf : M.bellmanOp f = f)
    (pol : Policy X A) (x : X) :
    M.valuePolicy pol x ≤ f x := by
  have ht1 : Tendsto (fun N ↦ M.truncValuePolicy pol N x) atTop (𝓝 (M.valuePolicy pol x)) :=
    M.tendsto_truncValuePolicy pol x
  have ht2 : Tendsto (fun N ↦ M.bellmanOp^[N] 0 x) atTop (𝓝 (f x)) :=
    (tendsto_pi_nhds.1 (M.tendsto_bellmanOp_iterate hf)) x
  exact le_of_tendsto_of_tendsto ht1 ht2
    (Filter.Eventually.of_forall fun N ↦ M.truncValuePolicy_le_bellmanOp_iterate pol N x)

/-- For any fixed point `f` of `M.bellmanOp` and any state `x`, $V^*(x) \le f(x)$. -/
theorem FiniteMDP.optValue_le_fixedPoint {f : X → ℝ} (hf : M.bellmanOp f = f) (x : X) :
    M.optValue x ≤ f x := by
  rw [FiniteMDP.optValue_def]
  have hne : (Set.range fun pol : Policy X A ↦ M.valuePolicy pol x).Nonempty := by
    let pol₀ : Policy X A := fun _ h ↦ PMF.pure (Classical.arbitrary (A h.2))
    exact ⟨M.valuePolicy pol₀ x, pol₀, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨pol, rfl⟩
  exact M.valuePolicy_le_fixedPoint hf pol x

private lemma valueSM_eq_fixedPoint_of_isArgmaxSupported
    {f : X → ℝ} (hf : M.bellmanOp f = f) {πStar : SMPolicy X A}
    (hπ : IsArgmaxSupported (fun z : StateAction X A ↦ M.instantReward z + M.γ * M.transEval f z)
      πStar) :
    M.valueSM πStar = f := by
  have hfix : M.policyBellmanOp πStar f = f := by
    ext x
    rw [FiniteMDP.policyBellmanOp_def, FiniteMDP.policyReward_def,
      M.policyTransEval_eq_sum_transEval, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum :
        ∑ a : A x, (M.instantReward ⟨x, a⟩ * (πStar x a).toReal +
            M.γ * ((πStar x a).toReal * M.transEval f ⟨x, a⟩)) =
          ∑ a : A x, (M.instantReward ⟨x, a⟩ + M.γ * M.transEval f ⟨x, a⟩) *
            (πStar x a).toReal :=
      Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum, sum_mul_eq_sup'_of_support_subset_argmaxSet _ (πStar x)
      ((isArgmaxSupported_iff _ _).1 hπ x), ← FiniteMDP.bellmanOp_def, hf]
  exact (M.eq_valueSM_of_policyBellmanOp_fixedPoint πStar hfix).symm

/-- `M.optValue` is the unique fixed point of `M.bellmanOp`. -/
theorem FiniteMDP.optValue_eq_bellmanOp_fixedPoint :
    M.bellmanOp M.optValue = M.optValue ∧
      ∀ f : X → ℝ, M.bellmanOp f = f → f = M.optValue := by
  obtain ⟨f, hf, huniq⟩ := M.existsUnique_fixedPoint_bellmanOp
  obtain ⟨πStar, hπ⟩ := exists_smPolicy_isArgmaxSupported
    (fun z : StateAction X A ↦ M.instantReward z + M.γ * M.transEval f z)
  have hv_eq : M.valueSM πStar = f := valueSM_eq_fixedPoint_of_isArgmaxSupported M hf hπ
  have hopt_eq : M.optValue = f := by
    ext x
    refine le_antisymm (M.optValue_le_fixedPoint hf x) ?_
    rw [← hv_eq]
    exact M.valueSM_le_optValue πStar x
  refine ⟨by rw [hopt_eq, hf], fun g hg ↦ by rw [hopt_eq]; exact huniq g hg⟩

/-- Every stationary Markov policy `πStar` supported on $\mathrm{arg\,max} Q^*(x, \cdot)$ is
optimal: $V_{\pi^*}(x) = V^*(x)$ for all $x$. -/
theorem FiniteMDP.valueSM_eq_optValue_of_isArgmaxSupported
    {πStar : SMPolicy X A} (hπ : IsArgmaxSupported M.optQValue πStar) (x : X) :
    M.valueSM πStar x = M.optValue x := by
  have hq :
      M.optQValue =
        fun z : StateAction X A ↦ M.instantReward z + M.γ * M.transEval M.optValue z :=
    funext M.optQValue_def
  rw [hq] at hπ
  exact congrFun (valueSM_eq_fixedPoint_of_isArgmaxSupported M
    M.optValue_eq_bellmanOp_fixedPoint.1 hπ) x

/-- Existence of an argmax-supported optimal stationary Markov policy. -/
theorem FiniteMDP.exists_optimal_smPolicy :
    ∃ πStar : SMPolicy X A,
      IsArgmaxSupported M.optQValue πStar ∧ ∀ x : X, M.valueSM πStar x = M.optValue x := by
  obtain ⟨πStar, hπ⟩ := exists_smPolicy_isArgmaxSupported M.optQValue
  exact ⟨πStar, hπ, M.valueSM_eq_optValue_of_isArgmaxSupported hπ⟩

/-- Upper bound $Q_\pi(z) \le Q^*(z)$ for every stationary Markov policy `π` and every
state-action pair `z`. -/
theorem FiniteMDP.qValueSM_le_optQValue (π : SMPolicy X A) (z : StateAction X A) :
    M.qValueSM π z ≤ M.optQValue z := by
  rw [FiniteMDP.qValueSM_def, FiniteMDP.optQValue_def,
    FiniteMDP.transEval_def, FiniteMDP.transEval_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ M.γ_nonneg)
  exact Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (M.valueSM_le_optValue π y) ENNReal.toReal_nonneg

/-- Policy evaluation identities for `V_π`:
$V_\pi(x) = r_\pi(x) + \gamma P_\pi V_\pi(x) = \sum_{a \in \mathcal{A}_x} Q_\pi(x, a)\,\pi(x, a)$.
-/
theorem FiniteMDP.valueSM_bellman_identities (π : SMPolicy X A) (x : X) :
    M.valueSM π x = M.policyReward π x + M.γ * M.policyTransEval π (M.valueSM π) x ∧
      M.valueSM π x = ∑ a : A x, M.qValueSM π ⟨x, a⟩ * (π x a).toReal :=
  ⟨M.valueSM_eq_policyBellman π x, M.valueSM_eq_sum_qValueSM π x⟩

/-- Policy evaluation identities for `Q_π`:
$Q_\pi(x, a) = r(x, a) + \gamma \sum_{(y, b) \in \mathcal{Z}} P(x, a, y)\,\pi(y, b)\,Q_\pi(y, b)
= r(x, a) + \gamma \sum_{y \in \mathcal{X}} P(x, a, y)\,V_\pi(y)$. -/
theorem FiniteMDP.qValueSM_bellman_identities (π : SMPolicy X A) (z : StateAction X A) :
    M.qValueSM π z =
        M.instantReward z +
          M.γ * ∑ z' : StateAction X A,
            (M.P z z'.1).toReal * (π z'.1 z'.2).toReal * M.qValueSM π z' ∧
      M.qValueSM π z = M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.valueSM π y := by
  have h2 :
      M.qValueSM π z = M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.valueSM π y := by
    rw [FiniteMDP.qValueSM_def, FiniteMDP.transEval_def]
  refine ⟨?_, h2⟩
  rw [h2]
  congr 2
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [M.valueSM_eq_sum_qValueSM π y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- If `πStar` is argmax-supported for `M.optQValue`, then $Q_{\pi^*} = Q^*$. -/
theorem FiniteMDP.qValueSM_eq_optQValue_of_isArgmaxSupported
    {πStar : SMPolicy X A} (hπ : IsArgmaxSupported M.optQValue πStar) :
    M.qValueSM πStar = M.optQValue := by
  ext z
  rw [FiniteMDP.qValueSM_def, FiniteMDP.optQValue_def]
  have hv : M.valueSM πStar = M.optValue := funext (M.valueSM_eq_optValue_of_isArgmaxSupported hπ)
  rw [hv]

/-- Optimal value expressed as the maximum of `Q^*`:
$V^*(x) = \max_{a \in \mathcal{A}_x} Q^*(x, a)$ for all $x \in \mathcal{X}$. -/
theorem FiniteMDP.optValue_eq_max_optQValue (x : X) :
    M.optValue x = Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ M.optQValue ⟨x, a⟩ := by
  have hfix := congrFun M.optValue_eq_bellmanOp_fixedPoint.1 x
  rw [← hfix, FiniteMDP.bellmanOp_def]
  simp_rw [FiniteMDP.optQValue_def]

/-- Bellman optimality equations for `Q^*`:
$Q^*(x, a) = r(x, a) + \gamma \sum_{y \in \mathcal{X}} P(x, a, y)
\max_{b \in \mathcal{A}_y} Q^*(y, b)$
and $Q^*(x, a) = r(x, a) + \gamma \sum_{y \in \mathcal{X}} P(x, a, y)\,V^*(y)$. -/
theorem FiniteMDP.optQValue_bellman (z : StateAction X A) :
    M.optQValue z =
        M.instantReward z +
          M.γ * ∑ y : X, (M.P z y).toReal *
            (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ M.optQValue ⟨y, b⟩) ∧
      M.optQValue z = M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.optValue y := by
  have h2 : M.optQValue z = M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.optValue y := by
    rw [FiniteMDP.optQValue_def, FiniteMDP.transEval_def]
  refine ⟨?_, h2⟩
  rw [h2]
  simp_rw [M.optValue_eq_max_optQValue]

/-- Full characterization of optimal stationary Markov policies, policy evaluation identities, and
Bellman optimality equations for `V^*` and `Q^*`. -/
theorem FiniteMDP.optimal_policy_characterization :
    (∀ πStar : SMPolicy X A, IsArgmaxSupported M.optQValue πStar →
      ∀ x : X, M.valueSM πStar x = M.optValue x) ∧
    (∀ π : SMPolicy X A,
      (∀ z : StateAction X A, M.qValueSM π z ≤ M.optQValue z) ∧
      (∀ x : X,
        M.valueSM π x = M.policyReward π x + M.γ * M.policyTransEval π (M.valueSM π) x ∧
        M.valueSM π x = ∑ a : A x, M.qValueSM π ⟨x, a⟩ * (π x a).toReal) ∧
      (∀ z : StateAction X A,
        M.qValueSM π z =
          M.instantReward z +
            M.γ * ∑ z' : StateAction X A,
              (M.P z z'.1).toReal * (π z'.1 z'.2).toReal * M.qValueSM π z' ∧
        M.qValueSM π z =
          M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.valueSM π y)) ∧
    ((∀ πStar : SMPolicy X A, IsArgmaxSupported M.optQValue πStar →
      M.qValueSM πStar = M.optQValue) ∧
      (∀ x : X,
        M.optValue x = Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ M.optQValue ⟨x, a⟩) ∧
      (∀ z : StateAction X A,
        M.optQValue z =
          M.instantReward z +
            M.γ * ∑ y : X, (M.P z y).toReal *
              (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ M.optQValue ⟨y, b⟩) ∧
        M.optQValue z =
          M.instantReward z + M.γ * ∑ y : X, (M.P z y).toReal * M.optValue y)) :=
  ⟨fun _ hπ x ↦ M.valueSM_eq_optValue_of_isArgmaxSupported hπ x,
    fun π ↦ ⟨M.qValueSM_le_optQValue π, M.valueSM_bellman_identities π,
      M.qValueSM_bellman_identities π⟩,
    ⟨fun _ hπ ↦ M.qValueSM_eq_optQValue_of_isArgmaxSupported hπ,
      M.optValue_eq_max_optQValue, M.optQValue_bellman⟩⟩

end OptimalPolicyProof

end Papers.arxiv_2501_08800
