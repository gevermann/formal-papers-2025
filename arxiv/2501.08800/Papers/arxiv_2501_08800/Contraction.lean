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

public import PaperLib.Probability.StochasticApproximation.AsynchronousContractionExt
public import Papers.arxiv_2501_08800.OptimalPolicy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Greedy Policies, Contraction Estimate, and Value-Convergence Bridge

This module formalizes Section 3 (`\label{cont}`, Lemma 9 `\label{contr}`) and the Step 1
value-convergence bridge and contraction interface in Section 5 of Sylvain
Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the Monte-Carlo
First-Visit Algorithm* (`arXiv:2501.08800`):

1. **Greedy and $\varepsilon$-greedy policies**: `greedyPolicy` ($\pi_q$) and `epsGreedyPolicy`
   ($\pi^\varepsilon_q$), evaluation identities, exploration lower bounds, the $\ell^1$ distance
   bound $\|\pi_q(x, \cdot) - \pi^\varepsilon_q(x, \cdot)\|_1 \le 2\varepsilon(x)$, and
   measurability of random $\varepsilon$-greedy policies.
2. **Contraction operator and Lemma 9**: `FiniteMDP.evalGreedyOp`
   ($\mathcal{H}(\varepsilon, q) = Q_{\pi^\varepsilon_q}$), coordinatewise upper bound
   $\mathcal{H}(\varepsilon, q) \le Q^*$, fixed-point identity $\mathcal{H}(0, Q^*) = Q^*$, the
   asymmetric $\ell^\infty$ contraction bound `FiniteMDP.norm_evalGreedyOp_sub_optQValue_le`, and
   the bridge `FiniteMDP.isOneSidedAsyncContraction_evalGreedyAsyncOp` into
   `ProbabilityTheory.IsOneSidedAsyncContraction` for $\gamma < 1/2$.
3. **Step 1 value convergence and erratum witness**: eventual `argmaxSet` inclusion under
   $q_k \to q^*$, convergence $V_{\pi^{\varepsilon_k}_{q_k}}(x) \to V^*(x)$ when
   $\varepsilon_k \to 0$ and $q_k \to Q^*$, and a counterexample witnessing the mismatch in an
   intermediate algebraic identity in Step 1 of the proof of Theorem 3.

## Main declarations

* `Papers.arxiv_2501_08800.greedyPolicy`, `Papers.arxiv_2501_08800.epsGreedyPolicy`,
  `Papers.arxiv_2501_08800.epsGreedyPolicy_pos_of_pos`,
  `Papers.arxiv_2501_08800.l1_dist_greedyPolicy_epsGreedyPolicy_le`,
  `Papers.arxiv_2501_08800.measurable_epsGreedyPolicy_apply`.
* `Papers.arxiv_2501_08800.maxActionEps`, `Papers.arxiv_2501_08800.FiniteMDP.evalGreedyOp`,
  `Papers.arxiv_2501_08800.FiniteMDP.norm_evalGreedyOp_sub_optQValue_le`,
  `Papers.arxiv_2501_08800.FiniteMDP.evalGreedyAsyncOp`,
  `Papers.arxiv_2501_08800.FiniteMDP.isOneSidedAsyncContraction_evalGreedyAsyncOp`.
* `Papers.arxiv_2501_08800.argmaxSet_subset_of_close`,
  `Papers.arxiv_2501_08800.eventually_argmaxSet_subset_of_tendsto`,
  `Papers.arxiv_2501_08800.FiniteMDP.tendsto_evalGreedyOp_of_tendsto`,
  `Papers.arxiv_2501_08800.FiniteMDP.tendsto_valueSM_epsGreedyPolicy_of_tendsto`,
  `Papers.arxiv_2501_08800.exists_counterexample_step1_intermediate_eq`.

## Source correspondence

* Subsection 2.3 (`\eqref{gg1}`, greedy policy $\pi_q$) in
  `3revision.tex` (lines 387–430).
* Section 3 (`\label{cont}`, Lemma 9 `\label{contr}`) in `3revision.tex` (lines 735–825).
* Section 5 (`\label{convgen}`, Proof of Theorem 3 Step 1 and Step 2 contraction bridge) in
  `3revision.tex` (lines 1051–1097).

## Formalization Notes

* In `3revision.tex` (lines 1064–1066, Step 1 of the proof of
  Theorem 3), the intermediate identity
  $V_{\hat\pi^k}(x) = \frac{\varepsilon_k(x)}{|\mathcal{A}_x|} \sum_a Q_{\hat\pi^k}(x, a)
  + (1 - \varepsilon_k(x)) \max_a Q_{\hat\pi^k}(x, a)$ does not hold in general because
  $\hat\pi^k = \pi^{\varepsilon_k}_{\hat Q^k}$ concentrates its greedy mass on
  $\mathrm{arg\,max}\,\hat Q^k(x, \cdot)$ rather than
  $\mathrm{arg\,max}\,Q_{\hat\pi^k}(x, \cdot)$; see
  `exists_counterexample_step1_intermediate_eq`. The claimed Step 1 conclusion
  $V_{\hat\pi^k}(x) \to V^*(x)$ remains valid and is proved in
  `FiniteMDP.tendsto_valueSM_epsGreedyPolicy_of_tendsto` via eventual `argmaxSet` inclusion and
  Lemma 9.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Greedy and $\varepsilon$-greedy stationary Markov policies -/

section GreedyPolicies

variable {X : Type*} {A : X → Type*} [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]

private lemma sum_coe_indicator_const {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (c : M) :
    ∑ a : ι, (s : Set ι).indicator (fun _ ↦ c) a = s.card • c := by
  classical
  calc ∑ a : ι, (s : Set ι).indicator (fun _ ↦ c) a
      = ∑ a : ι, if a ∈ s then c else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ s <;> simp [ha]
    _ = ∑ a ∈ s, c := by simp [Finset.sum_ite_mem]
    _ = s.card • c := Finset.sum_const c

/-- The $q$-greedy stationary Markov policy
$\pi_q(x, a) = \mathbf{1}_{\{a \in \mathrm{arg\,max}\,q(x, \cdot)\}} /
|\mathrm{arg\,max}\,q(x, \cdot)|$. -/
def greedyPolicy (q : StateAction X A → ℝ) : SMPolicy X A := fun x ↦
  let s : Finset (A x) := argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  PMF.ofFintype ((s : Set (A x)).indicator fun _ ↦ (s.card : ℝ≥0∞)⁻¹) (by
    rw [sum_coe_indicator_const, nsmul_eq_mul]
    have hne : (s.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).card_pos.ne'
    exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top s.card))

/-- Pointwise evaluation of `greedyPolicy q` in `ℝ≥0∞`. -/
lemma greedyPolicy_apply (q : StateAction X A → ℝ) (x : X) (a : A x) :
    greedyPolicy q x a =
      ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩) : Set (A x)).indicator
        (fun _ ↦ ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩)).card : ℝ≥0∞)⁻¹)) a := by
  simp [greedyPolicy]

/-- On an action in `argmaxSet`, `greedyPolicy q x a` equals the reciprocal cardinality. -/
lemma greedyPolicy_apply_of_mem {q : StateAction X A → ℝ} {x : X} {a : A x}
    (ha : a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩)) :
    greedyPolicy q x a = ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩)).card : ℝ≥0∞)⁻¹ := by
  rw [greedyPolicy_apply, Set.indicator_of_mem (Finset.mem_coe.2 ha)]

/-- Outside `argmaxSet`, `greedyPolicy q x a` vanishes. -/
lemma greedyPolicy_apply_of_notMem {q : StateAction X A → ℝ} {x : X} {a : A x}
    (ha : a ∉ argmaxSet (fun b : A x ↦ q ⟨x, b⟩)) :
    greedyPolicy q x a = 0 := by
  rw [greedyPolicy_apply, Set.indicator_of_notMem (mt Finset.mem_coe.1 ha)]

/-- Real-valued pointwise evaluation of `greedyPolicy q`. -/
lemma greedyPolicy_apply_toReal (q : StateAction X A → ℝ) (x : X) (a : A x) :
    (greedyPolicy q x a).toReal =
      ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩) : Set (A x)).indicator
        (fun _ ↦ ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩)).card : ℝ)⁻¹)) a := by
  by_cases ha : a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  · rw [greedyPolicy_apply_of_mem ha, Set.indicator_of_mem (Finset.mem_coe.2 ha),
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [greedyPolicy_apply_of_notMem ha, Set.indicator_of_notMem (mt Finset.mem_coe.1 ha),
      ENNReal.toReal_zero]

/-- `greedyPolicy q` is supported on `argmaxSet (fun b ↦ q ⟨x, b⟩)` at every state `x`. -/
theorem isArgmaxSupported_greedyPolicy (q : StateAction X A → ℝ) :
    IsArgmaxSupported q (greedyPolicy q) := by
  rw [isArgmaxSupported_iff_forall_ne_zero]
  intro x a hne
  by_contra hnot
  exact hne (greedyPolicy_apply_of_notMem hnot)

/-- Averaging `q ⟨x, ·⟩` against `greedyPolicy q x` yields the maximum of `q ⟨x, ·⟩`. -/
theorem sum_greedyPolicy_mul_eq_sup' (q : StateAction X A → ℝ) (x : X) :
    ∑ a : A x, q ⟨x, a⟩ * (greedyPolicy q x a).toReal =
      Finset.univ.sup' Finset.univ_nonempty fun b : A x ↦ q ⟨x, b⟩ :=
  sum_mul_eq_sup'_of_support_subset_argmaxSet _ (greedyPolicy q x)
    ((isArgmaxSupported_iff _ _).1 (isArgmaxSupported_greedyPolicy q) x)

private def epsGreedyWeight (ε : X → ℝ) (q : StateAction X A → ℝ) (x : X) (a : A x) : ℝ :=
  let e := max 0 (min 1 (ε x))
  let s : Finset (A x) := argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  e / (Fintype.card (A x) : ℝ) + (s : Set (A x)).indicator (fun _ ↦ (1 - e) / (s.card : ℝ)) a

omit [∀ x, Nonempty (A x)] in
private lemma epsGreedyWeight_nonneg (ε : X → ℝ) (q : StateAction X A → ℝ) (x : X) (a : A x) :
    0 ≤ epsGreedyWeight ε q x a :=
  add_nonneg (div_nonneg (le_max_left 0 _) (Nat.cast_nonneg _))
    (Set.indicator_nonneg (fun _ _ ↦
      div_nonneg (sub_nonneg.2 (max_le zero_le_one (min_le_left 1 _))) (Nat.cast_nonneg _)) a)

private lemma sum_epsGreedyWeight_eq_one (ε : X → ℝ) (q : StateAction X A → ℝ) (x : X) :
    ∑ a : A x, epsGreedyWeight ε q x a = 1 := by
  set e := max 0 (min 1 (ε x))
  set s : Finset (A x) := argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  have hcardA : (Fintype.card (A x) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := A x)).ne'
  have hcardS : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).card_pos.ne'
  change ∑ a : A x,
      (e / (Fintype.card (A x) : ℝ) +
        (s : Set (A x)).indicator (fun _ ↦ (1 - e) / (s.card : ℝ)) a) = 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_coe_indicator_const, nsmul_eq_mul, mul_div_cancel₀ _ hcardA, mul_div_cancel₀ _ hcardS]
  ring

/-- The $\varepsilon$-greedy stationary Markov policy
$\pi^\varepsilon_q(x, a) = \frac{\varepsilon(x)}{|\mathcal{A}_x|} +
\mathbf{1}_{\{a \in \mathrm{arg\,max}\,q(x, \cdot)\}}
\frac{1 - \varepsilon(x)}{|\mathrm{arg\,max}\,q(x, \cdot)|}$,
clamping $\varepsilon(x)$ internally to $[0, 1]$ so the policy is always a valid `PMF`. -/
def epsGreedyPolicy (ε : X → ℝ) (q : StateAction X A → ℝ) : SMPolicy X A := fun x ↦
  PMF.ofFintype (fun a : A x ↦ ENNReal.ofReal (epsGreedyWeight ε q x a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ epsGreedyWeight_nonneg ε q x a),
      sum_epsGreedyWeight_eq_one, ENNReal.ofReal_one])

/-- Pointwise evaluation of `epsGreedyPolicy ε q` in `ℝ≥0∞` (with clamped exploration rate). -/
lemma epsGreedyPolicy_apply (ε : X → ℝ) (q : StateAction X A → ℝ) (x : X) (a : A x) :
    epsGreedyPolicy ε q x a =
      ENNReal.ofReal (max 0 (min 1 (ε x)) / (Fintype.card (A x) : ℝ) +
        ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩) : Set (A x)).indicator
          (fun _ ↦ (1 - max 0 (min 1 (ε x))) /
            ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩)).card : ℝ))) a) := by
  simp [epsGreedyPolicy, epsGreedyWeight]

/-- Real-valued pointwise evaluation of `epsGreedyPolicy ε q` when `ε x ∈ Set.Icc 0 1`. -/
lemma epsGreedyPolicy_apply_toReal {ε : X → ℝ} {x : X} (hε : ε x ∈ Set.Icc 0 1)
    (q : StateAction X A → ℝ) (a : A x) :
    (epsGreedyPolicy ε q x a).toReal =
      ε x / (Fintype.card (A x) : ℝ) +
        ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩) : Set (A x)).indicator
          (fun _ ↦ (1 - ε x) / ((argmaxSet (fun b : A x ↦ q ⟨x, b⟩)).card : ℝ))) a := by
  have hcl : max 0 (min 1 (ε x)) = ε x := by rw [min_eq_right hε.2, max_eq_right hε.1]
  change (ENNReal.ofReal (epsGreedyWeight ε q x a)).toReal = _
  rw [ENNReal.toReal_ofReal (epsGreedyWeight_nonneg ε q x a)]
  simp only [epsGreedyWeight, hcl]

/-- Convex-combination identity relating `epsGreedyPolicy` to the uniform distribution and
`greedyPolicy` when `ε x ∈ Set.Icc 0 1`. -/
lemma epsGreedyPolicy_apply_toReal_eq_convex {ε : X → ℝ} {x : X} (hε : ε x ∈ Set.Icc 0 1)
    (q : StateAction X A → ℝ) (a : A x) :
    (epsGreedyPolicy ε q x a).toReal =
      ε x / (Fintype.card (A x) : ℝ) + (1 - ε x) * (greedyPolicy q x a).toReal := by
  rw [epsGreedyPolicy_apply_toReal hε q a, greedyPolicy_apply_toReal q x a]
  congr 1
  by_cases ha : a ∈ argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  · simp [Set.indicator_of_mem (Finset.mem_coe.2 ha), div_eq_mul_inv]
  · simp [Set.indicator_of_notMem (mt Finset.mem_coe.1 ha)]

/-- Setting the exploration rate to `0` recovers `greedyPolicy`. -/
@[simp] lemma epsGreedyPolicy_zero (q : StateAction X A → ℝ) :
    epsGreedyPolicy 0 q = greedyPolicy q := by
  funext x
  ext a
  rw [epsGreedyPolicy_apply, greedyPolicy_apply]
  have hcl : max (0 : ℝ) (min 1 ((0 : X → ℝ) x)) = 0 := by simp
  rw [hcl, zero_div, zero_add, sub_zero]
  set s : Finset (A x) := argmaxSet (fun b : A x ↦ q ⟨x, b⟩)
  by_cases ha : a ∈ s
  · have hpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast (argmaxSet_nonempty (fun b : A x ↦ q ⟨x, b⟩)).card_pos
    rw [Set.indicator_of_mem (Finset.mem_coe.2 ha), Set.indicator_of_mem (Finset.mem_coe.2 ha),
      one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  · rw [Set.indicator_of_notMem (mt Finset.mem_coe.1 ha),
      Set.indicator_of_notMem (mt Finset.mem_coe.1 ha), ENNReal.ofReal_zero]

/-- Exploration lower bound `ε x / |A x| ≤ (epsGreedyPolicy ε q x a).toReal` for
`ε x ∈ Set.Icc 0 1`. -/
lemma div_card_le_epsGreedyPolicy_toReal {ε : X → ℝ} {x : X} (hε : ε x ∈ Set.Icc 0 1)
    (q : StateAction X A → ℝ) (a : A x) :
    ε x / (Fintype.card (A x) : ℝ) ≤ (epsGreedyPolicy ε q x a).toReal := by
  rw [epsGreedyPolicy_apply_toReal_eq_convex hε q a]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hε.2) ENNReal.toReal_nonneg)

/-- Strict positivity and uniform exploration lower bound for `epsGreedyPolicy` whenever
`0 < ε x ≤ 1`. -/
theorem epsGreedyPolicy_pos_of_pos {ε : X → ℝ} {x : X} (hε_pos : 0 < ε x) (hε_le : ε x ≤ 1)
    (q : StateAction X A → ℝ) (a : A x) :
    0 < epsGreedyPolicy ε q x a ∧
      ε x / (Fintype.card (A x) : ℝ) ≤ (epsGreedyPolicy ε q x a).toReal := by
  have hle := div_card_le_epsGreedyPolicy_toReal ⟨hε_pos.le, hε_le⟩ q a
  have hcard : (0 : ℝ) < (Fintype.card (A x) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A x)
  exact ⟨(ENNReal.toReal_pos_iff.1 (lt_of_lt_of_le (div_pos hε_pos hcard) hle)).1, hle⟩

/-- Total-variation ($\ell^1$) distance bound between `greedyPolicy q` and `epsGreedyPolicy ε q`:
$\sum_{a \in \mathcal{A}_x} |\pi_q(x, a) - \pi^\varepsilon_q(x, a)| \le 2 \varepsilon(x)$. -/
theorem l1_dist_greedyPolicy_epsGreedyPolicy_le {ε : X → ℝ} {x : X} (hε : ε x ∈ Set.Icc 0 1)
    (q : StateAction X A → ℝ) :
    ∑ a : A x, |(greedyPolicy q x a).toReal - (epsGreedyPolicy ε q x a).toReal| ≤ 2 * ε x := by
  have hcard : (Fintype.card (A x) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := A x)).ne'
  calc ∑ a : A x, |(greedyPolicy q x a).toReal - (epsGreedyPolicy ε q x a).toReal|
      ≤ ∑ a : A x, ε x * ((greedyPolicy q x a).toReal + 1 / (Fintype.card (A x) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [epsGreedyPolicy_apply_toReal_eq_convex hε q a]
        have hsub :
            (greedyPolicy q x a).toReal -
                (ε x / (Fintype.card (A x) : ℝ) + (1 - ε x) * (greedyPolicy q x a).toReal) =
              ε x * ((greedyPolicy q x a).toReal - 1 / (Fintype.card (A x) : ℝ)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hε.1]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) hε.1
        rw [abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]
    _ = ε x * (∑ a : A x, (greedyPolicy q x a).toReal +
          ∑ _a : A x, (1 : ℝ) / (Fintype.card (A x) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * ε x := by
        rw [PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one_div_cancel hcard]
        ring

private lemma measurable_epsGreedyPolicy_apply_aux {Ω : Type*} [MeasurableSpace Ω]
    {ε : Ω → X → ℝ} {q : Ω → StateAction X A → ℝ}
    (hε : ∀ x, Measurable (fun ω ↦ ε ω x))
    (hq : ∀ z, Measurable (fun ω ↦ q ω z))
    (x : X) (a : A x) :
    Measurable (fun ω ↦ epsGreedyPolicy (ε ω) (q ω) x a) := by
  let S : A x → Set Ω := fun b ↦ ⋂ c : A x, {ω : Ω | q ω ⟨x, c⟩ ≤ q ω ⟨x, b⟩}
  have hS_meas : ∀ b : A x, MeasurableSet (S b) := fun b ↦
    MeasurableSet.iInter fun c ↦ measurableSet_le (hq ⟨x, c⟩) (hq ⟨x, b⟩)
  have hS_iff : ∀ (ω : Ω) (b : A x), ω ∈ S b ↔ b ∈ argmaxSet (fun c : A x ↦ q ω ⟨x, c⟩) :=
    fun ω b ↦ by rw [mem_argmaxSet_iff, Set.mem_iInter]; rfl
  let ind : A x → Ω → ℝ := fun b ↦ (S b).indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : ∀ b : A x, Measurable (ind b) := fun b ↦
    measurable_const.indicator (hS_meas b)
  let e : Ω → ℝ := fun ω ↦ max 0 (min 1 (ε ω x))
  have he_meas : Measurable e := measurable_const.max (measurable_const.min (hε x))
  have hcard_eq : ∀ ω : Ω,
      ((argmaxSet (fun c : A x ↦ q ω ⟨x, c⟩)).card : ℝ) = ∑ b : A x, ind b ω := fun ω ↦ by
    set s : Finset (A x) := argmaxSet (fun c : A x ↦ q ω ⟨x, c⟩)
    have hcongr : ∑ b : A x, ind b ω = ∑ b : A x, (s : Set (A x)).indicator (fun _ ↦ (1 : ℝ)) b :=
      Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [ind]
        by_cases hb : b ∈ s
        · rw [Set.indicator_of_mem ((hS_iff ω b).2 hb), Set.indicator_of_mem (Finset.mem_coe.2 hb)]
        · rw [Set.indicator_of_notMem (mt (hS_iff ω b).1 hb),
            Set.indicator_of_notMem (mt Finset.mem_coe.1 hb)]
    rw [hcongr, sum_coe_indicator_const, nsmul_eq_mul, mul_one]
  have hfun_eq : (fun ω ↦ epsGreedyPolicy (ε ω) (q ω) x a) =
      fun ω ↦ ENNReal.ofReal
        (e ω / (Fintype.card (A x) : ℝ) + ind a ω * ((1 - e ω) / ∑ b : A x, ind b ω)) := by
    funext ω
    rw [epsGreedyPolicy_apply, hcard_eq ω]
    congr 2
    dsimp only [ind, e]
    by_cases ha : a ∈ argmaxSet (fun c : A x ↦ q ω ⟨x, c⟩)
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 ha),
        Set.indicator_of_mem ((hS_iff ω a).2 ha), one_mul]
    · rw [Set.indicator_of_notMem (mt Finset.mem_coe.1 ha),
        Set.indicator_of_notMem (mt (hS_iff ω a).1 ha), zero_mul]
  rw [hfun_eq]
  exact ENNReal.measurable_ofReal.comp
    ((he_meas.div_const _).add
      ((hind_meas a).mul
        ((measurable_const.sub he_meas).div (Finset.measurable_sum Finset.univ fun b _ ↦
          hind_meas b))))

/-- Measurability of `ω ↦ epsGreedyPolicy (ε ω) (q ω) x a` with respect to an arbitrary
`σ`-algebra `m` on `Ω` whenever `ε` and `q` have `m`-measurable coordinates. -/
theorem measurable_epsGreedyPolicy_apply {Ω : Type*} {m : MeasurableSpace Ω}
    {ε : Ω → X → ℝ} {q : Ω → StateAction X A → ℝ}
    (hε : ∀ x, Measurable[m] (fun ω ↦ ε ω x))
    (hq : ∀ z, Measurable[m] (fun ω ↦ q ω z))
    (x : X) (a : A x) :
    Measurable[m] (fun ω ↦ epsGreedyPolicy (ε ω) (q ω) x a) :=
  @measurable_epsGreedyPolicy_apply_aux X A _ _ Ω m ε q hε hq x a

/-- Strong `m`-measurability of `ω ↦ (epsGreedyPolicy (ε ω) (q ω) x a).toReal`. -/
theorem stronglyMeasurable_epsGreedyPolicy_apply_toReal {Ω : Type*} {m : MeasurableSpace Ω}
    {ε : Ω → X → ℝ} {q : Ω → StateAction X A → ℝ}
    (hε : ∀ x, Measurable[m] (fun ω ↦ ε ω x))
    (hq : ∀ z, Measurable[m] (fun ω ↦ q ω z))
    (x : X) (a : A x) :
    StronglyMeasurable[m] (fun ω ↦ (epsGreedyPolicy (ε ω) (q ω) x a).toReal) :=
  (ENNReal.measurable_toReal.comp (measurable_epsGreedyPolicy_apply hε hq x a)).stronglyMeasurable

end GreedyPolicies

/-! ### Contraction estimate (Section 3, Lemma 9) and asynchronous contraction bridge -/

section ContractionEstimate

section MaxActionEps

variable {X : Type*} {A : X → Type*} [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]

/-- State-level exploration rate obtained by taking the actionwise maximum of a state-action
perturbation `η : StateAction X A → ℝ`. -/
def maxActionEps (η : StateAction X A → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ η ⟨x, a⟩

/-- Definitional unfolding of `maxActionEps`. -/
lemma maxActionEps_def (η : StateAction X A → ℝ) (x : X) :
    maxActionEps η x = Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ η ⟨x, a⟩ := by rfl

/-- When `η ⟨x, a⟩ = ε x` depends only on the state `x`, `maxActionEps` recovers `ε`. -/
@[simp] lemma maxActionEps_comp_fst (ε : X → ℝ) :
    maxActionEps (fun z : StateAction X A ↦ ε z.1) = ε := by
  funext x
  rw [maxActionEps_def]
  exact Finset.sup'_const Finset.univ_nonempty (ε x)

/-- If `η z ∈ [0, 1]` for all `z`, then `maxActionEps η x ∈ [0, 1]` for all `x`. -/
lemma maxActionEps_mem_Icc {η : StateAction X A → ℝ} (hη : ∀ z, η z ∈ Set.Icc 0 1) (x : X) :
    maxActionEps η x ∈ Set.Icc 0 1 := by
  rw [maxActionEps_def]
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (A x))
  exact ⟨(hη ⟨x, a₀⟩).1.trans (Finset.le_sup' (f := fun a : A x ↦ η ⟨x, a⟩) (Finset.mem_univ a₀)),
    Finset.sup'_le _ _ fun a _ ↦ (hη ⟨x, a⟩).2⟩

/-- The `ℓ^∞` norm of `maxActionEps η` does not exceed `‖η‖`. -/
lemma norm_maxActionEps_le [Fintype X] (η : StateAction X A → ℝ) :
    ‖maxActionEps η‖ ≤ ‖η‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg η)).2 fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_le, maxActionEps_def]
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (A x))
  exact ⟨((neg_le_neg (norm_le_pi_norm η ⟨x, a₀⟩)).trans (neg_abs_le _)).trans
      (Finset.le_sup' (f := fun a : A x ↦ η ⟨x, a⟩) (Finset.mem_univ a₀)),
    Finset.sup'_le _ _ fun a _ ↦ (le_abs_self _).trans (norm_le_pi_norm η ⟨x, a⟩)⟩

end MaxActionEps

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Policy evaluation of the $\varepsilon$-greedy policy:
$\mathcal{H}(\varepsilon, q)(x, a) = Q_{\pi^\varepsilon_q}(x, a)$. -/
def FiniteMDP.evalGreedyOp (ε : X → ℝ) (q : StateAction X A → ℝ) : StateAction X A → ℝ :=
  M.qValueSM (epsGreedyPolicy ε q)

/-- Definitional unfolding of `FiniteMDP.evalGreedyOp`. -/
lemma FiniteMDP.evalGreedyOp_def (ε : X → ℝ) (q : StateAction X A → ℝ) :
    M.evalGreedyOp ε q = M.qValueSM (epsGreedyPolicy ε q) := by rfl

/-- Pointwise evaluation of `FiniteMDP.evalGreedyOp`. -/
@[simp] lemma FiniteMDP.evalGreedyOp_apply (ε : X → ℝ) (q : StateAction X A → ℝ)
    (z : StateAction X A) :
    M.evalGreedyOp ε q z = M.qValueSM (epsGreedyPolicy ε q) z := by rfl

/-- Coordinatewise upper bound $\mathcal{H}(\varepsilon, q)(z) \le Q^*(z)$ (Lemma 9, first part).
-/
theorem FiniteMDP.evalGreedyOp_le_optQValue (ε : X → ℝ) (q : StateAction X A → ℝ)
    (z : StateAction X A) :
    M.evalGreedyOp ε q z ≤ M.optQValue z :=
  M.qValueSM_le_optQValue (epsGreedyPolicy ε q) z

/-- Exact fixed-point identity $\mathcal{H}(0, Q^*) = Q^*$. -/
@[simp] theorem FiniteMDP.evalGreedyOp_zero_optQValue :
    M.evalGreedyOp 0 M.optQValue = M.optQValue := by
  rw [FiniteMDP.evalGreedyOp_def, epsGreedyPolicy_zero]
  exact M.qValueSM_eq_optQValue_of_isArgmaxSupported (isArgmaxSupported_greedyPolicy M.optQValue)

/-- **Lemma 9**: asymmetric $\ell^\infty$ contraction estimate for
$\mathcal{H}(\varepsilon, q) = Q_{\pi^\varepsilon_q}$ around $Q^*$:
$$\|\mathcal{H}(\varepsilon, q) - Q^*\|_\infty \le \frac{\gamma}{1 - \gamma}
\bigl(\|Q^* - q\|_\infty + \|(q - Q^*)_+\|_\infty + 2\|Q^*\|_\infty \|\varepsilon\|_\infty\bigr).$$
-/
theorem FiniteMDP.norm_evalGreedyOp_sub_optQValue_le {ε : X → ℝ}
    (hε : ∀ x, ε x ∈ Set.Icc 0 1) (q : StateAction X A → ℝ) :
    ‖M.evalGreedyOp ε q - M.optQValue‖ ≤
      (M.γ / (1 - M.γ)) *
        (‖M.optQValue - q‖ + ‖(q - M.optQValue)⁺‖ + 2 * ‖M.optQValue‖ * ‖ε‖) := by
  set π : SMPolicy X A := epsGreedyPolicy ε q
  set π₀ : SMPolicy X A := greedyPolicy q
  set B : ℝ := ‖M.optQValue - q‖ + ‖(q - M.optQValue)⁺‖ + 2 * ‖M.optQValue‖ * ‖ε‖
  set Δ : X → ℝ := fun y ↦
    (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ M.optQValue ⟨y, b⟩) -
      ∑ b : A y, (π y b).toReal * M.optQValue ⟨y, b⟩
  have hΔ_le : ∀ y : X, Δ y ≤ B := fun y ↦ by
    set Δ₁ : ℝ :=
      (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ M.optQValue ⟨y, b⟩) -
        (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ q ⟨y, b⟩)
    set Δ₂ : ℝ :=
      (Finset.univ.sup' Finset.univ_nonempty fun b : A y ↦ q ⟨y, b⟩) -
        ∑ b : A y, q ⟨y, b⟩ * (π₀ y b).toReal
    set Δ₃ : ℝ := ∑ b : A y, (q ⟨y, b⟩ - M.optQValue ⟨y, b⟩) * (π₀ y b).toReal
    set Δ₄ : ℝ := ∑ b : A y, M.optQValue ⟨y, b⟩ * ((π₀ y b).toReal - (π y b).toReal)
    have hsplit : Δ y = Δ₁ + Δ₂ + Δ₃ + Δ₄ := by
      have h34 : Δ₃ + Δ₄ =
          ∑ b : A y, q ⟨y, b⟩ * (π₀ y b).toReal -
            ∑ b : A y, (π y b).toReal * M.optQValue ⟨y, b⟩ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      dsimp only [Δ, Δ₁, Δ₂]
      linarith [h34]
    have h1 : Δ₁ ≤ ‖M.optQValue - q‖ := by
      rw [sub_le_iff_le_add']
      refine Finset.sup'_le _ _ fun b _ ↦ ?_
      have hdiff : M.optQValue ⟨y, b⟩ - q ⟨y, b⟩ ≤ ‖M.optQValue - q‖ :=
        (le_abs_self _).trans (norm_le_pi_norm (M.optQValue - q) ⟨y, b⟩)
      have hqle : q ⟨y, b⟩ ≤ Finset.univ.sup' Finset.univ_nonempty fun c : A y ↦ q ⟨y, c⟩ :=
        Finset.le_sup' (f := fun c : A y ↦ q ⟨y, c⟩) (Finset.mem_univ b)
      linarith
    have h2 : Δ₂ = 0 := by dsimp only [Δ₂]; rw [sum_greedyPolicy_mul_eq_sup', sub_self]
    have h3 : Δ₃ ≤ ‖(q - M.optQValue)⁺‖ := by
      calc Δ₃ ≤ ∑ b : A y, ‖(q - M.optQValue)⁺‖ * (π₀ y b).toReal :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
              ((le_max_left _ 0).trans
                ((le_abs_self _).trans (norm_le_pi_norm (q - M.optQValue)⁺ ⟨y, b⟩)))
              ENNReal.toReal_nonneg
        _ = ‖(q - M.optQValue)⁺‖ := by
            rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    have h4 : Δ₄ ≤ 2 * ‖M.optQValue‖ * ‖ε‖ := by
      have hε_le : ε y ≤ ‖ε‖ := (le_abs_self (ε y)).trans (norm_le_pi_norm ε y)
      calc Δ₄ ≤ ∑ b : A y, ‖M.optQValue‖ * |(π₀ y b).toReal - (π y b).toReal| :=
            (le_abs_self _).trans <| (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun b _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (norm_le_pi_norm M.optQValue ⟨y, b⟩) (abs_nonneg _)
        _ = ‖M.optQValue‖ * ∑ b : A y, |(π₀ y b).toReal - (π y b).toReal| := by
            rw [← Finset.mul_sum]
        _ ≤ ‖M.optQValue‖ * (2 * ‖ε‖) :=
            mul_le_mul_of_nonneg_left
              ((l1_dist_greedyPolicy_epsGreedyPolicy_le (hε y) q).trans (by linarith))
              (norm_nonneg _)
        _ = 2 * ‖M.optQValue‖ * ‖ε‖ := by ring
    linarith [hsplit, h1, h2, h3, h4]
  have hB_nonneg : 0 ≤ B := by positivity
  have hrhs_nn : 0 ≤ M.γ * B + M.γ * ‖M.evalGreedyOp ε q - M.optQValue‖ :=
    add_nonneg (mul_nonneg M.γ_nonneg hB_nonneg) (mul_nonneg M.γ_nonneg (norm_nonneg _))
  have hstep : ‖M.evalGreedyOp ε q - M.optQValue‖ ≤
      M.γ * B + M.γ * ‖M.evalGreedyOp ε q - M.optQValue‖ := by
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).2 fun z ↦ ?_
    have hnorm_eq : ‖(M.evalGreedyOp ε q - M.optQValue) z‖ = M.optQValue z - M.qValueSM π z := by
      change |M.qValueSM π z - M.optQValue z| = M.optQValue z - M.qValueSM π z
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (M.qValueSM_le_optQValue π z))]
    rw [hnorm_eq]
    have hdiff_eq : M.optQValue z - M.qValueSM π z =
        M.γ * ∑ y : X, (M.P z y).toReal * Δ y +
          M.γ * ∑ y : X, (M.P z y).toReal *
            ∑ b : A y, (π y b).toReal * (M.optQValue ⟨y, b⟩ - M.qValueSM π ⟨y, b⟩) := by
      rw [(M.optQValue_bellman z).1, (M.qValueSM_bellman_identities π z).2]
      simp_rw [M.valueSM_eq_sum_qValueSM π]
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_sub, ← mul_add]
      congr 1
      dsimp only [Δ]
      have hsum :
          ∑ b : A y, (π y b).toReal * (M.optQValue ⟨y, b⟩ - M.qValueSM π ⟨y, b⟩) =
            ∑ b : A y, (π y b).toReal * M.optQValue ⟨y, b⟩ -
              ∑ b : A y, M.qValueSM π ⟨y, b⟩ * (π y b).toReal := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      linarith [hsum]
    have hsum1 : ∑ y : X, (M.P z y).toReal * Δ y ≤ B :=
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hΔ_le y) ENNReal.toReal_nonneg).trans
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    have hsum2 : ∑ y : X, (M.P z y).toReal *
        ∑ b : A y, (π y b).toReal * (M.optQValue ⟨y, b⟩ - M.qValueSM π ⟨y, b⟩) ≤
        ‖M.evalGreedyOp ε q - M.optQValue‖ := by
      refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
      refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
      have hpt : M.optQValue ⟨y, b⟩ - M.qValueSM π ⟨y, b⟩ ≤
          |M.qValueSM π ⟨y, b⟩ - M.optQValue ⟨y, b⟩| := by rw [abs_sub_comm]; exact le_abs_self _
      exact hpt.trans (norm_le_pi_norm (M.evalGreedyOp ε q - M.optQValue) ⟨y, b⟩)
    rw [hdiff_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum1 M.γ_nonneg)
      (mul_le_mul_of_nonneg_left hsum2 M.γ_nonneg)
  have hmul : (1 - M.γ) * ‖M.evalGreedyOp ε q - M.optQValue‖ ≤ M.γ * B := by linarith
  exact ((le_div_iff₀' M.one_sub_γ_pos).2 hmul).trans_eq (by ring)

/-- State-action-indexed perturbation wrapper `(η, q) ↦ M.evalGreedyOp (maxActionEps η) q`
matching `ProbabilityTheory.IsOneSidedAsyncContraction`. -/
def FiniteMDP.evalGreedyAsyncOp (η : StateAction X A → ℝ) (q : StateAction X A → ℝ) :
    StateAction X A → ℝ :=
  M.evalGreedyOp (maxActionEps η) q

/-- Definitional unfolding of `FiniteMDP.evalGreedyAsyncOp`. -/
lemma FiniteMDP.evalGreedyAsyncOp_def (η : StateAction X A → ℝ) (q : StateAction X A → ℝ) :
    M.evalGreedyAsyncOp η q = M.evalGreedyOp (maxActionEps η) q := by rfl

/-- On state-only perturbations `η ⟨x, a⟩ = ε x`, `FiniteMDP.evalGreedyAsyncOp` agrees with
`FiniteMDP.evalGreedyOp`. -/
@[simp] lemma FiniteMDP.evalGreedyAsyncOp_comp_fst (ε : X → ℝ) (q : StateAction X A → ℝ) :
    M.evalGreedyAsyncOp (fun z ↦ ε z.1) q = M.evalGreedyOp ε q := by
  rw [FiniteMDP.evalGreedyAsyncOp_def, maxActionEps_comp_fst]

/-- Bridge from Lemma 9 to `ProbabilityTheory.IsOneSidedAsyncContraction` when
`M.γ < 1 / 2`, with contraction factor `ρ = γ / (1 - γ) ∈ [0, 1)` and perturbation gain
`β = (γ / (1 - γ)) * max 1 (2 * ‖Q^*‖)`. -/
theorem FiniteMDP.isOneSidedAsyncContraction_evalGreedyAsyncOp (hγ : M.γ < 1 / 2) :
    IsOneSidedAsyncContraction M.evalGreedyAsyncOp M.optQValue
      (M.γ / (1 - M.γ)) ((M.γ / (1 - M.γ)) * max 1 (2 * ‖M.optQValue‖)) := by
  set ρ : ℝ := M.γ / (1 - M.γ)
  set c : ℝ := max 1 (2 * ‖M.optQValue‖)
  have hρ0 : 0 ≤ ρ := div_nonneg M.γ_nonneg M.one_sub_γ_pos.le
  have hρ1 : ρ < 1 := (div_lt_one M.one_sub_γ_pos).2 (by linarith)
  have hc1 : 1 ≤ c := le_max_left 1 _
  have hc2 : 2 * ‖M.optQValue‖ ≤ c := le_max_right 1 _
  have hβ0 : 0 ≤ ρ * c := mul_nonneg hρ0 (zero_le_one.trans hc1)
  refine ⟨hρ0, hρ1, hβ0, fun η q _ z ↦ M.evalGreedyOp_le_optQValue (maxActionEps η) q z,
    fun η q hη ↦ ?_⟩
  rw [FiniteMDP.evalGreedyAsyncOp_def, norm_sub_rev]
  have hterm2 : ρ * ‖(q - M.optQValue)⁺‖ ≤ (ρ * c) * ‖(q - M.optQValue)⁺‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hρ0)
      (norm_nonneg (q - M.optQValue)⁺)
  have hterm3 : ρ * (2 * ‖M.optQValue‖ * ‖maxActionEps η‖) ≤ (ρ * c) * ‖η‖ := by
    calc ρ * (2 * ‖M.optQValue‖ * ‖maxActionEps η‖)
        = (ρ * (2 * ‖M.optQValue‖)) * ‖maxActionEps η‖ := by ring
      _ ≤ (ρ * c) * ‖maxActionEps η‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hρ0) (norm_nonneg _)
      _ ≤ (ρ * c) * ‖η‖ := mul_le_mul_of_nonneg_left (norm_maxActionEps_le η) hβ0
  calc ‖M.evalGreedyOp (maxActionEps η) q - M.optQValue‖
      ≤ ρ * (‖M.optQValue - q‖ + ‖(q - M.optQValue)⁺‖ + 2 * ‖M.optQValue‖ * ‖maxActionEps η‖) :=
        M.norm_evalGreedyOp_sub_optQValue_le (maxActionEps_mem_Icc hη) q
    _ = ρ * ‖M.optQValue - q‖ + ρ * ‖(q - M.optQValue)⁺‖ +
          ρ * (2 * ‖M.optQValue‖ * ‖maxActionEps η‖) := by ring
    _ ≤ ρ * ‖M.optQValue - q‖ + (ρ * c) * ‖(q - M.optQValue)⁺‖ + (ρ * c) * ‖η‖ :=
        add_le_add (add_le_add le_rfl hterm2) hterm3

end ContractionEstimate

/-! ### Step 1 value convergence and erratum witness -/

section Step1ValueConvergence

private lemma argmaxSet_subset_of_dist_lt_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    (fStar : ι → ℝ) :
    ∃ δ > 0, ∀ f : ι → ℝ, (∀ a : ι, |f a - fStar a| < δ) → argmaxSet f ⊆ argmaxSet fStar := by
  classical
  set s : Finset ι := argmaxSet fStar
  by_cases hcompl : sᶜ.Nonempty
  · set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fStar
    set m : ℝ := sᶜ.sup' hcompl fStar
    have hm_lt : m < M := (Finset.sup'_lt_iff hcompl).2 fun b hb ↦
      lt_of_le_of_ne (Finset.le_sup' fStar (Finset.mem_univ b))
        (fun heq ↦ Finset.mem_compl.1 hb ((mem_argmaxSet_iff_eq_sup' fStar b).2 heq))
    refine ⟨(M - m) / 2, by linarith, fun f hf a ha ↦ ?_⟩
    by_contra hnot
    have hfa_le : fStar a ≤ m := Finset.le_sup' fStar (Finset.mem_compl.2 hnot)
    obtain ⟨aStar, haStar⟩ := argmaxSet_nonempty fStar
    have hfaStar_eq : fStar aStar = M := eq_sup'_of_mem_argmaxSet haStar
    have h1 := (abs_sub_lt_iff.1 (hf a)).1
    have h2 := (abs_sub_lt_iff.1 (hf aStar)).2
    have hmax : f aStar ≤ f a := (mem_argmaxSet_iff f a).1 ha aStar
    linarith
  · exact ⟨1, zero_lt_one, fun _ _ a _ ↦ by
      by_contra hnot; exact hcompl ⟨a, Finset.mem_compl.2 hnot⟩⟩

/-- Stability of `argmaxSet` under small perturbations: for every `qStar : StateAction X A → ℝ`,
there exists `δ > 0` such that `‖q - qStar‖ < δ` implies
`argmaxSet (q ⟨x, ·⟩) ⊆ argmaxSet (qStar ⟨x, ·⟩)` at every state `x`. -/
lemma argmaxSet_subset_of_close {X : Type*} {A : X → Type*}
    [Fintype X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    (qStar : StateAction X A → ℝ) :
    ∃ δ > 0, ∀ q : StateAction X A → ℝ, ‖q - qStar‖ < δ →
      ∀ x : X, argmaxSet (fun b : A x ↦ q ⟨x, b⟩) ⊆ argmaxSet (fun b : A x ↦ qStar ⟨x, b⟩) := by
  by_cases hX : Nonempty X
  · have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
    have hex : ∀ x : X, ∃ δ > 0, ∀ f : A x → ℝ, (∀ b : A x, |f b - qStar ⟨x, b⟩| < δ) →
        argmaxSet f ⊆ argmaxSet (fun b : A x ↦ qStar ⟨x, b⟩) :=
      fun x ↦ argmaxSet_subset_of_dist_lt_aux (fun b : A x ↦ qStar ⟨x, b⟩)
    choose δ hδ_pos hδ_sub using hex
    set δmin : ℝ := Finset.univ.inf' hne δ
    refine ⟨δmin, (Finset.lt_inf'_iff hne).2 fun x _ ↦ hδ_pos x, fun q hq x ↦
      hδ_sub x (fun b : A x ↦ q ⟨x, b⟩) fun b ↦ ?_⟩
    exact ((norm_le_pi_norm (q - qStar) ⟨x, b⟩).trans_lt hq).trans_le
      (Finset.inf'_le δ (Finset.mem_univ x))
  · exact ⟨1, zero_lt_one, fun _ _ x ↦ (hX ⟨x⟩).elim⟩

/-- If `q k → qStar`, then eventually `argmaxSet (q k ⟨x, ·⟩) ⊆ argmaxSet (qStar ⟨x, ·⟩)` for
every state `x`. -/
theorem eventually_argmaxSet_subset_of_tendsto {X : Type*} {A : X → Type*}
    [Finite X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    {q : ℕ → StateAction X A → ℝ} {qStar : StateAction X A → ℝ}
    (hq : Tendsto q atTop (𝓝 qStar)) :
    ∀ᶠ k in atTop, ∀ x : X,
      argmaxSet (fun b : A x ↦ q k ⟨x, b⟩) ⊆ argmaxSet (fun b : A x ↦ qStar ⟨x, b⟩) := by
  have _ : Fintype X := Fintype.ofFinite X
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := argmaxSet_subset_of_close qStar
  exact ((tendsto_iff_norm_sub_tendsto_zero.1 hq).eventually (gt_mem_nhds hδ_pos)).mono
    fun k hk ↦ hδ_sub (q k) hk

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Convergence of the $\varepsilon$-greedy Q-value `M.evalGreedyOp (ε k) (q k)` to `M.optQValue`
whenever `ε k → 0` in `[0, 1]` and `q k → M.optQValue`. -/
theorem FiniteMDP.tendsto_evalGreedyOp_of_tendsto
    {ε : ℕ → X → ℝ} {q : ℕ → StateAction X A → ℝ}
    (hε_mem : ∀ k x, ε k x ∈ Set.Icc 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hq_lim : Tendsto q atTop (𝓝 M.optQValue)) :
    Tendsto (fun k ↦ M.evalGreedyOp (ε k) (q k)) atTop (𝓝 M.optQValue) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_q : Tendsto (fun k ↦ ‖M.optQValue - q k‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hq_lim
  have hnorm_pos : Tendsto (fun k ↦ ‖(q k - M.optQValue)⁺‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z ↦ by
        rw [Real.norm_eq_abs, Pi.posPart_apply, abs_of_nonneg (le_max_right _ 0)]
        exact (max_le (le_abs_self _) (abs_nonneg _)).trans
          (norm_le_pi_norm (q k - M.optQValue) z))
      (tendsto_iff_norm_sub_tendsto_zero.1 hq_lim)
  have hnorm_ε : Tendsto (fun k ↦ ‖ε k‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_iff_norm_sub_tendsto_zero.1 hε_lim
  have hrhs : Tendsto (fun k ↦ (M.γ / (1 - M.γ)) *
      (‖M.optQValue - q k‖ + ‖(q k - M.optQValue)⁺‖ + 2 * ‖M.optQValue‖ * ‖ε k‖)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hnorm_q.add hnorm_pos).add (hnorm_ε.const_mul (2 * ‖M.optQValue‖))).const_mul
        (M.γ / (1 - M.γ))
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ M.norm_evalGreedyOp_sub_optQValue_le (hε_mem k) (q k)) hrhs

/-- **Step 1 of Proof of Theorem 3**: if `ε k x ∈ [0, 1]`, `ε k → 0`, and
`q k → M.optQValue`, then the value function `M.valueSM (epsGreedyPolicy (ε k) (q k)) x`
converges to `M.optValue x` at every state `x`. -/
theorem FiniteMDP.tendsto_valueSM_epsGreedyPolicy_of_tendsto
    {ε : ℕ → X → ℝ} {q : ℕ → StateAction X A → ℝ}
    (hε_mem : ∀ k x, ε k x ∈ Set.Icc 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hq_lim : Tendsto q atTop (𝓝 M.optQValue))
    (x : X) :
    Tendsto (fun k ↦ M.valueSM (epsGreedyPolicy (ε k) (q k)) x) atTop (𝓝 (M.optValue x)) := by
  have hq_ev : Tendsto (fun k ↦ ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (M.tendsto_evalGreedyOp_of_tendsto hε_mem hε_lim hq_lim)
  have hε_x : Tendsto (fun k ↦ ε k x) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply] using (tendsto_pi_nhds.1 hε_lim) x
  have hrhs : Tendsto (fun k ↦
      ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖ + 2 * ‖M.optQValue‖ * ε k x) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hq_ev.add (hε_x.const_mul (2 * ‖M.optQValue‖))
  have hev_bound : ∀ᶠ k in atTop,
      ‖M.valueSM (epsGreedyPolicy (ε k) (q k)) x - M.optValue x‖ ≤
        ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖ + 2 * ‖M.optQValue‖ * ε k x := by
    refine (eventually_argmaxSet_subset_of_tendsto hq_lim).mono fun k hk ↦ ?_
    set π := epsGreedyPolicy (ε k) (q k)
    set π₀ := greedyPolicy (q k)
    have hsupp : ∑ a ∈ argmaxSet (fun b : A x ↦ M.optQValue ⟨x, b⟩), π₀ x a = 1 := by
      have h1 : ∑ a ∈ argmaxSet (fun b : A x ↦ q k ⟨x, b⟩), π₀ x a = 1 :=
        (isArgmaxSupported_iff _ _).1 (isArgmaxSupported_greedyPolicy (q k)) x
      refine le_antisymm ?_ (h1 ▸ Finset.sum_le_sum_of_subset (hk x))
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
        ((tsum_fintype fun a ↦ π₀ x a).symm.trans (π₀ x).tsum_coe)
    have hopt_eq : M.optValue x = ∑ a : A x, M.optQValue ⟨x, a⟩ * (π₀ x a).toReal := by
      rw [M.optValue_eq_max_optQValue x,
        sum_mul_eq_sup'_of_support_subset_argmaxSet _ (π₀ x) hsupp]
    have hsplit : M.valueSM π x - M.optValue x =
        ∑ a : A x, (M.qValueSM π ⟨x, a⟩ - M.optQValue ⟨x, a⟩) * (π x a).toReal +
          ∑ a : A x, M.optQValue ⟨x, a⟩ * ((π x a).toReal - (π₀ x a).toReal) := by
      rw [M.valueSM_eq_sum_qValueSM π x, hopt_eq, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hterm1 :
        |∑ a : A x, (M.qValueSM π ⟨x, a⟩ - M.optQValue ⟨x, a⟩) * (π x a).toReal| ≤
          ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖ := by
      calc |∑ a : A x, (M.qValueSM π ⟨x, a⟩ - M.optQValue ⟨x, a⟩) * (π x a).toReal|
          ≤ ∑ a : A x, ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖ * (π x a).toReal :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_right
                (norm_le_pi_norm (M.evalGreedyOp (ε k) (q k) - M.optQValue) ⟨x, a⟩)
                ENNReal.toReal_nonneg
        _ = ‖M.evalGreedyOp (ε k) (q k) - M.optQValue‖ := by
            rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    have hterm2 :
        |∑ a : A x, M.optQValue ⟨x, a⟩ * ((π x a).toReal - (π₀ x a).toReal)| ≤
          2 * ‖M.optQValue‖ * ε k x := by
      calc |∑ a : A x, M.optQValue ⟨x, a⟩ * ((π x a).toReal - (π₀ x a).toReal)|
          ≤ ∑ a : A x, ‖M.optQValue‖ * |(π₀ x a).toReal - (π x a).toReal| :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_right (norm_le_pi_norm M.optQValue ⟨x, a⟩) (abs_nonneg _)
        _ = ‖M.optQValue‖ * ∑ a : A x, |(π₀ x a).toReal - (π x a).toReal| := by
            rw [← Finset.mul_sum]
        _ ≤ ‖M.optQValue‖ * (2 * ε k x) :=
            mul_le_mul_of_nonneg_left (l1_dist_greedyPolicy_epsGreedyPolicy_le (hε_mem k x) (q k))
              (norm_nonneg _)
        _ = 2 * ‖M.optQValue‖ * ε k x := by ring
    rw [Real.norm_eq_abs, hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound hrhs

/-- Counterexample witnessing that the intermediate identity written in Step 1 of the proof of
Theorem 3 (`3revision.tex`, lines 1064–1066) does not hold in
general: on a one-state two-action `FiniteMDP Unit (fun _ ↦ Bool)` with `γ = 0 < 1 / 2`,
deterministic rewards `r((), false) = 0`, `r((), true) = 1`, exploration rate `ε = 0`, and
`q((), false) = 1`, `q((), true) = 0`, we have `V_{π^ε_q}(()) = 0 ≠ 1 = max_a Q_{π^ε_q}((), a)`.
-/
theorem exists_counterexample_step1_intermediate_eq :
    ∃ (M : FiniteMDP Unit (fun _ ↦ Bool)) (ε : Unit → ℝ)
      (q : StateAction Unit (fun _ ↦ Bool) → ℝ),
      M.γ < 1 / 2 ∧ (∀ x, ε x ∈ Set.Icc 0 1) ∧
      M.valueSM (epsGreedyPolicy ε q) () ≠
        (ε () / 2) * (∑ a : Bool, M.qValueSM (epsGreedyPolicy ε q) ⟨(), a⟩) +
          (1 - ε ()) * Finset.univ.sup' Finset.univ_nonempty
            (fun a : Bool ↦ M.qValueSM (epsGreedyPolicy ε q) ⟨(), a⟩) := by
  let M : FiniteMDP Unit (fun _ ↦ Bool) :=
    { P := fun _ ↦ PMF.pure ()
      S := fun z _ ↦ Measure.dirac (if z.2 then (1 : ℝ) else 0)
      isProb_S := fun _ _ ↦ Measure.dirac.isProbabilityMeasure
      sq_integrable_S := fun _ _ ↦ integrable_dirac (by simp)
      γ := 0
      γ_nonneg := le_rfl
      γ_lt_one := zero_lt_one }
  let ε : Unit → ℝ := 0
  let q : StateAction Unit (fun _ ↦ Bool) → ℝ := fun z ↦ if z.2 then 0 else 1
  refine ⟨M, ε, q, by norm_num [M], fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hqval : ∀ a : Bool,
      M.qValueSM (epsGreedyPolicy ε q) ⟨(), a⟩ = if a then (1 : ℝ) else 0 := fun a ↦ by
    rw [FiniteMDP.qValueSM_def, FiniteMDP.instantReward_def]
    simp only [M, zero_mul, add_zero, Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, FiniteMDP.meanReward_def, integral_dirac]
  have hargmax : argmaxSet (fun b : Bool ↦ q ⟨(), b⟩) = {false} := by
    ext b
    rw [mem_argmaxSet_iff, Finset.mem_singleton]
    cases b with
    | false =>
      simp only [iff_true]
      intro c; cases c <;> simp [q]
    | true =>
      simp only [Bool.true_eq_false, iff_false, not_forall, not_le]
      exact ⟨false, by simp [q]⟩
  have hπ_false : (epsGreedyPolicy ε q () false).toReal = 1 := by
    rw [epsGreedyPolicy_zero, greedyPolicy_apply_toReal, hargmax,
      Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_singleton_self false))]
    simp
  have hπ_true : (epsGreedyPolicy ε q () true).toReal = 0 := by
    rw [epsGreedyPolicy_zero, greedyPolicy_apply_toReal, hargmax,
      Set.indicator_of_notMem (by simp)]
  have hval : M.valueSM (epsGreedyPolicy ε q) () = 0 := by
    rw [M.valueSM_eq_sum_qValueSM, Fintype.sum_bool, hqval true, hqval false, hπ_true, hπ_false]
    norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun a : Bool ↦ M.qValueSM (epsGreedyPolicy ε q) ⟨(), a⟩) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by rw [hqval a]; cases a <;> norm_num) ?_
    simpa only [hqval true, ite_true] using Finset.le_sup'
      (f := fun a : Bool ↦ M.qValueSM (epsGreedyPolicy ε q) ⟨(), a⟩) (Finset.mem_univ true)
  rw [hval, hsup]
  simp only [ε, Pi.zero_apply]
  norm_num

end Step1ValueConvergence

end Papers.arxiv_2501_08800
