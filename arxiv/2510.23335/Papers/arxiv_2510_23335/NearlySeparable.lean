module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhairya Kantawala, "Epsilon-Optimal
   Policies for Average-Cost Separable MDPs with Perturbations", arXiv:2510.23335 (v1),
   https://arxiv.org/abs/2510.23335v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23335.TotallySeparable
public import Papers.arxiv_2510_23335.MarkovPerturbation

/-!
# Nearly Separable Average-Reward MDPs and Order-ε Constant-Policy Optimality

This module formalizes infinite-horizon average-reward Markov decision processes (MDPs) with
$\varepsilon$-perturbed separable rewards and transition kernels, establishing stability of
irreducibility and unichainness, uniform policywise average-reward Lipschitz bounds, and
$\mathcal{O}(\varepsilon)$-optimality of the baseline constant policy from `arXiv:2510.23335v1`,
proved under standard Lean axioms.

## Mathematical overview

1. **Nearly separable ($\varepsilon$-perturbed) MDP model**:
   For baseline state/action rewards `r_S : S → ℝ`, `r_A : A → ℝ`, baseline action transition
   distributions `P_A : A → S → ℝ`, and perturbations `r_pert : S → A → ℝ` and
   `Q : S → A → S → ℝ`, we define `perturbedReward`, `perturbedKernel`, `policyPerturbMatrix`, and
   the $\varepsilon$-indexed family forms `perturbedRewardFamily` and `perturbedKernelFamily`,
   proving affine $\varepsilon$-decompositions for both deterministic and randomized stationary
   policies.
2. **Perturbed stochasticity, irreducibility, and unichainness threshold**:
   Under actionwise probability distributions `hP_A` and actionwise irreducibility `hIrr` on finite
   nonempty state and action spaces, we construct an explicit positive radius
   `separablePerturbRadius P_A Q > 0` such that whenever `∑ s', Q s a s' = 0` and
   `|ε| < separablePerturbRadius P_A Q`, every transition probability remains strictly positive,
   `perturbedKernel P_A Q ε` is a valid unichain MDP kernel, and every deterministic or randomized
   stationary policy induces a primitive, irreducible Markov chain.
3. **Policywise expansions, uniform bound over $M^N$ policies, and $\mathcal{O}(\varepsilon)$
   optimality**:
   Using the group-inverse stationary perturbation theory in `MarkovPerturbation`, we establish for
   each deterministic policy `d : S → A` the exact expansion and `HasDerivAt` at `ε = 0` of the
   perturbed average reward, together with an explicit positive policywise Lipschitz constant
   `policyPerturbConst` and uniform policy maximum `uniformPolicyPerturbConst` over all $M^N$
   deterministic rules. Combining the perturbed optimal-gain upper bound with the perturbed
   baseline-policy lower bound yields $\mathcal{O}(\varepsilon)$-optimality for
   `separableOptimalPolicy`, for arbitrary `IsMaxOn` action maximizers, for user-supplied stationary
   distributions, and for uniformly bounded $\varepsilon$-indexed perturbation families.
   Concrete MDP witnesses and coupled benchmarks live in `NearlySeparableWitnesses`.

## Main declarations

* `Papers.arxiv_2510_23335.perturbedReward`, `Papers.arxiv_2510_23335.perturbedKernel`,
  `Papers.arxiv_2510_23335.policyPerturbMatrix`,
  `Papers.arxiv_2510_23335.perturbedRewardFamily`,
  `Papers.arxiv_2510_23335.perturbedKernelFamily`
* `Papers.arxiv_2510_23335.separablePerturbRadius`,
  `Papers.arxiv_2510_23335.separablePerturbRadius_pos`,
  `Papers.arxiv_2510_23335.perturbedKernel_pos`,
  `Papers.arxiv_2510_23335.isMDPTransitionKernel_perturbedKernel`,
  `Papers.arxiv_2510_23335.isPrimitive_policyTransitionMatrix_perturbedKernel`,
  `Papers.arxiv_2510_23335.isIrreducible_policyTransitionMatrix_perturbedKernel`,
  `Papers.arxiv_2510_23335.isUnichainMDP_perturbedKernel`
* `Papers.arxiv_2510_23335.detPolicyAverageReward_perturbed_eq`,
  `Papers.arxiv_2510_23335.perturbedDetPolicyAverageReward`,
  `Papers.arxiv_2510_23335.hasDerivAt_perturbedDetPolicyAverageReward`,
  `Papers.arxiv_2510_23335.policyPerturbConst`,
  `Papers.arxiv_2510_23335.abs_detPolicyAverageReward_perturbed_sub_le`,
  `Papers.arxiv_2510_23335.uniformPolicyPerturbConst`,
  `Papers.arxiv_2510_23335.abs_detPolicyAverageReward_perturbed_sub_le_uniform`,
  `Papers.arxiv_2510_23335.optimalAverageReward_perturbed_le`,
  `Papers.arxiv_2510_23335.detPolicyAverageReward_separableOptimal_perturbed_ge`
* `Papers.arxiv_2510_23335.nearlySeparable_epsilon_optimal`,
  `Papers.arxiv_2510_23335.nearlySeparable_epsilon_optimal_of_isMaxOn`,
  `Papers.arxiv_2510_23335.nearlySeparable_epsilon_optimal_of_stationary`,
  `Papers.arxiv_2510_23335.nearlySeparable_epsilon_optimal_family`

## Source correspondence

* `template.tex` (`arXiv:2510.23335v1`):
  * Section 2.1 (Eq. (4)) & Section 2.2 (Assumptions 1–3):
    `perturbedReward`, `perturbedKernel`, `policyPerturbMatrix`, `perturbedRewardFamily`,
    `perturbedKernelFamily`, `separablePerturbRadius`, `isMDPTransitionKernel_perturbedKernel`,
    `isIrreducible_policyTransitionMatrix_perturbedKernel`, `isUnichainMDP_perturbedKernel`.
  * Section 4, Proof of Theorem 2, Steps 1–2 (fixed-policy stationary and average-reward
    expansions, Lipschitz bound `|g_π^ε - g_π^0| ≤ C_π ε`):
    `stationary_policyTransitionMatrix_perturbed_eq`, `detPolicyAverageReward_perturbed_eq`,
    `hasDerivAt_perturbedDetPolicyAverageReward`, `policyPerturbConst`,
    `abs_detPolicyAverageReward_perturbed_sub_le`.
  * Section 4, Proof of Theorem 2, Steps 3–5 (uniform bound over $M^N$ stationary policies, upper
    bound on $g_\varepsilon^*$, lower bound on $g_{\pi^*,\varepsilon}$):
    `card_stationaryPolicies`, `uniformPolicyPerturbConst`,
    `abs_detPolicyAverageReward_perturbed_sub_le_uniform`, `optimalAverageReward_perturbed_le`,
    `detPolicyAverageReward_separableOptimal_perturbed_ge`.
  * Section 4, Theorem 2 and Proof Step 6 ($\mathcal{O}(\varepsilon)$-optimality of $\pi^*$):
    `optimalAverageReward_sub_separableOptimal_perturbed_le`, `nearlySeparable_epsilon_optimal`,
    `nearlySeparable_epsilon_optimal_of_isMaxOn`, `nearlySeparable_epsilon_optimal_of_stationary`,
    `nearlySeparable_epsilon_optimal_family`.

## Formalization Notes

In `arXiv:2510.23335v1`, Section 4, Proof of Theorem 2, Step 1, display (258) writes the
first-order stationary perturbation term of $P_\pi^\varepsilon = P_\pi^0 + \varepsilon Q_\pi$ with a
minus sign as $\pi^1 = -\pi^0 Q_\pi (I - P_\pi^0)^\#$. Because $\pi^\varepsilon (P_\pi^0 +
\varepsilon Q_\pi) = \pi^\varepsilon$ rearranges to $\pi^\varepsilon (I - P_\pi^0) = \varepsilon
\pi^\varepsilon Q_\pi$, right-multiplying by $(I - P_\pi^0)^\#$ yields the plus sign
$\pi^1 = +\pi^0 Q_\pi (I - P_\pi^0)^\#$. The companion module `NearlySeparableWitnesses` lifts
the two-state chain from `MarkovPerturbation` to a 2-state, 2-action nearly separable MDP
satisfying all standing assumptions of Section 2, confirming both the positive expansion and the
failure of an $\mathcal{O}(\varepsilon^2)$ remainder under the minus sign. Because Proof Steps
2–6 require only boundedness of the first-order term to deduce $|g_\pi^\varepsilon - g_\pi^0| \le
C_\pi \varepsilon$, the downstream proof and Theorem 2 hold unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2510_23335

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Nearly Separable ($\varepsilon$-Perturbed) MDP Model -/

section NearlySeparableModel

variable {S A : Type*}

/-- Nearly separable one-stage reward $r(s, a) = r_S(s) + r_A(a) + \varepsilon\,r_{\mathrm{pert}}(s,
a)$ obtained by adding an $\varepsilon$-scaled state-action perturbation to `separableReward`. -/
def perturbedReward (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) (ε : ℝ) : S → A → ℝ :=
  fun s a ↦ r_S s + r_A a + ε * r_pert s a

/-- Definitional formula for `perturbedReward`. -/
lemma perturbedReward_def (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) (ε : ℝ) :
    perturbedReward r_S r_A r_pert ε = fun s a ↦ r_S s + r_A a + ε * r_pert s a := rfl

/-- Pointwise evaluation of `perturbedReward` at `(s, a)`. -/
@[simp, grind =]
lemma perturbedReward_apply (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) (ε : ℝ)
    (s : S) (a : A) :
    perturbedReward r_S r_A r_pert ε s a = r_S s + r_A a + ε * r_pert s a := rfl

/-- Decomposition of `perturbedReward` into `separableReward` plus $\varepsilon \cdot
r_{\mathrm{pert}}$. -/
lemma perturbedReward_eq_separableReward_add (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    (ε : ℝ) (s : S) (a : A) :
    perturbedReward r_S r_A r_pert ε s a = separableReward r_S r_A s a + ε * r_pert s a := rfl

/-- At $\varepsilon = 0$, `perturbedReward` reduces to the baseline `separableReward`. -/
@[simp]
theorem perturbedReward_zero (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) :
    perturbedReward r_S r_A r_pert 0 = separableReward r_S r_A := by
  ext s a; simp

/-- Nearly separable transition kernel $P(s, a, s') = P_A(a, s') + \varepsilon\,Q(s, a, s')$
obtained by adding an $\varepsilon$-scaled state-action transition perturbation to
`separableKernel`. -/
def perturbedKernel (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (ε : ℝ) : S → A → S → ℝ :=
  fun s a s' ↦ P_A a s' + ε * Q s a s'

/-- Definitional formula for `perturbedKernel`. -/
lemma perturbedKernel_def (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (ε : ℝ) :
    perturbedKernel P_A Q ε = fun s a s' ↦ P_A a s' + ε * Q s a s' := rfl

/-- Pointwise evaluation of `perturbedKernel` at `(s, a, s')`. -/
@[simp, grind =]
lemma perturbedKernel_apply (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (ε : ℝ) (s : S) (a : A)
    (s' : S) :
    perturbedKernel P_A Q ε s a s' = P_A a s' + ε * Q s a s' := rfl

/-- Decomposition of `perturbedKernel` into `separableKernel` plus $\varepsilon \cdot Q$. -/
lemma perturbedKernel_eq_separableKernel_add (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (ε : ℝ)
    (s : S) (a : A) (s' : S) :
    perturbedKernel P_A Q ε s a s' = separableKernel P_A s a s' + ε * Q s a s' := rfl

/-- At $\varepsilon = 0$, `perturbedKernel` reduces to the baseline `separableKernel`. -/
@[simp]
theorem perturbedKernel_zero (P_A : A → S → ℝ) (Q : S → A → S → ℝ) :
    perturbedKernel P_A Q 0 = separableKernel P_A := by
  ext s a s'; simp

/-- Policy transition perturbation matrix $Q_d(s, s') = Q(s, d(s), s')$ induced by a deterministic
stationary decision rule $d : S \to A$. -/
def policyPerturbMatrix (Q : S → A → S → ℝ) (d : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ Q s (d s) s'

/-- Definitional formula for `policyPerturbMatrix`. -/
lemma policyPerturbMatrix_def (Q : S → A → S → ℝ) (d : S → A) :
    policyPerturbMatrix Q d = Matrix.of fun s s' ↦ Q s (d s) s' := rfl

/-- Entrywise evaluation $Q_d(s, s') = Q(s, d(s), s')$ of `policyPerturbMatrix`. -/
@[simp, grind =]
lemma policyPerturbMatrix_apply (Q : S → A → S → ℝ) (d : S → A) (s s' : S) :
    policyPerturbMatrix Q d s s' = Q s (d s) s' := rfl

/-- Identification of `policyPerturbMatrix Q d` with `mdpPolicyTransitionMatrix` on
`deterministicPolicyMatrix d`. -/
theorem policyPerturbMatrix_eq_mdpPolicyTransitionMatrix [Fintype A] (Q : S → A → S → ℝ)
    (d : S → A) :
    policyPerturbMatrix Q d =
      ProbabilityTheory.mdpPolicyTransitionMatrix Q
        (ProbabilityTheory.deterministicPolicyMatrix d) :=
  (ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq Q d).symm

/-- If every state-action slice of $Q$ has zero sum over next states, then every row of
`policyPerturbMatrix Q d` sums to zero. -/
theorem rowSum_policyPerturbMatrix [Fintype S] {Q : S → A → S → ℝ}
    (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) (d : S → A) (s : S) :
    ∑ s' : S, policyPerturbMatrix Q d s s' = 0 :=
  hQ s (d s)

/-- Affine decomposition $P_d^\varepsilon = P_d^0 + \varepsilon Q_d$ of `policyTransitionMatrix`
under `perturbedKernel`. -/
theorem policyTransitionMatrix_perturbedKernel [Fintype A] (P_A : A → S → ℝ) (Q : S → A → S → ℝ)
    (ε : ℝ) (d : S → A) :
    policyTransitionMatrix (perturbedKernel P_A Q ε) d =
      policyTransitionMatrix (separableKernel P_A) d + ε • policyPerturbMatrix Q d := by
  ext s s'; simp

/-- Affine decomposition $r_d^\varepsilon = r_d^0 + \varepsilon r_{\mathrm{pert}, d}$ of
`policyStageReward` under `perturbedReward`. -/
theorem policyStageReward_perturbedReward (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    (ε : ℝ) (d : S → A) :
    policyStageReward (perturbedReward r_S r_A r_pert ε) d =
      policyStageReward (separableReward r_S r_A) d + ε • policyStageReward r_pert d := by
  ext s; simp

/-- Affine decomposition of `ProbabilityTheory.mdpPolicyTransitionMatrix` under `perturbedKernel`
for arbitrary randomized stationary policies $\pi \in \mathbb{R}^{S \times A}$. -/
theorem mdpPolicyTransitionMatrix_perturbedKernel [Fintype A] (P_A : A → S → ℝ)
    (Q : S → A → S → ℝ) (ε : ℝ) (π : Matrix S A ℝ) :
    ProbabilityTheory.mdpPolicyTransitionMatrix (perturbedKernel P_A Q ε) π =
      ProbabilityTheory.mdpPolicyTransitionMatrix (separableKernel P_A) π +
        ε • ProbabilityTheory.mdpPolicyTransitionMatrix Q π := by
  ext s s'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ProbabilityTheory.mdpPolicyTransitionMatrix_apply, perturbedKernel_apply,
    separableKernel_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Affine decomposition of `ProbabilityTheory.mdpPolicyCost` under `perturbedReward` for arbitrary
randomized stationary policies $\pi \in \mathbb{R}^{S \times A}$. -/
theorem mdpPolicyCost_perturbedReward [Fintype A] (r_S : S → ℝ) (r_A : A → ℝ)
    (r_pert : S → A → ℝ) (ε : ℝ) (π : Matrix S A ℝ) :
    ProbabilityTheory.mdpPolicyCost (perturbedReward r_S r_A r_pert ε) π =
      ProbabilityTheory.mdpPolicyCost (separableReward r_S r_A) π +
        ε • ProbabilityTheory.mdpPolicyCost r_pert π := by
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.mdpPolicyCost_apply, perturbedReward_apply,
    separableReward_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- $\varepsilon$-indexed reward perturbation family
$r(s, a) = r_S(s) + r_A(a) + \varepsilon\,r_\varepsilon(s, a)$ allowing the perturbation function
itself to depend on $\varepsilon$. -/
def perturbedRewardFamily (r_S : S → ℝ) (r_A : A → ℝ) (r_ε : ℝ → S → A → ℝ) (ε : ℝ) :
    S → A → ℝ :=
  perturbedReward r_S r_A (r_ε ε) ε

/-- Definitional formula for `perturbedRewardFamily`. -/
lemma perturbedRewardFamily_def (r_S : S → ℝ) (r_A : A → ℝ) (r_ε : ℝ → S → A → ℝ) (ε : ℝ) :
    perturbedRewardFamily r_S r_A r_ε ε = perturbedReward r_S r_A (r_ε ε) ε := rfl

/-- Pointwise evaluation of `perturbedRewardFamily` at `(s, a)`. -/
@[simp, grind =]
lemma perturbedRewardFamily_apply (r_S : S → ℝ) (r_A : A → ℝ) (r_ε : ℝ → S → A → ℝ) (ε : ℝ)
    (s : S) (a : A) :
    perturbedRewardFamily r_S r_A r_ε ε s a = r_S s + r_A a + ε * r_ε ε s a := rfl

/-- At $\varepsilon = 0$, `perturbedRewardFamily` reduces to `separableReward`. -/
@[simp]
theorem perturbedRewardFamily_zero (r_S : S → ℝ) (r_A : A → ℝ) (r_ε : ℝ → S → A → ℝ) :
    perturbedRewardFamily r_S r_A r_ε 0 = separableReward r_S r_A :=
  perturbedReward_zero r_S r_A (r_ε 0)

/-- $\varepsilon$-indexed transition kernel perturbation family
$P(s, a, s') = P_A(a, s') + \varepsilon\,Q_\varepsilon(s, a, s')$ allowing the transition
perturbation itself to depend on $\varepsilon$. -/
def perturbedKernelFamily (P_A : A → S → ℝ) (Q_ε : ℝ → S → A → S → ℝ) (ε : ℝ) :
    S → A → S → ℝ :=
  perturbedKernel P_A (Q_ε ε) ε

/-- Definitional formula for `perturbedKernelFamily`. -/
lemma perturbedKernelFamily_def (P_A : A → S → ℝ) (Q_ε : ℝ → S → A → S → ℝ) (ε : ℝ) :
    perturbedKernelFamily P_A Q_ε ε = perturbedKernel P_A (Q_ε ε) ε := rfl

/-- Pointwise evaluation of `perturbedKernelFamily` at `(s, a, s')`. -/
@[simp, grind =]
lemma perturbedKernelFamily_apply (P_A : A → S → ℝ) (Q_ε : ℝ → S → A → S → ℝ) (ε : ℝ)
    (s : S) (a : A) (s' : S) :
    perturbedKernelFamily P_A Q_ε ε s a s' = P_A a s' + ε * Q_ε ε s a s' := rfl

/-- At $\varepsilon = 0$, `perturbedKernelFamily` reduces to `separableKernel`. -/
@[simp]
theorem perturbedKernelFamily_zero (P_A : A → S → ℝ) (Q_ε : ℝ → S → A → S → ℝ) :
    perturbedKernelFamily P_A Q_ε 0 = separableKernel P_A :=
  perturbedKernel_zero P_A (Q_ε 0)

end NearlySeparableModel

/-! ### 2. Perturbed Stochasticity, Irreducibility, and Unichainness Threshold -/

section PerturbStability

variable {S A : Type*}

/-- Explicit positive perturbation threshold
$\varepsilon_0(P_A, Q) = \bigl(\min_{a, s'} P_A(a, s')\bigr) / \bigl(\max_{s, a, s'} |Q(s, a, s')|
+ 1\bigr)$ within which `perturbedKernel P_A Q ε` remains entrywise strictly positive. -/
noncomputable def separablePerturbRadius [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P_A : A → S → ℝ) (Q : S → A → S → ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun p : A × S ↦ P_A p.1 p.2) /
    (Finset.univ.sup' Finset.univ_nonempty (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) + 1)

/-- Definitional formula for `separablePerturbRadius`. -/
lemma separablePerturbRadius_def [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P_A : A → S → ℝ) (Q : S → A → S → ℝ) :
    separablePerturbRadius P_A Q =
      (Finset.univ.inf' Finset.univ_nonempty fun p : A × S ↦ P_A p.1 p.2) /
        (Finset.univ.sup' Finset.univ_nonempty
          (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) + 1) := rfl

private lemma sup'_abs_perturb_add_one_pos [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (Q : S → A → S → ℝ) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) + 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) :=
    (abs_nonneg (Q s₀ a₀ s₀)).trans
      (Finset.le_sup' (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) (Finset.mem_univ (s₀, a₀, s₀)))
  linarith

/-- Under actionwise probability distributions and actionwise irreducibility,
`separablePerturbRadius P_A Q` is strictly positive. -/
theorem separablePerturbRadius_pos [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) :
    0 < separablePerturbRadius P_A Q := by
  rw [separablePerturbRadius_def]
  have hm : 0 < Finset.univ.inf' Finset.univ_nonempty fun p : A × S ↦ P_A p.1 p.2 :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
      pos_of_isIrreducible_separableActionMatrix hP_A hIrr p.1 p.2
  exact div_pos hm (sup'_abs_perturb_add_one_pos Q)

/-- Antitonicity of `separablePerturbRadius` in the entrywise magnitude of $Q$: if $|Q_1| \le
|Q_2|$ pointwise, then `separablePerturbRadius P_A Q₂ ≤ separablePerturbRadius P_A Q₁`. -/
theorem separablePerturbRadius_antitone_abs [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {Q₁ Q₂ : S → A → S → ℝ} (hdom : ∀ s a s', |Q₁ s a s'| ≤ |Q₂ s a s'|) :
    separablePerturbRadius P_A Q₂ ≤ separablePerturbRadius P_A Q₁ := by
  rw [separablePerturbRadius_def, separablePerturbRadius_def]
  have hm : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun p : A × S ↦ P_A p.1 p.2 :=
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
      pos_of_isIrreducible_separableActionMatrix hP_A hIrr p.1 p.2).le
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun q : S × A × S ↦ |Q₁ q.1 q.2.1 q.2.2|) + 1 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun q : S × A × S ↦ |Q₂ q.1 q.2.1 q.2.2|) + 1 := by
    refine add_le_add_left (Finset.sup'_le _ _ fun q _ ↦ ?_) 1
    exact (hdom q.1 q.2.1 q.2.2).trans
      (Finset.le_sup' (fun r : S × A × S ↦ |Q₂ r.1 r.2.1 r.2.2|) (Finset.mem_univ q))
  exact div_le_div_of_nonneg_left hm (sup'_abs_perturb_add_one_pos Q₁) hsup

/-- Whenever $|\varepsilon| < \mathrm{separablePerturbRadius}\,P_A\,Q$, every entry of
`perturbedKernel P_A Q ε` is strictly positive. -/
theorem perturbedKernel_pos [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P_A : A → S → ℝ) {Q : S → A → S → ℝ} {ε : ℝ}
    (hε : |ε| < separablePerturbRadius P_A Q) (s : S) (a : A) (s' : S) :
    0 < perturbedKernel P_A Q ε s a s' := by
  let m := Finset.univ.inf' Finset.univ_nonempty fun p : A × S ↦ P_A p.1 p.2
  let M := Finset.univ.sup' Finset.univ_nonempty fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|
  have hden : 0 < M + 1 := sup'_abs_perturb_add_one_pos Q
  have hm_le : m ≤ P_A a s' :=
    Finset.inf'_le (fun p : A × S ↦ P_A p.1 p.2) (Finset.mem_univ (a, s'))
  have hQ_le : |Q s a s'| ≤ M + 1 := by
    have h1 : |Q s a s'| ≤ M :=
      Finset.le_sup' (fun q : S × A × S ↦ |Q q.1 q.2.1 q.2.2|) (Finset.mem_univ (s, a, s'))
    linarith
  have habs_lt : |ε * Q s a s'| < P_A a s' := by
    rw [abs_mul]
    calc |ε| * |Q s a s'|
        ≤ |ε| * (M + 1) := mul_le_mul_of_nonneg_left hQ_le (abs_nonneg ε)
      _ < (m / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hε hden
      _ = m := div_mul_cancel₀ m hden.ne'
      _ ≤ P_A a s' := hm_le
  have hneg := (abs_lt.mp habs_lt).1
  rw [perturbedKernel_apply]
  linarith

/-- When every slice of $Q$ sums to zero and $|\varepsilon| < \mathrm{separablePerturbRadius}\,
P_A\,Q$, `perturbedKernel P_A Q ε` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_perturbedKernel [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    {Q : S → A → S → ℝ} (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) {ε : ℝ}
    (hε : |ε| < separablePerturbRadius P_A Q) :
    ProbabilityTheory.IsMDPTransitionKernel (perturbedKernel P_A Q ε) := by
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ (perturbedKernel_pos P_A hε s a s').le, fun s ↦ ?_⟩
  simp only [perturbedKernel_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    (hP_A a).sum_eq_one, hQ s a, mul_zero, add_zero]

/-- For every $|\varepsilon| < \mathrm{separablePerturbRadius}\,P_A\,Q$ and deterministic policy
$d : S \to A$, `policyTransitionMatrix (perturbedKernel P_A Q ε) d` is primitive. -/
theorem isPrimitive_policyTransitionMatrix_perturbedKernel [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] (P_A : A → S → ℝ) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε : |ε| < separablePerturbRadius P_A Q) (d : S → A) :
    (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsPrimitive :=
  isPrimitive_of_pos fun s s' ↦ by
    rw [policyTransitionMatrix_apply]
    exact perturbedKernel_pos P_A hε s (d s) s'

/-- For every $|\varepsilon| < \mathrm{separablePerturbRadius}\,P_A\,Q$ and deterministic policy
$d : S \to A$, `policyTransitionMatrix (perturbedKernel P_A Q ε) d` is irreducible. -/
theorem isIrreducible_policyTransitionMatrix_perturbedKernel [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (P_A : A → S → ℝ) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε : |ε| < separablePerturbRadius P_A Q) (d : S → A) :
    (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsIrreducible :=
  isIrreducible_of_pos fun s s' ↦ by
    rw [policyTransitionMatrix_apply]
    exact perturbedKernel_pos P_A hε s (d s) s'

/-- For every $|\varepsilon| < \mathrm{separablePerturbRadius}\,P_A\,Q$ and randomized policy $\pi$,
`mdpPolicyTransitionMatrix (perturbedKernel P_A Q ε) π` is primitive. -/
theorem isPrimitive_mdpPolicyTransitionMatrix_perturbedKernel [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] (P_A : A → S → ℝ) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε : |ε| < separablePerturbRadius P_A Q) {π : Matrix S A ℝ}
    (hπ : ProbabilityTheory.IsStochasticMatrix π) :
    (ProbabilityTheory.mdpPolicyTransitionMatrix (perturbedKernel P_A Q ε) π).IsPrimitive := by
  refine isPrimitive_of_pos fun s s' ↦ ?_
  have hrow_prob : ProbabilityTheory.IsProbDist (fun a ↦ π s a) :=
    ⟨fun a ↦ hπ.nonneg s a, hπ.row_sum s⟩
  obtain ⟨a₀, ha₀⟩ := hrow_prob.exists_pos
  rw [ProbabilityTheory.mdpPolicyTransitionMatrix_apply]
  exact (Finset.sum_pos_iff_of_nonneg fun a _ ↦
    mul_nonneg (perturbedKernel_pos P_A hε s a s').le (hπ.nonneg s a)).mpr
    ⟨a₀, Finset.mem_univ a₀, mul_pos (perturbedKernel_pos P_A hε s a₀ s') ha₀⟩

/-- For every $|\varepsilon| < \mathrm{separablePerturbRadius}\,P_A\,Q$ and randomized policy $\pi$,
`mdpPolicyTransitionMatrix (perturbedKernel P_A Q ε) π` is irreducible. -/
theorem isIrreducible_mdpPolicyTransitionMatrix_perturbedKernel [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (P_A : A → S → ℝ) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε : |ε| < separablePerturbRadius P_A Q) {π : Matrix S A ℝ}
    (hπ : ProbabilityTheory.IsStochasticMatrix π) :
    (ProbabilityTheory.mdpPolicyTransitionMatrix (perturbedKernel P_A Q ε) π).IsIrreducible := by
  classical
  exact (isPrimitive_mdpPolicyTransitionMatrix_perturbedKernel P_A hε hπ).isIrreducible

/-- When every slice of $Q$ sums to zero and $|\varepsilon| < \mathrm{separablePerturbRadius}\,
P_A\,Q$, `perturbedKernel P_A Q ε` forms a unichain MDP (`ProbabilityTheory.IsUnichainMDP`). -/
theorem isUnichainMDP_perturbedKernel [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [Nonempty A] {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    {Q : S → A → S → ℝ} (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) {ε : ℝ}
    (hε : |ε| < separablePerturbRadius P_A Q) :
    ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε) := by
  have hK := isMDPTransitionKernel_perturbedKernel hP_A hQ hε
  exact ⟨hK, fun d ↦ (isIrreducible_policyTransitionMatrix_perturbedKernel P_A hε d).isUnichain
    (isStochasticMatrix_policyTransitionMatrix hK d)⟩

end PerturbStability

/-! ### 3. Policywise Expansions, Uniform Bound over $M^N$ Policies, and $O(\varepsilon)$
Optimality -/

section PerturbOptimality

private lemma stationary_congr_matrix {S : Type*} [Fintype S] [DecidableEq S]
    {P₁ P₂ : Matrix S S ℝ} (heq : P₁ = P₂) (h₁ : P₁.IsUnichain) (h₂ : P₂.IsUnichain) :
    h₁.stationary = h₂.stationary := by
  cases heq; rfl

private lemma stationaryFirstOrderCorrection_congr_matrix {S : Type*} [Fintype S] [DecidableEq S]
    {P₁ P₂ Q₁ Q₂ : Matrix S S ℝ} (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
    (h₁ : P₁.IsUnichain) (h₂ : P₂.IsUnichain) :
    stationaryFirstOrderCorrection h₁ Q₁ = stationaryFirstOrderCorrection h₂ Q₂ := by
  cases hP; cases hQ; rfl

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Second-order group-inverse expansion of the stationary distribution of a fixed deterministic
policy $d : S \to A$ under `perturbedKernel P_A Q ε`, with explicit $\ell^1$ quadratic remainder
bound. -/
theorem stationary_policyTransitionMatrix_perturbed_eq {P_A : A → S → ℝ} {Q : S → A → S → ℝ}
    {ε : ℝ} {d : S → A}
    (hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain)
    (hPdε : (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain) :
    let P₀ := policyTransitionMatrix (separableKernel P_A) d
    let Q_d := policyPerturbMatrix Q d
    ∃ rem : S → ℝ,
      hPdε.stationary =
        hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d + (ε ^ 2) • rem ∧
      Matrix.l1VecNorm rem ≤
        (Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm (drazinInverse (1 - P₀))) ^ 2 := by
  dsimp only
  let P₀ := policyTransitionMatrix (separableKernel P_A) d
  let Q_d := policyPerturbMatrix Q d
  have heq := policyTransitionMatrix_perturbedKernel P_A Q ε d
  have hAdd : (P₀ + ε • Q_d).IsUnichain := heq ▸ hPdε
  have hstat := stationary_congr_matrix heq hPdε hAdd
  let D := drazinInverse (1 - P₀)
  refine ⟨(((hAdd.stationary ᵥ* Q_d) ᵥ* D) ᵥ* Q_d) ᵥ* D, ?_, ?_⟩
  · rw [hstat]; exact stationary_eq_add_firstOrder_add_sq_rem hPd₀ hAdd
  · have hprob : Matrix.l1VecNorm hAdd.stationary = 1 := by
      rw [Matrix.l1VecNorm_eq_sum_of_nonneg hAdd.isProbDist_stationary.nonneg,
        hAdd.isProbDist_stationary.sum_eq_one]
    have h1 : Matrix.l1VecNorm ((hAdd.stationary ᵥ* Q_d) ᵥ* D) ≤
        Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm D := by
      calc Matrix.l1VecNorm ((hAdd.stationary ᵥ* Q_d) ᵥ* D)
          ≤ Matrix.l1VecNorm (hAdd.stationary ᵥ* Q_d) * Matrix.linftyOpNorm D :=
            l1VecNorm_vecMul_le_mul_linftyOpNorm _ D
        _ ≤ (Matrix.l1VecNorm hAdd.stationary * Matrix.linftyOpNorm Q_d) *
              Matrix.linftyOpNorm D :=
            mul_le_mul_of_nonneg_right (l1VecNorm_vecMul_le_mul_linftyOpNorm _ Q_d)
              (Matrix.linftyOpNorm_nonneg D)
        _ = Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm D := by rw [hprob, one_mul]
    calc Matrix.l1VecNorm ((((hAdd.stationary ᵥ* Q_d) ᵥ* D) ᵥ* Q_d) ᵥ* D)
        ≤ Matrix.l1VecNorm (((hAdd.stationary ᵥ* Q_d) ᵥ* D) ᵥ* Q_d) * Matrix.linftyOpNorm D :=
          l1VecNorm_vecMul_le_mul_linftyOpNorm _ D
      _ ≤ (Matrix.l1VecNorm ((hAdd.stationary ᵥ* Q_d) ᵥ* D) * Matrix.linftyOpNorm Q_d) *
            Matrix.linftyOpNorm D :=
          mul_le_mul_of_nonneg_right (l1VecNorm_vecMul_le_mul_linftyOpNorm _ Q_d)
            (Matrix.linftyOpNorm_nonneg D)
      _ ≤ ((Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm D) * Matrix.linftyOpNorm Q_d) *
            Matrix.linftyOpNorm D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Matrix.linftyOpNorm_nonneg Q_d))
            (Matrix.linftyOpNorm_nonneg D)
      _ = (Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm D) ^ 2 := by ring

/-- Exact first-order and quadratic-remainder decomposition of `detPolicyAverageReward` under
`perturbedReward` and `perturbedKernel` for any fixed deterministic policy $d : S \to A$. -/
theorem detPolicyAverageReward_perturbed_eq (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} {Q : S → A → S → ℝ} {ε : ℝ} {d : S → A}
    (hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain)
    (hPdε : (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain) :
    detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) hPdε =
      detPolicyAverageReward (separableReward r_S r_A) hPd₀ +
        ε * (hPd₀.stationary ⬝ᵥ policyStageReward r_pert d +
          stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix Q d) ⬝ᵥ
            policyStageReward (separableReward r_S r_A) d) +
        (hPdε.stationary - hPd₀.stationary) ⬝ᵥ (ε • policyStageReward r_pert d) +
        (hPdε.stationary -
          (hPd₀.stationary +
            ε • stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix Q d))) ⬝ᵥ
          policyStageReward (separableReward r_S r_A) d := by
  have heq := policyTransitionMatrix_perturbedKernel P_A Q ε d
  have hAdd : (policyTransitionMatrix (separableKernel P_A) d +
      ε • policyPerturbMatrix Q d).IsUnichain := heq ▸ hPdε
  have hstat := stationary_congr_matrix heq hPdε hAdd
  rw [detPolicyAverageReward_eq_dotProduct, detPolicyAverageReward_eq_dotProduct,
    policyStageReward_perturbedReward, hstat]
  exact stationary_dotProduct_perturbed_eq hPd₀ hAdd
    (policyStageReward (separableReward r_S r_A) d) (policyStageReward r_pert d)

/-- Totalized perturbed average-reward function $\varepsilon \mapsto g_d^\varepsilon$ for a fixed
deterministic policy $d : S \to A$. -/
noncomputable def perturbedDetPolicyAverageReward (r_S : S → ℝ) (r_A : A → ℝ)
    (r_pert : S → A → ℝ) (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (d : S → A) (ε : ℝ) : ℝ := by
  classical
  exact if h : (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain then
    detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) h
  else 0

/-- Definitional formula for `perturbedDetPolicyAverageReward`. -/
lemma perturbedDetPolicyAverageReward_def (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    (P_A : A → S → ℝ) (Q : S → A → S → ℝ) (d : S → A) (ε : ℝ) :
    perturbedDetPolicyAverageReward r_S r_A r_pert P_A Q d ε =
      @dite _ (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain
        (Classical.propDecidable _)
        (fun h ↦ detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) h) (fun _ ↦ 0) := rfl

/-- When the perturbed policy chain is unichain, `perturbedDetPolicyAverageReward` agrees with
`detPolicyAverageReward`. -/
theorem perturbedDetPolicyAverageReward_of_isUnichain (r_S : S → ℝ) (r_A : A → ℝ)
    (r_pert : S → A → ℝ) {P_A : A → S → ℝ} {Q : S → A → S → ℝ} {d : S → A} {ε : ℝ}
    (hPdε : (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain) :
    perturbedDetPolicyAverageReward r_S r_A r_pert P_A Q d ε =
      detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) hPdε := by
  rw [perturbedDetPolicyAverageReward_def]; split_ifs; rfl

/-- At $\varepsilon = 0$, `perturbedDetPolicyAverageReward` equals the baseline separable policy
average reward. -/
theorem perturbedDetPolicyAverageReward_zero (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (Q : S → A → S → ℝ) {d : S → A}
    (hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain) :
    perturbedDetPolicyAverageReward r_S r_A r_pert P_A Q d 0 =
      detPolicyAverageReward (separableReward r_S r_A) hPd₀ := by
  have heq : policyTransitionMatrix (perturbedKernel P_A Q 0) d =
      policyTransitionMatrix (separableKernel P_A) d := by rw [perturbedKernel_zero]
  have h0 : (policyTransitionMatrix (perturbedKernel P_A Q 0) d).IsUnichain := heq.symm ▸ hPd₀
  rw [perturbedDetPolicyAverageReward_of_isUnichain r_S r_A r_pert h0,
    detPolicyAverageReward_eq_dotProduct, detPolicyAverageReward_eq_dotProduct,
    perturbedReward_zero, stationary_congr_matrix heq h0 hPd₀]

/-- Exact differentiability at $\varepsilon = 0$ of the perturbed policy average reward
$\varepsilon \mapsto g_d^\varepsilon$. -/
theorem hasDerivAt_perturbedDetPolicyAverageReward [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) (d : S → A)
    (hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain) :
    HasDerivAt (perturbedDetPolicyAverageReward r_S r_A r_pert P_A Q d)
      (hPd₀.stationary ⬝ᵥ policyStageReward r_pert d +
        stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix Q d) ⬝ᵥ
          policyStageReward (separableReward r_S r_A) d) 0 := by
  rw [hasDerivAt_iff_tendsto]
  let P₀ := policyTransitionMatrix (separableKernel P_A) d
  let Q_d := policyPerturbMatrix Q d
  let r₀ := policyStageReward (separableReward r_S r_A) d
  let r₁ := policyStageReward r_pert d
  let L := Matrix.linftyOpNorm Q_d * Matrix.linftyOpNorm (drazinInverse (1 - P₀))
  let K := L * Matrix.linftyVecNorm r₁ + L ^ 2 * Matrix.linftyVecNorm r₀
  have hlim : Tendsto (fun ε : ℝ ↦ |ε| * K) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ |ε| * K) := continuous_abs.mul continuous_const
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  refine squeeze_zero'
    (Eventually.of_forall fun ε ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    ?_ hlim
  have hrad := separablePerturbRadius_pos hP_A hIrr Q
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hrad) hrad] with ε hε_mem
  by_cases hε0 : ε = 0
  · simp [hε0]
  · have hε_abs : |ε| < separablePerturbRadius P_A Q := abs_lt.mpr hε_mem
    have hUε := isUnichainMDP_perturbedKernel hP_A hQ hε_abs
    let hPdε := hUε.isUnichain_deterministic d
    have heq := policyTransitionMatrix_perturbedKernel P_A Q ε d
    have hAdd : (P₀ + ε • Q_d).IsUnichain := heq ▸ hPdε
    have hstat := stationary_congr_matrix heq hPdε hAdd
    rw [perturbedDetPolicyAverageReward_of_isUnichain r_S r_A r_pert hPdε,
      perturbedDetPolicyAverageReward_zero r_S r_A r_pert Q hPd₀, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    have hrem_eq :
        detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) hPdε -
          detPolicyAverageReward (separableReward r_S r_A) hPd₀ -
          ε * (hPd₀.stationary ⬝ᵥ r₁ + stationaryFirstOrderCorrection hPd₀ Q_d ⬝ᵥ r₀) =
        (hAdd.stationary - hPd₀.stationary) ⬝ᵥ (ε • r₁) +
          (hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) ⬝ᵥ
            r₀ := by
      have hexp := detPolicyAverageReward_perturbed_eq r_S r_A r_pert hPd₀ hPdε
      rw [hstat] at hexp; linarith
    rw [hrem_eq]
    have hb1 : |(hAdd.stationary - hPd₀.stationary) ⬝ᵥ (ε • r₁)| ≤
        ε ^ 2 * (L * Matrix.linftyVecNorm r₁) := by
      rw [dotProduct_smul, smul_eq_mul, abs_mul]
      calc |ε| * |(hAdd.stationary - hPd₀.stationary) ⬝ᵥ r₁|
          ≤ |ε| * (Matrix.l1VecNorm (hAdd.stationary - hPd₀.stationary) *
              Matrix.linftyVecNorm r₁) :=
            mul_le_mul_of_nonneg_left
              (abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm _ _) (abs_nonneg ε)
        _ ≤ |ε| * ((|ε| * L) * Matrix.linftyVecNorm r₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (l1VecNorm_stationary_sub_le hPd₀ hAdd)
                (Matrix.linftyVecNorm_nonneg r₁)) (abs_nonneg ε)
        _ = ε ^ 2 * (L * Matrix.linftyVecNorm r₁) := by rw [← sq_abs]; ring
    have hb2 :
        |(hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) ⬝ᵥ
          r₀| ≤ ε ^ 2 * (L ^ 2 * Matrix.linftyVecNorm r₀) := by
      calc |(hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) ⬝ᵥ
            r₀|
          ≤ Matrix.l1VecNorm
              (hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) *
              Matrix.linftyVecNorm r₀ :=
            abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm _ _
        _ ≤ (ε ^ 2 * L ^ 2) * Matrix.linftyVecNorm r₀ :=
            mul_le_mul_of_nonneg_right (l1VecNorm_stationary_secondOrder_rem_le hPd₀ hAdd)
              (Matrix.linftyVecNorm_nonneg r₀)
        _ = ε ^ 2 * (L ^ 2 * Matrix.linftyVecNorm r₀) := by ring
    have hsum_le :
        |(hAdd.stationary - hPd₀.stationary) ⬝ᵥ (ε • r₁) +
          (hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) ⬝ᵥ
            r₀| ≤ ε ^ 2 * K :=
      (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
    have habs_pos : 0 < |ε| := abs_pos.mpr hε0
    calc |ε|⁻¹ *
          |(hAdd.stationary - hPd₀.stationary) ⬝ᵥ (ε • r₁) +
            (hAdd.stationary - (hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ Q_d)) ⬝ᵥ
              r₀|
        ≤ |ε|⁻¹ * (ε ^ 2 * K) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr habs_pos.le)
      _ = |ε|⁻¹ * (|ε| ^ 2 * K) := by rw [sq_abs]
      _ = |ε| * K := by rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]

/-- Explicit strictly positive policywise Lipschitz constant
$C_d = \|r_{\mathrm{pert}, d}\|_\infty + \|Q_d\|_\infty\,\|(I - P_d^0)^\#\|_\infty\,\|r_d^0\|_\infty
+ 1$ bounding $|g_d^\varepsilon - g_d^0| \le C_d\,\varepsilon$. -/
noncomputable def policyPerturbConst [Nonempty S] (r_S : S → ℝ) (r_A : A → ℝ)
    (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    (Q : S → A → S → ℝ) (d : S → A) : ℝ :=
  let hPd₀ := (isUnichainMDP_separableKernel hP_A hIrr).isUnichain_deterministic d
  Matrix.linftyVecNorm (policyStageReward r_pert d) +
    Matrix.linftyOpNorm (policyPerturbMatrix Q d) *
      Matrix.linftyOpNorm hPd₀.deviationMatrix *
      Matrix.linftyVecNorm (policyStageReward (separableReward r_S r_A) d) + 1

/-- Definitional formula for `policyPerturbConst`. -/
lemma policyPerturbConst_def [Nonempty S] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) (d : S → A) :
    policyPerturbConst r_S r_A r_pert hP_A hIrr Q d =
      Matrix.linftyVecNorm (policyStageReward r_pert d) +
        Matrix.linftyOpNorm (policyPerturbMatrix Q d) *
          Matrix.linftyOpNorm
            ((isUnichainMDP_separableKernel hP_A hIrr).isUnichain_deterministic d).deviationMatrix *
          Matrix.linftyVecNorm (policyStageReward (separableReward r_S r_A) d) + 1 := rfl

/-- Representation of `policyPerturbConst` directly in terms of the group inverse
`drazinInverse (1 - policyTransitionMatrix (separableKernel P_A) d)`. -/
theorem policyPerturbConst_eq_drazinInverse [Nonempty S] (r_S : S → ℝ) (r_A : A → ℝ)
    (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) (d : S → A) :
    policyPerturbConst r_S r_A r_pert hP_A hIrr Q d =
      Matrix.linftyVecNorm (policyStageReward r_pert d) +
        Matrix.linftyOpNorm (policyPerturbMatrix Q d) *
          Matrix.linftyOpNorm
            (drazinInverse (1 - policyTransitionMatrix (separableKernel P_A) d)) *
          Matrix.linftyVecNorm (policyStageReward (separableReward r_S r_A) d) + 1 := by
  let hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain :=
    (isUnichainMDP_separableKernel hP_A hIrr).isUnichain_deterministic d
  have hD : hPd₀.deviationMatrix =
      drazinInverse (1 - policyTransitionMatrix (separableKernel P_A) d) :=
    (drazinInverse_one_sub_eq_deviationMatrix hPd₀).symm
  rw [policyPerturbConst_def]
  change Matrix.linftyVecNorm (policyStageReward r_pert d) +
      Matrix.linftyOpNorm (policyPerturbMatrix Q d) *
        Matrix.linftyOpNorm hPd₀.deviationMatrix *
        Matrix.linftyVecNorm (policyStageReward (separableReward r_S r_A) d) + 1 = _
  rw [hD]

/-- For every deterministic policy $d : S \to A$, `policyPerturbConst` is strictly positive. -/
theorem policyPerturbConst_pos [Nonempty S] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) (d : S → A) :
    0 < policyPerturbConst r_S r_A r_pert hP_A hIrr Q d := by
  rw [policyPerturbConst_def]
  have h1 := Matrix.linftyVecNorm_nonneg (policyStageReward r_pert d)
  have h2 := mul_nonneg
    (mul_nonneg (Matrix.linftyOpNorm_nonneg (policyPerturbMatrix Q d))
      (Matrix.linftyOpNorm_nonneg
        ((isUnichainMDP_separableKernel hP_A hIrr).isUnichain_deterministic d).deviationMatrix))
    (Matrix.linftyVecNorm_nonneg (policyStageReward (separableReward r_S r_A) d))
  linarith

/-- Monotonicity of `policyPerturbConst` under pointwise bounds on $r_{\mathrm{pert}}$ and $Q$. -/
theorem policyPerturbConst_mono_abs [Nonempty S] (r_S : S → ℝ) (r_A : A → ℝ)
    {r₁ r₂ : S → A → ℝ} (hr : ∀ s a, |r₁ s a| ≤ |r₂ s a|) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q₁ Q₂ : S → A → S → ℝ}
    (hQ : ∀ s a s', |Q₁ s a s'| ≤ |Q₂ s a s'|) (d : S → A) :
    policyPerturbConst r_S r_A r₁ hP_A hIrr Q₁ d ≤
      policyPerturbConst r_S r_A r₂ hP_A hIrr Q₂ d := by
  rw [policyPerturbConst_def, policyPerturbConst_def]
  have hr_le : Matrix.linftyVecNorm (policyStageReward r₁ d) ≤
      Matrix.linftyVecNorm (policyStageReward r₂ d) := by
    rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
    refine Finset.sup'_le _ _ fun s _ ↦ (hr s (d s)).trans ?_
    exact Finset.le_sup' (fun u : S ↦ |policyStageReward r₂ d u|) (Finset.mem_univ s)
  have hQ_le : Matrix.linftyOpNorm (policyPerturbMatrix Q₁ d) ≤
      Matrix.linftyOpNorm (policyPerturbMatrix Q₂ d) := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum, Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    calc ∑ s' : S, |policyPerturbMatrix Q₁ d s s'|
        ≤ ∑ s' : S, |policyPerturbMatrix Q₂ d s s'| := Finset.sum_le_sum fun s' _ ↦ hQ s (d s) s'
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun u : S ↦ ∑ s' : S, |policyPerturbMatrix Q₂ d u s'|) :=
          Finset.le_sup' (fun u : S ↦ ∑ s' : S, |policyPerturbMatrix Q₂ d u s'|)
            (Finset.mem_univ s)
  have hprod_le := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hQ_le (Matrix.linftyOpNorm_nonneg
      ((isUnichainMDP_separableKernel hP_A hIrr).isUnichain_deterministic d).deviationMatrix))
    (Matrix.linftyVecNorm_nonneg (policyStageReward (separableReward r_S r_A) d))
  linarith

/-- Policywise linear average-reward perturbation bound $|g_d^\varepsilon - g_d^0| \le C_d\,
\varepsilon$ for any $\varepsilon \ge 0$ at which `perturbedKernel P_A Q ε` is a unichain MDP. -/
theorem abs_detPolicyAverageReward_perturbed_sub_le_of_isUnichainMDP [Nonempty S]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) (d : S → A) :
    let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
    |detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic d) -
      detPolicyAverageReward (separableReward r_S r_A)
        (hU₀.isUnichain_deterministic d)| ≤
      policyPerturbConst r_S r_A r_pert hP_A hIrr Q d * ε := by
  dsimp only
  let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
  let hPd₀ : (policyTransitionMatrix (separableKernel P_A) d).IsUnichain :=
    hU₀.isUnichain_deterministic d
  let hPdε : (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsUnichain :=
    hUε.isUnichain_deterministic d
  have heq := policyTransitionMatrix_perturbedKernel P_A Q ε d
  have hAdd : (policyTransitionMatrix (separableKernel P_A) d +
      ε • policyPerturbMatrix Q d).IsUnichain := heq ▸ hPdε
  have hstat := stationary_congr_matrix heq hPdε hAdd
  have hlhs :
      detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) (hUε.isUnichain_deterministic d) =
        hAdd.stationary ⬝ᵥ
          (policyStageReward (separableReward r_S r_A) d + ε • policyStageReward r_pert d) := by
    change detPolicyAverageReward (perturbedReward r_S r_A r_pert ε) hPdε = _
    rw [detPolicyAverageReward_eq_dotProduct, policyStageReward_perturbedReward, hstat]
  have hrhs :
      detPolicyAverageReward (separableReward r_S r_A) (hU₀.isUnichain_deterministic d) =
        hPd₀.stationary ⬝ᵥ policyStageReward (separableReward r_S r_A) d := by
    change detPolicyAverageReward (separableReward r_S r_A) hPd₀ = _
    rw [detPolicyAverageReward_eq_dotProduct]
  rw [hlhs, hrhs, policyPerturbConst_eq_drazinInverse]
  have hbound := abs_stationary_dotProduct_perturbed_sub_le hPd₀ hε₀ hAdd
    (policyStageReward (separableReward r_S r_A) d) (policyStageReward r_pert d)
  linarith

/-- Policywise linear average-reward perturbation bound $|g_d^\varepsilon - g_d^0| \le C_d\,
\varepsilon$ valid for all $0 \le \varepsilon < \mathrm{separablePerturbRadius}\,P_A\,Q$. -/
theorem abs_detPolicyAverageReward_perturbed_sub_le [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < separablePerturbRadius P_A Q) (d : S → A) :
    let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
    let hUε := isUnichainMDP_perturbedKernel hP_A hQ
      (by rwa [abs_of_nonneg hε₀] : |ε| < separablePerturbRadius P_A Q)
    |detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic d) -
      detPolicyAverageReward (separableReward r_S r_A)
        (hU₀.isUnichain_deterministic d)| ≤
      policyPerturbConst r_S r_A r_pert hP_A hIrr Q d * ε :=
  abs_detPolicyAverageReward_perturbed_sub_le_of_isUnichainMDP r_S r_A r_pert hP_A hIrr hε₀
    (isUnichainMDP_perturbedKernel hP_A hQ (by rwa [abs_of_nonneg hε₀])) d

/-- Exact cardinality $|S \to A| = |A|^{|S|}$ ($M^N$) of stationary policies. -/
theorem card_stationaryPolicies :
    Fintype.card (S → A) = Fintype.card A ^ Fintype.card S :=
  Fintype.card_fun

/-- Uniform positive perturbation constant $C = \max_{d : S \to A} C_d$ over all $M^N$
deterministic stationary policies. -/
noncomputable def uniformPolicyPerturbConst [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (policyPerturbConst r_S r_A r_pert hP_A hIrr Q)

/-- Definitional formula for `uniformPolicyPerturbConst`. -/
lemma uniformPolicyPerturbConst_def [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) :
    uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q =
      Finset.univ.sup' Finset.univ_nonempty (policyPerturbConst r_S r_A r_pert hP_A hIrr Q) := rfl

/-- Every policywise constant `policyPerturbConst ... d` is bounded above by
`uniformPolicyPerturbConst`. -/
theorem policyPerturbConst_le_uniformPolicyPerturbConst [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) (d : S → A) :
    policyPerturbConst r_S r_A r_pert hP_A hIrr Q d ≤
      uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q :=
  Finset.le_sup' (policyPerturbConst r_S r_A r_pert hP_A hIrr Q) (Finset.mem_univ d)

/-- `uniformPolicyPerturbConst` is strictly positive. -/
theorem uniformPolicyPerturbConst_pos [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) (Q : S → A → S → ℝ) :
    0 < uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (policyPerturbConst_pos r_S r_A r_pert hP_A hIrr Q (fun _ ↦ a₀)).trans_le
    (policyPerturbConst_le_uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q (fun _ ↦ a₀))

/-- Monotonicity of `uniformPolicyPerturbConst` under pointwise bounds on $r_{\mathrm{pert}}$ and
$Q$. -/
theorem uniformPolicyPerturbConst_mono_abs [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) {r₁ r₂ : S → A → ℝ} (hr : ∀ s a, |r₁ s a| ≤ |r₂ s a|)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q₁ Q₂ : S → A → S → ℝ}
    (hQ : ∀ s a s', |Q₁ s a s'| ≤ |Q₂ s a s'|) :
    uniformPolicyPerturbConst r_S r_A r₁ hP_A hIrr Q₁ ≤
      uniformPolicyPerturbConst r_S r_A r₂ hP_A hIrr Q₂ := by
  rw [uniformPolicyPerturbConst_def]
  exact Finset.sup'_le _ _ fun d _ ↦
    (policyPerturbConst_mono_abs r_S r_A hr hP_A hIrr hQ d).trans
      (policyPerturbConst_le_uniformPolicyPerturbConst r_S r_A r₂ hP_A hIrr Q₂ d)

/-- Uniform policy perturbation bound $|g_d^\varepsilon - g_d^0| \le C\,\varepsilon$ across all
deterministic stationary policies $d : S \to A$ at any unichain $\varepsilon \ge 0$. -/
theorem abs_detPolicyAverageReward_perturbed_sub_le_uniform_of_isUnichainMDP
    [Nonempty S] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) (d : S → A) :
    let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
    |detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic d) -
      detPolicyAverageReward (separableReward r_S r_A)
        (hU₀.isUnichain_deterministic d)| ≤
      uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε :=
  (abs_detPolicyAverageReward_perturbed_sub_le_of_isUnichainMDP r_S r_A r_pert hP_A hIrr hε₀
    hUε d).trans
    (mul_le_mul_of_nonneg_right
      (policyPerturbConst_le_uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q d) hε₀)

/-- Uniform policy perturbation bound $|g_d^\varepsilon - g_d^0| \le C\,\varepsilon$ valid
simultaneously for all $0 \le \varepsilon < \mathrm{separablePerturbRadius}\,P_A\,Q$ and all
deterministic stationary policies $d : S \to A$. -/
theorem abs_detPolicyAverageReward_perturbed_sub_le_uniform [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < separablePerturbRadius P_A Q) (d : S → A) :
    let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
    let hUε := isUnichainMDP_perturbedKernel hP_A hQ
      (by rwa [abs_of_nonneg hε₀] : |ε| < separablePerturbRadius P_A Q)
    |detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic d) -
      detPolicyAverageReward (separableReward r_S r_A)
        (hU₀.isUnichain_deterministic d)| ≤
      uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε :=
  abs_detPolicyAverageReward_perturbed_sub_le_uniform_of_isUnichainMDP r_S r_A r_pert hP_A hIrr
    hε₀ (isUnichainMDP_perturbedKernel hP_A hQ (by rwa [abs_of_nonneg hε₀])) d

/-- Upper bound $g_\varepsilon^* \le g_0^* + C\,\varepsilon$ on the perturbed optimal average reward
in terms of the unperturbed optimal average reward and `uniformPolicyPerturbConst`. -/
theorem optimalAverageReward_perturbed_le [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
    optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) ≤
      optimalAverageReward hU₀ (separableReward r_S r_A) +
        uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε := by
  dsimp only
  let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
  obtain ⟨d, hd⟩ := exists_detPolicyAverageReward_eq_optimalAverageReward hUε
    (perturbedReward r_S r_A r_pert ε)
  have hdiff := (abs_le.mp
    (abs_detPolicyAverageReward_perturbed_sub_le_uniform_of_isUnichainMDP r_S r_A r_pert hP_A hIrr
      hε₀ hUε d)).2
  have hopt₀ := detPolicyAverageReward_le_optimalAverageReward hU₀ (separableReward r_S r_A) d
  linarith

/-- Upper bound $g_\varepsilon^* \le g^* + C\,\varepsilon$ expressing the perturbed optimal average
reward bound directly in terms of `separableOptimalGain`. -/
theorem optimalAverageReward_perturbed_le_separableOptimalGain [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) ≤
      separableOptimalGain r_S r_A P_A +
        uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε := by
  have hle := optimalAverageReward_perturbed_le r_S r_A r_pert hP_A hIrr hε₀ hUε
  have hg₀ := (totallySeparable_optimal_policy r_S r_A hP_A hIrr).2.2.1
  linarith

/-- Lower bound $g^* - C\,\varepsilon \le g_{\pi^*, \varepsilon}$ on the perturbed average reward of
any constant policy $s \mapsto a^*$ whose action $a^*$ maximizes `separableActionObjective`. -/
theorem detPolicyAverageReward_const_perturbed_ge_of_isMaxOn [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {a_star : A} (hmax : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star)
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    separableOptimalGain r_S r_A P_A -
        uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε ≤
      detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic (fun _ ↦ a_star)) := by
  let hU₀ := isUnichainMDP_separableKernel hP_A hIrr
  let hPd₀ : (policyTransitionMatrix (separableKernel P_A) (fun _ ↦ a_star)).IsUnichain :=
    hU₀.isUnichain_deterministic (fun _ ↦ a_star)
  have hlow := (abs_le.mp
    (abs_detPolicyAverageReward_perturbed_sub_le_uniform_of_isUnichainMDP r_S r_A r_pert hP_A hIrr
      hε₀ hUε (fun _ ↦ a_star))).1
  have hbase : detPolicyAverageReward (separableReward r_S r_A) hPd₀ =
      separableOptimalGain r_S r_A P_A := by
    rw [detPolicyAverageReward_const_separable_eq_objective r_S r_A hP_A a_star hPd₀,
      separableOptimalGain_eq_of_isMaxOn r_S r_A P_A hmax]
  change -(uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε) ≤
    detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
      (hUε.isUnichain_deterministic (fun _ ↦ a_star)) -
      detPolicyAverageReward (separableReward r_S r_A) hPd₀ at hlow
  linarith

/-- Lower bound $g^* - C\,\varepsilon \le g_{\pi^*, \varepsilon}$ on the perturbed average reward of
`separableOptimalPolicy`. -/
theorem detPolicyAverageReward_separableOptimal_perturbed_ge [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    separableOptimalGain r_S r_A P_A -
        uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q * ε ≤
      detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
        (hUε.isUnichain_deterministic (separableOptimalPolicy r_S r_A P_A)) := by
  rw [separableOptimalPolicy_def]
  exact detPolicyAverageReward_const_perturbed_ge_of_isMaxOn r_S r_A r_pert hP_A hIrr
    (isMaxOn_separableOptimalAction r_S r_A P_A) hε₀ hUε

/-- Quantitative optimality-gap bound $0 \le g_\varepsilon^* - g_{\pi^*, \varepsilon} \le 2 C\,
\varepsilon$ for any action $a^*$ maximizing `separableActionObjective`. -/
theorem optimalAverageReward_sub_const_perturbed_le_of_isMaxOn [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {a_star : A} (hmax : IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star)
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    let π_star : S → A := fun _ ↦ a_star
    let rε := perturbedReward r_S r_A r_pert ε
    0 ≤ optimalAverageReward hUε rε -
        detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ∧
      optimalAverageReward hUε rε -
        detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ≤
        (2 * uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q) * ε := by
  dsimp only
  let π_star : S → A := fun _ ↦ a_star
  refine ⟨sub_nonneg.mpr
    (detPolicyAverageReward_le_optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) π_star),
    ?_⟩
  have hup := optimalAverageReward_perturbed_le_separableOptimalGain r_S r_A r_pert hP_A hIrr
    hε₀ hUε
  have hlow := detPolicyAverageReward_const_perturbed_ge_of_isMaxOn r_S r_A r_pert hP_A hIrr
    hmax hε₀ hUε
  linarith

/-- Quantitative optimality-gap bound $0 \le g_\varepsilon^* - g_{\pi^*, \varepsilon} \le 2 C\,
\varepsilon$ for `separableOptimalPolicy`. -/
theorem optimalAverageReward_sub_separableOptimal_perturbed_le [Nonempty S] [Nonempty A]
    (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible) {Q : S → A → S → ℝ}
    {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε)) :
    let π_star := separableOptimalPolicy r_S r_A P_A
    0 ≤ optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) -
        detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
          (hUε.isUnichain_deterministic π_star) ∧
      optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) -
        detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
          (hUε.isUnichain_deterministic π_star) ≤
        (2 * uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q) * ε := by
  dsimp only
  rw [separableOptimalPolicy_def]
  exact optimalAverageReward_sub_const_perturbed_le_of_isMaxOn r_S r_A r_pert hP_A hIrr
    (isMaxOn_separableOptimalAction r_S r_A P_A) hε₀ hUε

end PerturbOptimality

section MainTheorem

private lemma isMaxOn_separableActionObjective_of_stationary {S A : Type*} [Fintype S]
    [DecidableEq S] (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) {a_star : A}
    (hmax : IsMaxOn
      (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a)
      Set.univ a_star) :
    IsMaxOn (separableActionObjective r_S r_A P_A) Set.univ a_star := fun a ha ↦ by
  have h := hmax ha
  simpa only [stationary_separableActionMatrix_eq hP_A, separableActionObjective_apply] using h

private lemma isMaxOn_stationary_separableOptimalAction {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) {P_A : A → S → ℝ}
    (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a)) :
    IsMaxOn
      (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a)
      Set.univ (separableOptimalAction r_S r_A P_A) := fun a _ ↦ by
  change (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a ≤
    (isUnichain_separableActionMatrix hP_A (separableOptimalAction r_S r_A P_A)).stationary ⬝ᵥ
      r_S + r_A (separableOptimalAction r_S r_A P_A)
  simpa only [stationary_separableActionMatrix_eq hP_A, ← separableActionObjective_apply] using
    separableOptimalAction_le r_S r_A P_A a

/-- Maximizer-general $\mathcal{O}(\varepsilon)$-optimality for nearly separable MDPs: for any
action $a^*$ maximizing $\pi_a^\top r_S + r_A(a)$, there exist $C > 0$ and $\varepsilon_0 > 0$ such
that for every $0 \le \varepsilon < \varepsilon_0$, the perturbed MDP is unichain with irreducible
policy chains and the constant policy $s \mapsto a^*$ satisfies
$0 \le g_\varepsilon^* - g_{\pi^*, \varepsilon} \le C\,\varepsilon$. -/
theorem nearlySeparable_epsilon_optimal_of_isMaxOn {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {Q : S → A → S → ℝ} (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) {a_star : A}
    (hmax : IsMaxOn
      (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a)
      Set.univ a_star) :
    let π_star : S → A := fun _ ↦ a_star
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε),
        (∀ d : S → A, (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsIrreducible) ∧
        0 ≤ optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) -
          detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
            (hUε.isUnichain_deterministic π_star) ∧
        optimalAverageReward hUε (perturbedReward r_S r_A r_pert ε) -
          detPolicyAverageReward (perturbedReward r_S r_A r_pert ε)
            (hUε.isUnichain_deterministic π_star) ≤ C * ε := by
  dsimp only
  have hmax_obj := isMaxOn_separableActionObjective_of_stationary r_S r_A hP_A hmax
  refine ⟨2 * uniformPolicyPerturbConst r_S r_A r_pert hP_A hIrr Q,
    mul_pos zero_lt_two (uniformPolicyPerturbConst_pos r_S r_A r_pert hP_A hIrr Q),
    separablePerturbRadius P_A Q, separablePerturbRadius_pos hP_A hIrr Q,
    fun ε hε₀ hε₁ ↦ ?_⟩
  have hε_abs : |ε| < separablePerturbRadius P_A Q := by rwa [abs_of_nonneg hε₀]
  let hUε := isUnichainMDP_perturbedKernel hP_A hQ hε_abs
  obtain ⟨hgap₀, hgap₁⟩ := optimalAverageReward_sub_const_perturbed_le_of_isMaxOn r_S r_A r_pert
    hP_A hIrr hmax_obj hε₀ hUε
  exact ⟨hUε, isIrreducible_policyTransitionMatrix_perturbedKernel P_A hε_abs, hgap₀, hgap₁⟩

/-- Order-$\varepsilon$ average-optimality of `separableOptimalPolicy` in nearly separable MDPs. -/
theorem nearlySeparable_epsilon_optimal {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {Q : S → A → S → ℝ} (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0) :
    let π_star := separableOptimalPolicy r_S r_A P_A
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε),
        (∀ d : S → A, (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsIrreducible) ∧
        let rε := perturbedReward r_S r_A r_pert ε
        0 ≤ optimalAverageReward hUε rε -
            detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ∧
          optimalAverageReward hUε rε -
            detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ≤ C * ε := by
  dsimp only
  rw [separableOptimalPolicy_def]
  exact nearlySeparable_epsilon_optimal_of_isMaxOn r_S r_A r_pert hP_A hIrr hQ
    (isMaxOn_stationary_separableOptimalAction r_S r_A hP_A)

/-- Companion formulation of $\mathcal{O}(\varepsilon)$-optimality parameterized by any family of
stationary probability distributions $\pi_A : A \to S \to \mathbb{R}$ of the baseline action chains
and any action $a^*$ maximizing $\pi_a^\top r_S + r_A(a)$. -/
theorem nearlySeparable_epsilon_optimal_of_stationary {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ) (r_pert : S → A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {Q : S → A → S → ℝ} (hQ : ∀ s a, ∑ s' : S, Q s a s' = 0)
    {π_A : A → S → ℝ} (hπ_prob : ∀ a, ProbabilityTheory.IsProbDist (π_A a))
    (hπ_stat : ∀ a, ProbabilityTheory.IsStationaryMeasure (separableActionMatrix P_A a) (π_A a))
    {a_star : A} (hmax : ∀ a : A, π_A a ⬝ᵥ r_S + r_A a ≤ π_A a_star ⬝ᵥ r_S + r_A a_star) :
    let π_star : S → A := fun _ ↦ a_star
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernel P_A Q ε),
        (∀ d : S → A, (policyTransitionMatrix (perturbedKernel P_A Q ε) d).IsIrreducible) ∧
        let rε := perturbedReward r_S r_A r_pert ε
        0 ≤ optimalAverageReward hUε rε -
            detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ∧
          optimalAverageReward hUε rε -
            detPolicyAverageReward rε (hUε.isUnichain_deterministic π_star) ≤ C * ε := by
  have hπ_eq : ∀ a : A, π_A a = P_A a := fun a ↦
    eq_of_isStationaryMeasure_separableActionMatrix (hπ_prob a) (hπ_stat a)
  refine nearlySeparable_epsilon_optimal_of_isMaxOn r_S r_A r_pert hP_A hIrr hQ fun a _ ↦ ?_
  change (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a ≤
    (isUnichain_separableActionMatrix hP_A a_star).stationary ⬝ᵥ r_S + r_A a_star
  rw [stationary_separableActionMatrix_eq hP_A a, stationary_separableActionMatrix_eq hP_A a_star,
    ← hπ_eq a, ← hπ_eq a_star]
  exact hmax a

/-- Order-$\varepsilon$ average-optimality for $\varepsilon$-indexed reward and transition
perturbation families `(r_ε, Q_ε)` uniformly bounded over $\varepsilon \ge 0$ and $(s, a, s')$,
evaluated at any baseline global maximizer $a^*$. -/
theorem nearlySeparable_epsilon_optimal_family_of_isMaxOn {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {r_ε : ℝ → S → A → ℝ} {Q_ε : ℝ → S → A → S → ℝ}
    (hQ_sum : ∀ ε, 0 ≤ ε → ∀ s a, ∑ s' : S, Q_ε ε s a s' = 0)
    (hr_bdd : ∃ B_r : ℝ, ∀ ε, 0 ≤ ε → ∀ s a, |r_ε ε s a| ≤ B_r)
    (hQ_bdd : ∃ B_Q : ℝ, ∀ ε, 0 ≤ ε → ∀ s a s', |Q_ε ε s a s'| ≤ B_Q)
    {a_star : A} (hmax : IsMaxOn
      (fun a ↦ (isUnichain_separableActionMatrix hP_A a).stationary ⬝ᵥ r_S + r_A a)
      Set.univ a_star) :
    let π_star : S → A := fun _ ↦ a_star
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernelFamily P_A Q_ε ε),
        (∀ d : S → A,
          (policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) d).IsIrreducible) ∧
        0 ≤ optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
          detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
            (hUε.isUnichain_deterministic π_star) ∧
        optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
          detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
            (hUε.isUnichain_deterministic π_star) ≤ C * ε := by
  dsimp only
  obtain ⟨B_r, hB_r⟩ := hr_bdd
  obtain ⟨B_Q, hB_Q⟩ := hQ_bdd
  let r_cap : S → A → ℝ := fun _ _ ↦ B_r
  let Q_cap : S → A → S → ℝ := fun _ _ _ ↦ B_Q
  have hmax_obj := isMaxOn_separableActionObjective_of_stationary r_S r_A hP_A hmax
  refine ⟨2 * uniformPolicyPerturbConst r_S r_A r_cap hP_A hIrr Q_cap,
    mul_pos zero_lt_two (uniformPolicyPerturbConst_pos r_S r_A r_cap hP_A hIrr Q_cap),
    separablePerturbRadius P_A Q_cap, separablePerturbRadius_pos hP_A hIrr Q_cap,
    fun ε hε₀ hε₁ ↦ ?_⟩
  have hdom_r : ∀ s a, |r_ε ε s a| ≤ |r_cap s a| := fun s a ↦
    (hB_r ε hε₀ s a).trans (le_abs_self B_r)
  have hdom_Q : ∀ s a s', |Q_ε ε s a s'| ≤ |Q_cap s a s'| := fun s a s' ↦
    (hB_Q ε hε₀ s a s').trans (le_abs_self B_Q)
  have hrad_le := separablePerturbRadius_antitone_abs hP_A hIrr hdom_Q
  have hε_abs : |ε| < separablePerturbRadius P_A (Q_ε ε) := by
    rw [abs_of_nonneg hε₀]; exact hε₁.trans_le hrad_le
  let hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernelFamily P_A Q_ε ε) :=
    isUnichainMDP_perturbedKernel hP_A (hQ_sum ε hε₀) hε_abs
  obtain ⟨hgap₀, hgap₁⟩ := optimalAverageReward_sub_const_perturbed_le_of_isMaxOn r_S r_A (r_ε ε)
    hP_A hIrr hmax_obj hε₀ hUε
  have hconst_le := uniformPolicyPerturbConst_mono_abs r_S r_A hdom_r hP_A hIrr hdom_Q
  refine ⟨hUε, isIrreducible_policyTransitionMatrix_perturbedKernel P_A hε_abs, hgap₀, ?_⟩
  exact hgap₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst_le zero_le_two)
    hε₀)

/-- Order-$\varepsilon$ average-optimality of `separableOptimalPolicy` for $\varepsilon$-indexed
perturbation families `(r_ε, Q_ε)` uniformly bounded over $\varepsilon \ge 0$ and $(s, a, s')$. -/
theorem nearlySeparable_epsilon_optimal_family {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] (r_S : S → ℝ) (r_A : A → ℝ)
    {P_A : A → S → ℝ} (hP_A : ∀ a, ProbabilityTheory.IsProbDist (P_A a))
    (hIrr : ∀ a, (separableActionMatrix P_A a).IsIrreducible)
    {r_ε : ℝ → S → A → ℝ} {Q_ε : ℝ → S → A → S → ℝ}
    (hQ_sum : ∀ ε, 0 ≤ ε → ∀ s a, ∑ s' : S, Q_ε ε s a s' = 0)
    (hr_bdd : ∃ B_r : ℝ, ∀ ε, 0 ≤ ε → ∀ s a, |r_ε ε s a| ≤ B_r)
    (hQ_bdd : ∃ B_Q : ℝ, ∀ ε, 0 ≤ ε → ∀ s a s', |Q_ε ε s a s'| ≤ B_Q) :
    let π_star := separableOptimalPolicy r_S r_A P_A
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernelFamily P_A Q_ε ε),
        (∀ d : S → A,
          (policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) d).IsIrreducible) ∧
        0 ≤ optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
          detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
            (hUε.isUnichain_deterministic π_star) ∧
        optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
          detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
            (hUε.isUnichain_deterministic π_star) ≤ C * ε := by
  dsimp only
  rw [separableOptimalPolicy_def]
  exact nearlySeparable_epsilon_optimal_family_of_isMaxOn r_S r_A hP_A hIrr hQ_sum hr_bdd hQ_bdd
    (isMaxOn_stationary_separableOptimalAction r_S r_A hP_A)

end MainTheorem

end Papers.arxiv_2510_23335
