module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23500.AlphaSum
public import Papers.arxiv_2507_23500.Defs
public import Papers.arxiv_2507_23500.PermutationProb
public import Papers.arxiv_2507_23500.RandomSampling
public import Papers.arxiv_2507_23500.RefutationsAndWitnesses
public import Papers.arxiv_2507_23500.SecretaryAlgorithms
public import Papers.arxiv_2507_23500.TruthfulMechanism

/-!
# Online Combinatorial Allocation with Interdependent Values (`arXiv:2507.23500`)

Lean 4 formalization of Michal Feldman, Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser,
*Online Combinatorial Allocation with Interdependent Values* (`arXiv:2507.23500`, DOI:
`10.1145/3736252.3742518`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2507_23500.Defs`: Section 2 model and valuation classes (Definitions 1–4,
  separability, allocations, matchings, optimal welfare, and deterministic oracles), reusing
  `Cslib.GameTheory.CombinatorialAuction.Allocation`, `welfare`, and `unitDemandValuation`.
* `Papers.arxiv_2507_23500.PermutationProb`: uniform permutation conditioning and subset-averaging
  identities on `Cslib.Probability.PMF.uniformOfFintype` and `uniformOfFinset`.
* `Papers.arxiv_2507_23500.AlphaSum`: exact non-asymptotic proofs of Claim 1
  (`claim_alpha_sum_half`, `claim_alpha_sum_2e`, `claim_alpha_sum_2e_five`,
  `claim_alpha_sum_literal_2e`) and the line 433 subadditivity index counterexample
  (`counterexample_alpha_subadd_index`).
* `Papers.arxiv_2507_23500.SecretaryAlgorithms`: Algorithms 1 and 2, Lemma 1
  (`lem_xos_items_prob`), Theorem 1 (`thm_secretary_algo_2e`, `thm_secretary_algo_2e_one`,
  `counterexample_secretary_algo_2e_n2`), and Theorem 2 (`thm_secretary_algo_XOSoS`).
* `Papers.arxiv_2507_23500.RandomSampling`: Lemma 2 (`lem_4_approx_random_sampling`,
  `counterexample_lem_4_approx_without_self_signal`) and the Section 3.3 `4α`-competitive
  black-box framework (`framework_4alpha_competitive`).
* `Papers.arxiv_2507_23500.TruthfulMechanism`: Section 4.1 incentive compatibility definitions
  (Definition 5), literal `Rei19-Allocation-Subroutine`, Algorithm 4 (`alg:secretary-mechanism`),
  and Lemma 3 (`lem_truthful`, `alg4_isIR`, `alg4_hasNonnegPayments`).
* `Papers.arxiv_2507_23500.RefutationsAndWitnesses`: formal refutations of literal Theorem 3
  (`disproof_thm_secretary_e_rei19`, `disproof_rei19_no_const_approx`) and literal Theorem 4
  (`disproof_thm_secretary_truthful`, `disproof_alg4_no_const_approx`) via the tie-breaking-free
  `3n`-item Blocker family, together with non-degenerate joint non-vacuity witnesses
  (`nonvacuity_section3_and_4`, `nonvacuity_framework`). Informal Theorem 2 (`main.tex`, lines
  245–247), which depends on the refuted Theorems 3 and 4, is omitted.
-/

public section

namespace Papers.arxiv_2507_23500

/-- **Informal Theorem 1 (`main.tex`, lines 231–235)**: for non-strategic online combinatorial
allocation with `n ≥ 3` agents and interdependent valuations that are XOS over items, Algorithm 1
is `2e`-competitive under subadditivity over signals, and Algorithm 2 is `4`-competitive under the
stricter condition of XOS over signals. -/
theorem informal_thm_1 {n m : ℕ} (hn : 3 ≤ n)
    (inst : InterdependentInstance (Fin n) (Fin m))
    (hxos_items : ∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s))
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidOptOracle oracle) :
    ((∀ i X, IsSubadditiveOverSignals (inst.val i X)) →
      inst.opt / (2 * Real.exp 1) ≤
        secretaryExpectedWelfare inst oracle (Nat.floor ((n : ℝ) / Real.exp 1))) ∧
    ((have : NeZero n := ⟨by omega⟩; ∀ i X, IsXOSOverSignals (inst.val i X)) →
      inst.opt / 4 ≤ secretaryExpectedWelfare inst oracle (n / 2)) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨fun hsub => thm_secretary_algo_2e hn inst hxos_items hsub horacle,
    fun hxos => thm_secretary_algo_XOSoS inst hxos_items hxos horacle⟩

end Papers.arxiv_2507_23500
