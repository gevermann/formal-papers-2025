module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2510_01536.Chernoff
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QScale Propagation Sub-Protocol

This module formalizes Appendix D of `arXiv:2510.01536` (`main.tex:971-1079`) on a single genuine
set-valued Markov chain `propMarkovChain p : Cslib.Probability.MarkovChain (Finset P)`:

* In each round, every process `i ∈ H` holding message `m` independently sends `m` to every
  process `j ∈ P` with probability `p : unitInterval` (`propRoundStep`).
* **Theorem 1 (`thm:all:receive`, `main.tex:977-1011`)**: `thm_all_receive` proves both
  closed-form lower bounds
  `Pr(all receive by round k) ≥ 1 - (n - χ) * exp (-k * χ * p) ≥ 1 - (n - χ) / (k * χ * p)`.
* **Theorem 2 (`thm:all:receive:exact`, `main.tex:1013-1066`)**: `thm_all_receive_exact` proves
  the exact Markov-chain matrix formula `Pr(all receive by round k) = I_χ * T^k * I_n`, where
  `T_{s,t} = Pr(Bin(n - s, 1 - (1 - p)^s) = t - s)` for `t ≥ s` and `0` for `t < s`.

## Main definitions

* `Papers.arxiv_2510_01536.receiveProb`: single-round reception probability `1 - (1 - p)^s` in
  `unitInterval`.
* `Papers.arxiv_2510_01536.propRoundStep`: one round of independent push propagation.
* `Papers.arxiv_2510_01536.propMarkovChain`: `Cslib.Probability.MarkovChain (Finset P)` of the
  propagation sub-protocol.
* `Papers.arxiv_2510_01536.propagationTransitionMatrix`: `n × n` Binomial transition matrix `T`.
* `Papers.arxiv_2510_01536.basisVec`: standard basis vector `I_s` on `Fin n`.

## Main results

* `Papers.arxiv_2510_01536.thm_all_receive_exp`, `Papers.arxiv_2510_01536.thm_all_receive`:
  Theorem 1 (`thm:all:receive`, `main.tex:977-987`).
* `Papers.arxiv_2510_01536.thm_all_receive_exact`: Theorem 2 (`thm:all:receive:exact`,
  `main.tex:1013-1033`).
* `Papers.arxiv_2510_01536.propagation_all_receive_pos`: strict positivity of exact propagation
  probability for `p > 0`, `1 ≤ H₀.card`, `1 ≤ k`.
-/

public section

namespace Papers.arxiv_2510_01536

open scoped unitInterval ENNReal

/-! ### Single-Round Reception Probability and Propagation Markov Chain -/

/-- Probability in `[0, 1]` that a fixed process receives a message in one round from `s`
independent holders each transmitting with probability `p`: `1 - (1 - p) ^ s`. -/
noncomputable def receiveProb (p : I) (s : ℕ) : I :=
  ⟨1 - (1 - (p : ℝ)) ^ s,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p.2.2) s)⟩

/-- Real value of `receiveProb p s`. -/
@[simp]
theorem receiveProb_coe (p : I) (s : ℕ) :
    ((receiveProb p s : I) : ℝ) = 1 - (1 - (p : ℝ)) ^ s := by
  unfold receiveProb
  rfl

/-- One round of the QScale propagation sub-protocol (`main.tex:584-587, 978-981`):
each process `i ∈ H` currently holding `m` independently sends `m` to each `j ∈ P` with
probability `p`. -/
noncomputable def propRoundStep {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (H : Finset P) : PMF (Finset P) :=
  (bernoulliProduct (H × P) p).map fun ω =>
    H ∪ Finset.univ.filter fun j => ∃ i : H, ω (i, j) = true

/-- The propagation sub-protocol as a `Cslib.Probability.MarkovChain` on `Finset P`. -/
noncomputable def propMarkovChain {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) : Cslib.Probability.MarkovChain (Finset P) :=
  ⟨propRoundStep p⟩

/-- Step evaluation of `propMarkovChain`. -/
@[simp]
theorem propMarkovChain_apply {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (H : Finset P) : (propMarkovChain p) H = propRoundStep p H := by
  unfold propMarkovChain
  rfl

/-- Standard basis vector `I_i : Fin n → ℝ` with `1` at index `i` and `0` elsewhere. -/
noncomputable def basisVec (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

/-- Transition matrix `T` of the propagation holder-count Markov chain (`main.tex:1024-1030`),
indexed by `Fin n` where `i : Fin n` represents state `s = i.1 + 1 ∈ {1, ..., n}` and `j : Fin n`
represents state `t = j.1 + 1 ∈ {1, ..., n}`. -/
noncomputable def propagationTransitionMatrix (n : ℕ) (p : I) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.1 ≤ j.1 then
      (ProbabilityTheory.binomial (n - (i.1 + 1)) (receiveProb p (i.1 + 1))).real {j.1 - i.1}
    else 0

/-! ### Structural Lemmas for `bernoulliProduct` and `propRoundStep` -/

/-- The indicator that at least one coordinate of `bernoulliProduct ι p` is `true` has distribution
`coin (receiveProb p (Fintype.card ι))`, i.e., Bernoulli with parameter `1 - (1 - p)^|ι|`. -/
theorem bernoulliProduct_anyTrue_eq_coin {ι : Type*} [Fintype ι] (p : I) :
    (bernoulliProduct ι p).map (fun ω : ι → Bool => decide (∃ i : ι, ω i = true)) =
      Cslib.Probability.PMF.coin (receiveProb p (Fintype.card ι)) := by
  classical
  have hfalse :
      ((bernoulliProduct ι p).map (fun ω : ι → Bool => decide (∃ i : ι, ω i = true))) false =
        Cslib.Probability.PMF.coin (receiveProb p (Fintype.card ι)) false := by
    rw [PMF.map_apply, tsum_eq_single (fun _ : ι => false)]
    · simp only [Bool.false_eq_true, exists_false, decide_false, ↓reduceIte,
        bernoulliProduct_apply, Cslib.Probability.PMF.coin_apply, Finset.prod_const,
        Finset.card_univ, receiveProb_coe, sub_sub_cancel]
      rw [ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
    · intro ω hω
      have hex : ∃ i : ι, ω i = true := by
        by_contra hall
        push Not at hall
        apply hω
        funext i
        cases hval : ω i
        · rfl
        · exfalso; exact hall i hval
      simp [hex]
  apply Cslib.Probability.PMF.ext_bool
  have h1 := Cslib.Probability.PMF.apply_true_add_apply_false
    ((bernoulliProduct ι p).map (fun ω : ι → Bool => decide (∃ i : ι, ω i = true)))
  have h2 := Cslib.Probability.PMF.apply_true_add_apply_false
    (Cslib.Probability.PMF.coin (receiveProb p (Fintype.card ι)))
  rw [hfalse] at h1
  have hne : Cslib.Probability.PMF.coin (receiveProb p (Fintype.card ι)) false ≠ ⊤ :=
    PMF.apply_ne_top _ _
  exact (ENNReal.add_left_inj hne).mp (h1.trans h2.symm)

/-- Currying `bernoulliProduct (α × β) p` along the second coordinate yields the independent
product of `bernoulliProduct α p` indexed by `β`. -/
theorem bernoulliProduct_prod_curry {α β : Type*} [Fintype α] [Fintype β] (p : I) :
    (bernoulliProduct (α × β) p).map (fun (ω : α × β → Bool) (b : β) (a : α) => ω (a, b)) =
      Cslib.Probability.PMF.pi (fun _ : β => bernoulliProduct α p) := by
  classical
  ext g
  rw [PMF.map_apply, tsum_eq_single (fun x : α × β => g x.2 x.1)]
  · simp only [↓reduceIte, bernoulliProduct_apply, Cslib.Probability.PMF.pi_apply]
    rw [Fintype.prod_prod_type_right]
  · intro ω hω
    rw [ite_eq_right]
    intro heq
    apply hω
    funext ⟨a, b⟩
    have := congrFun (congrFun heq b) a
    exact this.symm

private theorem bernoulliProduct_restrict_compl {P : Type*} [Fintype P] [DecidableEq P]
    (H : Finset P) (q : I) :
    (bernoulliProduct P q).map (fun (ω : P → Bool) (j : ↥(Hᶜ)) => ω j.1) =
      bernoulliProduct (↥(Hᶜ)) q := by
  classical
  let e : P ≃ ↥H ⊕ ↥(Hᶜ) :=
    { toFun := fun x =>
        if hx : x ∈ H then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => s.elim Subtype.val Subtype.val
      left_inv := fun x => by by_cases hx : x ∈ H <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : b.1 ∉ H := Finset.mem_compl.mp b.2
          simp [hnot] }
  ext hit
  rw [PMF.map_apply, tsum_fintype]
  trans ∑ ωH : ↥H → Bool, bernoulliProduct (↥H) q ωH * bernoulliProduct (↥(Hᶜ)) q hit
  · let combine : (↥H → Bool) → (P → Bool) :=
      fun ωH x => if hx : x ∈ H then ωH ⟨x, hx⟩ else hit ⟨x, Finset.mem_compl.mpr hx⟩
    trans ∑ ω ∈ Finset.univ.filter (fun ω : P → Bool => hit = fun j : ↥(Hᶜ) => ω j.1),
        bernoulliProduct P q ω
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by simp
    symm
    refine Finset.sum_bij (fun ωH _ => combine ωH) ?_ ?_ ?_ ?_
    · intro ωH _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext j
      have hnot : j.1 ∉ H := Finset.mem_compl.mp j.2
      simp [combine, hnot]
    · intro ω₁ _ ω₂ _ h
      funext ⟨x, hx⟩
      have := congrFun h x
      simpa [combine, hx] using this
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨fun x => ω x.1, Finset.mem_univ _, ?_⟩
      funext x
      by_cases hx : x ∈ H
      · simp [combine, hx]
      · have hnot : x ∈ Hᶜ := Finset.mem_compl.mpr hx
        have hval := congrFun hω ⟨x, hnot⟩
        simpa [combine, hx] using hval
    · intro ωH _
      simp only [bernoulliProduct_apply]
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun x _ => ?_
        simp [e, combine, x.2]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hnot : j.1 ∉ H := Finset.mem_compl.mp j.2
        simp [e, combine, hnot]
  rw [← Finset.sum_mul]
  have htot : ∑ ωH : ↥H → Bool, bernoulliProduct (↥H) q ωH = 1 := by
    simpa only [tsum_fintype] using (bernoulliProduct (↥H) q).tsum_coe
  rw [htot, one_mul]

/-- Key structural reduction of `propRoundStep`: the new processes added in `Hᶜ` are determined by
independent `Bernoulli(1 - (1 - p)^|H|)` trials on `Hᶜ`. -/
theorem propRoundStep_eq_compl_map {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (H : Finset P) :
    propRoundStep p H =
      (bernoulliProduct (↥(Hᶜ)) (receiveProb p H.card)).map
        fun hit =>
          H ∪ (Finset.univ.filter fun j : ↥(Hᶜ) => hit j = true).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  have hcard : Fintype.card H = H.card := Fintype.card_coe H
  unfold propRoundStep
  have h1 :
      (fun ω : H × P → Bool =>
        H ∪ Finset.univ.filter fun j : P => ∃ i : H, ω (i, j) = true) =
      (fun (hitP : P → Bool) => H ∪ Finset.univ.filter fun j : P => hitP j = true) ∘
        (fun (g : P → H → Bool) (j : P) => decide (∃ i : H, g j i = true)) ∘
        (fun (ω : H × P → Bool) (j : P) (i : H) => ω (i, j)) := by
    funext ω
    ext x
    simp
  rw [h1, ← PMF.map_comp, ← PMF.map_comp, bernoulliProduct_prod_curry]
  have hpi_map :
      (Cslib.Probability.PMF.pi fun _ : P => bernoulliProduct H p).map
          (fun (g : P → H → Bool) (j : P) => decide (∃ i : H, g j i = true)) =
        Cslib.Probability.PMF.pi
          (fun _ : P => (bernoulliProduct H p).map
            fun ω : H → Bool => decide (∃ i : H, ω i = true)) :=
    (Cslib.Probability.PMF.pi_map (p := fun _ : P => bernoulliProduct H p)
      (f := fun (_ : P) (ω : H → Bool) => decide (∃ i : H, ω i = true))).symm
  rw [hpi_map]
  have hpi :
      Cslib.Probability.PMF.pi
          (fun _ : P => (bernoulliProduct H p).map
            fun ω : H → Bool => decide (∃ i : H, ω i = true)) =
        bernoulliProduct P (receiveProb p H.card) := by
    simp only [bernoulliProduct_anyTrue_eq_coin, hcard]
    rw [bernoulliProduct_eq_pi]
  rw [hpi]
  have h2 :
      (fun (hitP : P → Bool) => H ∪ Finset.univ.filter fun j : P => hitP j = true) =
      (fun (hit : ↥(Hᶜ) → Bool) =>
        H ∪ (Finset.univ.filter fun j : ↥(Hᶜ) => hit j = true).map
          ⟨Subtype.val, Subtype.val_injective⟩) ∘
        (fun (hitP : P → Bool) (j : ↥(Hᶜ)) => hitP j.1) := by
    funext hitP
    ext x
    by_cases hx : x ∈ H
    · simp [hx]
    · simp [hx]
  rw [h2, ← PMF.map_comp, bernoulliProduct_restrict_compl]

/-- Every state in the support of `propRoundStep p H` is a superset of `H`. -/
theorem subset_of_mem_support_propRoundStep {P : Type*} [Fintype P] [DecidableEq P]
    {p : I} {H H' : Finset P}
    (hmem : H' ∈ (propRoundStep p H).support) : H ⊆ H' := by
  unfold propRoundStep at hmem
  rw [PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨ω, _, rfl⟩
  exact Finset.subset_union_left

/-- Monotonicity invariant: every state reachable in `k` rounds from `H₀` contains `H₀`. -/
theorem subset_of_mem_support_propMarkovChain_pow {P : Type*} [Fintype P] [DecidableEq P]
    {p : I} (k : ℕ) {H₀ H : Finset P}
    (hmem : H ∈ ((propMarkovChain p ^ k) H₀).support) : H₀ ⊆ H := by
  induction k generalizing H with
  | zero =>
    rw [pow_zero, Cslib.Probability.MarkovChain.one_apply, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact Finset.Subset.rfl
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨H', hH', hstep⟩
    rw [propMarkovChain_apply] at hstep
    exact (ih hH').trans (subset_of_mem_support_propRoundStep hstep)

/-! ### Theorem 1 (`thm:all:receive`, `main.tex:977-1011`) -/

/-- One-round probability that a process `j ∉ H` still does not hold `m` equals `(1 - p)^|H|`. -/
theorem propRoundStep_notMem_prob {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (H : Finset P) {j : P} (hj : j ∉ H) :
    ((propRoundStep p H).toOuterMeasure {H' | j ∉ H'}).toReal =
      (1 - (p : ℝ)) ^ H.card := by
  classical
  rw [propRoundStep_eq_compl_map]
  let j' : ↥(Hᶜ) := ⟨j, Finset.mem_compl.mpr hj⟩
  have hev :
      ((bernoulliProduct (↥(Hᶜ)) (receiveProb p H.card)).map
          (fun hit => H ∪ (Finset.univ.filter fun x : ↥(Hᶜ) => hit x = true).map
            ⟨Subtype.val, Subtype.val_injective⟩)).toOuterMeasure {H' | j ∉ H'} =
      (bernoulliProduct (↥(Hᶜ)) (receiveProb p H.card)).toOuterMeasure {hit | hit j' = false} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext hit
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union, hj, false_or,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hnot
      cases hval : hit j'
      · rfl
      · exfalso; exact hnot ⟨j', hval, rfl⟩
    · rintro hfalse ⟨x, hxtrue, hxeq⟩
      have hx : x = j' := Subtype.ext hxeq
      subst hx
      simp [hfalse] at hxtrue
  rw [hev]
  have hmarg :
      (bernoulliProduct (↥(Hᶜ)) (receiveProb p H.card)).toOuterMeasure {hit | hit j' = false} =
      Cslib.Probability.PMF.coin (receiveProb p H.card) false := by
    have hmap := Cslib.Probability.PMF.pi_map_eval
      (fun _ : ↥(Hᶜ) => Cslib.Probability.PMF.coin (receiveProb p H.card)) j'
    have hsing :
        (Cslib.Probability.PMF.coin (receiveProb p H.card)).toOuterMeasure {false} =
        Cslib.Probability.PMF.coin (receiveProb p H.card) false := by
      simp
    rw [← hsing, ← hmap, PMF.toOuterMeasure_map_apply, bernoulliProduct_eq_pi]
    rfl
  rw [hmarg, Cslib.Probability.PMF.coin_apply_toReal]
  simp [receiveProb_coe]

/-- Multi-round upper bound on a single process `j` still missing `m` after `k` rounds:
`Pr(j ∉ H_{k+1}) ≤ (1 - p) ^ (k * |H₀|)` (`main.tex:994-998`). -/
theorem propMarkovChain_notMem_prob_le {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (k : ℕ) (H₀ : Finset P) (j : P) :
    (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | j ∉ H}).toReal ≤
      (1 - (p : ℝ)) ^ (k * H₀.card) := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, Cslib.Probability.MarkovChain.one_apply, Nat.zero_mul, pow_zero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply,
      Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have h1p1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
    have hterm :
        ∀ H' : Finset P,
          (((propMarkovChain p ^ k) H₀) H').toReal *
            (((propMarkovChain p) H').toOuterMeasure {H | j ∉ H}).toReal ≤
          (if j ∉ H' then (((propMarkovChain p ^ k) H₀) H').toReal else 0) *
            (1 - (p : ℝ)) ^ H₀.card := by
      intro H'
      rw [propMarkovChain_apply]
      by_cases hsupp : H' ∈ ((propMarkovChain p ^ k) H₀).support
      · have hsub : H₀ ⊆ H' := subset_of_mem_support_propMarkovChain_pow k hsupp
        by_cases hj' : j ∈ H'
        · have hzero : ((propRoundStep p H').toOuterMeasure {H | j ∉ H}).toReal = 0 := by
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_eq_zero fun H'' _ => ?_
            by_cases hnot : H'' ∈ {H : Finset P | j ∉ H}
            · have hnsupp : H'' ∉ (propRoundStep p H').support := fun hmem =>
                hnot (subset_of_mem_support_propRoundStep hmem hj')
              have hz : (propRoundStep p H') H'' = 0 := (PMF.apply_eq_zero_iff _ _).mpr hnsupp
              simp [hnot, hz]
            · simp [hnot]
          rw [hzero, mul_zero]
          simp [hj']
        · simp only [hj', not_false_eq_true, ↓reduceIte]
          rw [propRoundStep_notMem_prob p H' hj']
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact pow_le_pow_of_le_one h1p0 h1p1 (Finset.card_le_card hsub)
      · have hz : ((propMarkovChain p ^ k) H₀) H' = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [hz]
    calc ∑ H' : Finset P,
            (((propMarkovChain p ^ k) H₀) H').toReal *
              (((propMarkovChain p) H').toOuterMeasure {H | j ∉ H}).toReal
        ≤ ∑ H' : Finset P,
            (if j ∉ H' then (((propMarkovChain p ^ k) H₀) H').toReal else 0) *
              (1 - (p : ℝ)) ^ H₀.card := Finset.sum_le_sum fun H' _ => hterm H'
      _ = (∑ H' : Finset P,
            if j ∉ H' then (((propMarkovChain p ^ k) H₀) H').toReal else 0) *
            (1 - (p : ℝ)) ^ H₀.card := (Finset.sum_mul _ _ _).symm
      _ = (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | j ∉ H}).toReal *
            (1 - (p : ℝ)) ^ H₀.card := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          congr 1
          exact Finset.sum_congr rfl fun H' _ => by simp
      _ ≤ (1 - (p : ℝ)) ^ (k * H₀.card) * (1 - (p : ℝ)) ^ H₀.card :=
          mul_le_mul_of_nonneg_right ih (pow_nonneg h1p0 _)
      _ = (1 - (p : ℝ)) ^ ((k + 1) * H₀.card) := by
          rw [← pow_add, Nat.succ_mul]

/-- **Theorem 1 (`thm:all:receive`, exponential bound, `main.tex:977-987`)**:
if `H₀` is the initial set of `χ = H₀.card` holders, then after `k` rounds of propagation
with probability `p`, all processes receive `m` with probability at least
`1 - (n - χ) * exp (-k * χ * p)`. -/
theorem thm_all_receive_exp {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (k : ℕ) (H₀ : Finset P) :
    1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) *
        Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) ≤
      (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | H = Finset.univ}).toReal := by
  classical
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    ((propMarkovChain p ^ k) H₀) {H : Finset P | H = Finset.univ}
  have hfail_sub :
      (((propMarkovChain p ^ k) H₀).toOuterMeasure ({H : Finset P | H = Finset.univ}ᶜ)).toReal ≤
        (((propMarkovChain p ^ k) H₀).toOuterMeasure
          (⋃ j ∈ H₀ᶜ, {H : Finset P | j ∉ H})).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun H => ?_
    by_cases hsupp : H ∈ ((propMarkovChain p ^ k) H₀).support
    · by_cases hall : H = Finset.univ
      · have hnot : H ∉ ({H : Finset P | H = Finset.univ}ᶜ) := by simp [hall]
        rw [Set.indicator_of_notMem hnot]
        exact bot_le
      · have hmem : H ∈ (⋃ j ∈ H₀ᶜ, {H : Finset P | j ∉ H}) := by
          have hsub : H₀ ⊆ H := subset_of_mem_support_propMarkovChain_pow k hsupp
          have hex : ∃ j : P, j ∉ H := by
            by_contra hall'
            push Not at hall'
            apply hall
            ext x
            simp [hall' x]
          rcases hex with ⟨j, hj⟩
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_compl.mpr fun hj0 => hj (hsub hj0), hj⟩
        have hmem1 : H ∈ ({H : Finset P | H = Finset.univ}ᶜ) := hall
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem]
    · have hz : ((propMarkovChain p ^ k) H₀) H = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
      refine (Set.indicator_apply_le fun _ => le_rfl).trans ?_
      rw [hz]
      exact bot_le
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
    ((propMarkovChain p ^ k) H₀) H₀ᶜ (fun j => {H : Finset P | j ∉ H})
  have hsum :
      (∑ j ∈ H₀ᶜ, (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | j ∉ H}).toReal) ≤
        ((Fintype.card P - H₀.card : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (k * H₀.card) := by
    calc ∑ j ∈ H₀ᶜ, (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | j ∉ H}).toReal
        ≤ ∑ _j ∈ H₀ᶜ, (1 - (p : ℝ)) ^ (k * H₀.card) :=
          Finset.sum_le_sum fun j _ => propMarkovChain_notMem_prob_le p k H₀ j
      _ = (H₀ᶜ.card : ℝ) * (1 - (p : ℝ)) ^ (k * H₀.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card P - H₀.card : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (k * H₀.card) := by
          rw [Finset.card_compl]
  have hexp :
      (1 - (p : ℝ)) ^ (k * H₀.card) ≤ Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) := by
    refine Real.one_sub_pow_le_exp p.2.2 ?_
    push_cast
    exact le_rfl
  have hfail :
      (((propMarkovChain p ^ k) H₀).toOuterMeasure ({H : Finset P | H = Finset.univ}ᶜ)).toReal ≤
        ((Fintype.card P - H₀.card : ℕ) : ℝ) *
          Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) :=
    hfail_sub.trans (hunion.trans (hsum.trans
      (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))))
  linarith

/-- **Theorem 1 (`thm:all:receive`, full two-step chain, `main.tex:977-987`)**:
for `k ≥ 1`, `H₀.card ≥ 1`, and `0 < p`,
`1 - (n - χ) / (k * χ * p) ≤ 1 - (n - χ) * exp (-k * χ * p) ≤ Pr(all receive by round k)`. -/
theorem thm_all_receive {P : Type*} [Fintype P] [DecidableEq P]
    {p : I} (hpPos : 0 < (p : ℝ))
    {k : ℕ} (hk : 1 ≤ k) {H₀ : Finset P} (hH₀ : 1 ≤ H₀.card) :
    1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) / ((k : ℝ) * (H₀.card : ℝ) * (p : ℝ)) ≤
      1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) *
        Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) ∧
    1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) *
        Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) ≤
      (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | H = Finset.univ}).toReal := by
  refine ⟨?_, thm_all_receive_exp p k H₀⟩
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hχPos : (0 : ℝ) < (H₀.card : ℝ) := by exact_mod_cast hH₀
  have hxPos : 0 < (k : ℝ) * (H₀.card : ℝ) * (p : ℝ) := by positivity
  have hinv := (exp_neg_lt_inv hxPos).le
  have hmul :
      ((Fintype.card P - H₀.card : ℕ) : ℝ) *
          Real.exp (-((k : ℝ) * (H₀.card : ℝ) * (p : ℝ))) ≤
        ((Fintype.card P - H₀.card : ℕ) : ℝ) / ((k : ℝ) * (H₀.card : ℝ) * (p : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
  linarith

/-! ### Theorem 2 (`thm:all:receive:exact`, `main.tex:1013-1066`) -/

/-- Index bound `H.card - 1 < Fintype.card P` for any nonempty `H : Finset P`. -/
theorem card_sub_one_lt {P : Type*} [Fintype P] {H : Finset P} (hH : 1 ≤ H.card) :
    H.card - 1 < Fintype.card P := by
  have := Finset.card_le_univ H
  omega

/-- One-step cardinality transition of `propRoundStep` equals `propagationTransitionMatrix`. -/
theorem propRoundStep_card_prob_eq_matrix {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (H : Finset P) (hH : 1 ≤ H.card) (t : Fin (Fintype.card P)) :
    ((propRoundStep p H).toOuterMeasure {H' | H'.card = t.1 + 1}).toReal =
      propagationTransitionMatrix (Fintype.card P) p ⟨H.card - 1, card_sub_one_lt hH⟩ t := by
  classical
  have hs : (H.card - 1) + 1 = H.card := Nat.sub_add_cancel hH
  rw [propRoundStep_eq_compl_map, PMF.toOuterMeasure_map_apply]
  unfold propagationTransitionMatrix
  simp only [Matrix.of_apply, hs]
  have hcard_disj :
      ∀ hit : ↥(Hᶜ) → Bool,
        (H ∪ (Finset.univ.filter fun j : ↥(Hᶜ) => hit j = true).map
          ⟨Subtype.val, Subtype.val_injective⟩).card =
        H.card + bernoulliCount hit := by
    intro hit
    rw [Finset.card_union_of_disjoint, Finset.card_map, bernoulliCount_eq_card_filter]
    rw [Finset.disjoint_left]
    intro x hx hmem
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hmem
    rcases hmem with ⟨j, _, rfl⟩
    exact Finset.mem_compl.mp j.2 hx
  by_cases hle : H.card - 1 ≤ t.1
  · simp only [hle, ↓reduceIte]
    have hle' : H.card ≤ t.1 + 1 := by omega
    have hsub : t.1 - (H.card - 1) = (t.1 + 1) - H.card := by omega
    have hev :
        (fun hit : ↥(Hᶜ) → Bool =>
            H ∪ (Finset.univ.filter fun j : ↥(Hᶜ) => hit j = true).map
              ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹' {H' | H'.card = t.1 + 1} =
          {hit : ↥(Hᶜ) → Bool | bernoulliCount hit = (t.1 + 1) - H.card} := by
      ext hit
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard_disj]
      omega
    rw [hev, bernoulliProduct_count_prob_eq_binomial, Fintype.card_coe, Finset.card_compl, hsub]
  · simp only [hle, ↓reduceIte]
    have hlt : t.1 + 1 < H.card := by omega
    have hempty :
        (fun hit : ↥(Hᶜ) → Bool =>
            H ∪ (Finset.univ.filter fun j : ↥(Hᶜ) => hit j = true).map
              ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹' {H' | H'.card = t.1 + 1} = ∅ := by
      ext hit
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        hcard_disj]
      omega
    rw [hempty]
    simp

/-- Exact `k`-step holder-count distribution equals the `(H₀.card - 1, t)` entry of `T^k`. -/
theorem propMarkovChain_pow_card_prob_eq_matrix_pow {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (k : ℕ) (H₀ : Finset P) (hH₀ : 1 ≤ H₀.card) (t : Fin (Fintype.card P)) :
    (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | H.card = t.1 + 1}).toReal =
      (propagationTransitionMatrix (Fintype.card P) p ^ k)
        ⟨H₀.card - 1, card_sub_one_lt hH₀⟩ t := by
  classical
  let s₀ : Fin (Fintype.card P) := ⟨H₀.card - 1, card_sub_one_lt hH₀⟩
  induction k generalizing t with
  | zero =>
    rw [pow_zero, Cslib.Probability.MarkovChain.one_apply, pow_zero, Matrix.one_apply]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_eq_single H₀]
    · by_cases hst : (⟨H₀.card - 1, card_sub_one_lt hH₀⟩ : Fin (Fintype.card P)) = t
      · have hcard : H₀.card = t.1 + 1 := by
          have := congrArg Fin.val hst
          change H₀.card - 1 = t.1 at this
          omega
        simp [hcard]
      · have hcard : H₀.card ≠ t.1 + 1 := by
          intro heq
          apply hst
          ext
          change H₀.card - 1 = t.1
          omega
        simp [hst, hcard]
    · intro H _ hne
      simp [PMF.pure_apply, hne]
    · intro hnot; exact absurd (Finset.mem_univ H₀) hnot
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply,
      Cslib.Probability.PMF.toOuterMeasure_bind_toReal, pow_succ, Matrix.mul_apply]
    let T := propagationTransitionMatrix (Fintype.card P) p
    have hsplit :
        (∑ H' : Finset P,
            (((propMarkovChain p ^ k) H₀) H').toReal *
              (((propMarkovChain p) H').toOuterMeasure {H | H.card = t.1 + 1}).toReal) =
        ∑ s : Fin (Fintype.card P),
          ∑ H' ∈ Finset.univ.filter (fun H' : Finset P => H'.card = s.1 + 1),
            (((propMarkovChain p ^ k) H₀) H').toReal * T s t := by
      have hcard_pos :
          ∀ H' : Finset P,
            (((propMarkovChain p ^ k) H₀) H').toReal *
              (((propMarkovChain p) H').toOuterMeasure {H | H.card = t.1 + 1}).toReal =
            if hpos : 1 ≤ H'.card then
              (((propMarkovChain p ^ k) H₀) H').toReal *
                T ⟨H'.card - 1, card_sub_one_lt hpos⟩ t
            else 0 := by
        intro H'
        rw [propMarkovChain_apply]
        by_cases hsupp : H' ∈ ((propMarkovChain p ^ k) H₀).support
        · have hsub : H₀ ⊆ H' := subset_of_mem_support_propMarkovChain_pow k hsupp
          have hpos : 1 ≤ H'.card := hH₀.trans (Finset.card_le_card hsub)
          simp only [hpos, ↓reduceDIte]
          rw [propRoundStep_card_prob_eq_matrix p H' hpos t]
        · have hz : ((propMarkovChain p ^ k) H₀) H' = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hsupp
          split_ifs <;> simp [hz]
      calc ∑ H' : Finset P,
              (((propMarkovChain p ^ k) H₀) H').toReal *
                (((propMarkovChain p) H').toOuterMeasure {H | H.card = t.1 + 1}).toReal
          = ∑ H' ∈ Finset.univ.filter (fun H' : Finset P => 1 ≤ H'.card),
              (((propMarkovChain p ^ k) H₀) H').toReal *
                (((propMarkovChain p) H').toOuterMeasure {H | H.card = t.1 + 1}).toReal := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun H' _ => ?_
            rw [hcard_pos H']
            by_cases hpos : 1 ≤ H'.card
            · simp [hpos]
            · simp [hpos]
        _ = ∑ s : Fin (Fintype.card P),
              ∑ H' ∈ (Finset.univ.filter (fun H' : Finset P => 1 ≤ H'.card)).filter
                (fun H' => H'.card - 1 = s.1),
                (((propMarkovChain p ^ k) H₀) H').toReal * T s t := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun H' : Finset P =>
                if hpos : 1 ≤ H'.card then
                  (⟨H'.card - 1, card_sub_one_lt hpos⟩ : Fin (Fintype.card P))
                else s₀)
              (t := (Finset.univ : Finset (Fin (Fintype.card P))))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hfilt :
                (Finset.univ.filter (fun H' : Finset P => 1 ≤ H'.card)).filter
                  (fun H' => (if hpos : 1 ≤ H'.card then
                    (⟨H'.card - 1, card_sub_one_lt hpos⟩ : Fin (Fintype.card P))
                    else s₀) = s) =
                (Finset.univ.filter (fun H' : Finset P => 1 ≤ H'.card)).filter
                  (fun H' => H'.card - 1 = s.1) := by
              ext H'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hpos, heq⟩
                refine ⟨hpos, ?_⟩
                simp only [hpos, ↓reduceDIte] at heq
                exact congrArg Fin.val heq
              · rintro ⟨hpos, heq⟩
                refine ⟨hpos, ?_⟩
                simp only [hpos, ↓reduceDIte]
                exact Fin.ext heq
            rw [hfilt]
            refine Finset.sum_congr rfl fun H' hH' => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH'
            rw [propMarkovChain_apply, propRoundStep_card_prob_eq_matrix p H' hH'.1 t]
            have hidx : (⟨H'.card - 1, card_sub_one_lt hH'.1⟩ : Fin (Fintype.card P)) = s :=
              Fin.ext hH'.2
            rw [hidx]
        _ = ∑ s : Fin (Fintype.card P),
              ∑ H' ∈ Finset.univ.filter (fun H' : Finset P => H'.card = s.1 + 1),
                (((propMarkovChain p ^ k) H₀) H').toReal * T s t := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext H'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
    rw [hsplit]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← ih s, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun H' _ => by simp

/-- **Theorem 2 (`thm:all:receive:exact`, `main.tex:1013-1033`)**:
starting from `H₀` with `χ = H₀.card ≥ 1` holders, the exact probability that all `n` processes
receive `m` by round `k` equals `I_χ * T^k * I_n`. -/
theorem thm_all_receive_exact {P : Type*} [Fintype P] [DecidableEq P]
    (p : I) (k : ℕ) (H₀ : Finset P) (hH₀ : 1 ≤ H₀.card) :
    (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | H = Finset.univ}).toReal =
      dotProduct
        (basisVec (Fintype.card P) ⟨H₀.card - 1, card_sub_one_lt hH₀⟩)
        ((propagationTransitionMatrix (Fintype.card P) p ^ k).mulVec
          (basisVec (Fintype.card P)
            ⟨Fintype.card P - 1,
              Nat.sub_lt (hH₀.trans (Finset.card_le_univ H₀)) Nat.one_pos⟩)) := by
  have hn : 1 ≤ Fintype.card P := hH₀.trans (Finset.card_le_univ H₀)
  let sn : Fin (Fintype.card P) := ⟨Fintype.card P - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hev : {H : Finset P | H = Finset.univ} = {H : Finset P | H.card = sn.1 + 1} := by
    ext H
    simp only [Set.mem_ofPred_eq, sn, Nat.sub_add_cancel hn]
    exact (Finset.card_eq_iff_eq_univ H).symm
  rw [hev, propMarkovChain_pow_card_prob_eq_matrix_pow p k H₀ hH₀ sn]
  unfold basisVec
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, sn]

/-- Strict positivity of exact propagation probability whenever `p > 0`, `1 ≤ H₀.card`, and
`1 ≤ k` (used to establish asymptotic liveness with probability `1`). -/
theorem propagation_all_receive_pos {P : Type*} [Fintype P] [DecidableEq P]
    {p : I} (hpPos : 0 < (p : ℝ))
    {k : ℕ} (hk : 1 ≤ k) {H₀ : Finset P} (hH₀ : 1 ≤ H₀.card) :
    0 < (((propMarkovChain p ^ k) H₀).toOuterMeasure {H | H = Finset.univ}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
  refine ⟨Finset.univ, rfl, ?_⟩
  have hpne : ENNReal.ofReal (p : ℝ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hstep_univ : ∀ H : Finset P, 1 ≤ H.card → Finset.univ ∈ (propRoundStep p H).support := by
    intro H hH
    unfold propRoundStep
    rw [PMF.mem_support_map_iff]
    refine ⟨fun _ => true, ?_, ?_⟩
    · rw [mem_support_bernoulliProduct_iff]
      intro _
      simp [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply, hpne]
    · ext x
      rcases Finset.card_pos.mp hH with ⟨i, hi⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Or.inr ⟨⟨i, hi⟩, trivial⟩
  have hstep_fixed : Finset.univ ∈ (propRoundStep p (Finset.univ : Finset P)).support :=
    hstep_univ Finset.univ (hH₀.trans (Finset.card_le_univ H₀))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, pow_one, propMarkovChain_apply]
    exact hstep_univ H₀ hH₀
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl,
      Cslib.Probability.MarkovChain.pow_succ_apply, PMF.mem_support_bind_iff]
    refine ⟨Finset.univ, ih, ?_⟩
    rw [propMarkovChain_apply]
    exact hstep_fixed

end Papers.arxiv_2510_01536
