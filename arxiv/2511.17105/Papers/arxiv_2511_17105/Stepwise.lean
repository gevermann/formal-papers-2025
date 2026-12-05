module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17105.Defs
public import Papers.arxiv_2511_17105.Hardness
public import Papers.arxiv_2511_17105.UpperEnvelope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stepwise Exact Algorithms, Speed-Ups, Table 3 Example, and PPP Specialization

This module formalizes Section 7 (Sections 7.1–7.4, Algorithms 2–3 `alg:exf`/`alg:exb`, Table 3
`tab:exexemp`) and Section 8.2 (PPP stepwise equivalence, `main.tex:865-874`) of
Agnetis–Leus–Perneel–Salvadori (`arXiv:2511.17105`).

## Main definitions

* `Papers.arxiv_2511_17105.prefixSet`, `Papers.arxiv_2511_17105.suffixSet`,
  `Papers.arxiv_2511_17105.fullPrefix`, `Papers.arxiv_2511_17105.fullSuffix`:
  prefix/suffix partitions `S_{< k}`, `S_{≥ k}`, `J_{< k}`, `J_{≥ k}` (`main.tex:422-429`).
* `Papers.arxiv_2511_17105.forwardLine`, `Papers.arxiv_2511_17105.forwardProfit`,
  `Papers.arxiv_2511_17105.backwardLine`, `Papers.arxiv_2511_17105.backwardProfit`:
  parameterized affine profit functions `F(S, r)` and `B(S, p)` (`main.tex:450-453`).
* `Papers.arxiv_2511_17105.forwardStepwiseCands`,
  `Papers.arxiv_2511_17105.backwardStepwiseCands`:
  exact forward and backward stepwise candidate generators (Algorithms 2 & 3).
* `Papers.arxiv_2511_17105.table3Inst`: the 4-job instance of Table 3 (`tab:exexemp`).
* `Papers.arxiv_2511_17105.pppStepwiseProfit`: unified PPP stepwise profit function
  (`main.tex:867-868`).

## Main results

* `Papers.arxiv_2511_17105.subsetNetProfit_split_forward`,
  `Papers.arxiv_2511_17105.subsetNetProfit_split_backward`,
  `Papers.arxiv_2511_17105.forwardUnknown_mem_Icc`,
  `Papers.arxiv_2511_17105.backwardUnknown_mem_Icc`,
  `Papers.arxiv_2511_17105.forward_pruning_sound`,
  `Papers.arxiv_2511_17105.backward_pruning_sound`: Section 7.1 foundations.
* `Papers.arxiv_2511_17105.forwardBound_step`, `Papers.arxiv_2511_17105.backwardBound_step`:
  incremental bound updates (`main.tex:493, 614`).
* `Papers.arxiv_2511_17105.forwardStepwise_exact`,
  `Papers.arxiv_2511_17105.backwardStepwise_exact`: exactness of Algorithms 2 & 3.
* `Papers.arxiv_2511_17105.forward_strict_step_exact`,
  `Papers.arxiv_2511_17105.backward_strict_step_exact`,
  `Papers.arxiv_2511_17105.stepwise_strict_tie_counterexample`: strict dominance exactness on
  non-degenerate intervals vs. Case-1 failure of strict `>` at the terminal singleton interval.
* `Papers.arxiv_2511_17105.table3Inst_optimal`: verification of Table 3 (`S* = {0, 2}`,
  `z(S*) = 173.75`) together with its forward/backward bounds and candidate profits.
* `Papers.arxiv_2511_17105.forward_speedup_sound`,
  `Papers.arxiv_2511_17105.backward_speedup_sound`: Section 7.4 speed-up soundness.
* `Papers.arxiv_2511_17105.ppp_forward_eq_stepwiseProfit`,
  `Papers.arxiv_2511_17105.ppp_backward_eq_stepwiseProfit`,
  `Papers.arxiv_2511_17105.ppp_forward_param_mem_Icc`,
  `Papers.arxiv_2511_17105.pppToRealUJSSP_order_invariant`: Section 8.2 PPP stepwise equivalence.
-/

namespace Papers.arxiv_2511_17105

public section

/-! ## Section 7.1: Foundations of the Stepwise Exact Algorithms -/

section Foundations

/-- Jobs in `S` with 0-based index `< k` (corresponding to `S_{≤ k}` in 1-based indexing). -/
def prefixSet {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun i => i.1 < k)

/-- Jobs in `S` with 0-based index `≥ k` (corresponding to `S_{> k}` / `S_{≥ k+1}` in 1-based
indexing). -/
def suffixSet {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun i => k ≤ i.1)

/-- Full prefix job set `J_{< k} = {0, …, k - 1}`. -/
def fullPrefix (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.1 < k)

/-- Full suffix job set `J_{≥ k} = {k, …, n - 1}`. -/
def fullSuffix (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k ≤ i.1)

theorem mem_prefixSet {n : ℕ} {k : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    i ∈ prefixSet k S ↔ i ∈ S ∧ i.1 < k := by
  simp [prefixSet]

theorem mem_suffixSet {n : ℕ} {k : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    i ∈ suffixSet k S ↔ i ∈ S ∧ k ≤ i.1 := by
  simp [suffixSet]

theorem mem_fullPrefix {n : ℕ} {k : ℕ} {i : Fin n} :
    i ∈ fullPrefix n k ↔ i.1 < k := by
  simp [fullPrefix]

theorem mem_fullSuffix {n : ℕ} {k : ℕ} {i : Fin n} :
    i ∈ fullSuffix n k ↔ k ≤ i.1 := by
  simp [fullSuffix]

theorem prefixSet_zero {n : ℕ} (S : Finset (Fin n)) : prefixSet 0 S = ∅ := by
  ext i; simp [prefixSet]

theorem prefixSet_self {n : ℕ} (S : Finset (Fin n)) : prefixSet n S = S := by
  ext i; simp [prefixSet]

theorem suffixSet_zero {n : ℕ} (S : Finset (Fin n)) : suffixSet 0 S = S := by
  ext i; simp [suffixSet]

theorem suffixSet_self {n : ℕ} (S : Finset (Fin n)) : suffixSet n S = ∅ := by
  ext i; simp only [suffixSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
  intro _; exact i.2

theorem fullPrefix_zero (n : ℕ) : fullPrefix n 0 = ∅ := by
  ext i; simp [fullPrefix]

theorem fullPrefix_self (n : ℕ) : fullPrefix n n = Finset.univ := by
  ext i; simp [fullPrefix]

theorem fullSuffix_zero (n : ℕ) : fullSuffix n 0 = Finset.univ := by
  ext i; simp [fullSuffix]

theorem fullSuffix_self (n : ℕ) : fullSuffix n n = ∅ := by
  ext i; simp only [fullSuffix, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
  intro _; exact i.2

theorem prefixSet_subset_fullPrefix {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    prefixSet k S ⊆ fullPrefix n k := fun _ hi =>
  mem_fullPrefix.mpr (mem_prefixSet.mp hi).2

theorem suffixSet_subset_fullSuffix {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    suffixSet k S ⊆ fullSuffix n k := fun _ hi =>
  mem_fullSuffix.mpr (mem_suffixSet.mp hi).2

theorem prefixSet_union_suffixSet {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    prefixSet k S ∪ suffixSet k S = S := by
  ext i
  simp only [Finset.mem_union, mem_prefixSet, mem_suffixSet]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_or_ge i.1 k with hlt | hge
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hge⟩

theorem disjoint_prefix_suffix {n : ℕ} {k : ℕ} {A B : Finset (Fin n)}
    (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro i hiA hiB
  have h1 := mem_fullPrefix.mp (hA hiA)
  have h2 := mem_fullSuffix.mp (hB hiB)
  omega

theorem lt_of_mem_prefix_suffix {n : ℕ} {k : ℕ} {A B : Finset (Fin n)}
    (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k) :
    ∀ a ∈ A, ∀ b ∈ B, a < b := by
  intro a ha b hb
  have h1 := mem_fullPrefix.mp (hA ha)
  have h2 := mem_fullSuffix.mp (hB hb)
  exact Fin.mk_lt_mk.mpr (by omega)

/-- Forward affine profit function `F(S, r) = (∏_{i ∈ S} π_i) · r + (R(S) - c(S))`
(`main.tex:450`, Section 7.5 `a = ∏ π_i`, `b = R(S) - c(S)`). -/
noncomputable def forwardLine {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) : AffineLine where
  slope := subsetProd inst S
  intercept := subsetNetProfit inst S

/-- Evaluation of the forward parameterized profit function `F(S, r)` (`main.tex:450`). -/
noncomputable def forwardProfit {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) (r : ℝ) : ℝ :=
  (forwardLine inst S).eval r

/-- Backward affine profit function `B(S, p) = R(S) · p - c(S)` (`main.tex:453`, Section 7.5
`a = R(S)`, `b = -c(S)`). -/
noncomputable def backwardLine {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) : AffineLine where
  slope := subsetReward inst S
  intercept := -subsetCost inst S

/-- Evaluation of the backward parameterized profit function `B(S, p)` (`main.tex:453`). -/
noncomputable def backwardProfit {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) (p : ℝ) : ℝ :=
  (backwardLine inst S).eval p

theorem forwardProfit_eq {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) (r : ℝ) :
    forwardProfit inst S r = subsetNetProfit inst S + subsetProd inst S * r := by
  unfold forwardProfit forwardLine
  rw [AffineLine.eval_eq]
  ring

theorem backwardProfit_eq {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) (p : ℝ) :
    backwardProfit inst S p = subsetReward inst S * p - subsetCost inst S := by
  unfold backwardProfit backwardLine
  rw [AffineLine.eval_eq]
  ring

theorem forwardProfit_zero {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) :
    forwardProfit inst S 0 = subsetNetProfit inst S := by
  rw [forwardProfit_eq]; ring

theorem backwardProfit_one {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) :
    backwardProfit inst S 1 = subsetNetProfit inst S := by
  rw [backwardProfit_eq, subsetNetProfit_eq]; ring

/-- Decomposition of `subsetNetProfit` for any prefix `A ⊆ J_{< k}` and suffix `B ⊆ J_{≥ k}`
in terms of the forward profit function `F(A, R(B))` (`main.tex:433-439`). -/
theorem subsetNetProfit_union_forward {n : ℕ} (inst : UJSSPInstance n) {k : ℕ}
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k) :
    subsetNetProfit inst (A ∪ B) =
      forwardProfit inst A (subsetReward inst B) - subsetCost inst B := by
  rw [subsetNetProfit_eq, subsetReward_union_of_lt inst (lt_of_mem_prefix_suffix hA hB),
    subsetCost_union inst (disjoint_prefix_suffix hA hB), forwardProfit_eq, subsetNetProfit_eq]
  ring

/-- Decomposition of `subsetNetProfit` for any prefix `A ⊆ J_{< k}` and suffix `B ⊆ J_{≥ k}`
in terms of the backward profit function `B(B, ρ(A))` (`main.tex:433-444`). -/
theorem subsetNetProfit_union_backward {n : ℕ} (inst : UJSSPInstance n) {k : ℕ}
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k) :
    subsetNetProfit inst (A ∪ B) =
      subsetNetProfit inst A + backwardProfit inst B (subsetProd inst A) := by
  rw [subsetNetProfit_eq, subsetReward_union_of_lt inst (lt_of_mem_prefix_suffix hA hB),
    subsetCost_union inst (disjoint_prefix_suffix hA hB), backwardProfit_eq, subsetNetProfit_eq]
  ring

/-- **Section 7.1 Forward Split Identity (`main.tex:433-439`)**: for any `S` and threshold `k`,
`z(S) = F(S_{< k}, R(S_{≥ k})) - c(S_{≥ k})`. -/
theorem subsetNetProfit_split_forward {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (S : Finset (Fin n)) :
    subsetNetProfit inst S =
      forwardProfit inst (prefixSet k S) (subsetReward inst (suffixSet k S)) -
        subsetCost inst (suffixSet k S) := by
  conv_lhs => rw [← prefixSet_union_suffixSet k S]
  exact subsetNetProfit_union_forward inst (prefixSet_subset_fullPrefix k S)
    (suffixSet_subset_fullSuffix k S)

/-- **Section 7.1 Backward Split Identity (`main.tex:433-444`)**: for any `S` and threshold `k`,
`z(S) = z(S_{< k}) + B(S_{≥ k}, ρ(S_{< k}))`. -/
theorem subsetNetProfit_split_backward {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (S : Finset (Fin n)) :
    subsetNetProfit inst S =
      subsetNetProfit inst (prefixSet k S) +
        backwardProfit inst (suffixSet k S) (subsetProd inst (prefixSet k S)) := by
  conv_lhs => rw [← prefixSet_union_suffixSet k S]
  exact subsetNetProfit_union_backward inst (prefixSet_subset_fullPrefix k S)
    (suffixSet_subset_fullSuffix k S)

/-- **Forward Unknown Bound (`main.tex:463`)**: for every `Z`-ordered instance, `S`, and `k`,
`0 ≤ R(S_{≥ k}) ≤ R(J_{≥ k})`, with `R(J_{≥ n}) = 0`. -/
theorem forwardUnknown_mem_Icc {n : ℕ} (inst : UJSSPInstance n) (hz : inst.IsZOrdered)
    (k : ℕ) (S : Finset (Fin n)) :
    subsetReward inst (suffixSet k S) ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)) :=
  ⟨subsetReward_nonneg inst _,
    subsetReward_mono inst hz (suffixSet_subset_fullSuffix k S)⟩

/-- **Backward Unknown Bound (`main.tex:464`)**: for every `S` and `k`,
`ρ(J_{< k}) ≤ ρ(S_{< k}) ≤ 1`, with `ρ(J_{< 0}) = 1`. -/
theorem backwardUnknown_mem_Icc {n : ℕ} (inst : UJSSPInstance n) (k : ℕ) (S : Finset (Fin n)) :
    subsetProd inst (prefixSet k S) ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1 :=
  ⟨subsetProd_anti inst (prefixSet_subset_fullPrefix k S), subsetProd_le_one inst _⟩

/-- **Soundness of Forward Pruning (`main.tex:455, 468`)**: for a `Z`-ordered instance, if a prefix
`A ⊆ J_{< k}` is dominated over `[0, R(J_{≥ k})]` by a candidate family `C` of prefixes
(`⊆ J_{< k}`), then every completion `A ∪ B` (`B ⊆ J_{≥ k}`) is dominated by some `A' ∪ B` with
`A' ∈ C`. -/
theorem forward_pruning_sound {n : ℕ} (inst : UJSSPInstance n) (hz : inst.IsZOrdered) {k : ℕ}
    {C : Finset (Finset (Fin n))} (hC : ∀ A' ∈ C, A' ⊆ fullPrefix n k)
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k)
    (hdom : ∀ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
      ∃ A' ∈ C, forwardProfit inst A r ≤ forwardProfit inst A' r) :
    ∃ A' ∈ C, subsetNetProfit inst (A ∪ B) ≤ subsetNetProfit inst (A' ∪ B) := by
  have hr : subsetReward inst B ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)) :=
    ⟨subsetReward_nonneg inst B, subsetReward_mono inst hz hB⟩
  obtain ⟨A', hA'C, hle⟩ := hdom (subsetReward inst B) hr
  refine ⟨A', hA'C, ?_⟩
  rw [subsetNetProfit_union_forward inst hA hB,
    subsetNetProfit_union_forward inst (hC A' hA'C) hB]
  linarith

/-- **Soundness of Backward Pruning (`main.tex:455, 468`)**: if a suffix `B ⊆ J_{≥ k}` is dominated
over `[ρ(J_{< k}), 1]` by a candidate family `C` of suffixes (`⊆ J_{≥ k}`), then every completion
`A ∪ B` (`A ⊆ J_{< k}`) is dominated by some `A ∪ B'` with `B' ∈ C`. -/
theorem backward_pruning_sound {n : ℕ} (inst : UJSSPInstance n) {k : ℕ}
    {C : Finset (Finset (Fin n))} (hC : ∀ B' ∈ C, B' ⊆ fullSuffix n k)
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n k) (hB : B ⊆ fullSuffix n k)
    (hdom : ∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
      ∃ B' ∈ C, backwardProfit inst B p ≤ backwardProfit inst B' p) :
    ∃ B' ∈ C, subsetNetProfit inst (A ∪ B) ≤ subsetNetProfit inst (A ∪ B') := by
  have hp : subsetProd inst A ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1 :=
    ⟨subsetProd_anti inst hA, subsetProd_le_one inst A⟩
  obtain ⟨B', hB'C, hle⟩ := hdom (subsetProd inst A) hp
  refine ⟨B', hB'C, ?_⟩
  rw [subsetNetProfit_union_backward inst hA hB,
    subsetNetProfit_union_backward inst hA (hC B' hB'C)]
  linarith

end Foundations

/-! ## Sections 7.2 & 7.3: Forward and Backward Stepwise Exact Algorithms -/

section Algorithms

/-- **Forward bound update identity (`alg:exf`, `main.tex:493`)**: whenever `π_k > 0`,
`R(J_{≥ k+1}) = (R(J_{≥ k}) - π_k r_k) / π_k`. -/
theorem forwardBound_step {n : ℕ} (inst : UJSSPInstance n) {k : ℕ} (hk : k < n)
    (hpos : inst.prob ⟨k, hk⟩ ≠ 0) :
    subsetReward inst (fullSuffix n (k + 1)) =
      (subsetReward inst (fullSuffix n k) -
        inst.prob ⟨k, hk⟩ * inst.reward ⟨k, hk⟩) / inst.prob ⟨k, hk⟩ := by
  have hins : fullSuffix n k = insert ⟨k, hk⟩ (fullSuffix n (k + 1)) := by
    ext i
    simp only [fullSuffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hlt : ∀ s ∈ fullSuffix n (k + 1), (⟨k, hk⟩ : Fin n) < s := fun s hs => by
    have := mem_fullSuffix.mp hs
    exact Fin.mk_lt_mk.mpr (by omega)
  rw [hins, subsetReward_insert_lt inst hlt]
  field_simp [hpos]
  ring

/-- **Backward bound update identity (`alg:exb`, `main.tex:614`)**: whenever `π_k > 0`,
`ρ(J_{< k}) = ρ(J_{< k+1}) / π_k`. -/
theorem backwardBound_step {n : ℕ} (inst : UJSSPInstance n) {k : ℕ} (hk : k < n)
    (hpos : inst.prob ⟨k, hk⟩ ≠ 0) :
    subsetProd inst (fullPrefix n k) =
      subsetProd inst (fullPrefix n (k + 1)) / inst.prob ⟨k, hk⟩ := by
  have hins : fullPrefix n (k + 1) = insert ⟨k, hk⟩ (fullPrefix n k) := by
    ext i
    simp only [fullPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin n) ∉ fullPrefix n k := by
    simp [fullPrefix]
  rw [hins, subsetProd_insert inst hnotmem]
  field_simp [hpos]

/-- Non-strict dominance pruning of a prefix candidate set `C` on `[0, R(J_{≥ k})]` (repaired
Algorithm 2 `alg:exf`, retaining every candidate achieving the upper envelope at some feasible
`r ∈ [0, R(J_{≥ k})]`, avoiding empty return on terminal ties). -/
noncomputable def forwardPrune {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (C : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact C.filter fun S =>
    ∃ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
      ∀ S' ∈ C, forwardProfit inst S' r ≤ forwardProfit inst S r

/-- Candidate family `S^{c*}_{< k}` produced after `k` steps of the forward stepwise exact algorithm
(Algorithm 2 `alg:exf`, `main.tex:481-503`). -/
noncomputable def forwardStepwiseCands {n : ℕ} (inst : UJSSPInstance n) :
    ℕ → Finset (Finset (Fin n))
  | 0 => {∅}
  | k + 1 =>
      let prev := forwardStepwiseCands inst k
      let expanded :=
        if h : k < n then prev ∪ prev.image (insert ⟨k, h⟩) else prev
      forwardPrune inst (k + 1) expanded

/-- Non-strict dominance pruning of a suffix candidate set `C` on `[ρ(J_{< k}), 1]` (repaired
Algorithm 3 `alg:exb`, retaining every candidate achieving the upper envelope at some feasible
`p ∈ [ρ(J_{< k}), 1]`). -/
noncomputable def backwardPrune {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (C : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact C.filter fun S =>
    ∃ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
      ∀ S' ∈ C, backwardProfit inst S' p ≤ backwardProfit inst S p

/-- Candidate family `S^{c*}_{≥ k}` produced by the backward stepwise exact algorithm (Algorithm 3
`alg:exb`, `main.tex:602-624`), indexed by `k = n, n - 1, …, 0`. -/
noncomputable def backwardStepwiseCands {n : ℕ} (inst : UJSSPInstance n) (k : ℕ) :
    Finset (Finset (Fin n)) :=
  if h : k < n then
    let prev := backwardStepwiseCands inst (k + 1)
    let expanded := prev ∪ prev.image (insert ⟨k, h⟩)
    backwardPrune inst k expanded
  else
    {∅}
termination_by n - k

/-- Membership characterization of `forwardPrune`. -/
theorem mem_forwardPrune {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    {C : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    S ∈ forwardPrune inst k C ↔
      S ∈ C ∧ ∃ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
        ∀ S' ∈ C, forwardProfit inst S' r ≤ forwardProfit inst S r := by
  classical
  simp [forwardPrune]

/-- Membership characterization of `backwardPrune`. -/
theorem mem_backwardPrune {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    {C : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    S ∈ backwardPrune inst k C ↔
      S ∈ C ∧ ∃ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
        ∀ S' ∈ C, backwardProfit inst S' p ≤ backwardProfit inst S p := by
  classical
  simp [backwardPrune]

/-- Invariant of `forwardStepwiseCands inst k` for every `k ≤ n` on a `Z`-ordered instance. -/
theorem forwardStepwiseCands_invariant {n : ℕ} (inst : UJSSPInstance n) (hz : inst.IsZOrdered) :
    ∀ k ≤ n,
      (forwardStepwiseCands inst k).Nonempty ∧
      (∀ A ∈ forwardStepwiseCands inst k, A ⊆ fullPrefix n k) ∧
      (∀ A : Finset (Fin n), A ⊆ fullPrefix n k →
        ∀ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
          ∃ A' ∈ forwardStepwiseCands inst k,
            forwardProfit inst A r ≤ forwardProfit inst A' r) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Finset.singleton_nonempty ∅, ?_, ?_⟩
    · intro A hA
      rw [forwardStepwiseCands, Finset.mem_singleton] at hA
      subst hA; exact Finset.empty_subset _
    · intro A hA r _
      have hA_empty : A = ∅ := Finset.subset_empty.mp (fullPrefix_zero n ▸ hA)
      subst hA_empty
      exact ⟨∅, Finset.mem_singleton_self ∅, le_rfl⟩
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    obtain ⟨hprev_ne, hprev_sub, hprev_dom⟩ := ih (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk_lt⟩
    let prev := forwardStepwiseCands inst k
    let expanded := prev ∪ prev.image (insert j)
    have hexp_ne : expanded.Nonempty := hprev_ne.mono Finset.subset_union_left
    have hexp_sub : ∀ A ∈ expanded, A ⊆ fullPrefix n (k + 1) := by
      intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · intro x hx
        have := mem_fullPrefix.mp (hprev_sub A h1 hx)
        exact mem_fullPrefix.mpr (by omega)
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp h2
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact mem_fullPrefix.mpr (Nat.lt_succ_self k)
        · have := mem_fullPrefix.mp (hprev_sub A₀ hA₀ hx')
          exact mem_fullPrefix.mpr (by omega)
    have hstep_eq : forwardStepwiseCands inst (k + 1) = forwardPrune inst (k + 1) expanded := by
      rw [forwardStepwiseCands, dite_eq_left hk_lt]
    rw [hstep_eq]
    have hprune_attains : ∀ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n (k + 1))),
        ∃ A' ∈ forwardPrune inst (k + 1) expanded,
          ∀ S' ∈ expanded, forwardProfit inst S' r ≤ forwardProfit inst A' r := by
      intro r hr
      obtain ⟨A', hA'exp, hA'max⟩ :=
        Finset.exists_max_image expanded (fun S => forwardProfit inst S r) hexp_ne
      exact ⟨A', (mem_forwardPrune inst (k + 1)).mpr ⟨hA'exp, r, hr, hA'max⟩, hA'max⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨A', hA', _⟩ := hprune_attains 0 ⟨le_rfl, subsetReward_nonneg inst _⟩
      exact ⟨A', hA'⟩
    · intro A hA
      exact hexp_sub A ((mem_forwardPrune inst (k + 1)).mp hA).1
    · intro A hA r hr
      have hA_pre : A.erase j ⊆ fullPrefix n k := by
        intro x hx
        have hlt := mem_fullPrefix.mp (hA (Finset.mem_of_mem_erase hx))
        have hne : x.1 ≠ k := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
        exact mem_fullPrefix.mpr (by omega)
      have hlt_j : ∀ x ∈ A.erase j, x < j := fun x hx =>
        Fin.mk_lt_mk.mpr (mem_fullPrefix.mp (hA_pre hx))
      have hfull_ins : fullSuffix n k = insert j (fullSuffix n (k + 1)) := by
        ext x
        simp only [fullSuffix, j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hlt_suf : ∀ s ∈ fullSuffix n (k + 1), j < s := fun s hs =>
        Fin.mk_lt_mk.mpr (by have := mem_fullSuffix.mp hs; omega)
      have hdom_exp : ∃ E ∈ expanded, forwardProfit inst A r ≤ forwardProfit inst E r := by
        by_cases hj : j ∈ A
        · let r' := inst.prob j * (inst.reward j + r)
          have hr'_mem : r' ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)) := by
            constructor
            · exact mul_nonneg (inst.prob_nonneg j) (add_nonneg (inst.reward_nonneg j) hr.1)
            · rw [hfull_ins, subsetReward_insert_lt inst hlt_suf]
              exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (inst.prob_nonneg j)
          obtain ⟨P', hP'prev, hP'ge⟩ := hprev_dom (A.erase j) hA_pre r' hr'_mem
          have hP'_lt : ∀ x ∈ P', x < j := fun x hx =>
            Fin.mk_lt_mk.mpr (mem_fullPrefix.mp (hprev_sub P' hP'prev hx))
          have hP'_not : j ∉ P' := fun h => (hP'_lt j h).ne rfl
          have hA_eq : A = insert j (A.erase j) := (Finset.insert_erase hj).symm
          have hfwd_ins : ∀ {Q : Finset (Fin n)}, (∀ x ∈ Q, x < j) →
              forwardProfit inst (insert j Q) r =
                forwardProfit inst Q r' - inst.cost j := by
            intro Q hQ
            have hQ_not : j ∉ Q := fun h => (hQ j h).ne rfl
            rw [forwardProfit_eq, forwardProfit_eq, subsetNetProfit_eq, subsetNetProfit_eq,
              subsetReward_insert_gt inst hQ, subsetCost_insert inst hQ_not,
              subsetProd_insert inst hQ_not]
            dsimp only [r']
            ring
          refine ⟨insert j P', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP'prev), ?_⟩
          rw [hA_eq, hfwd_ins hlt_j, hfwd_ins hP'_lt]
          linarith
        · have hA_sub_k : A ⊆ fullPrefix n k := by
            intro x hx
            have hlt := mem_fullPrefix.mp (hA hx)
            have hne : x.1 ≠ k := fun h => hj ((Fin.ext h : x = j) ▸ hx)
            exact mem_fullPrefix.mpr (by omega)
          have hr_k : r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)) := by
            refine ⟨hr.1, hr.2.trans (subsetReward_mono inst hz ?_)⟩
            intro x hx
            exact mem_fullSuffix.mpr (Nat.le_of_succ_le (mem_fullSuffix.mp hx))
          obtain ⟨P', hP'prev, hP'ge⟩ := hprev_dom A hA_sub_k r hr_k
          exact ⟨P', Finset.mem_union_left _ hP'prev, hP'ge⟩
      obtain ⟨E, hEexp, hAE⟩ := hdom_exp
      obtain ⟨A', hA'pr, hA'max⟩ := hprune_attains r hr
      exact ⟨A', hA'pr, hAE.trans (hA'max E hEexp)⟩

/-- **Exactness of the Forward Stepwise Algorithm (Algorithm 2 `alg:exf`, `main.tex:474-503`)**:
on any `Z`-ordered instance, at termination `k = n`, `forwardStepwiseCands inst n` is nonempty,
and every returned subset `S ∈ forwardStepwiseCands inst n` is globally optimal
(`IsOptimalSubset inst S`). -/
theorem forwardStepwise_exact {n : ℕ} (inst : UJSSPInstance n) (hz : inst.IsZOrdered) :
    (forwardStepwiseCands inst n).Nonempty ∧
    ∀ S ∈ forwardStepwiseCands inst n, IsOptimalSubset inst S := by
  obtain ⟨hne, _, hdom⟩ := forwardStepwiseCands_invariant inst hz n le_rfl
  refine ⟨hne, fun S hS => ?_⟩
  rw [isOptimalSubset_iff]
  intro T
  have hT_sub : T ⊆ fullPrefix n n := by rw [fullPrefix_self]; exact Finset.subset_univ T
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 (subsetReward inst (fullSuffix n n)) := by
    simp [fullSuffix_self]
  obtain ⟨S', hS'mem, hTS'⟩ := hdom T hT_sub 0 hzero_mem
  rw [forwardProfit_zero, forwardProfit_zero] at hTS'
  cases n with
  | zero =>
    have h1 : T = ∅ := Finset.eq_empty_of_isEmpty T
    have h2 : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [h1, h2]
  | succ m =>
    rw [forwardStepwiseCands, dite_eq_left (Nat.lt_succ_self m)] at hS hS'mem
    have hS_filt := (mem_forwardPrune inst (m + 1)).mp hS
    have hS'_exp := ((mem_forwardPrune inst (m + 1)).mp hS'mem).1
    obtain ⟨r, hr, hSmax⟩ := hS_filt.2
    have hr0 : r = 0 := by
      have hsuf : subsetReward inst (fullSuffix (m + 1) (m + 1)) = 0 := by
        rw [fullSuffix_self, subsetReward_empty]
      linarith [hr.1, hr.2]
    subst hr0
    have hS'S := hSmax S' hS'_exp
    rw [forwardProfit_zero, forwardProfit_zero] at hS'S
    exact hTS'.trans hS'S

/-- Invariant of `backwardStepwiseCands inst k` for every `k ≤ n`. -/
theorem backwardStepwiseCands_invariant {n : ℕ} (inst : UJSSPInstance n) :
    ∀ d ≤ n,
      let k := n - d
      (backwardStepwiseCands inst k).Nonempty ∧
      (∀ B ∈ backwardStepwiseCands inst k, B ⊆ fullSuffix n k) ∧
      (∀ B : Finset (Fin n), B ⊆ fullSuffix n k →
        ∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
          ∃ B' ∈ backwardStepwiseCands inst k,
            backwardProfit inst B p ≤ backwardProfit inst B' p) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hbase : backwardStepwiseCands inst n = {∅} := by
      rw [backwardStepwiseCands, dite_eq_right (lt_irrefl n)]
    rw [hbase]
    refine ⟨Finset.singleton_nonempty ∅, ?_, ?_⟩
    · intro B hB
      rw [Finset.mem_singleton] at hB
      subst hB; exact Finset.empty_subset _
    · intro B hB p _
      have hB_empty : B = ∅ := Finset.subset_empty.mp (fullSuffix_self n ▸ hB)
      subst hB_empty
      exact ⟨∅, Finset.mem_singleton_self ∅, le_rfl⟩
  | succ d ih =>
    intro hd
    have hk_lt : n - (d + 1) < n := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    obtain ⟨hprev_ne, hprev_sub, hprev_dom⟩ := ih (Nat.le_of_succ_le hd)
    let k := n - (d + 1)
    let j : Fin n := ⟨k, hk_lt⟩
    let prev := backwardStepwiseCands inst (k + 1)
    have hprev_eq : prev = backwardStepwiseCands inst (n - d) := by
      dsimp only [prev, k]; rw [hsucc]
    let expanded := prev ∪ prev.image (insert j)
    have hexp_ne : expanded.Nonempty := (hprev_eq ▸ hprev_ne).mono Finset.subset_union_left
    have hexp_sub : ∀ B ∈ expanded, B ⊆ fullSuffix n k := by
      intro B hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · intro x hx
        have h1' : B ∈ backwardStepwiseCands inst (n - d) := hprev_eq ▸ h1
        have := mem_fullSuffix.mp (hprev_sub B h1' hx)
        exact mem_fullSuffix.mpr (by omega)
      · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp h2
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact mem_fullSuffix.mpr le_rfl
        · have hB₀' : B₀ ∈ backwardStepwiseCands inst (n - d) := hprev_eq ▸ hB₀
          have := mem_fullSuffix.mp (hprev_sub B₀ hB₀' hx')
          exact mem_fullSuffix.mpr (by omega)
    have hstep_eq : backwardStepwiseCands inst k = backwardPrune inst k expanded := by
      rw [backwardStepwiseCands, dite_eq_left hk_lt]
    dsimp only
    change (backwardStepwiseCands inst k).Nonempty ∧
      (∀ B ∈ backwardStepwiseCands inst k, B ⊆ fullSuffix n k) ∧
      (∀ B : Finset (Fin n), B ⊆ fullSuffix n k →
        ∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
          ∃ B' ∈ backwardStepwiseCands inst k,
            backwardProfit inst B p ≤ backwardProfit inst B' p)
    rw [hstep_eq]
    have hprune_attains : ∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
        ∃ B' ∈ backwardPrune inst k expanded,
          ∀ S' ∈ expanded, backwardProfit inst S' p ≤ backwardProfit inst B' p := by
      intro p hp
      obtain ⟨B', hB'exp, hB'max⟩ :=
        Finset.exists_max_image expanded (fun S => backwardProfit inst S p) hexp_ne
      exact ⟨B', (mem_backwardPrune inst k).mpr ⟨hB'exp, p, hp, hB'max⟩, hB'max⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨B', hB', _⟩ := hprune_attains 1 ⟨subsetProd_le_one inst _, le_rfl⟩
      exact ⟨B', hB'⟩
    · intro B hB
      exact hexp_sub B ((mem_backwardPrune inst k).mp hB).1
    · intro B hB p hp
      have hB_suf : B.erase j ⊆ fullSuffix n (n - d) := by
        intro x hx
        have hge := mem_fullSuffix.mp (hB (Finset.mem_of_mem_erase hx))
        have hne : x.1 ≠ k := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
        exact mem_fullSuffix.mpr (by omega)
      have hfull_ins : fullPrefix n (n - d) = insert j (fullPrefix n k) := by
        ext x
        simp only [fullPrefix, j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hj_not_pre : j ∉ fullPrefix n k := by simp [fullPrefix, j]
      have hdom_exp : ∃ E ∈ expanded, backwardProfit inst B p ≤ backwardProfit inst E p := by
        by_cases hj : j ∈ B
        · let p' := p * inst.prob j
          have hp'_mem : p' ∈ Set.Icc (subsetProd inst (fullPrefix n (n - d))) 1 := by
            constructor
            · rw [hfull_ins, subsetProd_insert inst hj_not_pre]
              have := mul_le_mul_of_nonneg_right hp.1 (inst.prob_nonneg j)
              linarith
            · have hp_nonneg : 0 ≤ p := (subsetProd_nonneg inst _).trans hp.1
              nlinarith [hp.2, inst.prob_nonneg j, inst.prob_le_one j]
          obtain ⟨Q', hQ'prev, hQ'ge⟩ := hprev_dom (B.erase j) hB_suf p' hp'_mem
          have hQ'_gt : ∀ x ∈ Q', j < x := fun x hx =>
            Fin.mk_lt_mk.mpr (by have := mem_fullSuffix.mp (hprev_sub Q' hQ'prev hx); omega)
          have hB'_gt : ∀ x ∈ B.erase j, j < x := fun x hx =>
            Fin.mk_lt_mk.mpr (by have := mem_fullSuffix.mp (hB_suf hx); omega)
          have hB_eq : B = insert j (B.erase j) := (Finset.insert_erase hj).symm
          have hbwd_ins : ∀ {Q : Finset (Fin n)}, (∀ x ∈ Q, j < x) →
              backwardProfit inst (insert j Q) p =
                p * inst.prob j * inst.reward j - inst.cost j + backwardProfit inst Q p' := by
            intro Q hQ
            have hQ_not : j ∉ Q := fun h => (hQ j h).ne rfl
            rw [backwardProfit_eq, backwardProfit_eq, subsetReward_insert_lt inst hQ,
              subsetCost_insert inst hQ_not]
            dsimp only [p']
            ring
          refine ⟨insert j Q',
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hprev_eq.symm ▸ hQ'prev)), ?_⟩
          rw [hB_eq, hbwd_ins hB'_gt, hbwd_ins hQ'_gt]
          linarith
        · have hB_sub_nd : B ⊆ fullSuffix n (n - d) := by
            intro x hx
            have hge := mem_fullSuffix.mp (hB hx)
            have hne : x.1 ≠ k := fun h => hj ((Fin.ext h : x = j) ▸ hx)
            exact mem_fullSuffix.mpr (by omega)
          have hp_nd : p ∈ Set.Icc (subsetProd inst (fullPrefix n (n - d))) 1 := by
            refine ⟨(subsetProd_anti inst ?_).trans hp.1, hp.2⟩
            intro x hx
            exact mem_fullPrefix.mpr (by have := mem_fullPrefix.mp hx; omega)
          obtain ⟨Q', hQ'prev, hQ'ge⟩ := hprev_dom B hB_sub_nd p hp_nd
          exact ⟨Q', Finset.mem_union_left _ (hprev_eq.symm ▸ hQ'prev), hQ'ge⟩
      obtain ⟨E, hEexp, hBE⟩ := hdom_exp
      obtain ⟨B', hB'pr, hB'max⟩ := hprune_attains p hp
      exact ⟨B', hB'pr, hBE.trans (hB'max E hEexp)⟩

/-- **Exactness of the Backward Stepwise Algorithm (Algorithm 3 `alg:exb`, `main.tex:594-624`)**:
at termination `k = 0`, `backwardStepwiseCands inst 0` is nonempty, and every returned subset
`S ∈ backwardStepwiseCands inst 0` is globally optimal (`IsOptimalSubset inst S`). -/
theorem backwardStepwise_exact {n : ℕ} (inst : UJSSPInstance n) :
    (backwardStepwiseCands inst 0).Nonempty ∧
    ∀ S ∈ backwardStepwiseCands inst 0, IsOptimalSubset inst S := by
  have hinv := backwardStepwiseCands_invariant inst n le_rfl
  simp only [Nat.sub_self] at hinv
  obtain ⟨hne, _, hdom⟩ := hinv
  refine ⟨hne, fun S hS => ?_⟩
  rw [isOptimalSubset_iff]
  intro T
  have hT_sub : T ⊆ fullSuffix n 0 := by rw [fullSuffix_zero]; exact Finset.subset_univ T
  have hone_mem : (1 : ℝ) ∈ Set.Icc (subsetProd inst (fullPrefix n 0)) 1 := by
    simp [fullPrefix_zero]
  obtain ⟨S', hS'mem, hTS'⟩ := hdom T hT_sub 1 hone_mem
  rw [backwardProfit_one, backwardProfit_one] at hTS'
  cases n with
  | zero =>
    have h1 : T = ∅ := Finset.eq_empty_of_isEmpty T
    have h2 : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [h1, h2]
  | succ m =>
    rw [backwardStepwiseCands, dite_eq_left (Nat.zero_lt_succ m)] at hS hS'mem
    have hS_filt := (mem_backwardPrune inst 0).mp hS
    have hS'_exp := ((mem_backwardPrune inst 0).mp hS'mem).1
    obtain ⟨p, hp, hSmax⟩ := hS_filt.2
    have hp1 : p = 1 := by
      have hpre : subsetProd inst (fullPrefix (m + 1) 0) = 1 := by
        rw [fullPrefix_zero, subsetProd_empty]
      linarith [hp.1, hp.2]
    subst hp1
    have hS'S := hSmax S' hS'_exp
    rw [backwardProfit_one, backwardProfit_one] at hS'S
    exact hTS'.trans hS'S

/-! ### Strict Dominance on Non-Degenerate Intervals vs. Terminal Tie Counterexample -/

/-- **Strict-pruning soundness on non-degenerate forward intervals (`alg:exf`,
`main.tex:489-499`)**: whenever `0 < R(J_{≥ k})` and `C` has been deduplicated so distinct subsets
have distinct affine profit lines `forwardLine inst S`, strict pruning preserves the exact maximum
over `C` at every `r ∈ [0, R(J_{≥ k})]`. -/
theorem forward_strict_step_exact {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (hlt : 0 < subsetReward inst (fullSuffix n k))
    (C : Finset (Finset (Fin n))) (hC : C.Nonempty)
    (hinj : Set.InjOn (forwardLine inst) (C : Set (Finset (Fin n)))) :
    ∃ Cstar : Finset (Finset (Fin n)),
      (∀ S, S ∈ Cstar ↔ S ∈ C ∧
        ∃ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
          ∀ S' ∈ C, S' ≠ S → forwardProfit inst S' r < forwardProfit inst S r) ∧
      Cstar.Nonempty ∧
      ∀ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
        ∃ S ∈ Cstar, ∀ S' ∈ C, forwardProfit inst S' r ≤ forwardProfit inst S r := by
  classical
  let Cstar := C.filter fun S =>
    ∃ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix n k)),
      ∀ S' ∈ C, S' ≠ S → forwardProfit inst S' r < forwardProfit inst S r
  refine ⟨Cstar, fun S => Finset.mem_filter, ?_⟩
  let Lset := C.image (forwardLine inst)
  have hLset : Lset.Nonempty := hC.image _
  obtain ⟨Sstar, hSstar_iff, hstar_ne, hstar_max⟩ :=
    strict_envelope_preserves_max_of_lt hlt Lset hLset
  have hlift : ∀ L ∈ Sstar, ∃ S ∈ Cstar, forwardLine inst S = L := by
    intro L hL
    have hLf := (hSstar_iff L).mp hL
    obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp hLf.1
    obtain ⟨r, hr, hstrict⟩ := hLf.2
    refine ⟨S, Finset.mem_filter.mpr ⟨hSC, r, hr, fun S' hS'C hne => ?_⟩, rfl⟩
    have hLne : forwardLine inst S' ≠ forwardLine inst S := fun heq => hne (hinj hS'C hSC heq)
    exact hstrict (forwardLine inst S') (Finset.mem_image_of_mem _ hS'C) hLne
  constructor
  · obtain ⟨L, hL⟩ := hstar_ne
    obtain ⟨S, hSC, _⟩ := hlift L hL
    exact ⟨S, hSC⟩
  · intro r hr
    obtain ⟨L, hL, hLmax⟩ := hstar_max r hr
    obtain ⟨S, hSC, hSL⟩ := hlift L hL
    refine ⟨S, hSC, fun S' hS'C => ?_⟩
    rw [forwardProfit, forwardProfit, hSL]
    exact hLmax (forwardLine inst S') (Finset.mem_image_of_mem _ hS'C)

/-- **Strict-pruning soundness on non-degenerate backward intervals (`alg:exb`,
`main.tex:610-620`)**: symmetric counterpart to `forward_strict_step_exact` whenever
`ρ(J_{< k}) < 1`. -/
theorem backward_strict_step_exact {n : ℕ} (inst : UJSSPInstance n) (k : ℕ)
    (hlt : subsetProd inst (fullPrefix n k) < 1)
    (C : Finset (Finset (Fin n))) (hC : C.Nonempty)
    (hinj : Set.InjOn (backwardLine inst) (C : Set (Finset (Fin n)))) :
    ∃ Cstar : Finset (Finset (Fin n)),
      (∀ S, S ∈ Cstar ↔ S ∈ C ∧
        ∃ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
          ∀ S' ∈ C, S' ≠ S → backwardProfit inst S' p < backwardProfit inst S p) ∧
      Cstar.Nonempty ∧
      ∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
        ∃ S ∈ Cstar, ∀ S' ∈ C, backwardProfit inst S' p ≤ backwardProfit inst S p := by
  classical
  let Cstar := C.filter fun S =>
    ∃ p ∈ Set.Icc (subsetProd inst (fullPrefix n k)) 1,
      ∀ S' ∈ C, S' ≠ S → backwardProfit inst S' p < backwardProfit inst S p
  refine ⟨Cstar, fun S => Finset.mem_filter, ?_⟩
  let Lset := C.image (backwardLine inst)
  have hLset : Lset.Nonempty := hC.image _
  obtain ⟨Sstar, hSstar_iff, hstar_ne, hstar_max⟩ :=
    strict_envelope_preserves_max_of_lt hlt Lset hLset
  have hlift : ∀ L ∈ Sstar, ∃ S ∈ Cstar, backwardLine inst S = L := by
    intro L hL
    have hLf := (hSstar_iff L).mp hL
    obtain ⟨S, hSC, rfl⟩ := Finset.mem_image.mp hLf.1
    obtain ⟨p, hp, hstrict⟩ := hLf.2
    refine ⟨S, Finset.mem_filter.mpr ⟨hSC, p, hp, fun S' hS'C hne => ?_⟩, rfl⟩
    have hLne : backwardLine inst S' ≠ backwardLine inst S := fun heq => hne (hinj hS'C hSC heq)
    exact hstrict (backwardLine inst S') (Finset.mem_image_of_mem _ hS'C) hLne
  constructor
  · obtain ⟨L, hL⟩ := hstar_ne
    obtain ⟨S, hSC, _⟩ := hlift L hL
    exact ⟨S, hSC⟩
  · intro p hp
    obtain ⟨L, hL, hLmax⟩ := hstar_max p hp
    obtain ⟨S, hSC, hSL⟩ := hlift L hL
    refine ⟨S, hSC, fun S' hS'C => ?_⟩
    rw [backwardProfit, backwardProfit, hSL]
    exact hLmax (backwardLine inst S') (Finset.mem_image_of_mem _ hS'C)

/-- **Case-1 Counterexample for strict `>` at the terminal step of Algorithms 2 & 3
(`alg:exf`, `main.tex:496`; `alg:exb`, `main.tex:617`)**:
for the 1-job Z-ordered instance `(π_0 = 1/2, r_0 = 2, c_0 = 1)`, the two subsets `∅` and `{0}`
have *distinct* affine profit functions (`F(∅, r) = r ≠ r / 2 = F({0}, r)` and
`B(∅, p) = 0 ≠ p - 1 = B({0}, p)`), so neither is removed by the coincidence test (lines 489, 610).
Yet at the degenerate terminal interval `[0, 0]` (resp. `[1, 1]`), both tie at profit `0`, so the
literal strict `>` filter returns `∅` (no optimal solution). The repaired non-strict
`forwardStepwiseCands` / `backwardStepwiseCands` retain both optimal subsets. -/
theorem stepwise_strict_tie_counterexample :
    ∃ inst : UJSSPInstance 1,
      inst.IsZOrdered ∧
      forwardLine inst ∅ ≠ forwardLine inst ({0}) ∧
      backwardLine inst ∅ ≠ backwardLine inst ({0}) ∧
      (∀ S ∈ ({∅, ({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))),
        ¬ ∃ r ∈ Set.Icc 0 (subsetReward inst (fullSuffix 1 1)),
          ∀ S' ∈ ({∅, ({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))),
            S' ≠ S → forwardProfit inst S' r < forwardProfit inst S r) ∧
      (∀ S ∈ ({∅, ({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))),
        ¬ ∃ p ∈ Set.Icc (subsetProd inst (fullPrefix 1 0)) 1,
          ∀ S' ∈ ({∅, ({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))),
            S' ≠ S → backwardProfit inst S' p < backwardProfit inst S p) ∧
      IsOptimalSubset inst ∅ ∧ IsOptimalSubset inst ({0}) := by
  let inst : UJSSPInstance 1 :=
    { prob := fun _ => 1 / 2
      reward := fun _ => 2
      cost := fun _ => 1
      prob_nonneg := fun _ => by norm_num
      prob_le_one := fun _ => by norm_num
      reward_nonneg := fun _ => by norm_num
      cost_nonneg := fun _ => by norm_num }
  have hz : inst.IsZOrdered := by
    rw [UJSSPInstance.isZOrdered_iff]
    intro i j _; fin_cases i; fin_cases j; simp [inst]
  have hne_f : forwardLine inst ∅ ≠ forwardLine inst ({0}) := by
    intro h
    have hsl := congrArg AffineLine.slope h
    simp [forwardLine, inst] at hsl
  have hne_b : backwardLine inst ∅ ≠ backwardLine inst ({0}) := by
    intro h
    have hsl := congrArg AffineLine.slope h
    simp [backwardLine, inst] at hsl
  have hprof0 : subsetNetProfit inst ∅ = 0 := subsetNetProfit_empty inst
  have hprof1 : subsetNetProfit inst ({0}) = 0 := by
    rw [subsetNetProfit_singleton]; norm_num [inst]
  have hopt : ∀ S : Finset (Fin 1), subsetNetProfit inst S = 0 := by
    intro S
    by_cases h : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by ext x; fin_cases x; simp [h]
      rw [hS, hprof1]
    · have hS : S = ∅ := by ext x; fin_cases x; simp [h]
      rw [hS, hprof0]
  refine ⟨inst, hz, hne_f, hne_b, ?_, ?_, ?_, ?_⟩
  · intro S hS ⟨r, hr, hstr⟩
    have hr0 : r = 0 := by
      rw [fullSuffix_self, subsetReward_empty] at hr
      linarith [hr.1, hr.2]
    subst hr0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · have hlt := hstr {0} (by simp) (by simp)
      rw [forwardProfit_zero, forwardProfit_zero, hprof0, hprof1] at hlt
      linarith
    · have hlt := hstr ∅ (by simp) (by simp)
      rw [forwardProfit_zero, forwardProfit_zero, hprof0, hprof1] at hlt
      linarith
  · intro S hS ⟨p, hp, hstr⟩
    have hp1 : p = 1 := by
      rw [fullPrefix_zero, subsetProd_empty] at hp
      linarith [hp.1, hp.2]
    subst hp1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · have hlt := hstr {0} (by simp) (by simp)
      rw [backwardProfit_one, backwardProfit_one, hprof0, hprof1] at hlt
      linarith
    · have hlt := hstr ∅ (by simp) (by simp)
      rw [backwardProfit_one, backwardProfit_one, hprof0, hprof1] at hlt
      linarith
  · rw [isOptimalSubset_iff]; intro T; rw [hopt T, hopt ∅]
  · rw [isOptimalSubset_iff]; intro T; rw [hopt T, hopt {0}]

end Algorithms

/-! ## Worked Example: Table 3 (`tab:exexemp`, `main.tex:505-694`) -/

section Table3Example

/-- The 4-job UJSSP instance of Table 3 (`tab:exexemp`, `main.tex:505-515`):
`(π, c, r) = ((3/4, 75, 250), (1/2, 150, 500), (1/2, 70, 350), (3/5, 30, 100))`,
with `Z = (750, 500, 350, 150)`. -/
noncomputable def table3Inst : UJSSPInstance 4 where
  prob
    | ⟨0, _⟩ => 3 / 4
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => 1 / 2
    | ⟨3, _⟩ => 3 / 5
  reward
    | ⟨0, _⟩ => 250
    | ⟨1, _⟩ => 500
    | ⟨2, _⟩ => 350
    | ⟨3, _⟩ => 100
  cost
    | ⟨0, _⟩ => 75
    | ⟨1, _⟩ => 150
    | ⟨2, _⟩ => 70
    | ⟨3, _⟩ => 30
  prob_nonneg j := by fin_cases j <;> norm_num
  prob_le_one j := by fin_cases j <;> norm_num
  reward_nonneg j := by fin_cases j <;> norm_num
  cost_nonneg j := by fin_cases j <;> norm_num

/-- `table3Inst` is Z-ordered (`750 ≥ 500 ≥ 350 ≥ 150`). -/
theorem table3Inst_isZOrdered : table3Inst.IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [table3Inst] <;> norm_num

/-- Exact forward and backward bounds of the Table 3 walkthrough (`main.tex:525-672`):
forward `R(J_{≥ 1}) = 352.5`, `R(J_{≥ 2}) = 205`, `R(J_{≥ 3}) = 60`;
backward `ρ(J_{< 3}) = 0.1875`, `ρ(J_{< 2}) = 0.375`, `ρ(J_{< 1}) = 0.75`. -/
theorem table3Inst_bounds :
    subsetReward table3Inst (fullSuffix 4 1) = 705 / 2 ∧
    subsetReward table3Inst (fullSuffix 4 2) = 205 ∧
    subsetReward table3Inst (fullSuffix 4 3) = 60 ∧
    subsetProd table3Inst (fullPrefix 4 3) = 3 / 16 ∧
    subsetProd table3Inst (fullPrefix 4 2) = 3 / 8 ∧
    subsetProd table3Inst (fullPrefix 4 1) = 3 / 4 := by
  have hs3 : fullSuffix 4 3 = {(3 : Fin 4)} := by
    ext x; fin_cases x <;> simp [fullSuffix]
  have hs2 : fullSuffix 4 2 = insert (2 : Fin 4) ({(3 : Fin 4)}) := by
    ext x; fin_cases x <;> simp [fullSuffix]
  have hs1 : fullSuffix 4 1 = insert (1 : Fin 4) (fullSuffix 4 2) := by
    ext x; fin_cases x <;> simp [fullSuffix]
  have hp1 : fullPrefix 4 1 = {(0 : Fin 4)} := by
    ext x; fin_cases x <;> simp [fullPrefix]
  have hp2 : fullPrefix 4 2 = insert (1 : Fin 4) ({(0 : Fin 4)}) := by
    ext x; fin_cases x <;> simp [fullPrefix]
  have hp3 : fullPrefix 4 3 = insert (2 : Fin 4) (fullPrefix 4 2) := by
    ext x; fin_cases x <;> simp [fullPrefix]
  have hr3 : subsetReward table3Inst (fullSuffix 4 3) = 60 := by
    rw [hs3, subsetReward_singleton]; norm_num [table3Inst]
  have hr2 : subsetReward table3Inst (fullSuffix 4 2) = 205 := by
    rw [hs2, subsetReward_insert_lt table3Inst (by
      intro s hs; rw [Finset.mem_singleton] at hs; subst hs; decide),
      subsetReward_singleton]
    norm_num [table3Inst]
  have hr1 : subsetReward table3Inst (fullSuffix 4 1) = 705 / 2 := by
    rw [hs1, subsetReward_insert_lt table3Inst (by
      intro s hs; rw [hs2, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> decide), hr2]
    norm_num [table3Inst]
  have hpr1 : subsetProd table3Inst (fullPrefix 4 1) = 3 / 4 := by
    rw [hp1, subsetProd_singleton]; norm_num [table3Inst]
  have hpr2 : subsetProd table3Inst (fullPrefix 4 2) = 3 / 8 := by
    rw [hp2, subsetProd_insert table3Inst (by decide), subsetProd_singleton]
    norm_num [table3Inst]
  have hpr3 : subsetProd table3Inst (fullPrefix 4 3) = 3 / 16 := by
    rw [hp3, subsetProd_insert table3Inst (by rw [hp2]; decide), hpr2]
    norm_num [table3Inst]
  exact ⟨hr1, hr2, hr3, hpr3, hpr2, hpr1⟩

/-- Helper evaluating `subsetNetProfit table3Inst` on any subset by splitting into `0, 1, 2, 3`. -/
private theorem table3Inst_netProfit_eval (S : Finset (Fin 4)) :
    subsetNetProfit table3Inst S =
      let p0 : ℝ := if (0 : Fin 4) ∈ S then 3 / 4 else 1
      let r0 : ℝ := if (0 : Fin 4) ∈ S then 3 / 4 * 250 - 75 else 0
      let p1 : ℝ := if (1 : Fin 4) ∈ S then 1 / 2 else 1
      let r1 : ℝ := if (1 : Fin 4) ∈ S then 1 / 2 * 500 else 0
      let c1 : ℝ := if (1 : Fin 4) ∈ S then 150 else 0
      let p2 : ℝ := if (2 : Fin 4) ∈ S then 1 / 2 else 1
      let r2 : ℝ := if (2 : Fin 4) ∈ S then 1 / 2 * 350 else 0
      let c2 : ℝ := if (2 : Fin 4) ∈ S then 70 else 0
      let r3 : ℝ := if (3 : Fin 4) ∈ S then 3 / 5 * 100 else 0
      let c3 : ℝ := if (3 : Fin 4) ∈ S then 30 else 0
      r0 + p0 * (r1 + p1 * (r2 + p2 * r3)) - c1 - c2 - c3 := by
  have hsplit3 : ∀ T : Finset (Fin 4), (∀ x ∈ T, (3 : Fin 4) ≤ x) →
      subsetReward table3Inst T = if (3 : Fin 4) ∈ T then 3 / 5 * 100 else 0 := by
    intro T hT
    by_cases h3 : (3 : Fin 4) ∈ T
    · have hTeq : T = {3} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx; have hge := hT x hx; exact Fin.ext (by omega)
        · rintro rfl; exact h3
      simp only [h3, ↓reduceIte]
      rw [hTeq, subsetReward_singleton]; norm_num [table3Inst]
    · have hTeq : T = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hge := hT x hx
        have hxeq : x = 3 := Fin.ext (by omega)
        exact h3 (hxeq ▸ hx)
      simp only [h3, ↓reduceIte]
      rw [hTeq, subsetReward_empty]
  have hstep : ∀ (j : Fin 4) (T : Finset (Fin 4)), (∀ x ∈ T, j ≤ x) →
      subsetReward table3Inst T =
        (if j ∈ T then table3Inst.prob j * (table3Inst.reward j +
            subsetReward table3Inst (T.erase j))
          else subsetReward table3Inst (T.erase j)) := by
    intro j T hT
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceIte]
      have hlt : ∀ s ∈ T.erase j, j < s := fun s hs =>
        lt_of_le_of_ne (hT s (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs).symm
      conv_lhs => rw [← Finset.insert_erase hj]
      exact subsetReward_insert_lt table3Inst hlt
    · simp only [hj, ↓reduceIte, Finset.erase_eq_of_notMem hj]
  have h0 := hstep 0 S (fun x _ => Fin.zero_le x)
  have h1 := hstep 1 (S.erase 0) (fun x hx => by
    have hne : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
    change 1 ≤ x.1; omega)
  have h2 := hstep 2 ((S.erase 0).erase 1) (fun x hx => by
    have h1' : x.1 ≠ 1 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
    have h0' : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx) (Fin.ext h)
    change 2 ≤ x.1; omega)
  have h3 := hsplit3 (((S.erase 0).erase 1).erase 2) (fun x hx => by
    have h2' : x.1 ≠ 2 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
    have h1' : x.1 ≠ 1 := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx) (Fin.ext h)
    have h0' : x.1 ≠ 0 := fun h =>
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) (Fin.ext h)
    change 3 ≤ x.1; omega)
  have hcost : subsetCost table3Inst S =
      (if (0 : Fin 4) ∈ S then (75 : ℝ) else 0) +
      (if (1 : Fin 4) ∈ S then 150 else 0) +
      (if (2 : Fin 4) ∈ S then 70 else 0) +
      (if (3 : Fin 4) ∈ S then 30 else 0) := by
    rw [subsetCost_eq_sum]
    have hsum : ∑ j ∈ S, table3Inst.cost j =
        ∑ j : Fin 4, if j ∈ S then table3Inst.cost j else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext x; simp
    rw [hsum, Fin.sum_univ_four]
    simp only [table3Inst]
  rw [subsetNetProfit_eq, h0, h1, h2, h3, hcost]
  simp only [Finset.mem_erase, ne_eq]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp only [h10, h20, h21, h30, h31, h32, not_false_eq_true, true_and, table3Inst]
  split_ifs <;> ring

/-- **Table 3 Worked Example (`tab:exexemp`, `main.tex:583-588, 683-694`)**:
for `table3Inst`, `S* = {0, 2}` (jobs `{1, 3}` in 1-based numbering) achieves net profit
`173.75 = 695 / 4`, strictly beats every other subset of `Fin 4`, and matches all four terminal
profit values reported in Steps 4 of the forward and backward walkthroughs. -/
theorem table3Inst_optimal :
    subsetNetProfit table3Inst ({(0 : Fin 4), 2}) = 695 / 4 ∧
    subsetNetProfit table3Inst ({(0 : Fin 4), 2, 3}) = 665 / 4 ∧
    subsetNetProfit table3Inst ({(0 : Fin 4), 1, 2}) = 1165 / 8 ∧
    subsetNetProfit table3Inst ({(2 : Fin 4)}) = 105 ∧
    subsetNetProfit table3Inst ({(1 : Fin 4), 2}) = 235 / 2 ∧
    IsOptimalSubset table3Inst ({(0 : Fin 4), 2}) ∧
    ∀ S : Finset (Fin 4), S ≠ {(0 : Fin 4), 2} →
      subsetNetProfit table3Inst S < subsetNetProfit table3Inst ({(0 : Fin 4), 2}) := by
  have hval : ∀ S : Finset (Fin 4), S ≠ {(0 : Fin 4), 2} →
      subsetNetProfit table3Inst S < 695 / 4 := by
    intro S hne
    rw [table3Inst_netProfit_eval]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
    all_goals simp only [h0, h1, h2, h3, ↓reduceIte]
    all_goals norm_num
    apply hne; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
  have hopt_val : subsetNetProfit table3Inst ({(0 : Fin 4), 2}) = 695 / 4 := by
    rw [table3Inst_netProfit_eval]; norm_num
  refine ⟨hopt_val,
    by rw [table3Inst_netProfit_eval]; norm_num,
    by rw [table3Inst_netProfit_eval]; norm_num,
    by rw [table3Inst_netProfit_eval]; norm_num,
    by rw [table3Inst_netProfit_eval]; norm_num, ?_, ?_⟩
  · rw [isOptimalSubset_iff, hopt_val]
    intro T
    by_cases hT : T = {(0 : Fin 4), 2}
    · rw [hT, hopt_val]
    · exact (hval T hT).le
  · intro S hne
    rw [hopt_val]
    exact hval S hne

end Table3Example

/-! ## Section 7.4: Speed-Ups (`main.tex:696-698`) -/

section Speedups

/-- **Forward Speed-Up Soundness (`main.tex:697`)**: if a prefix `A ⊆ J_{< j}` is dominated by a
candidate family `C` of prefixes (`⊆ J_{< j}`) for every `r ∈ [π_j r_j, R(J_{≥ j})]` (equivalently,
`A` is only optimal for `r < π_j r_j`), then adding job `j` to `A` never improves upon `C`: for
every suffix `B ⊆ J_{> j}`, there exists `A' ∈ C` with
`z(A ∪ {j} ∪ B) ≤ z(A' ∪ {j} ∪ B)` (and strictly if strict dominance holds). -/
theorem forward_speedup_sound {n : ℕ} (inst : UJSSPInstance n) (hz : inst.IsZOrdered) (j : Fin n)
    {C : Finset (Finset (Fin n))} (hC : ∀ A' ∈ C, A' ⊆ fullPrefix n j.1)
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n j.1) (hB : B ⊆ fullSuffix n (j.1 + 1)) :
    ((∀ r ∈ Set.Icc (inst.prob j * inst.reward j) (subsetReward inst (fullSuffix n j.1)),
        ∃ A' ∈ C, forwardProfit inst A r ≤ forwardProfit inst A' r) →
      ∃ A' ∈ C, subsetNetProfit inst (A ∪ insert j B) ≤
        subsetNetProfit inst (A' ∪ insert j B)) ∧
    ((∀ r ∈ Set.Icc (inst.prob j * inst.reward j) (subsetReward inst (fullSuffix n j.1)),
        ∃ A' ∈ C, forwardProfit inst A r < forwardProfit inst A' r) →
      ¬ IsOptimalSubset inst (A ∪ insert j B)) := by
  have hjB_sub : insert j B ⊆ fullSuffix n j.1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · exact mem_fullSuffix.mpr le_rfl
    · exact mem_fullSuffix.mpr (Nat.le_of_succ_le (mem_fullSuffix.mp (hB hxB)))
  have hlt_B : ∀ s ∈ B, j < s := fun s hs =>
    Fin.mk_lt_mk.mpr (by have := mem_fullSuffix.mp (hB hs); omega)
  have hr_mem : subsetReward inst (insert j B) ∈
      Set.Icc (inst.prob j * inst.reward j) (subsetReward inst (fullSuffix n j.1)) := by
    constructor
    · rw [subsetReward_insert_lt inst hlt_B]
      have hnn := mul_nonneg (inst.prob_nonneg j) (subsetReward_nonneg inst B)
      linarith
    · exact subsetReward_mono inst hz hjB_sub
  constructor
  · intro hdom
    obtain ⟨A', hA'C, hle⟩ := hdom _ hr_mem
    refine ⟨A', hA'C, ?_⟩
    rw [subsetNetProfit_union_forward inst hA hjB_sub,
      subsetNetProfit_union_forward inst (hC A' hA'C) hjB_sub]
    linarith
  · intro hstr hopt
    obtain ⟨A', hA'C, hlt⟩ := hstr _ hr_mem
    have hle := (isOptimalSubset_iff inst _).mp hopt (A' ∪ insert j B)
    rw [subsetNetProfit_union_forward inst hA hjB_sub,
      subsetNetProfit_union_forward inst (hC A' hA'C) hjB_sub] at hle
    linarith

/-- **Backward Speed-Up Soundness (`main.tex:697`)**: if a suffix `B ⊆ J_{> j}` is dominated by a
candidate family `C` of suffixes (`⊆ J_{> j}`) for every `p ∈ [ρ(J_{≤ j}), π_j]` (equivalently,
`B` is only optimal for `p > π_j`), then adding job `j` to `B` never improves upon `C`: for every
prefix `A ⊆ J_{< j}`, there exists `B' ∈ C` with
`z(insert j A ∪ B) ≤ z(insert j A ∪ B')` (and strictly if strict dominance holds). -/
theorem backward_speedup_sound {n : ℕ} (inst : UJSSPInstance n) (j : Fin n)
    {C : Finset (Finset (Fin n))} (hC : ∀ B' ∈ C, B' ⊆ fullSuffix n (j.1 + 1))
    {A B : Finset (Fin n)} (hA : A ⊆ fullPrefix n j.1) (hB : B ⊆ fullSuffix n (j.1 + 1)) :
    ((∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n (j.1 + 1))) (inst.prob j),
        ∃ B' ∈ C, backwardProfit inst B p ≤ backwardProfit inst B' p) →
      ∃ B' ∈ C, subsetNetProfit inst (insert j A ∪ B) ≤
        subsetNetProfit inst (insert j A ∪ B')) ∧
    ((∀ p ∈ Set.Icc (subsetProd inst (fullPrefix n (j.1 + 1))) (inst.prob j),
        ∃ B' ∈ C, backwardProfit inst B p < backwardProfit inst B' p) →
      ¬ IsOptimalSubset inst (insert j A ∪ B)) := by
  have hjA_sub : insert j A ⊆ fullPrefix n (j.1 + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact mem_fullPrefix.mpr (Nat.lt_succ_self _)
    · exact mem_fullPrefix.mpr (Nat.lt_succ_of_lt (mem_fullPrefix.mp (hA hxA)))
  have hj_notA : j ∉ A := fun h => (mem_fullPrefix.mp (hA h)).ne rfl
  have hp_mem : subsetProd inst (insert j A) ∈
      Set.Icc (subsetProd inst (fullPrefix n (j.1 + 1))) (inst.prob j) := by
    constructor
    · exact subsetProd_anti inst hjA_sub
    · rw [subsetProd_insert inst hj_notA]
      exact mul_le_of_le_one_right (inst.prob_nonneg j) (subsetProd_le_one inst A)
  constructor
  · intro hdom
    obtain ⟨B', hB'C, hle⟩ := hdom _ hp_mem
    refine ⟨B', hB'C, ?_⟩
    rw [subsetNetProfit_union_backward inst hjA_sub hB,
      subsetNetProfit_union_backward inst hjA_sub (hC B' hB'C)]
    linarith
  · intro hstr hopt
    obtain ⟨B', hB'C, hlt⟩ := hstr _ hp_mem
    have hle := (isOptimalSubset_iff inst _).mp hopt (insert j A ∪ B')
    rw [subsetNetProfit_union_backward inst hjA_sub hB,
      subsetNetProfit_union_backward inst hjA_sub (hC B' hB'C)] at hle
    linarith

end Speedups

/-! ## Section 8.2: Stepwise Equivalence on PPP-Derived Instances (`main.tex:865-874`) -/

section PPPStepwise

/-- Unified stepwise profit function for PPP-derived UJSSP instances (`main.tex:867-868`):
`-ln(∏_{i ∈ S} a_i) - (√W / ∏_{i ∈ S} a_i) · x`. -/
noncomputable def pppStepwiseProfit (a : List ℕ) (S : Finset (Fin a.length)) (x : ℝ) : ℝ :=
  -Real.log ((∏ i ∈ S, a[i] : ℕ) : ℝ) -
    Real.sqrt (a.prod : ℝ) / ((∏ i ∈ S, a[i] : ℕ) : ℝ) * x

private theorem ppp_prod_pos (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (S : Finset (Fin a.length)) : (0 : ℝ) < ((∏ i ∈ S, a[i] : ℕ) : ℝ) := by
  have h1 : 0 < ∏ i ∈ S, a[i] := Finset.prod_pos fun i _ => by have := ha i; omega
  exact Nat.cast_pos.mpr h1

private theorem ppp_sqrt_prod_pos (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i]) :
    0 < Real.sqrt (a.prod : ℝ) := by
  have h1 : 0 < a.prod := List.prod_pos fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hge : 2 ≤ a[i] := ha ⟨i, hi⟩
    omega
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1)

/-- **Forward PPP stepwise formula (`main.tex:865-869`)**: on `pppToRealUJSSP a ha`, under the
change of variable `x = 1 - r / √W`, `F(S, r) = √W + pppStepwiseProfit a S x`. The shift `√W` is
independent of `S`. -/
theorem ppp_forward_eq_stepwiseProfit (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (S : Finset (Fin a.length)) (r : ℝ) :
    forwardProfit (pppToRealUJSSP a ha) S r =
      Real.sqrt (a.prod : ℝ) +
        pppStepwiseProfit a S (1 - r / Real.sqrt (a.prod : ℝ)) := by
  have hsq : Real.sqrt (a.prod : ℝ) ≠ 0 := (ppp_sqrt_prod_pos a ha).ne'
  have hP : ((∏ i ∈ S, a[i] : ℕ) : ℝ) ≠ 0 := (ppp_prod_pos a ha S).ne'
  have hprod : subsetProd (pppToRealUJSSP a ha) S = (((∏ i ∈ S, a[i] : ℕ) : ℝ))⁻¹ := by
    rw [subsetProd_eq_prod]
    simp only [pppToRealUJSSP_prob, Finset.prod_inv_distrib, Nat.cast_prod]
  rw [forwardProfit_eq, pppToRealUJSSP_subsetNetProfit, hprod, pppStepwiseProfit]
  field_simp [hsq, hP]
  ring

/-- **Backward PPP stepwise formula (`main.tex:865-869`)**: on `pppToRealUJSSP a ha`,
`B(S, p) = √W · p + pppStepwiseProfit a S p`. The shift `√W · p` is independent of `S`, so
comparing backward profit functions at `p` is identical to comparing forward profit functions at
`x = p`. -/
theorem ppp_backward_eq_stepwiseProfit (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (S : Finset (Fin a.length)) (p : ℝ) :
    backwardProfit (pppToRealUJSSP a ha) S p =
      Real.sqrt (a.prod : ℝ) * p + pppStepwiseProfit a S p := by
  have hP : ((∏ i ∈ S, a[i] : ℕ) : ℝ) ≠ 0 := (ppp_prod_pos a ha S).ne'
  have hcost : subsetCost (pppToRealUJSSP a ha) S = Real.log ((∏ i ∈ S, a[i] : ℕ) : ℝ) := by
    rw [subsetCost_eq_sum]
    simp only [pppToRealUJSSP_cost]
    rw [Nat.cast_prod, Real.log_prod fun j _ => by
      have := ha j; exact (Nat.cast_pos.mpr (by omega)).ne']
  have hprod_inv : ∏ j ∈ S, (a[j] : ℝ)⁻¹ = (((∏ j ∈ S, a[j] : ℕ) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, Nat.cast_prod]
  rw [backwardProfit_eq, pppToRealUJSSP_subsetReward, hprod_inv, hcost, pppStepwiseProfit]
  field_simp [hP]
  ring

/-- **PPP forward parameter range (`main.tex:870-873`)**: as `r` ranges over `[0, R(J_{≥ k})]`,
the transformed variable `x = 1 - r / √W` ranges over `[1 / ∏_{i ≥ k} a_i, 1]`. -/
theorem ppp_forward_param_mem_Icc (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (k : ℕ) (r : ℝ) :
    r ∈ Set.Icc 0 (subsetReward (pppToRealUJSSP a ha) (fullSuffix a.length k)) ↔
      1 - r / Real.sqrt (a.prod : ℝ) ∈
        Set.Icc ((1 : ℝ) / ((∏ i ∈ fullSuffix a.length k, a[i] : ℕ) : ℝ)) 1 := by
  have hsq : 0 < Real.sqrt (a.prod : ℝ) := ppp_sqrt_prod_pos a ha
  have hP : (0 : ℝ) < ((∏ i ∈ fullSuffix a.length k, a[i] : ℕ) : ℝ) :=
    ppp_prod_pos a ha _
  rw [pppToRealUJSSP_subsetReward, Finset.prod_inv_distrib, ← Nat.cast_prod]
  simp only [Set.mem_Icc]
  have hdiv : ∀ y : ℝ,
      r ≤ Real.sqrt (a.prod : ℝ) * (1 - y) ↔ y ≤ 1 - r / Real.sqrt (a.prod : ℝ) := by
    intro y
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hsq]
    constructor <;> intro h <;> nlinarith
  have hzero : 0 ≤ r ↔ 1 - r / Real.sqrt (a.prod : ℝ) ≤ 1 := by
    rw [sub_le_self_iff, div_nonneg_iff]
    constructor
    · intro hr; exact Or.inl ⟨hr, hsq.le⟩
    · rintro (⟨hr, _⟩ | ⟨_, hle⟩)
      · exact hr
      · linarith
  rw [one_div, hdiv, hzero, and_comm]

private theorem list_ofFn_prod {n : ℕ} (g : Fin n → ℕ) :
    (List.ofFn g).prod = ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

/-- **Order invariance on PPP-derived UJSSP instances (`main.tex:865`)**: because all `Z`-ratios
of `pppToRealUJSSP a ha` are equal to `√W`, permuting the list `a` by any bijection `σ` preserves
the net profit of every subset `S`. -/
theorem pppToRealUJSSP_order_invariant (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (σ : Equiv.Perm (Fin a.length)) :
    let a' : List ℕ := List.ofFn fun i : Fin a.length => a[σ i]
    have ha' : ∀ i : Fin a'.length, 2 ≤ a'[i] := fun i => by
      have hi : i.1 < a.length := by simpa [a'] using i.2
      simpa [a'] using ha (σ ⟨i.1, hi⟩)
    ∀ S : Finset (Fin a'.length),
      subsetNetProfit (pppToRealUJSSP a' ha') S =
        subsetNetProfit (pppToRealUJSSP a ha)
          (S.image fun i => σ ⟨i.1, by simpa [a'] using i.2⟩) := by
  intro a' ha' S
  have hlen : a'.length = a.length := by simp [a']
  have hprod_all : a'.prod = a.prod := by
    have h1 : a'.prod = ∏ i : Fin a.length, a[σ i] := list_ofFn_prod fun i => a[σ i]
    have h2 : a.prod = ∏ i : Fin a.length, a[i] := by
      have hof : a = List.ofFn fun i : Fin a.length => a[i] := (List.ofFn_getElem (xs := a)).symm
      conv_lhs => rw [hof]
      exact list_ofFn_prod fun i : Fin a.length => a[i]
    rw [h1, h2]
    exact Equiv.prod_comp σ fun i : Fin a.length => a[i]
  let f : Fin a'.length → Fin a.length := fun i => σ ⟨i.1, hlen ▸ i.2⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have h1 : (⟨i.1, hlen ▸ i.2⟩ : Fin a.length) = ⟨j.1, hlen ▸ j.2⟩ := σ.injective hij
    exact Fin.ext (congrArg (fun k : Fin a.length => k.val) h1)
  have hprod_S : ∏ i ∈ S, a'[i] = ∏ j ∈ S.image f, a[j] := by
    rw [Finset.prod_image (fun x _ y _ h => hfinj h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [a', f]
  rw [pppToRealUJSSP_subsetNetProfit, pppToRealUJSSP_subsetNetProfit, hprod_all]
  have hS_eq : ∏ j ∈ S, a'[j] = ∏ j ∈ S.image (fun i => σ ⟨i.1, by simpa [a'] using i.2⟩), a[j] :=
    hprod_S
  rw [hS_eq]

end PPPStepwise

end

end Papers.arxiv_2511_17105
