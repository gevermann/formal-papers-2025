module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Probability.Product
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Advantage from Sampling Shallow Circuits

This module defines the mathematical objects for the formalization of
*Quantum Advantage from Sampling Shallow Circuits: Beyond Hardness of Marginals*
(`arXiv:2510.07808`):

## Main definitions

* `tow`: base-2 power tower (`tow 0 = 1`, `tow (k + 1) = 2 ^ tow k`).
* `hammingWeight`, `parityBool`, `innerWeight`: Hamming weight, parity, and inner product weight.
* `bernoulliPMF`, `biasedProductDist`, `uniformParityPMF`: biased product distributions `𝒰_p^ι`
  and uniform fixed-parity bitstring distributions.
* `ParityHalvingRel` (`def:PHP`) and `RelaxedParityHalvingRel` (`def:RPHP`).
* `dHost` (`def:dhost`), `dHard` (`def:dhard`), `dHardStar`, and the complex potential `potentialH`.
* `IsLocal`, `depInputs`, `IsLocalDist`, `IsUnbiasedLocalDist`: `d`-local functions and
  distributions over binary product inputs.
* `BipartiteDepGraph`: `d`-left-bounded bipartite dependency graphs, closed left neighborhoods,
  connectedness, and right-vertex deletion.
* `NC0Family` (`def:nc0`): constant-depth bounded-fan-in Boolean circuit families.
* `QuantumLayer`, `LayeredQuantumCircuit`, `paperGateSet`, `IsFourierHierarchy2`,
  `IsGridLocal2D`: layered shallow quantum circuits over `{H, CS, CNOT, Tof}` on
  `Cslib.Quantum.Circuit`, with 2D-grid geometric locality.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped NNReal ENNReal BigOperators Cslib.Probability.PMF

/-! ### Power Tower -/

/-- Base-2 power tower of height `k`: `tow 0 = 1`, `tow (k + 1) = 2 ^ tow k`. -/
@[expose] def tow : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tow k

@[simp] theorem tow_zero : tow 0 = 1 := rfl

@[simp] theorem tow_succ (k : ℕ) : tow (k + 1) = 2 ^ tow k := rfl

/-- Every tower value is positive. -/
theorem tow_pos (k : ℕ) : 0 < tow k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k _ => exact Nat.pow_pos (by norm_num)

/-- Every tower value is strictly smaller than the next. -/
theorem tow_lt_tow_succ (k : ℕ) : tow k < tow (k + 1) := by
  rw [tow_succ]
  exact Nat.lt_two_pow_self

/-- `tow` is strictly monotone. -/
theorem tow_strictMono : StrictMono tow :=
  strictMono_nat_of_lt_succ tow_lt_tow_succ

/-- `tow` is monotone. -/
theorem tow_mono : Monotone tow :=
  tow_strictMono.monotone

/-- `k < tow k` for every `k : ℕ`. -/
theorem lt_tow (k : ℕ) : k < tow k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : k + 1 ≤ tow k := ih
    exact lt_of_le_of_lt h1 (tow_lt_tow_succ k)

/-- `2 ^ k ≤ tow k` for every `k : ℕ`. -/
theorem two_pow_le_tow (k : ℕ) : 2 ^ k ≤ tow k := by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [tow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (lt_tow k)

/-! ### Bitstrings, Hamming Weight, and Parity -/

/-- Hamming weight of a Boolean string indexed by a finite type `ι`. -/
def hammingWeight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Hamming weight equals the sum of `{0, 1}` indicators. -/
theorem hammingWeight_eq_sum {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingWeight x = ∑ i : ι, if x i then 1 else 0 := by
  simp [hammingWeight]

/-- Hamming weight of the all-false string is `0`. -/
@[simp] theorem hammingWeight_const_false {ι : Type*} [Fintype ι] :
    hammingWeight (fun _ : ι ↦ false) = 0 := by
  simp [hammingWeight]

/-- Hamming weight is invariant under reindexing by an equivalence. -/
theorem hammingWeight_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : κ → Bool) :
    hammingWeight (x ∘ e) = hammingWeight x := by
  simp only [hammingWeight_eq_sum, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Hamming weight of a pointwise negated bitstring. -/
theorem hammingWeight_not {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingWeight (fun i ↦ !x i) + hammingWeight x = Fintype.card ι := by
  simp only [hammingWeight_eq_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ i : ι, (if !x i then (1 : ℕ) else 0) + (if x i then 1 else 0) = 1 := by
    intro i; cases x i <;> rfl
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
  simp

/-- Hamming weight is at most the cardinality of the index type. -/
theorem hammingWeight_le_card {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingWeight x ≤ Fintype.card ι := by
  simpa [hammingWeight] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i ↦ x i = true)

/-- Inner product weight `⟨x, z⟩ = ∑_i x_i z_i` in `ℕ`. -/
def innerWeight {ι : Type*} [Fintype ι] (x z : ι → Bool) : ℕ :=
  hammingWeight fun i ↦ x i && z i

theorem innerWeight_eq_sum {ι : Type*} [Fintype ι] (x z : ι → Bool) :
    innerWeight x z = ∑ i : ι, if x i && z i then 1 else 0 :=
  hammingWeight_eq_sum _

theorem innerWeight_comm {ι : Type*} [Fintype ι] (x z : ι → Bool) :
    innerWeight x z = innerWeight z x := by
  simp only [innerWeight_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Bool.and_comm]

/-- `⟨x, ¬z⟩ + ⟨x, z⟩ = |x|`. -/
theorem innerWeight_not_right {ι : Type*} [Fintype ι] (x z : ι → Bool) :
    innerWeight x (fun i ↦ !z i) + innerWeight x z = hammingWeight x := by
  simp only [innerWeight, hammingWeight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases z i <;> rfl

/-- Parity of a Boolean string as a `Bool` (`true` iff odd Hamming weight). -/
def parityBool {ι : Type*} [Fintype ι] (x : ι → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)

theorem parityBool_eq_true_iff {ι : Type*} [Fintype ι] (x : ι → Bool) :
    parityBool x = true ↔ hammingWeight x % 2 = 1 := by
  simp [parityBool]

theorem parityBool_eq_false_iff {ι : Type*} [Fintype ι] (x : ι → Bool) :
    parityBool x = false ↔ hammingWeight x % 2 = 0 := by
  simp only [parityBool, decide_eq_false_iff_not]
  omega

/-- Flipping one coordinate flips `parityBool`. -/
theorem parityBool_update_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) (i : ι) :
    parityBool (Function.update x i (!x i)) = !parityBool x := by
  have hwt : hammingWeight (Function.update x i (!x i)) + (if x i then 1 else 0) =
      hammingWeight x + (if !x i then 1 else 0) := by
    simp only [hammingWeight_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if Function.update x i (!x i) j then (1 : ℕ) else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j then 1 else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest]
    omega
  cases hxi : x i <;> simp only [hxi, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at hwt <;>
    simp only [parityBool] <;>
    by_cases hpar : hammingWeight x % 2 = 1 <;>
    simp [hpar] <;> omega

/-- Parity is additive under bitwise XOR. -/
theorem parityBool_xor {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    parityBool (fun i ↦ x i ^^ y i) = (parityBool x ^^ parityBool y) := by
  have hmod : (hammingWeight (fun i ↦ x i ^^ y i) + 2 * innerWeight x y) =
      hammingWeight x + hammingWeight y := by
    simp only [innerWeight, hammingWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> rfl
  simp only [parityBool]
  have h1 : hammingWeight (fun i ↦ x i ^^ y i) % 2 =
      (hammingWeight x + hammingWeight y) % 2 := by omega
  by_cases hx : hammingWeight x % 2 = 1 <;> by_cases hy : hammingWeight y % 2 = 1 <;>
    simp [h1, hx, hy] <;> omega

/-- Parity is invariant under equivalence reindexing. -/
theorem parityBool_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : κ → Bool) :
    parityBool (x ∘ e) = parityBool x := by
  simp [parityBool, hammingWeight_comp_equiv]

/-- The set of bitstrings of a fixed parity `b`. -/
def uniformParityFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (b : Bool) : Finset (ι → Bool) :=
  Finset.univ.filter fun y ↦ parityBool y = b

theorem mem_uniformParityFinset_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Bool} {y : ι → Bool} :
    y ∈ uniformParityFinset ι b ↔ parityBool y = b := by
  simp [uniformParityFinset]

/-- On a nonempty finite index type, every parity slice is nonempty. -/
theorem uniformParityFinset_nonempty (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Bool) : (uniformParityFinset ι b).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  cases b with
  | false =>
    refine ⟨fun _ ↦ false, ?_⟩
    simp [uniformParityFinset, parityBool]
  | true =>
    refine ⟨Function.update (fun _ ↦ false) i₀ true, ?_⟩
    have h := parityBool_update_not (fun _ : ι ↦ false) i₀
    simpa [uniformParityFinset, parityBool] using h

/-- The flip involution on a distinguished coordinate swaps the two parity slices. -/
theorem card_uniformParityFinset (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Bool) : (uniformParityFinset ι b).card = 2 ^ (Fintype.card ι - 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hswap : (uniformParityFinset ι false).card = (uniformParityFinset ι true).card := by
    refine Finset.card_bij (fun y _ ↦ Function.update y i₀ (!y i₀)) ?_ ?_ ?_
    · intro y hy
      rw [mem_uniformParityFinset_iff] at hy ⊢
      rw [parityBool_update_not, hy]
      rfl
    · intro y₁ _ y₂ _ h
      have h' := congrArg (fun z ↦ Function.update z i₀ (!z i₀)) h
      simpa [Function.update_idem] using h'
    · intro z hz
      refine ⟨Function.update z i₀ (!z i₀), ?_, by simp [Function.update_idem]⟩
      rw [mem_uniformParityFinset_iff] at hz ⊢
      rw [parityBool_update_not, hz]
      rfl
  have hsum : (uniformParityFinset ι false).card + (uniformParityFinset ι true).card =
      2 ^ Fintype.card ι := by
    have hdisj : Disjoint (uniformParityFinset ι false) (uniformParityFinset ι true) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      rw [mem_uniformParityFinset_iff] at h1 h2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    have hunion : uniformParityFinset ι false ∪ uniformParityFinset ι true = Finset.univ := by
      ext y
      simp only [Finset.mem_union, mem_uniformParityFinset_iff, Finset.mem_univ, iff_true]
      cases parityBool y <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  cases b <;> omega

/-! ### Biased Product and Parity Distributions -/

/-- Bernoulli distribution `𝒰_p` on `Bool` with `Pr[true] = p` and `Pr[false] = 1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hp))

@[simp] theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by
  rfl

@[simp] theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = 1 - (p : ℝ≥0∞) := by
  rfl

/-- The `p`-biased product distribution `𝒰_p^ι` over `ι → Bool`. -/
noncomputable def biasedProductDist (ι : Type*) [Fintype ι] (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (ι → Bool) :=
  pi fun _ : ι ↦ bernoulliPMF p hp

theorem biasedProductDist_eq_pi (ι : Type*) [Fintype ι] (p : ℝ≥0) (hp : p ≤ 1) :
    biasedProductDist ι p hp = pi fun _ : ι ↦ bernoulliPMF p hp := by
  rfl

/-- `1 / 4 ≤ 1` in `ℝ≥0`. -/
private theorem quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  norm_num

/-- The `(1/4)`-biased Bernoulli distribution `𝒰_{1/4}`. -/
noncomputable def quarterBernoulli : PMF Bool :=
  bernoulliPMF (1 / 4 : ℝ≥0) quarter_le_one

@[simp] theorem quarterBernoulli_true :
    quarterBernoulli true = (1 / 4 : ℝ≥0∞) := by
  rw [quarterBernoulli, bernoulliPMF_true, ENNReal.coe_div (by norm_num),
    ENNReal.coe_one, ENNReal.coe_ofNat]

@[simp] theorem quarterBernoulli_false :
    quarterBernoulli false = (3 / 4 : ℝ≥0∞) := by
  have hnn : (1 : ℝ≥0) - (1 / 4 : ℝ≥0) = (3 / 4 : ℝ≥0) := by
    ext; rw [NNReal.coe_sub quarter_le_one]; norm_num
  rw [quarterBernoulli, bernoulliPMF_false, ← ENNReal.coe_one, ← ENNReal.coe_sub, hnn,
    ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]

/-- The `(1/4)`-biased product distribution `𝒰_{1/4}^ι`. -/
noncomputable def quarterProductDist (ι : Type*) [Fintype ι] : PMF (ι → Bool) :=
  biasedProductDist ι (1 / 4 : ℝ≥0) quarter_le_one

theorem quarterProductDist_eq_pi (ι : Type*) [Fintype ι] :
    quarterProductDist ι = pi fun _ : ι ↦ quarterBernoulli := by
  rfl

/-- Point mass of `quarterProductDist` in terms of Hamming weight. -/
theorem quarterProductDist_apply {ι : Type*} [Fintype ι] (x : ι → Bool) :
    quarterProductDist ι x =
      ((1 / 4 : ℝ≥0∞) ^ hammingWeight x) *
        ((3 / 4 : ℝ≥0∞) ^ (Fintype.card ι - hammingWeight x)) := by
  have h14 : (((1 / 4 : ℝ≥0) : ℝ≥0∞)) = (1 / 4 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have h34 : (1 : ℝ≥0∞) - (((1 / 4 : ℝ≥0) : ℝ≥0∞)) = (3 / 4 : ℝ≥0∞) := by
    have hnn : (1 : ℝ≥0) - (1 / 4 : ℝ≥0) = (3 / 4 : ℝ≥0) := by
      ext
      rw [NNReal.coe_sub quarter_le_one]
      norm_num
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn,
      ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have hcard : (Finset.univ.filter fun i : ι ↦ ¬(x i = true)).card =
      Fintype.card ι - hammingWeight x := by
    have hnot : (Finset.univ.filter fun i : ι ↦ ¬(x i = true)) =
        (Finset.univ.filter fun i : ι ↦ (!x i) = true) := by
      ext i; cases x i <;> simp
    rw [hnot]
    have hsum := hammingWeight_not x
    change hammingWeight (fun i ↦ !x i) = Fintype.card ι - hammingWeight x
    omega
  rw [quarterProductDist, biasedProductDist, pi_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ x i = true)]
  congr 1
  · calc ∏ i ∈ Finset.univ.filter (fun i : ι ↦ x i = true),
          bernoulliPMF (1 / 4 : ℝ≥0) quarter_le_one (x i)
        = ∏ _i ∈ Finset.univ.filter (fun i : ι ↦ x i = true), (1 / 4 : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hxi : x i = true := (Finset.mem_filter.mp hi).2
          rw [hxi, bernoulliPMF_true, h14]
      _ = (1 / 4 : ℝ≥0∞) ^ hammingWeight x := by
          rw [Finset.prod_const, hammingWeight]
  · calc ∏ i ∈ Finset.univ.filter (fun i : ι ↦ ¬(x i = true)),
          bernoulliPMF (1 / 4 : ℝ≥0) quarter_le_one (x i)
        = ∏ _i ∈ Finset.univ.filter (fun i : ι ↦ ¬(x i = true)), (3 / 4 : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hxi : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
          rw [hxi, bernoulliPMF_false, h34]
      _ = (3 / 4 : ℝ≥0∞) ^ (Fintype.card ι - hammingWeight x) := by
          rw [Finset.prod_const, hcard]

/-- Uniform distribution over `ι → Bool` with fixed parity `b`. -/
noncomputable def uniformParityPMF (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Bool) : PMF (ι → Bool) :=
  uniformOfFinset (uniformParityFinset ι b) (uniformParityFinset_nonempty ι b)

/-- Point mass of `uniformParityPMF`. -/
theorem uniformParityPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Bool) (y : ι → Bool) :
    uniformParityPMF ι b y =
      if parityBool y = b then ((2 ^ (Fintype.card ι - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformParityPMF, uniformOfFinset_apply, mem_uniformParityFinset_iff,
    card_uniformParityFinset]

/-- Bitwise XOR with a fixed string `w` shifts the parity of `uniformParityPMF` by
`parityBool w`. -/
theorem uniformParityPMF_map_xor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Bool) (w : ι → Bool) :
    (uniformParityPMF ι b).map (fun z i ↦ z i ^^ w i) =
      uniformParityPMF ι (b ^^ parityBool w) := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (fun i ↦ y i ^^ w i)]
  · have heq : (fun i ↦ (y i ^^ w i) ^^ w i) = y :=
      funext fun i ↦ by cases y i <;> cases w i <;> rfl
    simp only [heq, ↓reduceIte, uniformParityPMF_apply, parityBool_xor]
    have hiff : (parityBool y ^^ parityBool w) = b ↔ parityBool y = (b ^^ parityBool w) := by
      cases parityBool y <;> cases parityBool w <;> cases b <;> decide
    rw [if_congr hiff rfl rfl]
  · intro z hz
    rw [ite_eq_right]
    intro h
    apply hz
    funext i
    have hi := congrFun h i
    cases z i <;> cases w i <;> cases y i <;> simp_all

/-! ### Relational Problems and Target Distributions -/

/-- Parity Halving Problem (`def:PHP`): given even-weight `x ∈ {0, 1}^n`, output `y ∈ {0, 1}^n`
with `|y| ≡ |x| / 2 (mod 2)`. -/
def ParityHalvingRel (n : ℕ) (x y : Fin n → Bool) : Prop :=
  Even (hammingWeight x) ∧ hammingWeight y % 2 = (hammingWeight x / 2) % 2

theorem parityHalvingRel_iff {n : ℕ} {x y : Fin n → Bool} :
    ParityHalvingRel n x y ↔
      Even (hammingWeight x) ∧ hammingWeight y % 2 = (hammingWeight x / 2) % 2 :=
  Iff.rfl

/-- For an undirected graph `G`, the edge-XOR vector `w(z)_e = z_u ⊕ z_v` for `e = {u, v}`. -/
@[expose] def edgeXor {V : Type*} (G : SimpleGraph V) (z : V → Bool) (e : G.edgeSet) : Bool :=
  Sym2.lift ⟨fun u v ↦ z u ^^ z v, fun u v ↦ Bool.xor_comm (z u) (z v)⟩ (e : Sym2 V)

@[simp] theorem edgeXor_mk {V : Type*} (G : SimpleGraph V) (z : V → Bool)
    {u v : V} (h : G.Adj u v) :
    edgeXor G z ⟨s(u, v), h⟩ = (z u ^^ z v) := rfl

/-- Bitwise complement preserves `edgeXor`. -/
theorem edgeXor_not {V : Type*} (G : SimpleGraph V) (z : V → Bool) :
    edgeXor G (fun v ↦ !z v) = edgeXor G z := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (!z u ^^ !z v) = (z u ^^ z v)
    cases z u <;> cases z v <;> rfl

/-- Relaxed Parity Halving Problem (`def:RPHP`) over an undirected graph `G = (V, E)`. -/
def RelaxedParityHalvingRel {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : V → Bool) (w : G.edgeSet → Bool) : Prop :=
  Even (hammingWeight x) ∧
    ∃ z : V → Bool,
      edgeXor G z = w ∧
      hammingWeight y % 2 = (innerWeight z x + hammingWeight x / 2) % 2

theorem relaxedParityHalvingRel_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V → Bool} {w : G.edgeSet → Bool} :
    RelaxedParityHalvingRel G x y w ↔
      Even (hammingWeight x) ∧
        ∃ z : V → Bool,
          edgeXor G z = w ∧
          hammingWeight y % 2 = (innerWeight z x + hammingWeight x / 2) % 2 :=
  Iff.rfl

/-- The target distribution `𝒟_host(𝒯)` (`def:dhost`) on
`(V → Bool) × (V → Bool) × (T.edgeSet → Bool)` for a finite nonempty graph (tree) `T`. -/
noncomputable def dHost {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) :
    PMF ((V → Bool) × (V → Bool) × (T.edgeSet → Bool)) :=
  (quarterProductDist V).bind fun x ↦
    (uniformOfFintype (V → Bool)).bind fun z ↦
      let yDist : PMF (V → Bool) :=
        if Odd (hammingWeight x) then
          uniformOfFintype (V → Bool)
        else
          uniformParityPMF V (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))
      yDist.map fun y ↦ (x, y, edgeXor T z)

theorem dHost_eq_bind {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : SimpleGraph V) :
    dHost T =
      (quarterProductDist V).bind fun x ↦
        (uniformOfFintype (V → Bool)).bind fun z ↦
          (if Odd (hammingWeight x) then uniformOfFintype (V → Bool)
           else uniformParityPMF V
             (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))).map
            fun y ↦ (x, y, edgeXor T z) := by
  rfl

/-- The host-free hard distribution `𝒟_hard(n, m)` (`def:dhard`) for `m ≥ 1`. -/
noncomputable def dHard (n m : ℕ) (hm : 0 < m) :
    PMF ((Fin n → Bool) × (Fin m → Bool)) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (quarterProductDist (Fin n)).bind fun x ↦
    let yDist : PMF (Fin m → Bool) :=
      if Odd (hammingWeight x) then
        uniformOfFintype (Fin m → Bool)
      else
        uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))
    yDist.map fun y ↦ (x, y)

theorem dHard_eq_bind (n m : ℕ) (hm : 0 < m) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    dHard n m hm =
      (quarterProductDist (Fin n)).bind fun x ↦
        (if Odd (hammingWeight x) then uniformOfFintype (Fin m → Bool)
         else uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
          fun y ↦ (x, y) := by
  rfl

/-- The unbiased variant `𝒟_hard*(n, m)` (`prop:nc0_upper2`) where `x ~ 𝒰_{1/2}^n`. -/
noncomputable def dHardStar (n m : ℕ) (hm : 0 < m) :
    PMF ((Fin n → Bool) × (Fin m → Bool)) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (uniformOfFintype (Fin n → Bool)).bind fun x ↦
    let yDist : PMF (Fin m → Bool) :=
      if Odd (hammingWeight x) then
        uniformOfFintype (Fin m → Bool)
      else
        uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))
    yDist.map fun y ↦ (x, y)

theorem dHardStar_eq_bind (n m : ℕ) (hm : 0 < m) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    dHardStar n m hm =
      (uniformOfFintype (Fin n → Bool)).bind fun x ↦
        (if Odd (hammingWeight x) then uniformOfFintype (Fin m → Bool)
         else uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
          fun y ↦ (x, y) := by
  rfl

/-- The first marginal of `dHard n m hm` is the `(1/4)`-biased product distribution `𝒰_{1/4}^n`. -/
theorem dHard_map_fst (n m : ℕ) (hm : 0 < m) :
    (dHard n m hm).map Prod.fst = quarterProductDist (Fin n) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [dHard, PMF.map_bind]
  have hconst (x : Fin n → Bool) :
      ((if Odd (hammingWeight x) then uniformOfFintype (Fin m → Bool)
        else uniformParityPMF (Fin m) (decide ((hammingWeight x / 2) % 2 = 1))).map
          (fun y ↦ (x, y))).map Prod.fst = PMF.pure x := by
    rw [PMF.map_comp]
    exact PMF.map_const _ x
  simp only [hconst, PMF.bind_pure]

/-- Complex-valued potential function `h(x, y) = i^{|x|} (-1)^{|y|}`. -/
def potentialH {n m : ℕ} (xy : (Fin n → Bool) × (Fin m → Bool)) : ℂ :=
  Complex.I ^ hammingWeight xy.1 * (-1 : ℂ) ^ hammingWeight xy.2

theorem potentialH_eq {n m : ℕ} (xy : (Fin n → Bool) × (Fin m → Bool)) :
    potentialH xy = Complex.I ^ hammingWeight xy.1 * (-1 : ℂ) ^ hammingWeight xy.2 := by
  rfl

/-- The complex norm of `potentialH` is identically `1`. -/
theorem norm_potentialH {n m : ℕ} (xy : (Fin n → Bool) × (Fin m → Bool)) :
    ‖potentialH xy‖ = 1 := by
  simp [potentialH]

/-- The real part of `potentialH` lies in `[-1, 1]`. -/
theorem re_potentialH_mem_Icc {n m : ℕ} (xy : (Fin n → Bool) × (Fin m → Bool)) :
    (potentialH xy).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hle : |(potentialH xy).re| ≤ 1 := by
    calc |(potentialH xy).re| ≤ ‖potentialH xy‖ := Complex.abs_re_le_norm _
      _ = 1 := norm_potentialH xy
  exact abs_le.mp hle

/-! ### Local Functions and Bipartite Dependency Graphs -/

/-- Output coordinate `o` of `f` depends only on the input coordinates in `S`. -/
def DependsOnCoord {ι κ : Type*} (f : (ι → Bool) → κ → Bool) (o : κ) (S : Finset ι) : Prop :=
  ∀ x y : ι → Bool, (∀ j ∈ S, x j = y j) → f x o = f y o

theorem dependsOnCoord_iff {ι κ : Type*} {f : (ι → Bool) → κ → Bool} {o : κ} {S : Finset ι} :
    DependsOnCoord f o S ↔ ∀ x y : ι → Bool, (∀ j ∈ S, x j = y j) → f x o = f y o :=
  Iff.rfl

/-- A function `f : (ι → Bool) → (κ → Bool)` is `d`-local if every output bit depends on at most
`d` input bits. -/
def IsLocal {ι κ : Type*} (d : ℕ) (f : (ι → Bool) → κ → Bool) : Prop :=
  ∀ o : κ, ∃ S : Finset ι, S.card ≤ d ∧ DependsOnCoord f o S

theorem isLocal_iff {ι κ : Type*} {d : ℕ} {f : (ι → Bool) → κ → Bool} :
    IsLocal d f ↔ ∀ o : κ, ∃ S : Finset ι, S.card ≤ d ∧ DependsOnCoord f o S :=
  Iff.rfl

/-- Monotonicity of `IsLocal` in the locality bound `d`. -/
theorem IsLocal.mono {ι κ : Type*} {d₁ d₂ : ℕ} {f : (ι → Bool) → κ → Bool}
    (hf : IsLocal d₁ f) (hd : d₁ ≤ d₂) : IsLocal d₂ f := fun o ↦
  let ⟨S, hS, hdep⟩ := hf o
  ⟨S, hS.trans hd, hdep⟩

/-- The set of essential input coordinates `I_f(o)` that output bit `o` genuinely depends on. -/
noncomputable def depInputs {ι κ : Type*} [Fintype ι]
    (f : (ι → Bool) → κ → Bool) (o : κ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ x y : ι → Bool, (∀ k, k ≠ j → x k = y k) ∧ f x o ≠ f y o

/-- Membership characterization for `depInputs`. -/
theorem mem_depInputs_iff {ι κ : Type*} [Fintype ι]
    (f : (ι → Bool) → κ → Bool) (o : κ) (j : ι) :
    j ∈ depInputs f o ↔ ∃ x y : ι → Bool, (∀ k, k ≠ j → x k = y k) ∧ f x o ≠ f y o := by
  classical
  simp [depInputs]

/-- Every support set for output `o` contains `depInputs f o`. -/
theorem depInputs_subset_of_dependsOnCoord {ι κ : Type*} [Fintype ι]
    {f : (ι → Bool) → κ → Bool} {o : κ} {S : Finset ι}
    (hS : DependsOnCoord f o S) : depInputs f o ⊆ S := by
  intro j hj
  rw [mem_depInputs_iff] at hj
  obtain ⟨x, y, hxy, hne⟩ := hj
  by_contra hnot
  exact hne (hS x y fun k hk ↦ hxy k fun hkj ↦ hnot (hkj ▸ hk))

/-- Every output coordinate depends only on its essential inputs `depInputs f o`. -/
theorem dependsOnCoord_depInputs {ι κ : Type*} [Fintype ι]
    (f : (ι → Bool) → κ → Bool) (o : κ) :
    DependsOnCoord f o (depInputs f o) := by
  classical
  intro x y hagree
  suffices ∀ (D : Finset ι) (u v : ι → Bool),
      (∀ k, u k ≠ v k → k ∈ D) → (∀ k ∈ depInputs f o, u k = v k) → f u o = f v o by
    exact this Finset.univ x y (fun _ _ ↦ Finset.mem_univ _) hagree
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro u v hD _
    have huv : u = v := funext fun k ↦ by
      by_contra hne
      exact Finset.notMem_empty k (hD k hne)
    rw [huv]
  | insert a s ha ih =>
    intro u v hD hdep
    by_cases hauv : u a = v a
    · exact ih u v (fun k hk ↦ by
        rcases Finset.mem_insert.mp (hD k hk) with rfl | hks
        · exact absurd hauv hk
        · exact hks) hdep
    · have ha_not : a ∉ depInputs f o := fun hmem ↦ hauv (hdep a hmem)
      let u' := Function.update u a (v a)
      have hstep : f u o = f u' o := by
        by_contra hne
        exact ha_not ((mem_depInputs_iff f o a).mpr ⟨u, u', fun k hk ↦ by
          simp [u', Function.update_of_ne hk], hne⟩)
      rw [hstep]
      refine ih u' v (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · rcases eq_or_ne k a with rfl | hka
        · simp [u'] at hk
        · simp only [u', Function.update_of_ne hka] at hk
          rcases Finset.mem_insert.mp (hD k hk) with rfl | hks
          · exact absurd rfl hka
          · exact hks
      · rcases eq_or_ne k a with rfl | hka
        · exact absurd hk ha_not
        · simp [u', Function.update_of_ne hka, hdep k hk]

/-- Characterization of `IsLocal` via essential input cardinality. -/
theorem isLocal_iff_card_depInputs {ι κ : Type*} [Fintype ι] {d : ℕ}
    {f : (ι → Bool) → κ → Bool} :
    IsLocal d f ↔ ∀ o : κ, (depInputs f o).card ≤ d := by
  constructor
  · intro hf o
    obtain ⟨S, hS, hdep⟩ := hf o
    exact (Finset.card_le_card (depInputs_subset_of_dependsOnCoord hdep)).trans hS
  · intro h o
    exact ⟨depInputs f o, h o, dependsOnCoord_depInputs f o⟩

/-- Restrict a function `f` by fixing input coordinates in `S` to `ρ`. -/
def restrictFun {ι κ : Type*} [DecidableEq ι] (f : (ι → Bool) → κ → Bool)
    (S : Finset ι) (ρ : S → Bool) (z : {j : ι // j ∉ S} → Bool) : κ → Bool :=
  f fun j ↦ if h : j ∈ S then ρ ⟨j, h⟩ else z ⟨j, h⟩

theorem restrictFun_apply {ι κ : Type*} [DecidableEq ι] (f : (ι → Bool) → κ → Bool)
    (S : Finset ι) (ρ : S → Bool) (z : {j : ι // j ∉ S} → Bool) (o : κ) :
    restrictFun f S ρ z o = f (fun j ↦ if h : j ∈ S then ρ ⟨j, h⟩ else z ⟨j, h⟩) o := by
  rfl

/-- Fixing input bits in `S` only shrinks each output's essential input set to `I(o) \ S`. -/
theorem depInputs_restrictFun_subset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → κ → Bool) (S : Finset ι) (ρ : S → Bool) (o : κ) :
    (depInputs (restrictFun f S ρ) o).image Subtype.val ⊆ depInputs f o \ S := by
  intro j hj
  obtain ⟨⟨j', hj'⟩, hmem, rfl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_sdiff]
  refine ⟨?_, hj'⟩
  rw [mem_depInputs_iff] at hmem ⊢
  obtain ⟨z₁, z₂, hagree, hne⟩ := hmem
  refine ⟨fun k ↦ if h : k ∈ S then ρ ⟨k, h⟩ else z₁ ⟨k, h⟩,
    fun k ↦ if h : k ∈ S then ρ ⟨k, h⟩ else z₂ ⟨k, h⟩, ?_, hne⟩
  intro k hk
  by_cases hkS : k ∈ S
  · simp [hkS]
  · simp only [hkS, ↓reduceDIte]
    exact hagree ⟨k, hkS⟩ (fun heq ↦ hk (congrArg Subtype.val heq))

/-- A distribution over `κ → Bool` is `d`-local if it equals `f(Π)` for some `d`-local function
`f : (Fin m → Bool) → κ → Bool` and some binary product distribution `Π`. -/
def IsLocalDist {κ : Type*} (d : ℕ) (μ : PMF (κ → Bool)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → Bool) → κ → Bool) (p : Fin m → PMF Bool),
    IsLocal d f ∧ μ = (pi p).map f

theorem isLocalDist_iff {κ : Type*} {d : ℕ} {μ : PMF (κ → Bool)} :
    IsLocalDist d μ ↔
      ∃ (m : ℕ) (f : (Fin m → Bool) → κ → Bool) (p : Fin m → PMF Bool),
        IsLocal d f ∧ μ = (pi p).map f :=
  Iff.rfl

/-- A distribution over `κ → Bool` is `d`-local with unbiased random bits if it equals
`f(𝒰_{1/2}^m)`. -/
def IsUnbiasedLocalDist {κ : Type*} (d : ℕ) (μ : PMF (κ → Bool)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → Bool) → κ → Bool),
    IsLocal d f ∧ μ = (uniformOfFintype (Fin m → Bool)).map f

theorem isUnbiasedLocalDist_iff {κ : Type*} {d : ℕ} {μ : PMF (κ → Bool)} :
    IsUnbiasedLocalDist d μ ↔
      ∃ (m : ℕ) (f : (Fin m → Bool) → κ → Bool),
        IsLocal d f ∧ μ = (uniformOfFintype (Fin m → Bool)).map f :=
  Iff.rfl

/-- Every unbiased `d`-local distribution is a `d`-local distribution. -/
theorem IsUnbiasedLocalDist.to_isLocalDist {κ : Type*} {d : ℕ}
    {μ : PMF (κ → Bool)} (h : IsUnbiasedLocalDist d μ) : IsLocalDist d μ := by
  obtain ⟨m, f, hf, rfl⟩ := h
  refine ⟨m, f, fun _ ↦ uniformOfFintype Bool, hf, ?_⟩
  rw [pi_uniformOfFintype]

/-- Bipartite dependency graph between left vertices `L` (outputs) and right vertices `R`
(inputs). -/
@[ext] structure BipartiteDepGraph (L R : Type*) where
  /-- Adjacent right vertices `I_G(i)` for each left vertex `i`. -/
  adj : L → Finset R

namespace BipartiteDepGraph

variable {L R : Type*}

/-- `G` is `d`-left-bounded if every left vertex has at most `d` right neighbors. -/
def IsLeftBounded (G : BipartiteDepGraph L R) (d : ℕ) : Prop :=
  ∀ i : L, (G.adj i).card ≤ d

theorem isLeftBounded_iff {G : BipartiteDepGraph L R} {d : ℕ} :
    G.IsLeftBounded d ↔ ∀ i : L, (G.adj i).card ≤ d :=
  Iff.rfl

theorem IsLeftBounded.card_adj_le {G : BipartiteDepGraph L R} {d : ℕ}
    (hG : G.IsLeftBounded d) (i : L) : (G.adj i).card ≤ d :=
  hG i

/-- Deleting a subset `S ⊆ R` of right vertices and their incident edges. -/
def deleteRight [DecidableEq R] (G : BipartiteDepGraph L R) (S : Finset R) :
    BipartiteDepGraph L R where
  adj i := G.adj i \ S

@[simp] theorem deleteRight_adj [DecidableEq R] (G : BipartiteDepGraph L R) (S : Finset R)
    (i : L) : (G.deleteRight S).adj i = G.adj i \ S := by
  rfl

@[simp] theorem deleteRight_empty [DecidableEq R] (G : BipartiteDepGraph L R) :
    G.deleteRight ∅ = G := by
  ext i e
  simp

theorem deleteRight_union [DecidableEq R] (G : BipartiteDepGraph L R) (S₁ S₂ : Finset R) :
    G.deleteRight (S₁ ∪ S₂) = (G.deleteRight S₁).deleteRight S₂ := by
  ext i e
  simp only [deleteRight_adj, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Right-vertex deletion preserves left-degree bounds. -/
theorem IsLeftBounded.deleteRight [DecidableEq R] {G : BipartiteDepGraph L R} {d : ℕ}
    (hG : G.IsLeftBounded d) (S : Finset R) : (G.deleteRight S).IsLeftBounded d :=
  fun i ↦ (Finset.card_le_card Finset.sdiff_subset).trans (hG i)

/-- Two left vertices are connected if they share a right neighbor. -/
def LeftConnected [DecidableEq R] (G : BipartiteDepGraph L R) (i₁ i₂ : L) : Prop :=
  (G.adj i₁ ∩ G.adj i₂).Nonempty

theorem leftConnected_iff [DecidableEq R] {G : BipartiteDepGraph L R} {i₁ i₂ : L} :
    G.LeftConnected i₁ i₂ ↔ (G.adj i₁ ∩ G.adj i₂).Nonempty :=
  Iff.rfl

/-- Closed left neighborhood `N_G(i) = {i} ∪ {i' | I_G(i) ∩ I_G(i') ≠ ∅}`. -/
def leftNbhd [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i : L) : Finset L :=
  insert i (Finset.univ.filter fun i' ↦ (G.adj i ∩ G.adj i').Nonempty)

/-- Every left vertex belongs to its own closed left neighborhood. -/
theorem mem_leftNbhd_self [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i : L) : i ∈ G.leftNbhd i :=
  Finset.mem_insert_self i _

/-- Membership in `leftNbhd`. -/
theorem mem_leftNbhd_iff [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {i i' : L} :
    i' ∈ G.leftNbhd i ↔ i' = i ∨ (G.adj i ∩ G.adj i').Nonempty := by
  simp [leftNbhd]

/-- Deleting right vertices shrinks left neighborhoods. -/
theorem leftNbhd_deleteRight_subset [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (S : Finset R) (i : L) :
    (G.deleteRight S).leftNbhd i ⊆ G.leftNbhd i := by
  intro i' hi'
  rw [mem_leftNbhd_iff] at hi' ⊢
  rcases hi' with rfl | ⟨e, he⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨e, ?_⟩
    simp only [deleteRight_adj, Finset.mem_inter, Finset.mem_sdiff] at he ⊢
    exact ⟨he.1.1, he.2.1⟩

/-- Two left neighborhoods `N_G(i₁)` and `N_G(i₂)` are connected if some `u ∈ N_G(i₁)` and
`v ∈ N_G(i₂)` share a right neighbor. -/
def NbhdConnected [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i₁ i₂ : L) : Prop :=
  ∃ u ∈ G.leftNbhd i₁, ∃ v ∈ G.leftNbhd i₂, (G.adj u ∩ G.adj v).Nonempty

theorem nbhdConnected_iff [Fintype L] [DecidableEq L] [DecidableEq R]
    {G : BipartiteDepGraph L R} {i₁ i₂ : L} :
    G.NbhdConnected i₁ i₂ ↔
      ∃ u ∈ G.leftNbhd i₁, ∃ v ∈ G.leftNbhd i₂, (G.adj u ∩ G.adj v).Nonempty :=
  Iff.rfl

/-- Right degree of a right vertex `e ∈ R`. -/
def rightDeg [Fintype L] [DecidableEq R] (G : BipartiteDepGraph L R) (e : R) : ℕ :=
  (Finset.univ.filter fun i : L ↦ e ∈ G.adj i).card

theorem rightDeg_eq_card_filter [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (e : R) :
    G.rightDeg e = (Finset.univ.filter fun i : L ↦ e ∈ G.adj i).card := by
  rfl

/-- Double counting of edges in a bipartite dependency graph. -/
theorem sum_rightDeg_eq_sum_card_adj [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) :
    ∑ e ∈ Finset.univ.biUnion G.adj, G.rightDeg e = ∑ i : L, (G.adj i).card := by
  classical
  simp only [rightDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨i, h⟩, h⟩⟩

/-- The bipartite dependency graph associated to a local function `f`. -/
noncomputable def ofFun {ι κ : Type*} [Fintype ι] (f : (ι → Bool) → κ → Bool) :
    BipartiteDepGraph κ ι where
  adj o := depInputs f o

@[simp] theorem ofFun_adj {ι κ : Type*} [Fintype ι] (f : (ι → Bool) → κ → Bool) (o : κ) :
    (ofFun f).adj o = depInputs f o := by
  rfl

end BipartiteDepGraph

/-! ### Classical `NC⁰` and Layered Quantum `QNC⁰` Circuits -/

/-- A family of classical `NC⁰` circuits (`def:nc0`): constant-depth circuits over the De Morgan
Boolean basis (`AND`, `OR`, `NOT`, constants) of fan-in at most `2`. -/
structure NC0Family where
  /-- Number of input bits for index `n`. -/
  inputLen : ℕ → ℕ
  /-- Number of output bits for index `n`. -/
  outputLen : ℕ → ℕ
  /-- Constant depth bound `d`. -/
  depthBound : ℕ
  /-- The circuit at index `n`. -/
  circuit : ∀ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (inputLen n) (outputLen n)
  /-- Every circuit in the family has depth at most `depthBound`. -/
  depth_le : ∀ n, (circuit n).depth ≤ depthBound

/-- The paper's discrete quantum gate set `{H, CS, CNOT, Tof}`. -/
noncomputable def paperGateSet : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨1, Cslib.Quantum.Gate.hadamard⟩,
   ⟨2, Cslib.Quantum.Gate.ctrlPhase 2⟩,
   ⟨2, Cslib.Quantum.Gate.cnot⟩,
   ⟨3, Cslib.Quantum.Gate.toffoli⟩}

theorem hadamard_mem_paperGateSet :
    (⟨1, Cslib.Quantum.Gate.hadamard⟩ : Σ k, Cslib.Quantum.Gate k) ∈ paperGateSet := by
  simp [paperGateSet]

theorem ctrlPhase_two_mem_paperGateSet :
    (⟨2, Cslib.Quantum.Gate.ctrlPhase 2⟩ : Σ k, Cslib.Quantum.Gate k) ∈ paperGateSet := by
  simp [paperGateSet]

theorem cnot_mem_paperGateSet :
    (⟨2, Cslib.Quantum.Gate.cnot⟩ : Σ k, Cslib.Quantum.Gate k) ∈ paperGateSet := by
  simp [paperGateSet]

theorem toffoli_mem_paperGateSet :
    (⟨3, Cslib.Quantum.Gate.toffoli⟩ : Σ k, Cslib.Quantum.Gate k) ∈ paperGateSet := by
  simp [paperGateSet]

theorem mem_paperGateSet_iff (g : Σ k, Cslib.Quantum.Gate k) :
    g ∈ paperGateSet ↔
      g = ⟨1, Cslib.Quantum.Gate.hadamard⟩ ∨
      g = ⟨2, Cslib.Quantum.Gate.ctrlPhase 2⟩ ∨
      g = ⟨2, Cslib.Quantum.Gate.cnot⟩ ∨
      g = ⟨3, Cslib.Quantum.Gate.toffoli⟩ := by
  simp [paperGateSet]

/-- A single parallel layer of non-overlapping quantum gates on `n` qubits. -/
structure QuantumLayer (n : ℕ) where
  /-- Gates applied in parallel in this layer. -/
  gates : List (Cslib.Quantum.PlacedGate n)
  /-- Distinct gates in the layer act on disjoint sets of qubits. -/
  disjoint : gates.Pairwise fun g₁ g₂ ↦ ∀ i j, g₁.wires i ≠ g₂.wires j

/-- A layered quantum circuit on `n` qubits, whose depth is the number of layers. -/
structure LayeredQuantumCircuit (n : ℕ) where
  /-- Sequence of parallel gate layers, applied first to last. -/
  layers : List (QuantumLayer n)

namespace LayeredQuantumCircuit

variable {n : ℕ}

/-- Depth of a layered quantum circuit (number of parallel layers). -/
def depth (C : LayeredQuantumCircuit n) : ℕ :=
  C.layers.length

theorem depth_eq (C : LayeredQuantumCircuit n) : C.depth = C.layers.length := by
  rfl

/-- Underlying sequential `Cslib.Quantum.Circuit` obtained by flattening the layers. -/
def toCircuit (C : LayeredQuantumCircuit n) : Cslib.Quantum.Circuit n :=
  C.layers.flatMap QuantumLayer.gates

theorem toCircuit_eq (C : LayeredQuantumCircuit n) :
    C.toCircuit = C.layers.flatMap QuantumLayer.gates := by
  rfl

/-- Every gate in `C` belongs to gate set `B`. -/
def IsOver (B : Set (Σ k, Cslib.Quantum.Gate k)) (C : LayeredQuantumCircuit n) : Prop :=
  C.toCircuit.IsOver B

theorem isOver_iff {B : Set (Σ k, Cslib.Quantum.Gate k)} {C : LayeredQuantumCircuit n} :
    C.IsOver B ↔ C.toCircuit.IsOver B :=
  Iff.rfl

/-- Every gate in `C` acts on at most `c₁` qubits. -/
def ArityAtMost (c₁ : ℕ) (C : LayeredQuantumCircuit n) : Prop :=
  ∀ g ∈ C.toCircuit, g.arity ≤ c₁

theorem arityAtMost_iff {c₁ : ℕ} {C : LayeredQuantumCircuit n} :
    C.ArityAtMost c₁ ↔ ∀ g ∈ C.toCircuit, g.arity ≤ c₁ :=
  Iff.rfl

/-- `C` lies in the second level of the Fourier Hierarchy (`FH_2`): Hadamard gates appear only
in the first layer (index `0`) and the last layer (index `depth - 1`). -/
def IsFourierHierarchy2 (C : LayeredQuantumCircuit n) : Prop :=
  ∀ (k : ℕ) (hk : k < C.layers.length),
    k ≠ 0 → k + 1 ≠ C.layers.length →
      ∀ g ∈ (C.layers[k]'hk).gates,
        (⟨g.arity, g.gate⟩ : Σ m, Cslib.Quantum.Gate m) ≠ ⟨1, Cslib.Quantum.Gate.hadamard⟩

theorem isFourierHierarchy2_iff {C : LayeredQuantumCircuit n} :
    C.IsFourierHierarchy2 ↔
      ∀ (k : ℕ) (hk : k < C.layers.length),
        k ≠ 0 → k + 1 ≠ C.layers.length →
          ∀ g ∈ (C.layers[k]'hk).gates,
            (⟨g.arity, g.gate⟩ : Σ m, Cslib.Quantum.Gate m) ≠ ⟨1, Cslib.Quantum.Gate.hadamard⟩ :=
  Iff.rfl

/-- Manhattan (`ℓ₁`) distance on the 2D integer grid `ℤ × ℤ`. -/
def gridDist (p q : ℤ × ℤ) : ℕ :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

theorem gridDist_eq (p q : ℤ × ℤ) :
    gridDist p q = (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rfl

/-- A finite set of qubit positions on `ℤ × ℤ` is 2D-grid-adjacent: every 2-qubit gate acts on
Manhattan-adjacent grid points (`gridDist = 1`), and every 3-qubit gate acts on a 3-point
L-tromino / path of Manhattan-adjacent points (one qubit Manhattan-adjacent to the other two,
fitting inside a `2 × 2` square). -/
def GateGridLocal {k : ℕ} (pos : Fin n ↪ ℤ × ℤ) (wires : Fin k ↪ Fin n) : Prop :=
  ∃ center : Fin k, ∀ i : Fin k, i ≠ center → gridDist (pos (wires center)) (pos (wires i)) = 1

theorem gateGridLocal_iff {k : ℕ} {pos : Fin n ↪ ℤ × ℤ} {wires : Fin k ↪ Fin n} :
    GateGridLocal pos wires ↔
      ∃ center : Fin k, ∀ i : Fin k, i ≠ center →
        gridDist (pos (wires center)) (pos (wires i)) = 1 :=
  Iff.rfl

/-- A layered quantum circuit is 2D-grid geometrically local if its qubits can be injectively placed
on `ℤ × ℤ` so that every multi-qubit gate (`arity ≥ 2`) acts on grid-adjacent qubits. -/
def IsGridLocal2D (C : LayeredQuantumCircuit n) : Prop :=
  ∃ pos : Fin n ↪ ℤ × ℤ, ∀ g ∈ C.toCircuit, 1 ≤ g.arity → GateGridLocal pos g.wires

theorem isGridLocal2D_iff {C : LayeredQuantumCircuit n} :
    C.IsGridLocal2D ↔
      ∃ pos : Fin n ↪ ℤ × ℤ, ∀ g ∈ C.toCircuit, 1 ≤ g.arity → GateGridLocal pos g.wires :=
  Iff.rfl

/-- The computational-basis measurement distribution of `C` on input `|0^n⟩`. -/
noncomputable def sampleZero (C : LayeredQuantumCircuit n) : PMF (Fin n → Bool) :=
  Cslib.Quantum.Circuit.measure C.toCircuit (fun _ ↦ false)

theorem sampleZero_eq (C : LayeredQuantumCircuit n) :
    C.sampleZero = Cslib.Quantum.Circuit.measure C.toCircuit (fun _ ↦ false) := by
  rfl

end LayeredQuantumCircuit

/-- A family of `QNC⁰` quantum circuits (Definition 3.9): constant gate arity `c₁` and constant
depth `c₂`. -/
structure QNC0Family where
  /-- Register width on index `n`. -/
  width : ℕ → ℕ
  /-- Constant bound on gate arity. -/
  arityBound : ℕ
  /-- Constant bound on circuit depth. -/
  depthBound : ℕ
  /-- The layered circuit at index `n`. -/
  circuit : ∀ n, LayeredQuantumCircuit (width n)
  /-- Every gate has arity at most `arityBound`. -/
  arity_le : ∀ n, (circuit n).ArityAtMost arityBound
  /-- Every circuit has depth at most `depthBound`. -/
  depth_le : ∀ n, (circuit n).depth ≤ depthBound

end Papers.arxiv_2510_07808
