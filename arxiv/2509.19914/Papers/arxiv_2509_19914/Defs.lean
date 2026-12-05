module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Gehnen, Kübra Güven, Moritz
   Stocker, "Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal",
   arXiv:2509.19914, https://arxiv.org/abs/2509.19914, DOI:
   https://doi.org/10.4230/LIPICS.STACS.2026.43. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Online Unbounded Knapsack with Removal: Core Definitions

Core mathematical definitions and preliminary results for the Online Unbounded Knapsack Problem
with Removal from Gehnen, Güven, and Stocker (`arXiv:2509.19914`, `main.tex` Section 1).

## Main definitions

* `Papers.arxiv_2509_19914.Item`: knapsack item with weight `w ∈ (0, 1]` and value `v > 0`.
* `Papers.arxiv_2509_19914.Item.density`, `.maxCopies`, `.cumValue`, `.cumWeight`, `.fill`:
  item density, maximum copy multiplicity `⌊1 / w⌋`, cumulative value/weight, and fill multiset.
* `Papers.arxiv_2509_19914.IsValidSolution`, `optValue`: valid multiset solutions and optimal
  offline gain on a finite instance.
* `Papers.arxiv_2509_19914.DetAlg`, `RandAlg`: deterministic and randomized online algorithms,
  strict/non-strict competitiveness, and competitive ratios in `ℝ≥0∞`.

## Main results

* `Papers.arxiv_2509_19914.exists_optSolution`: every finite instance attains its optimal gain.
* `Papers.arxiv_2509_19914.mul_floor_inv_ge`: Lemma 1 (`lemma:multiplicity`,
  `main.tex:191-199`), showing `x * ⌊1 / x⌋ ≥ n / (n + 1)` for `0 < x ≤ 1 / n`.
-/

public section

namespace Papers.arxiv_2509_19914

open scoped ENNReal

/-! ### Items and multiset solutions -/

/-- An item in an instance of the Online Unbounded Knapsack Problem with Removal,
having weight `w ∈ (0, 1]` and positive value `v > 0`. -/
@[ext]
structure Item where
  /-- The weight of the item, lying in `(0, 1]`. -/
  weight : ℝ
  /-- The value of the item, strictly positive. -/
  value : ℝ
  /-- Positivity of item weight. -/
  weight_pos : 0 < weight
  /-- Every item fits individually into the unit-capacity knapsack. -/
  weight_le_one : weight ≤ 1
  /-- Positivity of item value. -/
  value_pos : 0 < value

namespace Item

/-- Construct a proportional item with `value = weight = w`. -/
def prop (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) : Item where
  weight := w
  value := w
  weight_pos := hw0
  weight_le_one := hw1
  value_pos := hw0

@[simp]
theorem weight_prop {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) : (prop w hw0 hw1).weight = w := by
  rfl

@[simp]
theorem value_prop {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) : (prop w hw0 hw1).value = w := by
  rfl

/-- An item is proportional if its value equals its weight. -/
def IsProportional (x : Item) : Prop :=
  x.value = x.weight

theorem isProportional_iff (x : Item) : x.IsProportional ↔ x.value = x.weight := by
  rfl

theorem IsProportional.eq {x : Item} (h : x.IsProportional) : x.value = x.weight :=
  h

theorem isProportional_prop {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (prop w hw0 hw1).IsProportional := by
  rfl

/-- The density `ρ(x) = v(x) / w(x)` of an item. -/
noncomputable def density (x : Item) : ℝ :=
  x.value / x.weight

theorem density_eq (x : Item) : x.density = x.value / x.weight := by
  rfl

theorem density_pos (x : Item) : 0 < x.density :=
  div_pos x.value_pos x.weight_pos

theorem density_mul_weight (x : Item) : x.density * x.weight = x.value :=
  div_mul_cancel₀ x.value x.weight_pos.ne'

/-- The maximal number of copies `⌊1 / w(x)⌋` of `x` that fit in the knapsack simultaneously. -/
noncomputable def maxCopies (x : Item) : ℕ :=
  ⌊1 / x.weight⌋₊

theorem maxCopies_eq (x : Item) : x.maxCopies = ⌊1 / x.weight⌋₊ := by
  rfl

theorem one_le_inv_weight (x : Item) : 1 ≤ 1 / x.weight :=
  (one_le_div x.weight_pos).mpr x.weight_le_one

theorem one_le_maxCopies (x : Item) : 1 ≤ x.maxCopies :=
  Nat.le_floor (by simpa using x.one_le_inv_weight)

theorem maxCopies_pos (x : Item) : 0 < x.maxCopies :=
  x.one_le_maxCopies

theorem maxCopies_mul_weight_le_one (x : Item) : (x.maxCopies : ℝ) * x.weight ≤ 1 := by
  have h1 : (x.maxCopies : ℝ) ≤ 1 / x.weight :=
    Nat.floor_le (div_nonneg zero_le_one x.weight_pos.le)
  exact (le_div_iff₀ x.weight_pos).mp h1

theorem le_maxCopies_iff (x : Item) {k : ℕ} : k ≤ x.maxCopies ↔ (k : ℝ) * x.weight ≤ 1 := by
  rw [maxCopies, Nat.le_floor_iff (div_nonneg zero_le_one x.weight_pos.le),
    le_div_iff₀ x.weight_pos]

theorem maxCopies_lt_of_inv_lt_weight (x : Item) {n : ℕ} (hn : 0 < n)
    (h : 1 / (n : ℝ) < x.weight) : x.maxCopies < n := by
  rw [maxCopies, Nat.floor_lt (div_nonneg zero_le_one x.weight_pos.le)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_lt_iff₀ x.weight_pos).mpr (by
    have := (div_lt_iff₀ hn').mp h
    linarith)

/-- The cumulative value `v*(x) = v(x) · ⌊1 / w(x)⌋` of an item. -/
noncomputable def cumValue (x : Item) : ℝ :=
  x.value * (x.maxCopies : ℝ)

theorem cumValue_eq (x : Item) : x.cumValue = x.value * (x.maxCopies : ℝ) := by
  rfl

theorem cumValue_pos (x : Item) : 0 < x.cumValue :=
  mul_pos x.value_pos (Nat.cast_pos.mpr x.maxCopies_pos)

theorem value_le_cumValue (x : Item) : x.value ≤ x.cumValue := by
  rw [cumValue]
  have h1 : (1 : ℝ) ≤ x.maxCopies := by exact_mod_cast x.one_le_maxCopies
  nlinarith [x.value_pos]

/-- The cumulative weight `w(x) · ⌊1 / w(x)⌋` of an item. -/
noncomputable def cumWeight (x : Item) : ℝ :=
  x.weight * (x.maxCopies : ℝ)

theorem cumWeight_eq (x : Item) : x.cumWeight = x.weight * (x.maxCopies : ℝ) := by
  rfl

theorem cumWeight_pos (x : Item) : 0 < x.cumWeight :=
  mul_pos x.weight_pos (Nat.cast_pos.mpr x.maxCopies_pos)

theorem cumWeight_le_one (x : Item) : x.cumWeight ≤ 1 := by
  rw [cumWeight, mul_comm]
  exact x.maxCopies_mul_weight_le_one

theorem cumWeight_eq_div (x : Item) : x.cumWeight = (x.maxCopies : ℝ) / (1 / x.weight) := by
  rw [cumWeight, one_div, div_inv_eq_mul, mul_comm]

theorem cumValue_eq_density_mul_cumWeight (x : Item) :
    x.cumValue = x.density * x.cumWeight := by
  rw [cumValue, cumWeight, density]
  field_simp [x.weight_pos.ne']

theorem cumValue_eq_cumWeight_of_isProportional {x : Item} (hx : x.IsProportional) :
    x.cumValue = x.cumWeight := by
  rw [cumValue, cumWeight, hx]

/-- The multiset `fill(x)` consisting of `⌊1 / w(x)⌋` copies of `x`. -/
noncomputable def fill (x : Item) : Multiset Item :=
  Multiset.replicate x.maxCopies x

theorem fill_eq (x : Item) : x.fill = Multiset.replicate x.maxCopies x := by
  rfl

@[simp]
theorem card_fill (x : Item) : x.fill.card = x.maxCopies := by
  simp [fill]

@[simp]
theorem mem_fill_iff (x y : Item) : y ∈ x.fill ↔ y = x := by
  rw [fill, Multiset.mem_replicate]
  exact ⟨fun h => h.2, fun h => ⟨x.maxCopies_pos.ne', h⟩⟩

theorem fill_ne_zero (x : Item) : x.fill ≠ 0 := by
  intro h
  have := congrArg Multiset.card h
  simp only [card_fill, Multiset.card_zero] at this
  exact x.maxCopies_pos.ne' this

end Item

/-- An instance is proportional if every item in it has equal value and weight. -/
def IsProportionalInstance (I : List Item) : Prop :=
  ∀ x ∈ I, x.IsProportional

theorem isProportionalInstance_iff (I : List Item) :
    IsProportionalInstance I ↔ ∀ x ∈ I, x.IsProportional :=
  Iff.rfl

theorem IsProportionalInstance.mem {I : List Item} (h : IsProportionalInstance I)
    {x : Item} (hx : x ∈ I) : x.IsProportional :=
  h x hx

theorem isProportionalInstance_nil : IsProportionalInstance [] := by
  intro x hx
  simp at hx

/-- The total weight `∑_{x ∈ S} w(x)` of a multiset of items. -/
def totalWeight (S : Multiset Item) : ℝ :=
  (S.map Item.weight).sum

/-- The total value (gain) `∑_{x ∈ S} v(x)` of a multiset of items. -/
def totalValue (S : Multiset Item) : ℝ :=
  (S.map Item.value).sum

@[simp]
theorem totalWeight_zero : totalWeight 0 = 0 := by
  simp [totalWeight]

@[simp]
theorem totalValue_zero : totalValue 0 = 0 := by
  simp [totalValue]

@[simp]
theorem totalWeight_singleton (x : Item) : totalWeight {x} = x.weight := by
  simp [totalWeight]

@[simp]
theorem totalValue_singleton (x : Item) : totalValue {x} = x.value := by
  simp [totalValue]

@[simp]
theorem totalWeight_cons (x : Item) (S : Multiset Item) :
    totalWeight (x ::ₘ S) = x.weight + totalWeight S := by
  simp [totalWeight]

@[simp]
theorem totalValue_cons (x : Item) (S : Multiset Item) :
    totalValue (x ::ₘ S) = x.value + totalValue S := by
  simp [totalValue]

@[simp]
theorem totalWeight_add (S T : Multiset Item) :
    totalWeight (S + T) = totalWeight S + totalWeight T := by
  simp [totalWeight]

@[simp]
theorem totalValue_add (S T : Multiset Item) :
    totalValue (S + T) = totalValue S + totalValue T := by
  simp [totalValue]

@[simp]
theorem totalWeight_replicate (k : ℕ) (x : Item) :
    totalWeight (Multiset.replicate k x) = (k : ℝ) * x.weight := by
  simp [totalWeight]

@[simp]
theorem totalValue_replicate (k : ℕ) (x : Item) :
    totalValue (Multiset.replicate k x) = (k : ℝ) * x.value := by
  simp [totalValue]

@[simp]
theorem totalWeight_nsmul (k : ℕ) (S : Multiset Item) :
    totalWeight (k • S) = (k : ℝ) * totalWeight S := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, totalWeight_add, ih, Nat.cast_add, Nat.cast_one]
    ring

@[simp]
theorem totalValue_nsmul (k : ℕ) (S : Multiset Item) :
    totalValue (k • S) = (k : ℝ) * totalValue S := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, totalValue_add, ih, Nat.cast_add, Nat.cast_one]
    ring

@[simp]
theorem totalWeight_fill (x : Item) : totalWeight x.fill = x.cumWeight := by
  rw [Item.fill_eq, totalWeight_replicate, Item.cumWeight_eq, mul_comm]

@[simp]
theorem totalValue_fill (x : Item) : totalValue x.fill = x.cumValue := by
  rw [Item.fill_eq, totalValue_replicate, Item.cumValue_eq, mul_comm]

theorem totalWeight_nonneg (S : Multiset Item) : 0 ≤ totalWeight S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [totalWeight_cons]
    linarith [x.weight_pos]

theorem totalValue_nonneg (S : Multiset Item) : 0 ≤ totalValue S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [totalValue_cons]
    linarith [x.value_pos]

theorem totalWeight_pos_of_ne_zero {S : Multiset Item} (hS : S ≠ 0) : 0 < totalWeight S := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hS
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [totalWeight_cons]
  linarith [x.weight_pos, totalWeight_nonneg T]

theorem totalValue_pos_of_ne_zero {S : Multiset Item} (hS : S ≠ 0) : 0 < totalValue S := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hS
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [totalValue_cons]
  linarith [x.value_pos, totalValue_nonneg T]

@[gcongr]
theorem totalWeight_mono {S T : Multiset Item} (h : S ≤ T) : totalWeight S ≤ totalWeight T := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [totalWeight_add]
  linarith [totalWeight_nonneg R]

@[gcongr]
theorem totalValue_mono {S T : Multiset Item} (h : S ≤ T) : totalValue S ≤ totalValue T := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [totalValue_add]
  linarith [totalValue_nonneg R]

theorem totalWeight_le_of_mem {S : Multiset Item} {x : Item} (hx : x ∈ S) :
    x.weight ≤ totalWeight S := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [totalWeight_cons]
  linarith [totalWeight_nonneg T]

theorem totalValue_le_of_mem {S : Multiset Item} {x : Item} (hx : x ∈ S) :
    x.value ≤ totalValue S := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [totalValue_cons]
  linarith [totalValue_nonneg T]

theorem totalValue_eq_totalWeight_of_isProportional {S : Multiset Item}
    (hS : ∀ x ∈ S, x.IsProportional) : totalValue S = totalWeight S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [totalValue_cons, totalWeight_cons,
      hS x (Multiset.mem_cons_self x S),
      ih (fun y hy => hS y (Multiset.mem_cons_of_mem hy))]

theorem totalWeight_ofList (L : List Item) :
    totalWeight (L : Multiset Item) = (L.map Item.weight).sum := by
  simp [totalWeight]

theorem totalValue_ofList (L : List Item) :
    totalValue (L : Multiset Item) = (L.map Item.value).sum := by
  simp [totalValue]

private theorem count_mul_weight_le_totalWeight [DecidableEq Item] (S : Multiset Item) (x : Item) :
    (S.count x : ℝ) * x.weight ≤ totalWeight S := by
  have hle : Multiset.replicate (S.count x) x ≤ S :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  simpa only [totalWeight_replicate] using totalWeight_mono hle

private theorem count_le_maxCopies_of_totalWeight_le_one [DecidableEq Item] {S : Multiset Item}
    (hS : totalWeight S ≤ 1) (x : Item) : S.count x ≤ x.maxCopies :=
  (x.le_maxCopies_iff).mpr ((count_mul_weight_le_totalWeight S x).trans hS)

theorem card_mul_le_totalWeight {S : Multiset Item} {c : ℝ} (hc : ∀ x ∈ S, c ≤ x.weight) :
    (S.card : ℝ) * c ≤ totalWeight S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, totalWeight_cons]
    have hx := hc x (Multiset.mem_cons_self x S)
    have hS := ih (fun y hy => hc y (Multiset.mem_cons_of_mem hy))
    linarith

theorem totalWeight_le_card_mul {S : Multiset Item} {c : ℝ} (hc : ∀ x ∈ S, x.weight ≤ c) :
    totalWeight S ≤ (S.card : ℝ) * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, totalWeight_cons]
    have hx := hc x (Multiset.mem_cons_self x S)
    have hS := ih (fun y hy => hc y (Multiset.mem_cons_of_mem hy))
    linarith

theorem totalValue_le_card_mul {S : Multiset Item} {c : ℝ} (hc : ∀ x ∈ S, x.value ≤ c) :
    totalValue S ≤ (S.card : ℝ) * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, totalValue_cons]
    have hx := hc x (Multiset.mem_cons_self x S)
    have hS := ih (fun y hy => hc y (Multiset.mem_cons_of_mem hy))
    linarith

theorem totalValue_le_density_mul_totalWeight {S : Multiset Item} {d : ℝ}
    (hd : ∀ x ∈ S, x.density ≤ d) : totalValue S ≤ d * totalWeight S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [totalValue_cons, totalWeight_cons, mul_add]
    have hx := hd x (Multiset.mem_cons_self x S)
    have hxw : x.value ≤ d * x.weight := by
      have hmul := mul_le_mul_of_nonneg_right hx x.weight_pos.le
      rwa [x.density_mul_weight] at hmul
    have hS := ih (fun y hy => hd y (Multiset.mem_cons_of_mem hy))
    linarith

/-- A multiset `S` is a valid solution to an instance `I` if every item in `S` appears in `I`
and the total weight of `S` is at most `1`. -/
def IsValidSolution (I : List Item) (S : Multiset Item) : Prop :=
  (∀ x ∈ S, x ∈ I) ∧ totalWeight S ≤ 1

theorem isValidSolution_iff (I : List Item) (S : Multiset Item) :
    IsValidSolution I S ↔ (∀ x ∈ S, x ∈ I) ∧ totalWeight S ≤ 1 :=
  Iff.rfl

theorem IsValidSolution.mem {I : List Item} {S : Multiset Item} (h : IsValidSolution I S)
    {x : Item} (hx : x ∈ S) : x ∈ I :=
  h.1 x hx

theorem IsValidSolution.weight_le_one {I : List Item} {S : Multiset Item}
    (h : IsValidSolution I S) : totalWeight S ≤ 1 :=
  h.2

theorem isValidSolution_zero (I : List Item) : IsValidSolution I 0 :=
  ⟨fun _ hx => (Multiset.notMem_zero _ hx).elim, by simp⟩

theorem isValidSolution_singleton {I : List Item} {x : Item} (hx : x ∈ I) :
    IsValidSolution I {x} :=
  ⟨fun y hy => by rwa [Multiset.mem_singleton.mp hy], by simpa using x.weight_le_one⟩

theorem isValidSolution_fill {I : List Item} {x : Item} (hx : x ∈ I) :
    IsValidSolution I x.fill :=
  ⟨fun y hy => by rwa [(x.mem_fill_iff y).mp hy], by simpa using x.cumWeight_le_one⟩

theorem IsValidSolution.of_le {I : List Item} {S T : Multiset Item}
    (h : IsValidSolution I T) (hST : S ≤ T) : IsValidSolution I S :=
  ⟨fun x hx => h.1 x (Multiset.mem_of_le hST hx), (totalWeight_mono hST).trans h.2⟩

theorem IsValidSolution.of_subset {I J : List Item} {S : Multiset Item}
    (h : IsValidSolution I S) (hIJ : ∀ x ∈ I, x ∈ J) : IsValidSolution J S :=
  ⟨fun x hx => hIJ x (h.1 x hx), h.2⟩

/-- The set of valid solutions to any finite instance `I` is finite. -/
theorem finite_isValidSolution (I : List Item) :
    {S : Multiset Item | IsValidSolution I S}.Finite := by
  classical
  let dom : Finset Item := I.toFinset
  let f : {S : Multiset Item // IsValidSolution I S} → (x : dom) → Fin (x.1.maxCopies + 1) :=
    fun S x => ⟨S.1.count x.1,
      Nat.lt_succ_of_le (count_le_maxCopies_of_totalWeight_le_one S.2.2 x.1)⟩
  have hfin : Finite {S : Multiset Item // IsValidSolution I S} := by
    refine Finite.of_injective f ?_
    intro S T hST
    ext x
    by_cases hx : x ∈ dom
    · have hfx := congrArg (fun g => (g ⟨x, hx⟩).1) hST
      exact hfx
    · have hxI : x ∉ I := by simpa [dom] using hx
      have hS0 : S.1.count x = 0 := Multiset.count_eq_zero.mpr (fun hmem => hxI (S.2.1 x hmem))
      have hT0 : T.1.count x = 0 := Multiset.count_eq_zero.mpr (fun hmem => hxI (T.2.1 x hmem))
      rw [hS0, hT0]
  exact Set.finite_coe_iff.mp hfin

/-- The optimal offline value `v(Opt(I))` achievable on instance `I`. -/
noncomputable def optValue (I : List Item) : ℝ :=
  sSup (totalValue '' {S : Multiset Item | IsValidSolution I S})

/-- Every finite instance admits an optimal valid solution attaining `optValue I`. -/
theorem exists_optSolution (I : List Item) :
    ∃ S : Multiset Item, IsValidSolution I S ∧ totalValue S = optValue I := by
  have hfin : (totalValue '' {S : Multiset Item | IsValidSolution I S}).Finite :=
    (finite_isValidSolution I).image totalValue
  have hne : (totalValue '' {S : Multiset Item | IsValidSolution I S}).Nonempty :=
    ⟨totalValue 0, 0, isValidSolution_zero I, rfl⟩
  have hmem : optValue I ∈ totalValue '' {S : Multiset Item | IsValidSolution I S} :=
    Set.Nonempty.csSup_mem hne hfin
  obtain ⟨S, hS, hval⟩ := hmem
  exact ⟨S, hS, hval⟩

theorem totalValue_le_optValue {I : List Item} {S : Multiset Item} (hS : IsValidSolution I S) :
    totalValue S ≤ optValue I := by
  have hbdd : BddAbove (totalValue '' {S : Multiset Item | IsValidSolution I S}) :=
    ((finite_isValidSolution I).image totalValue).bddAbove
  exact le_csSup hbdd ⟨S, hS, rfl⟩

theorem optValue_nonneg (I : List Item) : 0 ≤ optValue I := by
  simpa using totalValue_le_optValue (isValidSolution_zero I)

@[simp]
theorem optValue_nil : optValue [] = 0 := by
  obtain ⟨S, hS, hval⟩ := exists_optSolution []
  have hS0 : S = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    exact List.not_mem_nil (hS.1 x hx)
  rw [← hval, hS0, totalValue_zero]

theorem optValue_pos_of_ne_nil {I : List Item} (hI : I ≠ []) : 0 < optValue I := by
  cases I with
  | nil => exact (hI rfl).elim
  | cons x xs =>
    have h1 : x.value ≤ optValue (x :: xs) := by
      simpa using totalValue_le_optValue (isValidSolution_singleton (List.mem_cons_self))
    exact x.value_pos.trans_le h1

theorem optValue_le_one_of_isProportional {I : List Item} (hI : IsProportionalInstance I) :
    optValue I ≤ 1 := by
  obtain ⟨S, hS, hval⟩ := exists_optSolution I
  rw [← hval, totalValue_eq_totalWeight_of_isProportional (fun x hx => hI x (hS.1 x hx))]
  exact hS.2

theorem optValue_mono_subset {I J : List Item} (hIJ : ∀ x ∈ I, x ∈ J) :
    optValue I ≤ optValue J := by
  obtain ⟨S, hS, hval⟩ := exists_optSolution I
  rw [← hval]
  exact totalValue_le_optValue (hS.of_subset hIJ)

/-! ### Deterministic online algorithms -/

/-- A deterministic online algorithm for the Online Unbounded Knapsack Problem with Removal.
When receiving item `x` after prefix `hist` with current knapsack `S`, it outputs a new valid
knapsack obtained by adding some number of copies of `x` and removing an arbitrary submultiset. -/
structure DetAlg where
  /-- Single-step transition given arrival history, current knapsack, and arriving item. -/
  step : List Item → Multiset Item → Item → Multiset Item
  /-- The updated knapsack contains only previously kept items and copies of the arriving item. -/
  step_subset : ∀ hist S x, ∃ k : ℕ, step hist S x ≤ S + Multiset.replicate k x
  /-- The updated knapsack respects the unit weight capacity whenever the previous one does. -/
  step_weight_le : ∀ hist S x, totalWeight S ≤ 1 → totalWeight (step hist S x) ≤ 1

namespace DetAlg

/-- Execute a deterministic online algorithm from a given history and knapsack state. -/
def runFrom (A : DetAlg) : List Item → Multiset Item → List Item → Multiset Item
  | _, S, [] => S
  | hist, S, x :: xs => A.runFrom (hist ++ [x]) (A.step hist S x) xs

/-- The final knapsack `Alg(I)` produced by deterministic algorithm `A` on instance `I`. -/
def run (A : DetAlg) (I : List Item) : Multiset Item :=
  A.runFrom [] 0 I

@[simp]
theorem runFrom_nil (A : DetAlg) (hist : List Item) (S : Multiset Item) :
    A.runFrom hist S [] = S := by
  rfl

@[simp]
theorem runFrom_cons (A : DetAlg) (hist : List Item) (S : Multiset Item)
    (x : Item) (xs : List Item) :
    A.runFrom hist S (x :: xs) = A.runFrom (hist ++ [x]) (A.step hist S x) xs := by
  rfl

@[simp]
theorem run_nil (A : DetAlg) : A.run [] = 0 := by
  rfl

theorem run_eq_runFrom (A : DetAlg) (I : List Item) : A.run I = A.runFrom [] 0 I := by
  rfl

theorem run_cons (A : DetAlg) (x : Item) (xs : List Item) :
    A.run (x :: xs) = A.runFrom [x] (A.step [] 0 x) xs := by
  rw [run_eq_runFrom, runFrom_cons, List.nil_append]

theorem runFrom_append (A : DetAlg) (hist : List Item) (S : Multiset Item)
    (I₁ I₂ : List Item) :
    A.runFrom hist S (I₁ ++ I₂) = A.runFrom (hist ++ I₁) (A.runFrom hist S I₁) I₂ := by
  induction I₁ generalizing hist S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.nil_append, runFrom_cons, ih, List.append_assoc]

theorem run_append (A : DetAlg) (I₁ I₂ : List Item) :
    A.run (I₁ ++ I₂) = A.runFrom I₁ (A.run I₁) I₂ := by
  simpa [run] using A.runFrom_append [] 0 I₁ I₂

theorem run_append_singleton (A : DetAlg) (I : List Item) (x : Item) :
    A.run (I ++ [x]) = A.step I (A.run I) x := by
  rw [A.run_append I [x], runFrom_cons, runFrom_nil]

theorem isValidSolution_runFrom (A : DetAlg) (hist : List Item) (S : Multiset Item)
    (I : List Item) (hS : IsValidSolution hist S) :
    IsValidSolution (hist ++ I) (A.runFrom hist S I) := by
  induction I generalizing hist S with
  | nil => simpa using hS
  | cons x xs ih =>
    rw [runFrom_cons]
    have hstep : IsValidSolution (hist ++ [x]) (A.step hist S x) := by
      refine ⟨?_, A.step_weight_le hist S x hS.2⟩
      intro y hy
      obtain ⟨k, hk⟩ := A.step_subset hist S x
      have hy' := Multiset.mem_of_le hk hy
      rcases Multiset.mem_add.mp hy' with hyS | hyx
      · exact List.mem_append_left [x] (hS.1 y hyS)
      · rw [(Multiset.mem_replicate.mp hyx).2]
        exact List.mem_append_right hist List.mem_cons_self
    have hrec := ih (hist ++ [x]) (A.step hist S x) hstep
    simpa [List.append_assoc] using hrec

/-- The output of every deterministic online algorithm is a valid solution. -/
theorem isValidSolution_run (A : DetAlg) (I : List Item) : IsValidSolution I (A.run I) := by
  simpa [run] using A.isValidSolution_runFrom [] 0 I (isValidSolution_zero [])

theorem totalValue_run_le_optValue (A : DetAlg) (I : List Item) :
    totalValue (A.run I) ≤ optValue I :=
  totalValue_le_optValue (A.isValidSolution_run I)

theorem totalValue_run_nonneg (A : DetAlg) (I : List Item) :
    0 ≤ totalValue (A.run I) :=
  totalValue_nonneg (A.run I)

theorem totalValue_run_le_one_of_isProportional (A : DetAlg) {I : List Item}
    (hI : IsProportionalInstance I) : totalValue (A.run I) ≤ 1 :=
  (A.totalValue_run_le_optValue I).trans (optValue_le_one_of_isProportional hI)

/-- Strict `c`-competitiveness of a deterministic algorithm for the general problem:
`c ≥ 1` and `v(Opt(I)) ≤ c · v(Alg(I))` for every instance `I`. -/
def IsCompetitive (A : DetAlg) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ I : List Item, optValue I ≤ c * totalValue (A.run I)

theorem isCompetitive_iff (A : DetAlg) (c : ℝ) :
    A.IsCompetitive c ↔ 1 ≤ c ∧ ∀ I : List Item, optValue I ≤ c * totalValue (A.run I) :=
  Iff.rfl

theorem IsCompetitive.one_le {A : DetAlg} {c : ℝ} (h : A.IsCompetitive c) : 1 ≤ c :=
  h.1

theorem IsCompetitive.bound {A : DetAlg} {c : ℝ} (h : A.IsCompetitive c) (I : List Item) :
    optValue I ≤ c * totalValue (A.run I) :=
  h.2 I

/-- Strict `c`-competitiveness of a deterministic algorithm for the proportional problem. -/
def IsPropCompetitive (A : DetAlg) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ I : List Item, IsProportionalInstance I → optValue I ≤ c * totalValue (A.run I)

theorem isPropCompetitive_iff (A : DetAlg) (c : ℝ) :
    A.IsPropCompetitive c ↔
      1 ≤ c ∧ ∀ I : List Item, IsProportionalInstance I → optValue I ≤ c * totalValue (A.run I) :=
  Iff.rfl

theorem IsPropCompetitive.one_le {A : DetAlg} {c : ℝ} (h : A.IsPropCompetitive c) : 1 ≤ c :=
  h.1

theorem IsPropCompetitive.bound {A : DetAlg} {c : ℝ} (h : A.IsPropCompetitive c)
    {I : List Item} (hI : IsProportionalInstance I) :
    optValue I ≤ c * totalValue (A.run I) :=
  h.2 I hI

/-- Non-strict `(c, α)`-competitiveness: `c ≥ 1`, `α ≥ 0`, and `v(Opt(I)) ≤ c · v(Alg(I)) + α`. -/
def IsNonStrictCompetitive (A : DetAlg) (c α : ℝ) : Prop :=
  1 ≤ c ∧ 0 ≤ α ∧ ∀ I : List Item, optValue I ≤ c * totalValue (A.run I) + α

theorem isNonStrictCompetitive_iff (A : DetAlg) (c α : ℝ) :
    A.IsNonStrictCompetitive c α ↔
      1 ≤ c ∧ 0 ≤ α ∧ ∀ I : List Item, optValue I ≤ c * totalValue (A.run I) + α :=
  Iff.rfl

theorem IsNonStrictCompetitive.one_le {A : DetAlg} {c α : ℝ} (h : A.IsNonStrictCompetitive c α) :
    1 ≤ c :=
  h.1

theorem IsNonStrictCompetitive.alpha_nonneg {A : DetAlg} {c α : ℝ}
    (h : A.IsNonStrictCompetitive c α) : 0 ≤ α :=
  h.2.1

theorem IsNonStrictCompetitive.bound {A : DetAlg} {c α : ℝ} (h : A.IsNonStrictCompetitive c α)
    (I : List Item) : optValue I ≤ c * totalValue (A.run I) + α :=
  h.2.2 I

theorem IsCompetitive.toIsPropCompetitive {A : DetAlg} {c : ℝ} (h : A.IsCompetitive c) :
    A.IsPropCompetitive c :=
  ⟨h.1, fun I _ => h.2 I⟩

theorem IsCompetitive.toIsNonStrictCompetitive {A : DetAlg} {c : ℝ} (h : A.IsCompetitive c) :
    A.IsNonStrictCompetitive c 0 :=
  ⟨h.1, le_rfl, fun I => by simpa using h.2 I⟩

/-- The strict competitive ratio of a deterministic algorithm in `ℝ≥0∞` (`∞` if non-competitive). -/
noncomputable def competitiveRatio (A : DetAlg) : ℝ≥0∞ :=
  ⨅ (c : ℝ) (_ : A.IsCompetitive c), ENNReal.ofReal c

/-- The strict competitive ratio of a deterministic algorithm on proportional instances. -/
noncomputable def propCompetitiveRatio (A : DetAlg) : ℝ≥0∞ :=
  ⨅ (c : ℝ) (_ : A.IsPropCompetitive c), ENNReal.ofReal c

theorem competitiveRatio_le_of_isCompetitive {A : DetAlg} {c : ℝ} (h : A.IsCompetitive c) :
    A.competitiveRatio ≤ ENNReal.ofReal c :=
  iInf₂_le c h

theorem le_competitiveRatio_of_forall {A : DetAlg} {r : ℝ}
    (h : ∀ c : ℝ, A.IsCompetitive c → r ≤ c) :
    ENNReal.ofReal r ≤ A.competitiveRatio :=
  le_iInf₂ fun c hc => ENNReal.ofReal_le_ofReal (h c hc)

theorem propCompetitiveRatio_le_of_isPropCompetitive {A : DetAlg} {c : ℝ}
    (h : A.IsPropCompetitive c) : A.propCompetitiveRatio ≤ ENNReal.ofReal c :=
  iInf₂_le c h

theorem le_propCompetitiveRatio_of_forall {A : DetAlg} {r : ℝ}
    (h : ∀ c : ℝ, A.IsPropCompetitive c → r ≤ c) :
    ENNReal.ofReal r ≤ A.propCompetitiveRatio :=
  le_iInf₂ fun c hc => ENNReal.ofReal_le_ofReal (h c hc)

end DetAlg

/-! ### Randomized online algorithms -/

/-- A randomized online algorithm against an oblivious adversary: a discrete probability
distribution over deterministic online algorithms. -/
abbrev RandAlg : Type := PMF DetAlg

namespace RandAlg

/-- The expected gain `𝔼[v(Alg(I))]` of a randomized algorithm `μ` on instance `I`. -/
noncomputable def expectedValue (μ : RandAlg) (I : List Item) : ℝ :=
  ∑' A : DetAlg, (μ A).toReal * totalValue (A.run I)

theorem expectedValue_eq (μ : RandAlg) (I : List Item) :
    μ.expectedValue I = ∑' A : DetAlg, (μ A).toReal * totalValue (A.run I) := by
  rfl

theorem summable_toReal_pmf {α : Type*} (μ : PMF α) :
    Summable (fun a : α => (μ a).toReal) := by
  have hne : ∑' a : α, μ a ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hne

theorem tsum_toReal_pmf {α : Type*} (μ : PMF α) :
    ∑' a : α, (μ a).toReal = 1 := by
  have hfin : ∀ a : α, μ a ≠ ⊤ := PMF.apply_ne_top μ
  rw [← ENNReal.tsum_toReal_eq hfin, μ.tsum_coe, ENNReal.toReal_one]

theorem summable_expectedValue (μ : RandAlg) (I : List Item) :
    Summable (fun A : DetAlg => (μ A).toReal * totalValue (A.run I)) := by
  refine Summable.of_nonneg_of_le
    (fun A => mul_nonneg ENNReal.toReal_nonneg (A.totalValue_run_nonneg I))
    (fun A => mul_le_mul_of_nonneg_left (A.totalValue_run_le_optValue I) ENNReal.toReal_nonneg)
    ((summable_toReal_pmf μ).mul_right (optValue I))

theorem expectedValue_eq_toReal_tsum (μ : RandAlg) (I : List Item) :
    μ.expectedValue I = (∑' A : DetAlg, μ A * ENNReal.ofReal (totalValue (A.run I))).toReal := by
  have hfin : ∀ A : DetAlg, μ A * ENNReal.ofReal (totalValue (A.run I)) ≠ ⊤ := fun A =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ A) ENNReal.ofReal_ne_top
  rw [expectedValue, ENNReal.tsum_toReal_eq hfin]
  refine tsum_congr fun A => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (A.totalValue_run_nonneg I)]

theorem expectedValue_nonneg (μ : RandAlg) (I : List Item) : 0 ≤ μ.expectedValue I :=
  tsum_nonneg fun A => mul_nonneg ENNReal.toReal_nonneg (A.totalValue_run_nonneg I)

theorem expectedValue_le_optValue (μ : RandAlg) (I : List Item) :
    μ.expectedValue I ≤ optValue I := by
  calc μ.expectedValue I
      ≤ ∑' A : DetAlg, (μ A).toReal * optValue I :=
        (summable_expectedValue μ I).tsum_le_tsum
          (fun A => mul_le_mul_of_nonneg_left (A.totalValue_run_le_optValue I)
            ENNReal.toReal_nonneg)
          ((summable_toReal_pmf μ).mul_right (optValue I))
    _ = (∑' A : DetAlg, (μ A).toReal) * optValue I := tsum_mul_right
    _ = optValue I := by rw [tsum_toReal_pmf, one_mul]

@[simp]
theorem expectedValue_pure (A : DetAlg) (I : List Item) :
    expectedValue (PMF.pure A) I = totalValue (A.run I) := by
  rw [expectedValue, tsum_eq_single A]
  · simp
  · intro A' hA'
    simp [PMF.pure_apply_of_ne _ _ hA']

theorem expectedValue_map {α : Type*} [Fintype α] (ν : PMF α) (f : α → DetAlg)
    (I : List Item) :
    expectedValue (ν.map f) I = ∑ a : α, (ν a).toReal * totalValue ((f a).run I) := by
  rw [expectedValue_eq_toReal_tsum]
  have htsum := Cslib.Probability.PMF.tsum_map_mul ν f
    (fun A => ENNReal.ofReal (totalValue (A.run I)))
  rw [htsum, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((f a).totalValue_run_nonneg I)]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top ν a) ENNReal.ofReal_ne_top

theorem expectedValue_uniform_two (A₁ A₂ : DetAlg) (I : List Item) :
    expectedValue ((Cslib.Probability.PMF.uniformOfFintype Bool).map
      (fun b => if b then A₁ else A₂)) I =
      (totalValue (A₁.run I) + totalValue (A₂.run I)) / 2 := by
  rw [expectedValue_map, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Strict `c`-competitiveness in expectation for the general problem. -/
def IsCompetitive (μ : RandAlg) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ I : List Item, optValue I ≤ c * μ.expectedValue I

theorem isCompetitive_iff (μ : RandAlg) (c : ℝ) :
    μ.IsCompetitive c ↔ 1 ≤ c ∧ ∀ I : List Item, optValue I ≤ c * μ.expectedValue I :=
  Iff.rfl

theorem IsCompetitive.one_le {μ : RandAlg} {c : ℝ} (h : μ.IsCompetitive c) : 1 ≤ c :=
  h.1

theorem IsCompetitive.bound {μ : RandAlg} {c : ℝ} (h : μ.IsCompetitive c) (I : List Item) :
    optValue I ≤ c * μ.expectedValue I :=
  h.2 I

/-- Strict `c`-competitiveness in expectation for the proportional problem. -/
def IsPropCompetitive (μ : RandAlg) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ I : List Item, IsProportionalInstance I → optValue I ≤ c * μ.expectedValue I

theorem isPropCompetitive_iff (μ : RandAlg) (c : ℝ) :
    μ.IsPropCompetitive c ↔
      1 ≤ c ∧ ∀ I : List Item, IsProportionalInstance I → optValue I ≤ c * μ.expectedValue I :=
  Iff.rfl

theorem IsPropCompetitive.one_le {μ : RandAlg} {c : ℝ} (h : μ.IsPropCompetitive c) : 1 ≤ c :=
  h.1

theorem IsPropCompetitive.bound {μ : RandAlg} {c : ℝ} (h : μ.IsPropCompetitive c)
    {I : List Item} (hI : IsProportionalInstance I) :
    optValue I ≤ c * μ.expectedValue I :=
  h.2 I hI

theorem IsCompetitive.toIsPropCompetitive {μ : RandAlg} {c : ℝ} (h : μ.IsCompetitive c) :
    μ.IsPropCompetitive c :=
  ⟨h.1, fun I _ => h.2 I⟩

theorem isCompetitive_pure_iff (A : DetAlg) (c : ℝ) :
    IsCompetitive (PMF.pure A) c ↔ A.IsCompetitive c := by
  simp [IsCompetitive, DetAlg.IsCompetitive]

/-- The strict competitive ratio in expectation of a randomized algorithm in `ℝ≥0∞`. -/
noncomputable def competitiveRatio (μ : RandAlg) : ℝ≥0∞ :=
  ⨅ (c : ℝ) (_ : μ.IsCompetitive c), ENNReal.ofReal c

/-- The strict competitive ratio in expectation of a randomized algorithm on proportional
instances. -/
noncomputable def propCompetitiveRatio (μ : RandAlg) : ℝ≥0∞ :=
  ⨅ (c : ℝ) (_ : μ.IsPropCompetitive c), ENNReal.ofReal c

theorem competitiveRatio_le_of_isCompetitive {μ : RandAlg} {c : ℝ} (h : μ.IsCompetitive c) :
    μ.competitiveRatio ≤ ENNReal.ofReal c :=
  iInf₂_le c h

theorem le_competitiveRatio_of_forall {μ : RandAlg} {r : ℝ}
    (h : ∀ c : ℝ, μ.IsCompetitive c → r ≤ c) :
    ENNReal.ofReal r ≤ μ.competitiveRatio :=
  le_iInf₂ fun c hc => ENNReal.ofReal_le_ofReal (h c hc)

theorem propCompetitiveRatio_le_of_isPropCompetitive {μ : RandAlg} {c : ℝ}
    (h : μ.IsPropCompetitive c) : μ.propCompetitiveRatio ≤ ENNReal.ofReal c :=
  iInf₂_le c h

theorem le_propCompetitiveRatio_of_forall {μ : RandAlg} {r : ℝ}
    (h : ∀ c : ℝ, μ.IsPropCompetitive c → r ≤ c) :
    ENNReal.ofReal r ≤ μ.propCompetitiveRatio :=
  le_iInf₂ fun c hc => ENNReal.ofReal_le_ofReal (h c hc)

end RandAlg

/-! ### Lemma 1 (`lemma:multiplicity`, `main.tex:191-199`) -/

/-- Auxiliary identity `x · ⌊1 / x⌋ = ⌊1 / x⌋ / (1 / x)` from Lemma 1 (`lemma:multiplicity`,
`main.tex:191-199`). -/
theorem mul_floor_inv_eq_div (x : ℝ) :
    x * (⌊1 / x⌋₊ : ℝ) = (⌊1 / x⌋₊ : ℝ) / (1 / x) := by
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- **Lemma 1** (`lemma:multiplicity`, `main.tex:191-199`): if `0 < x ≤ 1 / n` for `n ≥ 1`, then
`x · ⌊1 / x⌋ = ⌊1 / x⌋ / (1 / x) ≥ n / (n + 1)`. -/
theorem mul_floor_inv_ge {x : ℝ} {n : ℕ} (hx : 0 < x) (hxn : x ≤ 1 / (n : ℝ)) (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) ≤ x * (⌊1 / x⌋₊ : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hinv_ge : (n : ℝ) ≤ 1 / x := (le_div_iff₀ hx).mpr (by
    have := (le_div_iff₀ hn_pos).mp hxn
    linarith)
  have hn_le_floor : n ≤ ⌊1 / x⌋₊ := Nat.le_floor hinv_ge
  have hfloor_lt : 1 / x < (⌊1 / x⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (1 / x)
  have hfloor_pos : (0 : ℝ) < (⌊1 / x⌋₊ : ℝ) + 1 := by positivity
  have hinv_pos : 0 < 1 / x := div_pos zero_lt_one hx
  have h1 : (⌊1 / x⌋₊ : ℝ) / ((⌊1 / x⌋₊ : ℝ) + 1) ≤ (⌊1 / x⌋₊ : ℝ) / (1 / x) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hinv_pos hfloor_lt.le
  have h2 : (n : ℝ) / ((n : ℝ) + 1) ≤ (⌊1 / x⌋₊ : ℝ) / ((⌊1 / x⌋₊ : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hfloor_pos]
    have hcast : (n : ℝ) ≤ (⌊1 / x⌋₊ : ℝ) := Nat.cast_le.mpr hn_le_floor
    nlinarith
  rw [mul_floor_inv_eq_div x]
  exact h2.trans h1

/-- Division form of Lemma 1 (`lemma:multiplicity`, `main.tex:191-199`). -/
theorem div_inv_floor_inv_ge {x : ℝ} {n : ℕ} (hx : 0 < x) (hxn : x ≤ 1 / (n : ℝ)) (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) ≤ (⌊1 / x⌋₊ : ℝ) / (1 / x) := by
  rw [← mul_floor_inv_eq_div x]
  exact mul_floor_inv_ge hx hxn hn

end Papers.arxiv_2509_19914
