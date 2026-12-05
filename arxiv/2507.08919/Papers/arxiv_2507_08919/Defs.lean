module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "Communication complexity
   of pointer chasing via the fixed-set lemma", arXiv:2507.08919,
   https://arxiv.org/abs/2507.08919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise

/-!
# Definitions for pointer chasing and deterministic round protocols

This module defines the $k$-pointer-chasing function, balanced output bits, fixed sets, unfixed
density, pointer liveness, and deterministic $k$-round communication protocols (`BitTree` and
`AlternatingProtocol`) following Emanuele Viola, *Communication complexity of pointer chasing via
the fixed-set lemma* (`arXiv:2507.08919`, `pointer-chasing-fixed-set.tex:48-88`).

## Main definitions

* `Papers.arxiv_2507_08919.chaseFrom`, `Papers.arxiv_2507_08919.chase`: following $k$ pointers
  alternately through arrays $a, b : \mathrm{Fin}\ n \to \mathrm{Fin}\ n$.
* `Papers.arxiv_2507_08919.IsBalancedBit`, `Papers.arxiv_2507_08919.firstBit`,
  `Papers.arxiv_2507_08919.halfBit`, `Papers.arxiv_2507_08919.msb`: balanced Boolean output
  functions on $\mathrm{Fin}\ n$.
* `Papers.arxiv_2507_08919.pointerChasingFrom`, `Papers.arxiv_2507_08919.pointerChasing`:
  the $k$-pointer-chasing Boolean function.
* `Papers.arxiv_2507_08919.IsFixedOn`, `Papers.arxiv_2507_08919.unfixedDensity`,
  `Papers.arxiv_2507_08919.IsAlive`: fixed coordinate sets, unfixed density
  $|A| / n^{n - |F|}$, and the liveness condition $\mathbb{P}_{a \in A}[a[i] = v] < 2 / n$.
* `Papers.arxiv_2507_08919.BitTree`, `Papers.arxiv_2507_08919.AlternatingProtocol`:
  prefix-free binary message trees and deterministic $k$-round two-player protocols where Alice
  speaks first.

## Main results

* `Papers.arxiv_2507_08919.chase_three`: verifies the paper's example
  $b[a[b[a[0]]]]$ for $3$-pointer chasing.
* `Papers.arxiv_2507_08919.isBalancedBit_firstBit`,
  `Papers.arxiv_2507_08919.isBalancedBit_halfBit`,
  `Papers.arxiv_2507_08919.isBalancedBit_msb`: standard first-bit functions are balanced.
* `Papers.arxiv_2507_08919.AlternatingProtocol.firstNeed_le_two_mul_comm`,
  `Papers.arxiv_2507_08919.AlternatingProtocol.secondNeed_le_two_mul_comm`,
  `Papers.arxiv_2507_08919.AlternatingProtocol.firstNeed_le_comm_add`,
  `Papers.arxiv_2507_08919.AlternatingProtocol.secondNeed_le_comm_add`: structural bounds
  relating two-sided round-elimination budgets to total communication.
-/

public section

namespace Papers.arxiv_2507_08919

open Cslib

/-! ### Pointer chasing -/

/-- Follow `k` pointers starting at `a p₀`, alternating between arrays `a` and `b`.
For `k = 0`, this returns `a p₀`; for `k = 1`, `b (a p₀)`; for `k = 3`, `b (a (b (a p₀)))`. -/
def chaseFrom {n : ℕ} (p₀ : Fin n) :
    ℕ → (Fin n → Fin n) → (Fin n → Fin n) → Fin n
  | 0, a, _ => a p₀
  | k + 1, a, b => chaseFrom (a p₀) k b a

@[simp] theorem chaseFrom_zero {n : ℕ} (p₀ : Fin n) (a b : Fin n → Fin n) :
    chaseFrom p₀ 0 a b = a p₀ := by
  simp only [chaseFrom]

@[simp] theorem chaseFrom_succ {n : ℕ} (p₀ : Fin n) (k : ℕ) (a b : Fin n → Fin n) :
    chaseFrom p₀ (k + 1) a b = chaseFrom (a p₀) k b a := by
  simp only [chaseFrom]

/-- Follow `k` pointers starting at `a 0`, alternating between `a` and `b`. -/
def chase {n : ℕ} (hn : 0 < n) (k : ℕ) (a b : Fin n → Fin n) : Fin n :=
  chaseFrom ⟨0, hn⟩ k a b

@[simp] theorem chase_zero {n : ℕ} (hn : 0 < n) (a b : Fin n → Fin n) :
    chase hn 0 a b = a ⟨0, hn⟩ := by
  simp only [chase, chaseFrom_zero]

theorem chase_one {n : ℕ} (hn : 0 < n) (a b : Fin n → Fin n) :
    chase hn 1 a b = b (a ⟨0, hn⟩) := by
  simp only [chase, chaseFrom_succ, chaseFrom_zero]

theorem chase_two {n : ℕ} (hn : 0 < n) (a b : Fin n → Fin n) :
    chase hn 2 a b = a (b (a ⟨0, hn⟩)) := by
  simp only [chase, chaseFrom_succ, chaseFrom_zero]

/-- Verification of the paper's `3`-pointer chasing example: `b[a[b[a[0]]]]`. -/
theorem chase_three {n : ℕ} (hn : 0 < n) (a b : Fin n → Fin n) :
    chase hn 3 a b = b (a (b (a ⟨0, hn⟩))) := by
  simp only [chase, chaseFrom_succ, chaseFrom_zero]

/-! ### Balanced output bits -/

/-- A Boolean function on `Fin n` is balanced if each fiber has size at most `n / 2`.
Since the two fibers partition `Fin n`, this implies `n` is even and both fibers have size `n / 2`.
-/
def IsBalancedBit {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∀ c : Bool, 2 * (Finset.univ.filter (fun v : Fin n ↦ f v = c)).card ≤ n

/-- Fiber size bound extracted from `IsBalancedBit`. -/
theorem IsBalancedBit.two_mul_card_le {n : ℕ} {f : Fin n → Bool}
    (h : IsBalancedBit f) (c : Bool) :
    2 * (Finset.univ.filter (fun v : Fin n ↦ f v = c)).card ≤ n :=
  h c

/-- The least-significant bit (`bit 0`) of a pointer in `Fin n`. -/
def firstBit {n : ℕ} (v : Fin n) : Bool :=
  Nat.testBit v.val 0

/-- The upper-half indicator `decide (n / 2 ≤ v)` of a pointer in `Fin n`. When `n = 2 ^ (m + 1)`,
this coincides with the most-significant bit `msb m`. -/
def halfBit (n : ℕ) (v : Fin n) : Bool :=
  decide (n / 2 ≤ v.val)

/-- The most-significant bit (`bit m`) of a pointer in `Fin (2 ^ (m + 1))`. -/
def msb (m : ℕ) (v : Fin (2 ^ (m + 1))) : Bool :=
  Nat.testBit v.val m

private theorem isBalancedBit_of_involution {n : ℕ} {f : Fin n → Bool}
    (τ : Fin n → Fin n) (hinv : Function.Involutive τ) (hflip : ∀ v, f (τ v) = !f v) :
    IsBalancedBit f := by
  intro c
  have hcard : (Finset.univ.filter (fun v : Fin n ↦ f v = c)).card =
      (Finset.univ.filter (fun v : Fin n ↦ f v = !c)).card := by
    refine Finset.card_bij (fun v _ ↦ τ v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hflip, hv]
    · intro v₁ _ v₂ _ h
      exact hinv.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨τ w, ?_, hinv w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip, hw, Bool.not_not]
  have hsum : (Finset.univ.filter (fun v : Fin n ↦ f v = c)).card +
      (Finset.univ.filter (fun v : Fin n ↦ f v = !c)).card = n := by
    have hcomp : Finset.univ.filter (fun v : Fin n ↦ f v = !c) =
        Finset.univ.filter (fun v : Fin n ↦ ¬(f v = c)) := by
      ext v
      cases f v <;> cases c <;> simp
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  omega

/-- For even `n`, the least-significant bit `firstBit` is balanced. -/
theorem isBalancedBit_firstBit {n : ℕ} (heven : Even n) :
    IsBalancedBit (firstBit (n := n)) := by
  obtain ⟨m, rfl⟩ := heven
  refine isBalancedBit_of_involution
    (fun v : Fin (m + m) ↦ ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by
      split_ifs <;> omega⟩)
    (fun v ↦ ?_) (fun v ↦ ?_)
  · apply Fin.ext
    dsimp only
    split_ifs <;> omega
  · simp only [firstBit, Nat.testBit_zero]
    split_ifs with h
    · have h1 : (v.val + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : v.val % 2 = 1 := by omega
      have h2 : (v.val - 1) % 2 = 0 := by omega
      simp [h1, h2]

/-- For even `n`, the half-split bit `halfBit n` is balanced. -/
theorem isBalancedBit_halfBit {n : ℕ} (heven : Even n) :
    IsBalancedBit (halfBit n) := by
  obtain ⟨m, rfl⟩ := heven
  refine isBalancedBit_of_involution
    (fun v : Fin (m + m) ↦ ⟨if v.val < m then v.val + m else v.val - m, by
      split_ifs <;> omega⟩)
    (fun v ↦ ?_) (fun v ↦ ?_)
  · apply Fin.ext
    dsimp only
    split_ifs <;> omega
  · simp only [halfBit]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    split_ifs with h
    · have h1 : m ≤ v.val + m := by omega
      have h2 : ¬(m ≤ v.val) := by omega
      simp [h1, h2]
    · have h1 : ¬(m ≤ v.val - m) := by omega
      have h2 : m ≤ v.val := by omega
      simp [h1, h2]

/-- On `Fin (2 ^ (m + 1))`, the most-significant bit coincides with `halfBit`. -/
theorem msb_eq_halfBit (m : ℕ) (v : Fin (2 ^ (m + 1))) :
    msb m v = halfBit (2 ^ (m + 1)) v := by
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hhalf : 2 ^ (m + 1) / 2 = 2 ^ m := by
    rw [hpow, Nat.mul_div_left _ (by omega)]
  have hlt : v.val < 2 ^ m * 2 := hpow ▸ v.isLt
  have hq : v.val / 2 ^ m < 2 := Nat.div_lt_of_lt_mul hlt
  have htest : Nat.testBit v.val m = decide ((v.val / 2 ^ m) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases hmod : (v.val / 2 ^ m) % 2 with
    | zero => rfl
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      rfl
  rw [msb, halfBit, hhalf, htest]
  by_cases hv : 2 ^ m ≤ v.val
  · have hdiv : v.val / 2 ^ m = 1 := by
      have hge : 1 ≤ v.val / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by simpa)
      omega
    simp [hv, hdiv]
  · have hdiv : v.val / 2 ^ m = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hv)
    simp [hv, hdiv]

/-- For every `m`, the most-significant bit `msb m` on `Fin (2 ^ (m + 1))` is balanced. -/
theorem isBalancedBit_msb (m : ℕ) : IsBalancedBit (msb m) := by
  have hev : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  simpa only [funext (msb_eq_halfBit m)] using isBalancedBit_halfBit hev

/-- The `k`-pointer-chasing function starting at `p₀` with output bit `f`. -/
def pointerChasingFrom {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n) (k : ℕ)
    (a b : Fin n → Fin n) : Bool :=
  f (chaseFrom p₀ k a b)

@[simp] theorem pointerChasingFrom_zero {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n)
    (a b : Fin n → Fin n) : pointerChasingFrom f p₀ 0 a b = f (a p₀) := by
  simp only [pointerChasingFrom, chaseFrom_zero]

@[simp] theorem pointerChasingFrom_succ {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n) (k : ℕ)
    (a b : Fin n → Fin n) :
    pointerChasingFrom f p₀ (k + 1) a b = pointerChasingFrom f (a p₀) k b a := by
  simp only [pointerChasingFrom, chaseFrom_succ]

/-- The `k`-pointer-chasing function starting at `a 0` with output bit `f`. -/
def pointerChasing {n : ℕ} (f : Fin n → Bool) (hn : 0 < n) (k : ℕ)
    (a b : Fin n → Fin n) : Bool :=
  pointerChasingFrom f ⟨0, hn⟩ k a b

theorem pointerChasing_eq_from {n : ℕ} (f : Fin n → Bool) (hn : 0 < n) (k : ℕ)
    (a b : Fin n → Fin n) :
    pointerChasing f hn k a b = pointerChasingFrom f ⟨0, hn⟩ k a b := by
  simp only [pointerChasing]

/-! ### Fixed sets, unfixed density, and liveness -/

/-- A subset `A` of arrays `ι → α` is fixed on `F` if every coordinate `i ∈ F` takes a constant
value across `A` (`pointer-chasing-fixed-set.tex:80`). -/
def IsFixedOn {ι α : Type*} (A : Finset (ι → α)) (F : Finset ι) : Prop :=
  ∀ i ∈ F, ∃ v : α, ∀ a ∈ A, a i = v

/-- Extract the constant value at a fixed coordinate `i ∈ F`. -/
theorem IsFixedOn.exists_const {ι α : Type*} {A : Finset (ι → α)} {F : Finset ι}
    (h : IsFixedOn A F) {i : ι} (hi : i ∈ F) : ∃ v : α, ∀ a ∈ A, a i = v :=
  h i hi

/-- Monotonicity of `IsFixedOn` under shrinking `A` and `F`. -/
theorem IsFixedOn.mono {ι α : Type*} {A A' : Finset (ι → α)} {F F' : Finset ι}
    (h : IsFixedOn A F) (hA : A' ⊆ A) (hF : F' ⊆ F) : IsFixedOn A' F' := by
  intro i hi
  obtain ⟨v, hv⟩ := h i (hF hi)
  exact ⟨v, fun a ha ↦ hv a (hA ha)⟩

/-- Any set of arrays is fixed on the empty set of coordinates. -/
theorem isFixedOn_empty {ι α : Type*} (A : Finset (ι → α)) : IsFixedOn A ∅ :=
  fun _ hi ↦ absurd hi (Finset.notMem_empty _)

/-- Filtering `A` to arrays with `a i = v` extends the fixed coordinate set by `i`. -/
theorem IsFixedOn.insert_filter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {A : Finset (ι → α)} {F : Finset ι} (h : IsFixedOn A F) (i : ι) (v : α) :
    IsFixedOn (A.filter (fun a ↦ a i = v)) (insert i F) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hjF
  · exact ⟨v, fun a ha ↦ (Finset.mem_filter.mp ha).2⟩
  · obtain ⟨w, hw⟩ := h j hjF
    exact ⟨w, fun a ha ↦ hw a (Finset.mem_filter.mp ha).1⟩

/-- The unfixed density `|A| / |α| ^ (|ι| - |F|)` of `A` relative to fixed coordinates `F`
(`pointer-chasing-fixed-set.tex:83`). -/
noncomputable def unfixedDensity {ι α : Type*} [Fintype ι] [Fintype α]
    (A : Finset (ι → α)) (F : Finset ι) : ℝ :=
  (A.card : ℝ) / (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card)

theorem unfixedDensity_eq {ι α : Type*} [Fintype ι] [Fintype α]
    (A : Finset (ι → α)) (F : Finset ι) :
    unfixedDensity A F = (A.card : ℝ) / (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card) := by
  simp only [unfixedDensity]

/-- Coordinate `i` is `c`-alive in `A` if `A` is nonempty and every value `v : α` appears at
coordinate `i` with uniform probability strictly less than `c / |α|`. -/
def IsAliveWith {ι α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (A : Finset (ι → α)) (i : ι) : Prop :=
  A.Nonempty ∧
    ∀ v : α, ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) <
      c / (Fintype.card α : ℝ)

/-- Construct `IsAliveWith c A i` from nonemptiness and the fiber probability bound. -/
theorem IsAliveWith.mk {ι α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} {A : Finset (ι → α)} {i : ι} (hne : A.Nonempty)
    (hprob : ∀ v : α, ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) <
      c / (Fintype.card α : ℝ)) : IsAliveWith c A i :=
  ⟨hne, hprob⟩

/-- A set with a `c`-alive coordinate is nonempty. -/
theorem IsAliveWith.nonempty {ι α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} {A : Finset (ι → α)} {i : ι} (h : IsAliveWith c A i) : A.Nonempty :=
  h.1

/-- Uniform fiber probability bound at a `c`-alive coordinate. -/
theorem IsAliveWith.prob_lt {ι α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} {A : Finset (ι → α)} {i : ι} (h : IsAliveWith c A i) (v : α) :
    ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) < c / (Fintype.card α : ℝ) :=
  h.2 v

/-- Coordinate `i` is alive in `A` if `A` is nonempty and
`ℙ_{a ∈ A}[a[i] = v] < 2 / |α|` for every `v : α` (`pointer-chasing-fixed-set.tex:86-87`). -/
def IsAlive {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (ι → α)) (i : ι) : Prop :=
  IsAliveWith 2 A i

/-- Equivalence between `IsAlive` and `IsAliveWith 2`. -/
theorem isAlive_iff_isAliveWith {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (ι → α)) (i : ι) :
    IsAlive A i ↔ IsAliveWith 2 A i := by
  simp only [IsAlive]

/-- Construct `IsAlive A i` from nonemptiness and the `2 / |α|` fiber bound. -/
theorem IsAlive.mk {ι α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {i : ι} (hne : A.Nonempty)
    (hprob : ∀ v : α, ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) <
      2 / (Fintype.card α : ℝ)) : IsAlive A i :=
  ⟨hne, hprob⟩

/-- A set with an alive coordinate is nonempty. -/
theorem IsAlive.nonempty {ι α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {i : ι} (h : IsAlive A i) : A.Nonempty :=
  h.1

/-- Uniform fiber probability bound `< 2 / |α|` at an alive coordinate. -/
theorem IsAlive.prob_lt {ι α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {i : ι} (h : IsAlive A i) (v : α) :
    ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) < 2 / (Fintype.card α : ℝ) :=
  h.2 v

theorem isAlive_iff {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (ι → α)) (i : ι) :
    IsAlive A i ↔ A.Nonempty ∧
      ∀ v : α, ((A.filter (fun a ↦ a i = v)).card : ℝ) / (A.card : ℝ) <
        2 / (Fintype.card α : ℝ) := by
  simp only [IsAlive, IsAliveWith]

/-! ### Prefix-free binary message trees and alternating `k`-round protocols -/

/-- A binary decision tree representing one round of bits sent by a player holding `x : X`,
terminating in a continuation of type `α`. -/
inductive BitTree (X α : Type*) where
  /-- Stop sending bits and continue with `val`. -/
  | leaf (val : α)
  /-- Send `bit x` and continue down `ifFalse` or `ifTrue`. -/
  | branch (bit : X → Bool) (ifFalse ifTrue : BitTree X α)

namespace BitTree

variable {X α : Type*}

/-- Evaluate a message tree on input `x : X` to obtain the continuation at the reached leaf. -/
def eval : BitTree X α → X → α
  | .leaf a, _ => a
  | .branch bit t₀ t₁, x => cond (bit x) (t₁.eval x) (t₀.eval x)

@[simp] theorem eval_leaf (a : α) (x : X) : (leaf a : BitTree X α).eval x = a := by
  simp only [eval]

@[simp] theorem eval_branch (bit : X → Bool) (t₀ t₁ : BitTree X α) (x : X) :
    (branch bit t₀ t₁).eval x = cond (bit x) (t₁.eval x) (t₀.eval x) := by
  simp only [eval]

/-- Maximum number of bits sent by the tree on any branch. -/
def depth : BitTree X α → ℕ
  | .leaf _ => 0
  | .branch _ t₀ t₁ => max t₀.depth t₁.depth + 1

@[simp] theorem depth_leaf (a : α) : (leaf a : BitTree X α).depth = 0 := by
  simp only [depth]

@[simp] theorem depth_branch (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  simp only [depth]

/-- Maximum of `f` over all leaves of the tree. -/
def maxWith (f : α → ℕ) : BitTree X α → ℕ
  | .leaf a => f a
  | .branch _ t₀ t₁ => max (t₀.maxWith f) (t₁.maxWith f)

@[simp] theorem maxWith_leaf (f : α → ℕ) (a : α) :
    (leaf a : BitTree X α).maxWith f = f a := by
  simp only [maxWith]

@[simp] theorem maxWith_branch (f : α → ℕ) (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).maxWith f = max (t₀.maxWith f) (t₁.maxWith f) := by
  simp only [maxWith]

/-- Maximum of `depth(leaf) + f(leaf)` over all leaves of the tree. -/
def maxDepthAdd (f : α → ℕ) : BitTree X α → ℕ
  | .leaf a => f a
  | .branch _ t₀ t₁ => max (t₀.maxDepthAdd f) (t₁.maxDepthAdd f) + 1

@[simp] theorem maxDepthAdd_leaf (f : α → ℕ) (a : α) :
    (leaf a : BitTree X α).maxDepthAdd f = f a := by
  simp only [maxDepthAdd]

@[simp] theorem maxDepthAdd_branch (f : α → ℕ) (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).maxDepthAdd f = max (t₀.maxDepthAdd f) (t₁.maxDepthAdd f) + 1 := by
  simp only [maxDepthAdd]

/-- Whether the tree sends at least one bit (is not an immediate leaf). -/
def IsBranch : BitTree X α → Prop
  | .leaf _ => False
  | .branch _ _ _ => True

@[simp] theorem isBranch_leaf (a : α) : ¬(leaf a : BitTree X α).IsBranch := by
  simp only [IsBranch, not_false_eq_true]

@[simp] theorem isBranch_branch (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).IsBranch := by
  simp only [IsBranch]

/-- Predicate holding when every leaf of the tree satisfies `P`. -/
def All (P : α → Prop) : BitTree X α → Prop
  | .leaf a => P a
  | .branch _ t₀ t₁ => t₀.All P ∧ t₁.All P

@[simp] theorem all_leaf (P : α → Prop) (a : α) :
    (leaf a : BitTree X α).All P ↔ P a := by
  simp only [All]

theorem all_branch (P : α → Prop) (bit : X → Bool) (t₀ t₁ : BitTree X α) :
    (branch bit t₀ t₁).All P ↔ t₀.All P ∧ t₁.All P := by
  simp only [All]

/-- `T.HasLeaf d a` means `a` occurs as a leaf of `T` at depth `d`. -/
inductive HasLeaf : BitTree X α → ℕ → α → Prop
  /-- A leaf sits at depth `0`. -/
  | leaf (a : α) : HasLeaf (.leaf a) 0 a
  /-- Descend into the `false` subtree. -/
  | left (bit : X → Bool) {t₀ t₁ : BitTree X α} {d : ℕ} {a : α} :
      HasLeaf t₀ d a → HasLeaf (.branch bit t₀ t₁) (d + 1) a
  /-- Descend into the `true` subtree. -/
  | right (bit : X → Bool) {t₀ t₁ : BitTree X α} {d : ℕ} {a : α} :
      HasLeaf t₁ d a → HasLeaf (.branch bit t₀ t₁) (d + 1) a

theorem HasLeaf.one_le_of_isBranch {T : BitTree X α} {d : ℕ} {a : α}
    (h : T.HasLeaf d a) (hb : T.IsBranch) : 1 ≤ d := by
  cases h with
  | leaf => exact hb.elim
  | left => omega
  | right => omega

theorem HasLeaf.le_maxWith {T : BitTree X α} {d : ℕ} {a : α}
    (h : T.HasLeaf d a) (f : α → ℕ) : f a ≤ T.maxWith f := by
  induction h with
  | leaf => exact le_rfl
  | left _ _ ih => exact ih.trans (le_max_left _ _)
  | right _ _ ih => exact ih.trans (le_max_right _ _)

theorem HasLeaf.add_le_maxDepthAdd {T : BitTree X α} {d : ℕ} {a : α}
    (h : T.HasLeaf d a) (f : α → ℕ) : d + f a ≤ T.maxDepthAdd f := by
  induction h with
  | leaf => simp
  | @left _ t₀ t₁ _ _ _ ih =>
    simp only [maxDepthAdd_branch]
    have := le_max_left (t₀.maxDepthAdd f) (t₁.maxDepthAdd f)
    omega
  | @right _ t₀ t₁ _ _ _ ih =>
    simp only [maxDepthAdd_branch]
    have := le_max_right (t₀.maxDepthAdd f) (t₁.maxDepthAdd f)
    omega

theorem HasLeaf.all {T : BitTree X α} {d : ℕ} {a : α} {P : α → Prop}
    (h : T.HasLeaf d a) (hP : T.All P) : P a := by
  induction h with
  | leaf => exact hP
  | left _ _ ih => exact ih hP.1
  | right _ _ ih => exact ih hP.2

theorem maxWith_mono {f g : α → ℕ} (h : ∀ a, f a ≤ g a) (T : BitTree X α) :
    T.maxWith f ≤ T.maxWith g := by
  induction T with
  | leaf a => exact h a
  | branch _ _ _ ih₀ ih₁ => exact max_le_max ih₀ ih₁

theorem maxDepthAdd_mono {f g : α → ℕ} (h : ∀ a, f a ≤ g a) (T : BitTree X α) :
    T.maxDepthAdd f ≤ T.maxDepthAdd g := by
  induction T with
  | leaf a => exact h a
  | branch _ _ _ ih₀ ih₁ => exact Nat.succ_le_succ (max_le_max ih₀ ih₁)

theorem maxWith_le_of_all {P : α → Prop} {f g : α → ℕ}
    (h : ∀ a, P a → f a ≤ g a) {T : BitTree X α} (hT : T.All P) :
    T.maxWith f ≤ T.maxWith g := by
  induction T with
  | leaf a => exact h a hT
  | branch _ _ _ ih₀ ih₁ => exact max_le_max (ih₀ hT.1) (ih₁ hT.2)

theorem maxDepthAdd_le_of_all {P : α → Prop} {f g : α → ℕ}
    (h : ∀ a, P a → f a ≤ g a) {T : BitTree X α} (hT : T.All P) :
    T.maxDepthAdd f ≤ T.maxDepthAdd g := by
  induction T with
  | leaf a => exact h a hT
  | branch _ _ _ ih₀ ih₁ => exact Nat.succ_le_succ (max_le_max (ih₀ hT.1) (ih₁ hT.2))

theorem maxDepthAdd_add_const (f : α → ℕ) (c : ℕ) (T : BitTree X α) :
    T.maxDepthAdd (fun a ↦ f a + c) = T.maxDepthAdd f + c := by
  induction T with
  | leaf a => simp only [maxDepthAdd_leaf]
  | branch _ _ _ ih₀ ih₁ =>
    simp only [maxDepthAdd_branch, ih₀, ih₁]
    omega

theorem maxWith_add_const (f : α → ℕ) (c : ℕ) (T : BitTree X α) :
    T.maxWith (fun a ↦ f a + c) = T.maxWith f + c := by
  induction T with
  | leaf a => simp only [maxWith_leaf]
  | branch _ _ _ ih₀ ih₁ =>
    simp only [maxWith_branch, ih₀, ih₁]
    omega

theorem maxWith_le_maxDepthAdd (f : α → ℕ) (T : BitTree X α) :
    T.maxWith f ≤ T.maxDepthAdd f := by
  induction T with
  | leaf a => exact le_rfl
  | branch _ _ _ ih₀ ih₁ =>
    simp only [maxWith_branch, maxDepthAdd_branch]
    omega

theorem maxDepthAdd_two_mul_le (f : α → ℕ) (T : BitTree X α) :
    T.maxDepthAdd (fun a ↦ 2 * f a) ≤ 2 * T.maxDepthAdd f := by
  induction T with
  | leaf a => exact le_rfl
  | branch _ _ _ ih₀ ih₁ =>
    simp only [maxDepthAdd_branch]
    omega

theorem maxWith_two_add_two_mul_le (f : α → ℕ) {T : BitTree X α} (hb : T.IsBranch) :
    T.maxWith (fun a ↦ 2 + 2 * f a) ≤ 2 * T.maxDepthAdd f := by
  cases T with
  | leaf => exact hb.elim
  | branch _ t₀ t₁ =>
    have h₀ : t₀.maxWith (fun a ↦ 2 * f a) ≤ 2 * t₀.maxDepthAdd f :=
      (maxWith_le_maxDepthAdd _ t₀).trans (maxDepthAdd_two_mul_le f t₀)
    have h₁ : t₁.maxWith (fun a ↦ 2 * f a) ≤ 2 * t₁.maxDepthAdd f :=
      (maxWith_le_maxDepthAdd _ t₁).trans (maxDepthAdd_two_mul_le f t₁)
    have hm : ∀ t : BitTree X α,
        t.maxWith (fun a ↦ 2 + 2 * f a) = t.maxWith (fun a ↦ 2 * f a) + 2 := by
      intro t
      simpa only [add_comm] using maxWith_add_const (fun a ↦ 2 * f a) 2 t
    simp only [maxWith_branch, maxDepthAdd_branch, hm]
    omega

/-- Embed a fixed-length `t`-bit message function `send : X → BitString t` and continuation
`cont : BitString t → α` as a `BitTree`. -/
def ofBitString : (t : ℕ) → (X → BitString t) → (BitString t → α) → BitTree X α
  | 0, _, cont => .leaf (cont Fin.elim0)
  | t + 1, send, cont => .branch (fun x ↦ send x 0)
      (ofBitString t (fun x ↦ Fin.tail (send x)) (fun m ↦ cont (Fin.cons false m)))
      (ofBitString t (fun x ↦ Fin.tail (send x)) (fun m ↦ cont (Fin.cons true m)))

@[simp] theorem eval_ofBitString (t : ℕ) (send : X → BitString t) (cont : BitString t → α)
    (x : X) : (ofBitString t send cont).eval x = cont (send x) := by
  induction t with
  | zero => rw [ofBitString, eval_leaf, Subsingleton.elim (send x) Fin.elim0]
  | succ t ih =>
    simp only [ofBitString, eval_branch, ih]
    conv_rhs => rw [← Fin.cons_self_tail (send x)]
    cases send x 0 <;> rfl

theorem isBranch_ofBitString {t : ℕ} (ht : 1 ≤ t) (send : X → BitString t)
    (cont : BitString t → α) : (ofBitString t send cont).IsBranch := by
  cases t with
  | zero => omega
  | succ t => simp [ofBitString]

theorem all_ofBitString {P : α → Prop} {t : ℕ} (send : X → BitString t)
    (cont : BitString t → α) (h : ∀ m, P (cont m)) :
    (ofBitString t send cont).All P := by
  induction t with
  | zero => simpa only [ofBitString, all_leaf] using h Fin.elim0
  | succ t ih =>
    rw [ofBitString, all_branch]
    exact ⟨ih _ _ (fun m ↦ h _), ih _ _ (fun m ↦ h _)⟩

theorem maxDepthAdd_ofBitString_const {t d : ℕ} {f : α → ℕ} (send : X → BitString t)
    (cont : BitString t → α) (h : ∀ m, f (cont m) = d) :
    (ofBitString t send cont).maxDepthAdd f = t + d := by
  induction t with
  | zero => simpa only [ofBitString, maxDepthAdd_leaf, zero_add] using h Fin.elim0
  | succ t ih =>
    simp only [ofBitString, maxDepthAdd_branch,
      ih (fun x ↦ Fin.tail (send x)) (fun m ↦ cont (Fin.cons false m))
        (fun m ↦ h (Fin.cons false m)),
      ih (fun x ↦ Fin.tail (send x)) (fun m ↦ cont (Fin.cons true m))
        (fun m ↦ h (Fin.cons true m)), max_self]
    omega

theorem maxDepthAdd_ofBitString_le {t d : ℕ} {f : α → ℕ} {send : X → BitString t}
    {cont : BitString t → α} (h : ∀ m, f (cont m) ≤ d) :
    (ofBitString t send cont).maxDepthAdd f ≤ t + d := by
  induction t generalizing d with
  | zero => simpa [ofBitString] using h _
  | succ t ih =>
    simp only [ofBitString, maxDepthAdd_branch]
    have h₀ := ih (cont := fun m ↦ cont (Fin.cons false m))
      (send := fun x ↦ Fin.tail (send x)) (fun m ↦ h _)
    have h₁ := ih (cont := fun m ↦ cont (Fin.cons true m))
      (send := fun x ↦ Fin.tail (send x)) (fun m ↦ h _)
    omega

end BitTree

universe u w

/-- A deterministic `k`-round two-player communication protocol with outputs in `Z` where the player
holding `X` goes first and the player holding `Y` goes second
(`pointer-chasing-fixed-set.tex:54-60`).
At `k = 0`, the first player outputs a function `X → Z` with no communication.
At `k + 1`, the first player sends a binary message tree (`BitTree`) whose leaves are `k`-round
protocols with the players swapped. -/
@[expose] def AlternatingProtocol : (X Y : Type u) → (Z : Type w) → ℕ → Type (max u w)
  | X, _, Z, 0 => X → Z
  | X, Y, Z, k + 1 => BitTree X (AlternatingProtocol Y X Z k)

namespace AlternatingProtocol

variable {X Y : Type u} {Z : Type w}

/-- Construct a `0`-round protocol where the first speaker outputs `out x` with no communication. -/
def output (out : X → Z) : AlternatingProtocol X Y Z 0 :=
  out

/-- Construct a `(k + 1)`-round protocol where the first speaker sends message tree `msg`. -/
def round {k : ℕ} (msg : BitTree X (AlternatingProtocol Y X Z k)) :
    AlternatingProtocol X Y Z (k + 1) :=
  msg

/-- Output of a `k`-round protocol when the first speaker holds `x : X` and the second holds
`y : Y`. -/
def run : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → X → Y → Z
  | _, _, 0, out, x, _ => out x
  | _, _, _ + 1, msg, x, y => run (msg.eval x) y x

@[simp] theorem run_output (out : X → Z) (x : X) (y : Y) :
    (output (Y := Y) out).run x y = out x := by
  simp only [output, run]

theorem run_zero (P : AlternatingProtocol X Y Z 0) (x : X) (y : Y) :
    P.run x y = P x := by
  simp only [run]

@[simp] theorem run_round {k : ℕ} (msg : BitTree X (AlternatingProtocol Y X Z k))
    (x : X) (y : Y) : (round msg).run x y = (msg.eval x).run y x := by
  simp only [round, run]

theorem run_succ {k : ℕ} (P : AlternatingProtocol X Y Z (k + 1)) (x : X) (y : Y) :
    P.run x y = (BitTree.eval P x).run y x := by
  simp only [run]

/-- Worst-case total number of bits communicated across all `k` rounds. -/
def comm : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
  | _, _, 0, _ => 0
  | _, _, _ + 1, msg => msg.maxDepthAdd comm

@[simp] theorem comm_output (out : X → Z) :
    (output (Y := Y) out).comm = 0 := by
  simp only [comm]

@[simp] theorem comm_round {k : ℕ} (msg : BitTree X (AlternatingProtocol Y X Z k)) :
    (round msg).comm = msg.maxDepthAdd comm := by
  simp only [round, comm]

/-- Every round sends at least one bit (no empty `0`-bit rounds). -/
def NonEmptyRounds : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → Prop
  | _, _, 0, _ => True
  | _, _, _ + 1, msg => msg.IsBranch ∧ msg.All NonEmptyRounds

@[simp] theorem nonEmptyRounds_output (out : X → Z) :
    (output (Y := Y) out).NonEmptyRounds := by
  simp only [NonEmptyRounds]

theorem nonEmptyRounds_round {k : ℕ} (msg : BitTree X (AlternatingProtocol Y X Z k)) :
    (round msg).NonEmptyRounds ↔ msg.IsBranch ∧ msg.All NonEmptyRounds := by
  simp only [round, NonEmptyRounds]

/-- Construct a `(k + 1)`-round protocol whose first message has fixed bit-length `t`. -/
def fixedRound {k : ℕ} (t : ℕ) (send : X → BitString t)
    (cont : BitString t → AlternatingProtocol Y X Z k) : AlternatingProtocol X Y Z (k + 1) :=
  round (BitTree.ofBitString t send cont)

@[simp] theorem run_fixedRound {k : ℕ} (t : ℕ) (send : X → BitString t)
    (cont : BitString t → AlternatingProtocol Y X Z k) (x : X) (y : Y) :
    (fixedRound t send cont).run x y = (cont (send x)).run y x := by
  simp only [fixedRound, run_round, BitTree.eval_ofBitString]

theorem comm_fixedRound_le {k t d : ℕ} (send : X → BitString t)
    (cont : BitString t → AlternatingProtocol Y X Z k) (h : ∀ m, (cont m).comm ≤ d) :
    (fixedRound t send cont).comm ≤ t + d := by
  simpa only [fixedRound, comm_round] using BitTree.maxDepthAdd_ofBitString_le h

theorem comm_fixedRound_const {k t d : ℕ} (send : X → BitString t)
    (cont : BitString t → AlternatingProtocol Y X Z k) (h : ∀ m, (cont m).comm = d) :
    (fixedRound t send cont).comm = t + d := by
  simpa only [fixedRound, comm_round] using BitTree.maxDepthAdd_ofBitString_const send cont h

theorem nonEmptyRounds_fixedRound {k t : ℕ} (ht : 1 ≤ t) (send : X → BitString t)
    (cont : BitString t → AlternatingProtocol Y X Z k) (h : ∀ m, (cont m).NonEmptyRounds) :
    (fixedRound t send cont).NonEmptyRounds := by
  rw [fixedRound, nonEmptyRounds_round]
  exact ⟨BitTree.isBranch_ofBitString ht send cont, BitTree.all_ofBitString send cont h⟩

mutual
  /-- Round-elimination density budget required on the first speaker's input set (`B`). -/
  def firstNeed : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
    | _, _, 0, _ => 0
    | _, _, _ + 1, msg => msg.maxDepthAdd secondNeed

  /-- Round-elimination density budget required on the second player's input set (`A`). -/
  def secondNeed : {X Y : Type u} → {k : ℕ} → AlternatingProtocol X Y Z k → ℕ
    | _, _, 0, _ => 0
    | _, _, 1, _ => 0
    | _, _, _ + 2, msg => msg.maxWith (fun q ↦ 2 + firstNeed q)
end

@[simp] theorem firstNeed_output (out : X → Z) :
    (output (Y := Y) out).firstNeed = 0 := by
  simp only [firstNeed]

@[simp] theorem firstNeed_round {k : ℕ} (msg : BitTree X (AlternatingProtocol Y X Z k)) :
    (round msg).firstNeed = msg.maxDepthAdd secondNeed := by
  simp only [round, firstNeed]

theorem firstNeed_succ {k : ℕ} (P : AlternatingProtocol X Y Z (k + 1)) :
    P.firstNeed = BitTree.maxDepthAdd secondNeed P := by
  simp only [firstNeed]

@[simp] theorem secondNeed_output (out : X → Z) :
    (output (Y := Y) out).secondNeed = 0 := by
  simp only [secondNeed]

@[simp] theorem secondNeed_round_zero (msg : BitTree X (AlternatingProtocol Y X Z 0)) :
    (round msg).secondNeed = 0 := by
  simp only [secondNeed]

@[simp] theorem secondNeed_round_succ {k : ℕ}
    (msg : BitTree X (AlternatingProtocol Y X Z (k + 1))) :
    (round msg).secondNeed = msg.maxWith (fun q ↦ 2 + q.firstNeed) := by
  simp only [round, secondNeed]

theorem secondNeed_succ_succ {k : ℕ} (P : AlternatingProtocol X Y Z (k + 2)) :
    P.secondNeed = BitTree.maxWith (fun q ↦ 2 + q.firstNeed) P := by
  simp only [secondNeed]

private theorem need_le_two_mul_comm_aux :
    ∀ {k : ℕ} {X Y : Type u} (P : AlternatingProtocol X Y Z k),
      P.NonEmptyRounds → P.firstNeed ≤ 2 * P.comm ∧ P.secondNeed ≤ 2 * P.comm
  | 0, _, _, _, _ => ⟨le_rfl, le_rfl⟩
  | 1, _, _, msg, hne => by
    refine ⟨?_, Nat.zero_le _⟩
    have h1 : msg.maxDepthAdd secondNeed ≤ msg.maxDepthAdd (fun q ↦ 2 * q.comm) :=
      BitTree.maxDepthAdd_le_of_all (fun q hq ↦ (need_le_two_mul_comm_aux q hq).2) hne.2
    exact h1.trans (BitTree.maxDepthAdd_two_mul_le comm msg)
  | _ + 2, _, _, msg, hne => by
    refine ⟨?_, ?_⟩
    · have h1 : msg.maxDepthAdd secondNeed ≤ msg.maxDepthAdd (fun q ↦ 2 * q.comm) :=
        BitTree.maxDepthAdd_le_of_all (fun q hq ↦ (need_le_two_mul_comm_aux q hq).2) hne.2
      exact h1.trans (BitTree.maxDepthAdd_two_mul_le comm msg)
    · have h1 : msg.maxWith (fun q ↦ 2 + q.firstNeed) ≤
          msg.maxWith (fun q ↦ 2 + 2 * q.comm) :=
        BitTree.maxWith_le_of_all
          (fun q hq ↦ Nat.add_le_add_left (need_le_two_mul_comm_aux q hq).1 2) hne.2
      exact h1.trans (BitTree.maxWith_two_add_two_mul_le comm hne.1)

/-- For protocols with non-empty rounds (`t ≥ 1` in each round), the first-speaker budget is at
most `2 * P.comm`. -/
theorem firstNeed_le_two_mul_comm {k : ℕ} (P : AlternatingProtocol X Y Z k)
    (hne : P.NonEmptyRounds) : P.firstNeed ≤ 2 * P.comm :=
  (need_le_two_mul_comm_aux P hne).1

/-- For protocols with non-empty rounds (`t ≥ 1` in each round), the second-player budget is at
most `2 * P.comm`. -/
theorem secondNeed_le_two_mul_comm {k : ℕ} (P : AlternatingProtocol X Y Z k)
    (hne : P.NonEmptyRounds) : P.secondNeed ≤ 2 * P.comm :=
  (need_le_two_mul_comm_aux P hne).2

private theorem need_le_comm_add_aux :
    ∀ {k : ℕ} {X Y : Type u} (P : AlternatingProtocol X Y Z k),
      P.firstNeed ≤ P.comm + (k - 1) ∧ P.secondNeed ≤ P.comm + k
  | 0, _, _, _ => ⟨le_rfl, le_rfl⟩
  | 1, _, _, msg => by
    refine ⟨?_, Nat.zero_le _⟩
    simpa only [firstNeed, comm, Nat.sub_self, add_zero] using
      BitTree.maxDepthAdd_mono (fun q ↦ (need_le_comm_add_aux q).2) msg
  | k + 2, _, _, msg => by
    refine ⟨?_, ?_⟩
    · have h1 : msg.maxDepthAdd secondNeed ≤ msg.maxDepthAdd (fun q ↦ q.comm + (k + 1)) :=
        BitTree.maxDepthAdd_mono (fun q ↦ (need_le_comm_add_aux q).2) msg
      exact h1.trans_eq (BitTree.maxDepthAdd_add_const comm (k + 1) msg)
    · have h1 : msg.maxWith (fun q ↦ 2 + q.firstNeed) ≤
          msg.maxWith (fun q ↦ q.comm + (k + 2)) := by
        refine BitTree.maxWith_mono (fun q ↦ ?_) msg
        have hq := (need_le_comm_add_aux q).1
        omega
      calc msg.maxWith (fun q ↦ 2 + q.firstNeed)
          ≤ msg.maxWith (fun q ↦ q.comm + (k + 2)) := h1
        _ = msg.maxWith comm + (k + 2) := BitTree.maxWith_add_const comm (k + 2) msg
        _ ≤ msg.maxDepthAdd comm + (k + 2) :=
          Nat.add_le_add_right (BitTree.maxWith_le_maxDepthAdd comm msg) _

/-- Even allowing empty (`0`-bit) rounds, the first-speaker budget is at most `P.comm + (k - 1)`.
-/
theorem firstNeed_le_comm_add {k : ℕ} (P : AlternatingProtocol X Y Z k) :
    P.firstNeed ≤ P.comm + (k - 1) :=
  (need_le_comm_add_aux P).1

/-- Even allowing empty (`0`-bit) rounds, the second-player budget is at most `P.comm + k`. -/
theorem secondNeed_le_comm_add {k : ℕ} (P : AlternatingProtocol X Y Z k) :
    P.secondNeed ≤ P.comm + k :=
  (need_le_comm_add_aux P).2

end AlternatingProtocol

end Papers.arxiv_2507_08919
