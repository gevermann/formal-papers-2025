module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler,
   "Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata",
   arXiv:2512.13185, https://arxiv.org/abs/2512.13185. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# ω-Continuous Semirings and Weighted Automata

This module formalizes the abstract weighted-automata framework from Section 2 of
Geißler and Winkler (`arXiv:2512.13185`, `main.tex:587-589`), following Kuich (1997):

- An `ω`-continuous semiring `OmegaContinuousSemiring S` equips a semiring `S` with an
  `ω`-complete partial order having least element `0` such that addition and multiplication are
  monotone and `ω`-continuous (bridged to Mathlib's `OmegaCompletePartialOrder` via
  `OmegaContinuousSemiring.toOmegaCompletePartialOrder`).
- Countable sums `omegaSum` and the Kleene star `kleeneStar x = ∑_{i ∈ ℕ} x^i` are defined
  for any `ω`-continuous semiring and instantiated for `ℝ≥0∞`, `MvPowerSeries V ℝ≥0∞`, and
  finite square matrices `Matrix Q Q S`.
- A weighted automaton `WeightedAutomaton S Q` over a finite state space `Q` consists of a
  transition matrix `M`, initial weights `I`, and final weights `F`, with semantics
  `‖A‖ = I M* F`.
- Block-matrix Kleene star identities (block-diagonal, block-upper-triangular, and Schur-type
  eliminations) and `ω`-continuous semiring homomorphism preservation are proved unconditionally
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal

universe u v w

/-- An `ω`-continuous semiring `(S, +, ·, 0, 1)` (`main.tex:587`, Kuich 1997): a semiring
equipped with a partial order `ordLe` with least element `0` and suprema `omegaSup` of ascending
`ω`-chains such that addition and multiplication are monotone and `ω`-continuous. -/
class OmegaContinuousSemiring (S : Type u) [Semiring S] where
  /-- Partial order relation on `S`. -/
  ordLe : S → S → Prop
  /-- Reflexivity of `ordLe`. -/
  ordLe_refl : ∀ a : S, ordLe a a
  /-- Transitivity of `ordLe`. -/
  ordLe_trans : ∀ {a b c : S}, ordLe a b → ordLe b c → ordLe a c
  /-- Antisymmetry of `ordLe`. -/
  ordLe_antisymm : ∀ {a b : S}, ordLe a b → ordLe b a → a = b
  /-- Zero is the least element for `ordLe`. -/
  zero_ordLe : ∀ x : S, ordLe 0 x
  /-- Addition is monotone in both arguments. -/
  ordLe_add_ordLe : ∀ {a b c d : S}, ordLe a b → ordLe c d → ordLe (a + c) (b + d)
  /-- Multiplication is monotone in both arguments. -/
  ordLe_mul_ordLe : ∀ {a b c d : S}, ordLe a b → ordLe c d → ordLe (a * c) (b * d)
  /-- Supremum of an ascending `ω`-chain. -/
  omegaSup : ∀ (c : ℕ → S), (∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)) → S
  /-- `omegaSup` is an upper bound of the chain. -/
  le_omegaSup : ∀ (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)) (n : ℕ),
    ordLe (c n) (omegaSup c hc)
  /-- `omegaSup` is the least upper bound of the chain. -/
  omegaSup_le : ∀ (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)) (x : S),
    (∀ n, ordLe (c n) x) → ordLe (omegaSup c hc) x
  /-- Addition preserves `ω`-chain suprema in the right argument. -/
  add_omegaSup : ∀ (a : S) (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)),
    a + omegaSup c hc =
      omegaSup (fun n ↦ a + c n) (fun _ _ h ↦ ordLe_add_ordLe (ordLe_refl a) (hc h))
  /-- Multiplication preserves `ω`-chain suprema in the right argument. -/
  mul_omegaSup : ∀ (a : S) (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)),
    a * omegaSup c hc =
      omegaSup (fun n ↦ a * c n) (fun _ _ h ↦ ordLe_mul_ordLe (ordLe_refl a) (hc h))
  /-- Multiplication preserves `ω`-chain suprema in the left argument. -/
  omegaSup_mul : ∀ (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)) (b : S),
    omegaSup c hc * b =
      omegaSup (fun n ↦ c n * b) (fun _ _ h ↦ ordLe_mul_ordLe (hc h) (ordLe_refl b))

namespace OmegaContinuousSemiring

section Basic

variable {S : Type u} [Semiring S] [OmegaContinuousSemiring S]

/-- Every `OmegaContinuousSemiring S` induces a canonical Mathlib `OmegaCompletePartialOrder S`
(not registered as a global instance to avoid diamonds on `MvPowerSeries` and `Matrix`). -/
@[instance_reducible]
def toOmegaCompletePartialOrder : OmegaCompletePartialOrder S :=
  let po : PartialOrder S :=
    { le := ordLe
      le_refl := ordLe_refl
      le_trans := fun _ _ _ ↦ ordLe_trans
      le_antisymm := fun _ _ ↦ ordLe_antisymm }
  { toPartialOrder := po
    ωSup := fun c ↦ omegaSup c.toOrderHom.toFun c.toOrderHom.monotone'
    le_ωSup := fun c n ↦ le_omegaSup c.toOrderHom.toFun c.toOrderHom.monotone' n
    ωSup_le := fun c x hx ↦ omegaSup_le c.toOrderHom.toFun c.toOrderHom.monotone' x hx }

/-- Left-hand monotonicity of addition in `ordLe`. -/
theorem ordLe_add_right (a b : S) : ordLe a (a + b) := by
  have h := ordLe_add_ordLe (ordLe_refl a) (zero_ordLe b)
  rwa [add_zero] at h

/-- Right-hand monotonicity of addition in `ordLe`. -/
theorem ordLe_add_left (a b : S) : ordLe b (a + b) := by
  have h := ordLe_add_ordLe (zero_ordLe a) (ordLe_refl b)
  rwa [zero_add] at h

/-- Monotonicity of `omegaSup` for pointwise-ordered chains. -/
theorem omegaSup_mono {c₁ c₂ : ℕ → S}
    {hc₁ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₁ m) (c₁ n)}
    {hc₂ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₂ m) (c₂ n)}
    (h : ∀ n, ordLe (c₁ n) (c₂ n)) :
    ordLe (omegaSup c₁ hc₁) (omegaSup c₂ hc₂) :=
  omegaSup_le c₁ hc₁ (omegaSup c₂ hc₂) fun n ↦ ordLe_trans (h n) (le_omegaSup c₂ hc₂ n)

/-- Congruence of `omegaSup` for pointwise-equal chains. -/
theorem omegaSup_congr {c₁ c₂ : ℕ → S}
    {hc₁ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₁ m) (c₁ n)}
    {hc₂ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₂ m) (c₂ n)}
    (h : ∀ n, c₁ n = c₂ n) :
    omegaSup c₁ hc₁ = omegaSup c₂ hc₂ :=
  ordLe_antisymm
    (omegaSup_mono fun n ↦ h n ▸ ordLe_refl _)
    (omegaSup_mono fun n ↦ (h n).symm ▸ ordLe_refl _)

/-- Supremum of a constant `ω`-chain. -/
theorem omegaSup_const (a : S) :
    omegaSup (fun _ ↦ a) (fun _ _ _ ↦ ordLe_refl a) = a :=
  ordLe_antisymm
    (omegaSup_le _ _ a fun _ ↦ ordLe_refl a)
    (le_omegaSup (fun _ ↦ a) (fun _ _ _ ↦ ordLe_refl a) 0)

/-- Supremum of a shifted `ω`-chain equals the supremum of the original chain. -/
theorem omegaSup_shift (c : ℕ → S) (hc : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c m) (c n)) (k : ℕ) :
    omegaSup (fun n ↦ c (n + k)) (fun _ _ h ↦ hc (Nat.add_le_add_right h k)) =
      omegaSup c hc := by
  apply ordLe_antisymm
  · exact omegaSup_le _ _ _ fun n ↦ le_omegaSup c hc (n + k)
  · exact omegaSup_le c hc _ fun n ↦
      ordLe_trans (hc (Nat.le_add_right n k))
        (le_omegaSup (fun m ↦ c (m + k)) (fun _ _ h ↦ hc (Nat.add_le_add_right h k)) n)

/-- Addition of two `ω`-chains commutes with `omegaSup`. -/
theorem omegaSup_add_chain (c₁ c₂ : ℕ → S)
    (hc₁ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₁ m) (c₁ n))
    (hc₂ : ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c₂ m) (c₂ n)) :
    omegaSup (fun n ↦ c₁ n + c₂ n) (fun _ _ h ↦ ordLe_add_ordLe (hc₁ h) (hc₂ h)) =
      omegaSup c₁ hc₁ + omegaSup c₂ hc₂ := by
  apply ordLe_antisymm
  · exact omegaSup_le _ _ _ fun n ↦
      ordLe_add_ordLe (le_omegaSup c₁ hc₁ n) (le_omegaSup c₂ hc₂ n)
  · rw [add_omegaSup (omegaSup c₁ hc₁) c₂ hc₂]
    apply omegaSup_le
    intro m
    rw [add_comm, add_omegaSup (c₂ m) c₁ hc₁]
    apply omegaSup_le
    intro k
    rw [add_comm]
    exact ordLe_trans
      (ordLe_add_ordLe (hc₁ (le_max_left k m)) (hc₂ (le_max_right k m)))
      (le_omegaSup (fun n ↦ c₁ n + c₂ n) (fun _ _ h ↦ ordLe_add_ordLe (hc₁ h) (hc₂ h)) (max k m))

/-- Monotonicity of finite sums in `ordLe`. -/
theorem finset_sum_ordLe {ι : Type*} (s : Finset ι) {f g : ι → S}
    (h : ∀ i ∈ s, ordLe (f i) (g i)) :
    ordLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ordLe_refl (0 : S)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ordLe_add_ordLe
      (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite sums of `ω`-chains commute with `omegaSup`. -/
theorem omegaSup_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℕ → S)
    (hc : ∀ i, ∀ ⦃m n : ℕ⦄, m ≤ n → ordLe (c i m) (c i n)) :
    omegaSup (fun n ↦ ∑ i ∈ s, c i n)
      (fun _ _ h ↦ finset_sum_ordLe s fun i _ ↦ hc i h) =
      ∑ i ∈ s, omegaSup (c i) (hc i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    trans omegaSup (fun _ ↦ (0 : S)) (fun _ _ _ ↦ ordLe_refl 0)
    · exact omegaSup_congr fun _ ↦ Finset.sum_empty
    · exact omegaSup_const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    trans omegaSup (fun n ↦ c a n + ∑ i ∈ s, c i n)
      (fun _ _ h ↦ ordLe_add_ordLe (hc a h) (finset_sum_ordLe s fun i _ ↦ hc i h))
    · exact omegaSup_congr fun _ ↦ Finset.sum_insert ha
    · exact omegaSup_add_chain (c a) (fun n ↦ ∑ i ∈ s, c i n) (hc a)
        (fun _ _ h ↦ finset_sum_ordLe s fun i _ ↦ hc i h)

/-- Partial sum `∑_{i < n} f i` in an `ω`-continuous semiring. -/
def partialSum (f : ℕ → S) (n : ℕ) : S :=
  ∑ i ∈ Finset.range n, f i

/-- Partial sums of any sequence are monotone in `ordLe`. -/
theorem partialSum_mono (f : ℕ → S) ⦃m n : ℕ⦄ (hmn : m ≤ n) :
    ordLe (partialSum f m) (partialSum f n) := by
  induction hmn with
  | refl => exact ordLe_refl _
  | @step k _ ih =>
    refine ordLe_trans ih ?_
    simp only [partialSum, Finset.sum_range_succ]
    exact ordLe_add_right _ _

/-- Countable sum `∑_{i ∈ ℕ} f i` defined as the `ω`-supremum of partial sums. -/
def omegaSum (f : ℕ → S) : S :=
  omegaSup (partialSum f) (partialSum_mono f)

/-- Every partial sum is bounded above by `omegaSum`. -/
theorem partialSum_le_omegaSum (f : ℕ → S) (n : ℕ) :
    ordLe (partialSum f n) (omegaSum f) :=
  le_omegaSup (partialSum f) (partialSum_mono f) n

/-- Every individual term is bounded above by `omegaSum`. -/
theorem term_le_omegaSum (f : ℕ → S) (k : ℕ) :
    ordLe (f k) (omegaSum f) := by
  refine ordLe_trans ?_ (partialSum_le_omegaSum f (k + 1))
  simp only [partialSum, Finset.sum_range_succ]
  exact ordLe_add_left _ _

/-- Least upper bound characterization of `omegaSum`. -/
theorem omegaSum_le (f : ℕ → S) (x : S) (h : ∀ n, ordLe (partialSum f n) x) :
    ordLe (omegaSum f) x :=
  omegaSup_le (partialSum f) (partialSum_mono f) x h

/-- Monotonicity of `omegaSum`. -/
theorem omegaSum_mono {f g : ℕ → S} (h : ∀ n, ordLe (f n) (g n)) :
    ordLe (omegaSum f) (omegaSum g) :=
  omegaSup_mono fun n ↦ finset_sum_ordLe (Finset.range n) fun i _ ↦ h i

/-- Countable sum of the zero sequence is `0`. -/
@[simp]
theorem omegaSum_zero : omegaSum (fun _ : ℕ ↦ (0 : S)) = 0 := by
  rw [omegaSum]
  trans omegaSup (fun _ ↦ (0 : S)) (fun _ _ _ ↦ ordLe_refl 0)
  · exact omegaSup_congr fun n ↦ by simp only [partialSum, Finset.sum_const_zero]
  · exact omegaSup_const 0

/-- Countable sum preserves pointwise addition. -/
theorem omegaSum_add (f g : ℕ → S) :
    omegaSum (fun n ↦ f n + g n) = omegaSum f + omegaSum g := by
  rw [omegaSum, omegaSum, omegaSum]
  trans omegaSup (fun n ↦ partialSum f n + partialSum g n)
    (fun _ _ h ↦ ordLe_add_ordLe (partialSum_mono f h) (partialSum_mono g h))
  · exact omegaSup_congr fun n ↦ Finset.sum_add_distrib
  · exact omegaSup_add_chain (partialSum f) (partialSum g) (partialSum_mono f) (partialSum_mono g)

/-- Left multiplication distributes over `omegaSum`. -/
theorem mul_omegaSum (a : S) (f : ℕ → S) :
    a * omegaSum f = omegaSum (fun n ↦ a * f n) := by
  rw [omegaSum, omegaSum, mul_omegaSup]
  exact omegaSup_congr fun n ↦ Finset.mul_sum (Finset.range n) f a

/-- Right multiplication distributes over `omegaSum`. -/
theorem omegaSum_mul (f : ℕ → S) (b : S) :
    omegaSum f * b = omegaSum (fun n ↦ f n * b) := by
  rw [omegaSum, omegaSum, omegaSup_mul]
  exact omegaSup_congr fun n ↦ Finset.sum_mul (Finset.range n) f b

/-- Shifting a countable sum by one index: `∑_{i ≥ 0} f i = f 0 + ∑_{i ≥ 0} f (i + 1)`. -/
theorem omegaSum_succ (f : ℕ → S) :
    omegaSum f = f 0 + omegaSum (fun n ↦ f (n + 1)) := by
  rw [omegaSum, omegaSum, add_omegaSup, ← omegaSup_shift (partialSum f) (partialSum_mono f) 1]
  exact omegaSup_congr fun n ↦ by
    simp only [partialSum]
    rw [Finset.sum_range_succ', add_comm]

/-- Finite sums commute with `omegaSum`. -/
theorem finset_sum_omegaSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → S) :
    ∑ i ∈ s, omegaSum (f i) = omegaSum (fun n ↦ ∑ i ∈ s, f i n) := by
  simp only [omegaSum]
  rw [← omegaSup_finset_sum s (fun i ↦ partialSum (f i)) (fun i ↦ partialSum_mono (f i))]
  exact omegaSup_congr fun n ↦ Finset.sum_comm

/-- If `f i = 0` for all `i ≥ N`, then `omegaSum f` equals the finite sum over `Finset.range N`. -/
theorem omegaSum_eq_sum_range {f : ℕ → S} {N : ℕ} (h : ∀ i, N ≤ i → f i = 0) :
    omegaSum f = ∑ i ∈ Finset.range N, f i := by
  apply ordLe_antisymm
  · apply omegaSum_le
    intro n
    by_cases hle : n ≤ N
    · exact partialSum_mono f hle
    · have hlt : N ≤ n := Nat.le_of_not_le hle
      have heq : partialSum f n = partialSum f N := by
        simp only [partialSum]
        symm
        apply Finset.sum_subset (Finset.range_mono hlt)
        intro i _ hi
        exact h i (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hi))
      rw [heq]
      exact ordLe_refl _
  · exact partialSum_le_omegaSum f N

/-- Kleene star `x* = ∑_{i ∈ ℕ} x^i` in an `ω`-continuous semiring (`main.tex:589`). -/
def kleeneStar (x : S) : S :=
  omegaSum (fun i ↦ x ^ i)

/-- Series expansion of `kleeneStar x`. -/
theorem kleeneStar_eq_omegaSum (x : S) :
    kleeneStar x = omegaSum (fun i ↦ x ^ i) := by
  rw [kleeneStar]

/-- Left unfolding equation `x* = 1 + x * x*`. -/
theorem kleeneStar_unfold_left (x : S) :
    kleeneStar x = 1 + x * kleeneStar x := by
  conv_lhs => rw [kleeneStar, omegaSum_succ, pow_zero]
  rw [kleeneStar, mul_omegaSum]
  congr 1
  congr 1
  ext n
  exact pow_succ' x n

/-- Right unfolding equation `x* = 1 + x* * x`. -/
theorem kleeneStar_unfold_right (x : S) :
    kleeneStar x = 1 + kleeneStar x * x := by
  conv_lhs => rw [kleeneStar, omegaSum_succ, pow_zero]
  rw [kleeneStar, omegaSum_mul]
  congr 1
  congr 1
  ext n
  exact pow_succ x n

/-- Kleene star of `0` is `1`. -/
@[simp]
theorem kleeneStar_zero : kleeneStar (0 : S) = 1 := by
  rw [kleeneStar_unfold_left, zero_mul, add_zero]

/-- Least pre-fixed-point property of the Kleene star: if `1 + x * y ≤ y`, then `x* ≤ y`. -/
theorem kleeneStar_le_of_le {x y : S} (h : ordLe (1 + x * y) y) :
    ordLe (kleeneStar x) y := by
  apply omegaSum_le
  intro n
  induction n with
  | zero =>
    simpa only [partialSum, Finset.range_zero, Finset.sum_empty] using zero_ordLe y
  | succ k ih =>
    have hstep : partialSum (fun i ↦ x ^ i) (k + 1) =
        1 + x * partialSum (fun i ↦ x ^ i) k := by
      simp only [partialSum, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact pow_succ' x i
    rw [hstep]
    exact ordLe_trans
      (ordLe_add_ordLe (ordLe_refl 1) (ordLe_mul_ordLe (ordLe_refl x) ih)) h

/-- Every power `x^k` is bounded by `kleeneStar x`. -/
theorem pow_le_kleeneStar (x : S) (k : ℕ) : ordLe (x ^ k) (kleeneStar x) :=
  term_le_omegaSum (fun i ↦ x ^ i) k

/-- Monotonicity of `kleeneStar`. -/
theorem kleeneStar_mono {x y : S} (h : ordLe x y) :
    ordLe (kleeneStar x) (kleeneStar y) := by
  apply omegaSum_mono
  intro n
  induction n with
  | zero => simpa only [pow_zero] using ordLe_refl (1 : S)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ordLe_mul_ordLe ih h

end Basic

section Hom

/-- An `ω`-continuous semiring homomorphism preserving `0`, `1`, `+`, `*`, and countable sums. -/
@[ext]
structure Hom (S₁ : Type u) (S₂ : Type v) [Semiring S₁] [Semiring S₂]
    [OmegaContinuousSemiring S₁] [OmegaContinuousSemiring S₂] extends S₁ →+* S₂ where
  /-- Preservation of countable sums. -/
  map_omegaSum' : ∀ f : ℕ → S₁, toRingHom (omegaSum f) = omegaSum (fun n ↦ toRingHom (f n))

/-- Application of an `ω`-continuous semiring homomorphism preserves `omegaSum`. -/
theorem Hom.map_omegaSum {S₁ : Type u} {S₂ : Type v} [Semiring S₁] [Semiring S₂]
    [OmegaContinuousSemiring S₁] [OmegaContinuousSemiring S₂]
    (φ : Hom S₁ S₂) (f : ℕ → S₁) :
    φ.toRingHom (omegaSum f) = omegaSum (fun n ↦ φ.toRingHom (f n)) :=
  φ.map_omegaSum' f

/-- Every `ω`-continuous semiring homomorphism preserves the Kleene star. -/
theorem Hom.map_kleeneStar {S₁ : Type u} {S₂ : Type v} [Semiring S₁] [Semiring S₂]
    [OmegaContinuousSemiring S₁] [OmegaContinuousSemiring S₂]
    (φ : Hom S₁ S₂) (x : S₁) :
    φ.toRingHom (kleeneStar x) = kleeneStar (φ.toRingHom x) := by
  rw [kleeneStar, kleeneStar, φ.map_omegaSum]
  congr 1
  ext n
  exact map_pow φ.toRingHom x n

end Hom

end OmegaContinuousSemiring

/-! ### Canonical Instances of `OmegaContinuousSemiring` -/

section Instances

/-- `ℝ≥0∞` is an `ω`-continuous semiring. -/
noncomputable instance instOmegaContinuousSemiringENNReal : OmegaContinuousSemiring ℝ≥0∞ where
  ordLe a b := a ≤ b
  ordLe_refl _ := le_rfl
  ordLe_trans := le_trans
  ordLe_antisymm := le_antisymm
  zero_ordLe _ := zero_le
  ordLe_add_ordLe h₁ h₂ := add_le_add h₁ h₂
  ordLe_mul_ordLe h₁ h₂ := mul_le_mul' h₁ h₂
  omegaSup c _ := ⨆ n : ℕ, c n
  le_omegaSup c _ n := le_iSup c n
  omegaSup_le _ _ _ hx := iSup_le hx
  add_omegaSup _ c _ := ENNReal.add_iSup c
  mul_omegaSup a c _ := ENNReal.mul_iSup a c
  omegaSup_mul c _ b := ENNReal.iSup_mul c b

/-- In `ℝ≥0∞`, `omegaSum` coincides with `tsum`. -/
theorem omegaSum_ennreal_eq_tsum (f : ℕ → ℝ≥0∞) :
    OmegaContinuousSemiring.omegaSum f = ∑' n : ℕ, f n := by
  change (⨆ n : ℕ, ∑ i ∈ Finset.range n, f i) = ∑' n : ℕ, f n
  exact ENNReal.tsum_eq_iSup_nat.symm

/-- Order in `ℝ≥0∞` as an `ω`-continuous semiring coincides with standard `≤`. -/
theorem ordLe_ennreal_iff (a b : ℝ≥0∞) :
    OmegaContinuousSemiring.ordLe a b ↔ a ≤ b :=
  Iff.rfl

private lemma ennreal_finset_sum_iSup_of_monotone {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i ∈ s, Monotone (f i)) :
    (∑ i ∈ s, ⨆ n : ℕ, f i n) = ⨆ n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ciSup_const]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    apply le_antisymm
    · rw [ENNReal.iSup_add]
      refine iSup_le fun m ↦ ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun k ↦ ?_
      refine le_iSup_of_le (max m k) ?_
      rw [Finset.sum_insert ha]
      refine add_le_add (hf a (Finset.mem_insert_self a s) (le_max_left m k)) ?_
      exact Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) (le_max_right m k)
    · refine iSup_le fun n ↦ ?_
      rw [Finset.sum_insert ha]
      exact add_le_add (le_iSup (f a) n) (le_iSup (fun k ↦ ∑ i ∈ s, f i k) n)

/-- Formal power series `MvPowerSeries V ℝ≥0∞` form an `ω`-continuous semiring
(`main.tex:591`). -/
noncomputable instance instOmegaContinuousSemiringMvPowerSeries {V : Type u} :
    OmegaContinuousSemiring (MvPowerSeries V ℝ≥0∞) where
  ordLe f g := ∀ m : V →₀ ℕ, MvPowerSeries.coeff m f ≤ MvPowerSeries.coeff m g
  ordLe_refl _ _ := le_rfl
  ordLe_trans h₁ h₂ m := le_trans (h₁ m) (h₂ m)
  ordLe_antisymm h₁ h₂ := MvPowerSeries.ext fun m ↦ le_antisymm (h₁ m) (h₂ m)
  zero_ordLe f m := by
    rw [map_zero]
    exact zero_le
  ordLe_add_ordLe h₁ h₂ m := by
    rw [map_add, map_add]
    exact add_le_add (h₁ m) (h₂ m)
  ordLe_mul_ordLe h₁ h₂ m := by
    classical
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    exact Finset.sum_le_sum fun p _ ↦ mul_le_mul' (h₁ p.1) (h₂ p.2)
  omegaSup c _ := (fun m ↦ ⨆ n : ℕ, MvPowerSeries.coeff m (c n) : MvPowerSeries V ℝ≥0∞)
  le_omegaSup c _ n m := le_iSup (fun k ↦ MvPowerSeries.coeff m (c k)) n
  omegaSup_le _ _ _ hg m := iSup_le fun n ↦ hg n m
  add_omegaSup a c _ := by
    let s : MvPowerSeries V ℝ≥0∞ := fun m ↦ ⨆ n : ℕ, MvPowerSeries.coeff m (c n)
    apply MvPowerSeries.ext
    intro m
    change MvPowerSeries.coeff m (a + s) = ⨆ n : ℕ, MvPowerSeries.coeff m (a + c n)
    rw [map_add]
    change MvPowerSeries.coeff m a + (⨆ n : ℕ, MvPowerSeries.coeff m (c n)) =
      ⨆ n : ℕ, MvPowerSeries.coeff m (a + c n)
    rw [ENNReal.add_iSup]
    simp only [map_add]
  mul_omegaSup a c hc := by
    classical
    let s : MvPowerSeries V ℝ≥0∞ := fun m ↦ ⨆ n : ℕ, MvPowerSeries.coeff m (c n)
    apply MvPowerSeries.ext
    intro m
    change MvPowerSeries.coeff m (a * s) = ⨆ n : ℕ, MvPowerSeries.coeff m (a * c n)
    rw [MvPowerSeries.coeff_mul]
    change (∑ p ∈ Finset.antidiagonal m,
        MvPowerSeries.coeff p.1 a * (⨆ n : ℕ, MvPowerSeries.coeff p.2 (c n))) =
      ⨆ n : ℕ, MvPowerSeries.coeff m (a * c n)
    have hmul : ∀ p ∈ Finset.antidiagonal m,
        MvPowerSeries.coeff p.1 a * (⨆ n : ℕ, MvPowerSeries.coeff p.2 (c n)) =
          ⨆ n : ℕ, MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 (c n) :=
      fun _ _ ↦ ENNReal.mul_iSup _ _
    rw [Finset.sum_congr rfl hmul]
    rw [ennreal_finset_sum_iSup_of_monotone (Finset.antidiagonal m)
      (fun p n ↦ MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 (c n))
      (fun p _ _ _ h ↦ mul_le_mul' le_rfl (hc h p.2))]
    simp only [MvPowerSeries.coeff_mul]
  omegaSup_mul c hc b := by
    classical
    let s : MvPowerSeries V ℝ≥0∞ := fun m ↦ ⨆ n : ℕ, MvPowerSeries.coeff m (c n)
    apply MvPowerSeries.ext
    intro m
    change MvPowerSeries.coeff m (s * b) = ⨆ n : ℕ, MvPowerSeries.coeff m (c n * b)
    rw [MvPowerSeries.coeff_mul]
    change (∑ p ∈ Finset.antidiagonal m,
        (⨆ n : ℕ, MvPowerSeries.coeff p.1 (c n)) * MvPowerSeries.coeff p.2 b) =
      ⨆ n : ℕ, MvPowerSeries.coeff m (c n * b)
    have hmul : ∀ p ∈ Finset.antidiagonal m,
        (⨆ n : ℕ, MvPowerSeries.coeff p.1 (c n)) * MvPowerSeries.coeff p.2 b =
          ⨆ n : ℕ, MvPowerSeries.coeff p.1 (c n) * MvPowerSeries.coeff p.2 b :=
      fun _ _ ↦ ENNReal.iSup_mul _ _
    rw [Finset.sum_congr rfl hmul]
    rw [ennreal_finset_sum_iSup_of_monotone (Finset.antidiagonal m)
      (fun p n ↦ MvPowerSeries.coeff p.1 (c n) * MvPowerSeries.coeff p.2 b)
      (fun p _ _ _ h ↦ mul_le_mul' (hc h p.1) le_rfl)]
    simp only [MvPowerSeries.coeff_mul]

/-- Coefficientwise characterization of `omegaSum` in `MvPowerSeries V ℝ≥0∞`. -/
theorem coeff_omegaSum {V : Type u} (f : ℕ → MvPowerSeries V ℝ≥0∞) (m : V →₀ ℕ) :
    MvPowerSeries.coeff m (OmegaContinuousSemiring.omegaSum f) =
      ∑' n : ℕ, MvPowerSeries.coeff m (f n) := by
  change (⨆ n : ℕ, MvPowerSeries.coeff m (∑ i ∈ Finset.range n, f i)) =
    ∑' n : ℕ, MvPowerSeries.coeff m (f n)
  rw [ENNReal.tsum_eq_iSup_nat]
  congr 1
  ext n
  rw [map_sum]

/-- Coefficientwise characterization of `ordLe` in `MvPowerSeries V ℝ≥0∞`. -/
theorem ordLe_mvPowerSeries_iff {V : Type u} (f g : MvPowerSeries V ℝ≥0∞) :
    OmegaContinuousSemiring.ordLe f g ↔
      ∀ m : V →₀ ℕ, MvPowerSeries.coeff m f ≤ MvPowerSeries.coeff m g :=
  Iff.rfl

/-- Finite square matrices over an `ω`-continuous semiring form an `ω`-continuous semiring. -/
instance instOmegaContinuousSemiringMatrix {Q : Type v} {S : Type u}
    [Fintype Q] [DecidableEq Q] [Semiring S] [OmegaContinuousSemiring S] :
    OmegaContinuousSemiring (Matrix Q Q S) where
  ordLe A B := ∀ p q : Q, OmegaContinuousSemiring.ordLe (A p q) (B p q)
  ordLe_refl _ _ _ := OmegaContinuousSemiring.ordLe_refl _
  ordLe_trans h₁ h₂ p q := OmegaContinuousSemiring.ordLe_trans (h₁ p q) (h₂ p q)
  ordLe_antisymm h₁ h₂ := by
    ext p q
    exact OmegaContinuousSemiring.ordLe_antisymm (h₁ p q) (h₂ p q)
  zero_ordLe _ _ _ := OmegaContinuousSemiring.zero_ordLe _
  ordLe_add_ordLe h₁ h₂ p q := OmegaContinuousSemiring.ordLe_add_ordLe (h₁ p q) (h₂ p q)
  ordLe_mul_ordLe h₁ h₂ p r := by
    simp only [Matrix.mul_apply]
    exact OmegaContinuousSemiring.finset_sum_ordLe Finset.univ fun q _ ↦
      OmegaContinuousSemiring.ordLe_mul_ordLe (h₁ p q) (h₂ q r)
  omegaSup c hc p q := OmegaContinuousSemiring.omegaSup (fun n ↦ c n p q) (fun _ _ h ↦ hc h p q)
  le_omegaSup c hc n p q :=
    OmegaContinuousSemiring.le_omegaSup (fun k ↦ c k p q) (fun _ _ h ↦ hc h p q) n
  omegaSup_le c hc M hM p q :=
    OmegaContinuousSemiring.omegaSup_le (fun k ↦ c k p q) (fun _ _ h ↦ hc h p q) (M p q)
      (fun n ↦ hM n p q)
  add_omegaSup A c hc := by
    ext p r
    exact OmegaContinuousSemiring.add_omegaSup (A p r) (fun n ↦ c n p r) (fun _ _ h ↦ hc h p r)
  mul_omegaSup A c hc := by
    ext p r
    simp only [Matrix.mul_apply]
    have hmul : ∀ q : Q,
        A p q * OmegaContinuousSemiring.omegaSup (fun n ↦ c n q r) (fun _ _ h ↦ hc h q r) =
        OmegaContinuousSemiring.omegaSup (fun n ↦ A p q * c n q r)
          (fun _ _ h ↦ OmegaContinuousSemiring.ordLe_mul_ordLe
            (OmegaContinuousSemiring.ordLe_refl _) (hc h q r)) := fun q ↦
      OmegaContinuousSemiring.mul_omegaSup (A p q) (fun n ↦ c n q r) (fun _ _ h ↦ hc h q r)
    change (∑ q : Q, A p q *
        OmegaContinuousSemiring.omegaSup (fun n ↦ c n q r) (fun _ _ h ↦ hc h q r)) = _
    simp_rw [hmul]
    rw [← OmegaContinuousSemiring.omegaSup_finset_sum Finset.univ]
  omegaSup_mul c hc B := by
    ext p r
    simp only [Matrix.mul_apply]
    have hmul : ∀ q : Q,
        OmegaContinuousSemiring.omegaSup (fun n ↦ c n p q) (fun _ _ h ↦ hc h p q) * B q r =
        OmegaContinuousSemiring.omegaSup (fun n ↦ c n p q * B q r)
          (fun _ _ h ↦ OmegaContinuousSemiring.ordLe_mul_ordLe (hc h p q)
            (OmegaContinuousSemiring.ordLe_refl _)) := fun q ↦
      OmegaContinuousSemiring.omegaSup_mul (fun n ↦ c n p q) (fun _ _ h ↦ hc h p q) (B q r)
    change (∑ q : Q,
        OmegaContinuousSemiring.omegaSup (fun n ↦ c n p q) (fun _ _ h ↦ hc h p q) * B q r) = _
    simp_rw [hmul]
    rw [← OmegaContinuousSemiring.omegaSup_finset_sum Finset.univ]

/-- Entrywise characterization of `omegaSum` for finite square matrices. -/
theorem matrix_omegaSum_apply {Q : Type v} {S : Type u}
    [Fintype Q] [DecidableEq Q] [Semiring S] [OmegaContinuousSemiring S]
    (M : ℕ → Matrix Q Q S) (p q : Q) :
    OmegaContinuousSemiring.omegaSum M p q =
      OmegaContinuousSemiring.omegaSum (fun n ↦ M n p q) := by
  change OmegaContinuousSemiring.omegaSup (fun n ↦ (∑ i ∈ Finset.range n, M i) p q) _ =
    OmegaContinuousSemiring.omegaSup (fun n ↦ ∑ i ∈ Finset.range n, M i p q) _
  exact OmegaContinuousSemiring.omegaSup_congr fun n ↦ Matrix.sum_apply p q (Finset.range n) M

/-- Entrywise characterization of `kleeneStar` for finite square matrices. -/
theorem matrix_kleeneStar_apply {Q : Type v} {S : Type u}
    [Fintype Q] [DecidableEq Q] [Semiring S] [OmegaContinuousSemiring S]
    (M : Matrix Q Q S) (p q : Q) :
    OmegaContinuousSemiring.kleeneStar M p q =
      OmegaContinuousSemiring.omegaSum (fun n ↦ (M ^ n) p q) :=
  matrix_omegaSum_apply (fun n ↦ M ^ n) p q

/-- Entrywise characterization of `ordLe` for matrices. -/
theorem matrix_ordLe_iff {Q : Type v} {S : Type u}
    [Fintype Q] [DecidableEq Q] [Semiring S] [OmegaContinuousSemiring S]
    (A B : Matrix Q Q S) :
    OmegaContinuousSemiring.ordLe A B ↔
      ∀ p q : Q, OmegaContinuousSemiring.ordLe (A p q) (B p q) :=
  Iff.rfl

end Instances

/-! ### Block-Matrix Kleene Star Identities -/

section BlockStar

variable {Q₁ : Type v} {Q₂ : Type w} {S : Type u}
variable [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
variable [Semiring S]

/-- Powers of a block-diagonal matrix are block-diagonal. -/
theorem pow_fromBlocks_diag (A : Matrix Q₁ Q₁ S) (B : Matrix Q₂ Q₂ S) (n : ℕ) :
    (Matrix.fromBlocks A (0 : Matrix Q₁ Q₂ S) (0 : Matrix Q₂ Q₁ S) B) ^ n =
      Matrix.fromBlocks (A ^ n) 0 0 (B ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact Matrix.fromBlocks_one.symm
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

variable [OmegaContinuousSemiring S]

/-- Kleene star of a block-diagonal matrix is block-diagonal. -/
theorem kleeneStar_fromBlocks_diag (A : Matrix Q₁ Q₁ S) (B : Matrix Q₂ Q₂ S) :
    OmegaContinuousSemiring.kleeneStar
        (Matrix.fromBlocks A (0 : Matrix Q₁ Q₂ S) (0 : Matrix Q₂ Q₁ S) B) =
      Matrix.fromBlocks
        (OmegaContinuousSemiring.kleeneStar A) 0 0
        (OmegaContinuousSemiring.kleeneStar B) := by
  ext x y
  rw [matrix_kleeneStar_apply]
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      simp only [pow_fromBlocks_diag, Matrix.fromBlocks_apply₁₁, matrix_kleeneStar_apply]
    | inr q =>
      simp only [pow_fromBlocks_diag, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        OmegaContinuousSemiring.omegaSum_zero]
  | inr p =>
    cases y with
    | inl q =>
      simp only [pow_fromBlocks_diag, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        OmegaContinuousSemiring.omegaSum_zero]
    | inr q =>
      simp only [pow_fromBlocks_diag, Matrix.fromBlocks_apply₂₂, matrix_kleeneStar_apply]

/-- Block-upper-triangular Kleene star identity:
`(fromBlocks A C 0 B)* = fromBlocks A* (A* * C * B*) 0 B*`. -/
theorem kleeneStar_fromBlocks_upper (A : Matrix Q₁ Q₁ S) (C : Matrix Q₁ Q₂ S)
    (B : Matrix Q₂ Q₂ S) :
    OmegaContinuousSemiring.kleeneStar (Matrix.fromBlocks A C 0 B) =
      Matrix.fromBlocks
        (OmegaContinuousSemiring.kleeneStar A)
        (OmegaContinuousSemiring.kleeneStar A * C * OmegaContinuousSemiring.kleeneStar B)
        0
        (OmegaContinuousSemiring.kleeneStar B) := by
  let M := Matrix.fromBlocks A C (0 : Matrix Q₂ Q₁ S) B
  let Astar := OmegaContinuousSemiring.kleeneStar A
  let Bstar := OmegaContinuousSemiring.kleeneStar B
  let U := Matrix.fromBlocks Astar (Astar * C * Bstar) 0 Bstar
  change OmegaContinuousSemiring.kleeneStar M = U
  apply OmegaContinuousSemiring.ordLe_antisymm
  · apply OmegaContinuousSemiring.kleeneStar_le_of_le
    have hEq : (1 : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) S) + M * U = U := by
      simp only [M, U]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      congr 1
      · exact (OmegaContinuousSemiring.kleeneStar_unfold_left A).symm
      · calc
          A * (Astar * C * Bstar) + C * Bstar
              = A * Astar * (C * Bstar) + (1 : Matrix Q₁ Q₁ S) * (C * Bstar) := by
                rw [Matrix.one_mul, Matrix.mul_assoc A Astar, Matrix.mul_assoc Astar C]
          _ = ((1 : Matrix Q₁ Q₁ S) + A * Astar) * (C * Bstar) := by
                rw [add_comm, Matrix.add_mul]
          _ = Astar * (C * Bstar) := by
                rw [← OmegaContinuousSemiring.kleeneStar_unfold_left A]
          _ = Astar * C * Bstar := (Matrix.mul_assoc _ _ _).symm
      · exact (OmegaContinuousSemiring.kleeneStar_unfold_left B).symm
    rw [hEq]
    exact OmegaContinuousSemiring.ordLe_refl U
  · let X := (OmegaContinuousSemiring.kleeneStar M).toBlocks₁₁
    let Y := (OmegaContinuousSemiring.kleeneStar M).toBlocks₁₂
    let Z := (OmegaContinuousSemiring.kleeneStar M).toBlocks₂₁
    let W := (OmegaContinuousSemiring.kleeneStar M).toBlocks₂₂
    have hsplit : OmegaContinuousSemiring.kleeneStar M = Matrix.fromBlocks X Y Z W :=
      (Matrix.fromBlocks_toBlocks (OmegaContinuousSemiring.kleeneStar M)).symm
    have hunfold : OmegaContinuousSemiring.kleeneStar M =
        1 + M * OmegaContinuousSemiring.kleeneStar M :=
      OmegaContinuousSemiring.kleeneStar_unfold_left M
    have hXeq : X = 1 + A * X + C * Z := by
      have h := congr_arg Matrix.toBlocks₁₁ hunfold
      rw [hsplit] at h
      simpa only [M, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.toBlocks_fromBlocks₁₁, add_assoc] using h
    have hWeq : W = 1 + B * W := by
      have h := congr_arg Matrix.toBlocks₂₂ hunfold
      rw [hsplit] at h
      simpa only [M, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add] using h
    have hYeq : Y = A * Y + C * W := by
      have h := congr_arg Matrix.toBlocks₁₂ hunfold
      rw [hsplit] at h
      simpa only [M, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.toBlocks_fromBlocks₁₂, zero_add] using h
    have hAstar_le : OmegaContinuousSemiring.ordLe Astar X := by
      apply OmegaContinuousSemiring.kleeneStar_le_of_le
      conv_rhs => rw [hXeq]
      exact OmegaContinuousSemiring.ordLe_add_right _ _
    have hBstar_le : OmegaContinuousSemiring.ordLe Bstar W := by
      apply OmegaContinuousSemiring.kleeneStar_le_of_le
      conv_rhs => rw [hWeq]
      exact OmegaContinuousSemiring.ordLe_refl _
    have hY_ge : ∀ p q, OmegaContinuousSemiring.ordLe ((Astar * C * Bstar) p q) (Y p q) := by
      have hpow : ∀ n : ℕ,
          ∀ p q, OmegaContinuousSemiring.ordLe
            (((∑ i ∈ Finset.range n, A ^ i) * (C * Bstar)) p q) (Y p q) := by
        intro n
        induction n with
        | zero =>
          intro p q
          simp only [Finset.range_zero, Finset.sum_empty, Matrix.zero_mul, Matrix.zero_apply]
          exact OmegaContinuousSemiring.zero_ordLe _
        | succ k ih =>
          intro p q
          rw [Finset.sum_range_succ', pow_zero, add_comm, Matrix.add_mul, Matrix.one_mul]
          have hshift :
              (∑ i ∈ Finset.range k, A ^ (i + 1)) * (C * Bstar) =
                A * ((∑ i ∈ Finset.range k, A ^ i) * (C * Bstar)) := by
            rw [← Matrix.mul_assoc A]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            exact pow_succ' A i
          rw [hshift, add_comm]
          have hstep : OmegaContinuousSemiring.ordLe
              ((A * ((∑ i ∈ Finset.range k, A ^ i) * (C * Bstar)) + C * Bstar) p q)
              ((A * Y + C * W) p q) := by
            simp only [Matrix.add_apply, Matrix.mul_apply]
            refine OmegaContinuousSemiring.ordLe_add_ordLe ?_ ?_
            · exact OmegaContinuousSemiring.finset_sum_ordLe Finset.univ fun r _ ↦
                OmegaContinuousSemiring.ordLe_mul_ordLe (OmegaContinuousSemiring.ordLe_refl _)
                  (ih r q)
            · exact OmegaContinuousSemiring.finset_sum_ordLe Finset.univ fun r _ ↦
                OmegaContinuousSemiring.ordLe_mul_ordLe (OmegaContinuousSemiring.ordLe_refl _)
                  ((matrix_ordLe_iff Bstar W).mp hBstar_le r q)
          simpa only [← hYeq] using hstep
      intro p q
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hAst : ∀ r : Q₁,
          Astar p r * (C * Bstar) r q =
            OmegaContinuousSemiring.omegaSum (fun i ↦ (A ^ i) p r * (C * Bstar) r q) := fun r ↦ by
        dsimp only [Astar]
        rw [matrix_kleeneStar_apply, OmegaContinuousSemiring.omegaSum_mul]
      simp_rw [hAst]
      rw [OmegaContinuousSemiring.finset_sum_omegaSum]
      apply OmegaContinuousSemiring.omegaSum_le
      intro n
      have hsum : OmegaContinuousSemiring.partialSum
          (fun i ↦ ∑ r : Q₁, (A ^ i) p r * (C * Bstar) r q) n =
          ((∑ i ∈ Finset.range n, A ^ i) * (C * Bstar)) p q := by
        simp only [OmegaContinuousSemiring.partialSum, Matrix.mul_apply, Matrix.sum_apply,
          Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum]
      exact hpow n p q
    rw [hsplit, matrix_ordLe_iff]
    intro x y
    cases x with
    | inl p =>
      cases y with
      | inl q => exact (matrix_ordLe_iff Astar X).mp hAstar_le p q
      | inr q => exact hY_ge p q
    | inr p =>
      cases y with
      | inl q => exact OmegaContinuousSemiring.zero_ordLe _
      | inr q => exact (matrix_ordLe_iff Bstar W).mp hBstar_le p q

/-- Block-matrix Schur-complement identity when the lower-right block is `0`:
the top-left block of `(fromBlocks A B C 0)*` equals `(A + B * C)*`. -/
theorem kleeneStar_fromBlocks_zero_lowerRight_toBlocks₁₁
    (A : Matrix Q₁ Q₁ S) (B : Matrix Q₁ Q₂ S) (C : Matrix Q₂ Q₁ S) :
    (OmegaContinuousSemiring.kleeneStar (Matrix.fromBlocks A B C 0)).toBlocks₁₁ =
      OmegaContinuousSemiring.kleeneStar (A + B * C) := by
  let M := Matrix.fromBlocks A B C (0 : Matrix Q₂ Q₂ S)
  let K := OmegaContinuousSemiring.kleeneStar (A + B * C)
  let X := (OmegaContinuousSemiring.kleeneStar M).toBlocks₁₁
  let Y := (OmegaContinuousSemiring.kleeneStar M).toBlocks₁₂
  let Z := (OmegaContinuousSemiring.kleeneStar M).toBlocks₂₁
  let W := (OmegaContinuousSemiring.kleeneStar M).toBlocks₂₂
  change X = K
  apply OmegaContinuousSemiring.ordLe_antisymm
  · let U := Matrix.fromBlocks K (K * B) (C * K) (1 + C * K * B)
    have hM_le_U : OmegaContinuousSemiring.ordLe (OmegaContinuousSemiring.kleeneStar M) U := by
      apply OmegaContinuousSemiring.kleeneStar_le_of_le
      have hEq : (1 : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) S) + M * U = U := by
        simp only [M, U]
        rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        simp only [Matrix.zero_mul, add_zero, zero_add]
        have hK : 1 + (A + B * C) * K = K :=
          (OmegaContinuousSemiring.kleeneStar_unfold_left (A + B * C)).symm
        congr 1
        · calc
            1 + (A * K + B * (C * K)) = 1 + (A + B * C) * K := by
              rw [Matrix.add_mul, Matrix.mul_assoc]
            _ = K := hK
        · calc
            A * (K * B) + B * (1 + C * K * B)
                = (1 : Matrix Q₁ Q₁ S) * B + (A * K * B + B * C * K * B) := by
                  rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
                  rw [add_comm (A * (K * B)), add_assoc, add_comm (B * (C * (K * B)))]
            _ = ((1 : Matrix Q₁ Q₁ S) + (A + B * C) * K) * B := by
                  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
            _ = K * B := by rw [hK]
        · rw [Matrix.mul_assoc]
      rw [hEq]
      exact OmegaContinuousSemiring.ordLe_refl U
    rw [matrix_ordLe_iff]
    intro p q
    exact (matrix_ordLe_iff _ _).mp hM_le_U (Sum.inl p) (Sum.inl q)
  · have hsplit : OmegaContinuousSemiring.kleeneStar M = Matrix.fromBlocks X Y Z W :=
      (Matrix.fromBlocks_toBlocks (OmegaContinuousSemiring.kleeneStar M)).symm
    have hunfold : OmegaContinuousSemiring.kleeneStar M =
        1 + M * OmegaContinuousSemiring.kleeneStar M :=
      OmegaContinuousSemiring.kleeneStar_unfold_left M
    have hXeq : X = 1 + (A * X + B * Z) := by
      have h := congr_arg Matrix.toBlocks₁₁ hunfold
      rw [hsplit] at h
      simpa only [M, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.toBlocks_fromBlocks₁₁] using h
    have hZeq : Z = C * X := by
      have h := congr_arg Matrix.toBlocks₂₁ hunfold
      rw [hsplit] at h
      simpa only [M, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_mul, add_zero, zero_add] using h
    apply OmegaContinuousSemiring.kleeneStar_le_of_le
    have hXfix : 1 + (A + B * C) * X = X := by
      rw [Matrix.add_mul, Matrix.mul_assoc, ← hZeq, ← hXeq]
    rw [hXfix]
    exact OmegaContinuousSemiring.ordLe_refl X

end BlockStar

/-! ### Weighted Automata over an `ω`-Continuous Semiring -/

/-- A weighted automaton `A = (Q, M, I, F)` over a semiring `S` and state type `Q`
(`main.tex:587-588`, Kuich 1997). -/
@[ext]
structure WeightedAutomaton (S : Type u) (Q : Type v) where
  /-- Transition weight matrix `M ∈ S^{Q × Q}`. -/
  trans : Matrix Q Q S
  /-- Initial weight vector `I ∈ S^Q`. -/
  init : Q → S
  /-- Final weight vector `F ∈ S^Q`. -/
  final : Q → S

namespace WeightedAutomaton

/-- Admissibility predicate: all transition, initial, and final weights of `A` lie in the
admissible weight subset `S' ⊆ S` (`main.tex:587-588`). -/
def IsAdmissible {S : Type u} {Q : Type v} (S' : Set S) (A : WeightedAutomaton S Q) : Prop :=
  (∀ p q : Q, A.trans p q ∈ S') ∧ (∀ q : Q, A.init q ∈ S') ∧ (∀ q : Q, A.final q ∈ S')

/-- Characterization of `WeightedAutomaton.IsAdmissible`. -/
theorem isAdmissible_iff {S : Type u} {Q : Type v} {S' : Set S} {A : WeightedAutomaton S Q} :
    A.IsAdmissible S' ↔
      (∀ p q : Q, A.trans p q ∈ S') ∧ (∀ q : Q, A.init q ∈ S') ∧ (∀ q : Q, A.final q ∈ S') :=
  Iff.rfl

/-- Constructor for `WeightedAutomaton.IsAdmissible`. -/
theorem IsAdmissible.mk {S : Type u} {Q : Type v} {S' : Set S} {A : WeightedAutomaton S Q}
    (htrans : ∀ p q : Q, A.trans p q ∈ S') (hinit : ∀ q : Q, A.init q ∈ S')
    (hfinal : ∀ q : Q, A.final q ∈ S') : A.IsAdmissible S' :=
  ⟨htrans, hinit, hfinal⟩

/-- Transition weights of an admissible automaton lie in `S'`. -/
theorem IsAdmissible.trans_mem {S : Type u} {Q : Type v} {S' : Set S} {A : WeightedAutomaton S Q}
    (h : A.IsAdmissible S') (p q : Q) : A.trans p q ∈ S' := h.1 p q

/-- Initial weights of an admissible automaton lie in `S'`. -/
theorem IsAdmissible.init_mem {S : Type u} {Q : Type v} {S' : Set S} {A : WeightedAutomaton S Q}
    (h : A.IsAdmissible S') (q : Q) : A.init q ∈ S' := h.2.1 q

/-- Final weights of an admissible automaton lie in `S'`. -/
theorem IsAdmissible.final_mem {S : Type u} {Q : Type v} {S' : Set S} {A : WeightedAutomaton S Q}
    (h : A.IsAdmissible S') (q : Q) : A.final q ∈ S' := h.2.2 q

/-- Semantics `‖A‖ = I M* F ∈ S` of a weighted automaton over an `ω`-continuous semiring
(`main.tex:589`). -/
def semantics {S : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    [Semiring S] [OmegaContinuousSemiring S] (A : WeightedAutomaton S Q) : S :=
  ∑ p : Q, ∑ q : Q, A.init p * OmegaContinuousSemiring.kleeneStar A.trans p q * A.final q

/-- Sum-over-pairs expansion of weighted automaton semantics. -/
theorem semantics_eq_sum {S : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    [Semiring S] [OmegaContinuousSemiring S] (A : WeightedAutomaton S Q) :
    A.semantics =
      ∑ p : Q, ∑ q : Q, A.init p * OmegaContinuousSemiring.kleeneStar A.trans p q * A.final q := by
  rw [semantics]

/-- Matrix-product form `‖A‖ = (I * M* * F) () ()` matching `main.tex:589`. -/
theorem semantics_eq_matrix_mul {S : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    [Semiring S] [OmegaContinuousSemiring S] (A : WeightedAutomaton S Q) :
    A.semantics =
      ((Matrix.of fun (_ : Unit) (p : Q) ↦ A.init p) *
        OmegaContinuousSemiring.kleeneStar A.trans *
        (Matrix.of fun (q : Q) (_ : Unit) ↦ A.final q)) () () := by
  simp only [semantics, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Series expansion `‖A‖ = ∑_{n ∈ ℕ} I M^n F`. -/
theorem semantics_eq_omegaSum_pow {S : Type u} {Q : Type v} [Fintype Q] [DecidableEq Q]
    [Semiring S] [OmegaContinuousSemiring S] (A : WeightedAutomaton S Q) :
    A.semantics =
      OmegaContinuousSemiring.omegaSum (fun n ↦
        ∑ p : Q, ∑ q : Q, A.init p * (A.trans ^ n) p q * A.final q) := by
  simp only [semantics, matrix_kleeneStar_apply]
  trans ∑ p : Q, OmegaContinuousSemiring.omegaSum (fun n ↦
      ∑ q : Q, A.init p * (A.trans ^ n) p q * A.final q)
  · apply Finset.sum_congr rfl
    intro p _
    trans ∑ q : Q, OmegaContinuousSemiring.omegaSum (fun n ↦
        A.init p * (A.trans ^ n) p q * A.final q)
    · apply Finset.sum_congr rfl
      intro q _
      rw [OmegaContinuousSemiring.mul_omegaSum, OmegaContinuousSemiring.omegaSum_mul]
    · exact OmegaContinuousSemiring.finset_sum_omegaSum Finset.univ _
  · exact OmegaContinuousSemiring.finset_sum_omegaSum Finset.univ _

/-- Map all weights of a weighted automaton by a function `f : S₁ → S₂`. -/
def map {S₁ : Type u} {S₂ : Type w} {Q : Type v} (f : S₁ → S₂)
    (A : WeightedAutomaton S₁ Q) : WeightedAutomaton S₂ Q where
  trans := A.trans.map f
  init q := f (A.init q)
  final q := f (A.final q)

/-- Transition matrix under `WeightedAutomaton.map`. -/
theorem map_trans_eq {S₁ : Type u} {S₂ : Type w} {Q : Type v} (f : S₁ → S₂)
    (A : WeightedAutomaton S₁ Q) :
    (A.map f).trans = A.trans.map f := by
  cases A
  rfl

/-- Entrywise characterization of `WeightedAutomaton.map`. -/
@[simp]
theorem map_trans {S₁ : Type u} {S₂ : Type w} {Q : Type v} (f : S₁ → S₂)
    (A : WeightedAutomaton S₁ Q) (p q : Q) :
    (A.map f).trans p q = f (A.trans p q) := by
  cases A
  rfl

/-- Initial weights under `WeightedAutomaton.map`. -/
@[simp]
theorem map_init {S₁ : Type u} {S₂ : Type w} {Q : Type v} (f : S₁ → S₂)
    (A : WeightedAutomaton S₁ Q) (q : Q) :
    (A.map f).init q = f (A.init q) := by
  cases A
  rfl

/-- Final weights under `WeightedAutomaton.map`. -/
@[simp]
theorem map_final {S₁ : Type u} {S₂ : Type w} {Q : Type v} (f : S₁ → S₂)
    (A : WeightedAutomaton S₁ Q) (q : Q) :
    (A.map f).final q = f (A.final q) := by
  cases A
  rfl

/-- Mapping a weighted automaton by an `ω`-continuous semiring homomorphism commutes with
its semantics: `‖A.map φ‖ = φ(‖A‖)`. -/
theorem map_semantics {S₁ : Type u} {S₂ : Type w} {Q : Type v}
    [Fintype Q] [DecidableEq Q] [Semiring S₁] [Semiring S₂]
    [OmegaContinuousSemiring S₁] [OmegaContinuousSemiring S₂]
    (φ : OmegaContinuousSemiring.Hom S₁ S₂) (A : WeightedAutomaton S₁ Q) :
    (A.map φ.toRingHom).semantics = φ.toRingHom A.semantics := by
  rw [semantics_eq_omegaSum_pow, semantics_eq_omegaSum_pow, φ.map_omegaSum]
  congr 1
  ext n
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hpow : (A.trans.map φ.toRingHom) ^ n = (A.trans ^ n).map φ.toRingHom := by
    induction n with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  simp only [map_init, map_final, map_mul]
  change φ.toRingHom (A.init p) * ((A.trans.map φ.toRingHom) ^ n) p q * φ.toRingHom (A.final q) =
    φ.toRingHom (A.init p) * φ.toRingHom ((A.trans ^ n) p q) * φ.toRingHom (A.final q)
  rw [hpow, Matrix.map_apply]

/-- Reindex the state space of a weighted automaton along an equivalence `e : Q ≃ Q'`. -/
def reindex {S : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q')
    (A : WeightedAutomaton S Q) : WeightedAutomaton S Q' where
  trans p' q' := A.trans (e.symm p') (e.symm q')
  init p' := A.init (e.symm p')
  final q' := A.final (e.symm q')

/-- Transition entries under `WeightedAutomaton.reindex`. -/
@[simp]
theorem reindex_trans {S : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q')
    (A : WeightedAutomaton S Q) (p' q' : Q') :
    (A.reindex e).trans p' q' = A.trans (e.symm p') (e.symm q') := by
  cases A
  rfl

/-- Initial weights under `WeightedAutomaton.reindex`. -/
@[simp]
theorem reindex_init {S : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q')
    (A : WeightedAutomaton S Q) (p' : Q') :
    (A.reindex e).init p' = A.init (e.symm p') := by
  cases A
  rfl

/-- Final weights under `WeightedAutomaton.reindex`. -/
@[simp]
theorem reindex_final {S : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q')
    (A : WeightedAutomaton S Q) (q' : Q') :
    (A.reindex e).final q' = A.final (e.symm q') := by
  cases A
  rfl

/-- Reindexing preserves admissibility. -/
theorem reindex_isAdmissible {S : Type u} {Q : Type v} {Q' : Type w}
    {S' : Set S} (e : Q ≃ Q') {A : WeightedAutomaton S Q} (hA : A.IsAdmissible S') :
    (A.reindex e).IsAdmissible S' :=
  ⟨fun p' q' ↦ hA.1 (e.symm p') (e.symm q'), fun p' ↦ hA.2.1 (e.symm p'),
    fun q' ↦ hA.2.2 (e.symm q')⟩

/-- Powers of a reindexed matrix agree with reindexing powers. -/
theorem reindex_trans_pow {S : Type u} {Q : Type v} {Q' : Type w}
    [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q'] [Semiring S]
    (e : Q ≃ Q') (A : WeightedAutomaton S Q) (n : ℕ) (p' q' : Q') :
    ((A.reindex e).trans ^ n) p' q' = (A.trans ^ n) (e.symm p') (e.symm q') := by
  induction n generalizing p' q' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e.symm _ _ fun r' ↦ ?_
    rw [ih]
    rfl

/-- Reindexing the state space preserves weighted-automaton semantics. -/
theorem reindex_semantics {S : Type u} {Q : Type v} {Q' : Type w}
    [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']
    [Semiring S] [OmegaContinuousSemiring S] (e : Q ≃ Q') (A : WeightedAutomaton S Q) :
    (A.reindex e).semantics = A.semantics := by
  rw [semantics_eq_omegaSum_pow, semantics_eq_omegaSum_pow]
  congr 1
  ext n
  refine Fintype.sum_equiv e.symm _ _ fun p' ↦ ?_
  refine Fintype.sum_equiv e.symm _ _ fun q' ↦ ?_
  rw [reindex_trans_pow]
  rfl

end WeightedAutomaton

end Papers.arxiv_2512_13185
