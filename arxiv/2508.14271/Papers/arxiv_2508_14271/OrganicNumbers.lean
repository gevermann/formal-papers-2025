module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.Substructures
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Organic Numbers (`is a` and `is a b`)

This module formalizes Sections 10.1–10.2 (*Organic Numbers*, Figure 4 and Figure 5 Rows 1–5) of
Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Section 10.1 (`is a` ≅ ℕ and Figure 4)**: `isOp [a]` on `FreeMonoid Coda`
  (`isAtomSpace_properties`, `replicateAtomEquiv`), `AddMonoid.End ℕ ≃+* ℕ`
  (`natAddMonoidEndEquiv`), `satSubspace`, `modSubspace`, and `remSubspace p q n` (Equation 10:
  `remSubspace_idempotent`, `remSubspace_add_eq`, `isSpace_remSpaceOp`,
  `remSubspace_specializations`, `remSubspace_figure4_examples`, `proseRemFormula_counterexample`,
  `nat_subspace_classification`, `nonReductiveNatSubspace_counterexample`,
  `nat_subspace_unrestricted_classification`), and field subspaces of `ℕ`
  (`zmodAddMonoidEnd_isUnit_iff_prime`, `isFieldSpace_zmod_iff_prime`,
  `isFieldSpace_remSpaceOp_iff`, `isFieldSpace_remSpaceOp_one_two`).
- **Section 10.2 (`is a b` = N₂ and Figure 5 Rows 2–5)**: `n2_projections_and_length_subspaces`,
  `reduce` on `ℤ` (`intAddMonoidEndEquiv`, `intAddMonoidEnd_comm_swap`), `sort` on `Fin 2 → ℕ`
  (`natMatrix2_comm_swap_iff`, `isUnit_matrix2_nat_iff`, `symMatrix2NatSubsemiring`,
  `symMatrix2NatEquiv`), `sort` + `b b ↦ b` (`NatBoolSort`, `natBoolSortEndo_classification`,
  `natBoolBlockDiagSubsemiring`, `natBoolBlockDiagEquiv`, `natBoolBlockDiagEquiv_ops`), `sort` +
  `b b ↦ ()` (`NatZMod2Sort`, `natZMod2SortEndo_classification`, `natZMod2BlockDiagSubsemiring`,
  `natZMod2BlockDiagEquiv`), and `sort` + GCD reduction (`gcdReduce`, `gcdReduce_idempotent`,
  `gcdReduce_coprime`, `gcdReduce_not_space_counterexample`).

## Formalization notes

- In Section 10.1 (`space.tex`, line 593), the inline formula `min(n mod p, q - 1)` disagrees with
  Equation (10) and Figure 4 at `(1, 4, 2)` and fails the space equation at `(3, 2)`
  (`proseRemFormula_counterexample`); the exact closed form of Equation (10) is `remSubspace`.
- In Section 10.1 (`space.tex`, lines 593–594), the prose states that the only subspaces of `N` are
  `1`, constants, and `rem(p, q)` for `p, q ≥ 1`. Without the reductive condition `s n ≤ n`, the
  operator `s n = if n % 2 = 0 then 2 else 3` is a subspace of `N` distinct from `1`, all
  constants, and every `rem(p, q)` (`nonReductiveNatSubspace_counterexample`). Up to `~ᵢ`
  equivalence and space isomorphism `SpaceIso`, however, every non-identity subspace of `(ℕ, +)` is
  canonically represented by `remSpaceOp p q` for `1 ≤ p ≤ q` (with `p = q = 1` covering all
  constant subspaces, `nat_subspace_unrestricted_classification`).
- In Section 10.1 (`space.tex`, line 594) and Section 11 (`space.tex`, lines 712–713), the prose
  states that the only field subspaces of `N` are `rem(p, p)` for prime `p`. Under `IsFieldSpace`,
  `remSpaceOp p q` (`1 ≤ p ≤ q`) is a field space iff `(p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨
  (p = q ∧ Nat.Prime p)` (`isFieldSpace_remSpaceOp_iff`): in particular, the 2-element saturation
  subspace `rem(1, 2)` (`bool`) is a non-constant field subspace of `N`
  (`isFieldSpace_remSpaceOp_one_two`).
- In Section 10.2 (`space.tex`, lines 656–658 vs. Figure 5 Row 4), reducing `b b ↦ b` after `sort`
  yields `NatBoolSort` with OR addition `(n, α) + (m, β) = (n + m, α || β)` (whose block-diagonal
  endomorphisms match `ℕ × Bool`), whereas Figure 5 Row 4 prints `bb = ()` and `ℕ × ℤ₂`
  (`NatZMod2Sort`, whose block-diagonal endomorphisms are isomorphic as a semiring to `ℕ × ZMod 2`
  via `natZMod2BlockDiagEquiv`).
- In Section 10.2 (`space.tex`, lines 659–661), `gcdReduce` is idempotent (`gcdReduce_idempotent`)
  but fails the space equation under mediant addition (`gcdReduce_not_space_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

open scoped BigOperators Matrix

private lemma sum_fin2 {R : Type*} [AddCommMonoid R] (f : Fin 2 → R) :
    (∑ j : Fin 2, f j) = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = f 0 + f 1
  rw [add_zero]

private lemma if_true_of {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma if_false_of {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by split_ifs; rfl

@[simp]
private lemma isOp_def (A B : PureData) :
    isOp A B = B.filter (fun c => decide (c ∈ A)) := rfl

/-! ### Section 10.1: Organic Natural Numbers `is a` and `rem(p, q)` -/

/-- Filtering pure data to a single atom `a` via `isOp [a]` defines an algebraic distributive
space on `FreeMonoid Coda` whose elements have the form `List.replicate n a`. -/
theorem isAtomSpace_properties (a : Coda) :
    let N : DataOp (FreeMonoid Coda) := fun X => FreeMonoid.ofList (isOp [a] X.toList)
    IsSpace N ∧
      DataOp.IsDistributive N ∧
      DataOp.IsAlgebraic N ∧
      ∀ X : PureData, isOp [a] X = List.replicate (isOp [a] X).length a := by
  have hrep : ∀ X : PureData, isOp [a] X = List.replicate (isOp [a] X).length a := fun X => by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [isOp_def, List.mem_filter, decide_eq_true_eq, List.mem_singleton] at hc
    exact hc.2
  have hidemp :
      DataOp.IsIdempotent
        (fun X : FreeMonoid Coda => FreeMonoid.ofList (isOp [a] X.toList)) :=
    DataOp.ext fun X => FreeMonoid.ext <| by
      change isOp [a] (isOp [a] X.toList) = isOp [a] X.toList; simp
  have hdist :
      DataOp.IsDistributive
        (fun X : FreeMonoid Coda => FreeMonoid.ofList (isOp [a] X.toList)) :=
    fun X Y => FreeMonoid.ext <| by
      change isOp [a] (X.toList ++ Y.toList) = isOp [a] X.toList ++ isOp [a] Y.toList; simp
  refine ⟨isSpace_of_idempotent_of_distributive hidemp hdist, hdist, fun X Y => ?_, hrep⟩
  apply FreeMonoid.ext
  change isOp [a] (X.toList ++ Y.toList) = isOp [a] (Y.toList ++ X.toList)
  rw [hrep (X.toList ++ Y.toList), hrep (Y.toList ++ X.toList)]
  congr 1; simp [Nat.add_comm]

/-- For any atom `a : Coda`, `n ↦ List.replicate n a` is a bijection between `ℕ` and the fixed
points `{X : PureData // isOp [a] X = X}`. -/
def replicateAtomEquiv (a : Coda) :
    ℕ ≃ {X : PureData // isOp [a] X = X} where
  toFun n := ⟨List.replicate n a, by simp⟩
  invFun X := X.1.length
  left_inv _ := List.length_replicate
  right_inv X := Subtype.ext <| by
    have h := (isAtomSpace_properties a).2.2.2 X.1
    rw [X.2] at h; exact h.symm

/-- Canonical semiring equivalence `AddMonoid.End ℕ ≃+* ℕ` mapping an additive endomorphism `f` of
`ℕ` to `f 1` and `k : ℕ` to multiplication by `k` (where multiplication in `AddMonoid.End ℕ` is
composition). -/
def natAddMonoidEndEquiv : AddMonoid.End ℕ ≃+* ℕ where
  toFun f := f 1
  invFun k := ⟨⟨fun n => k * n, Nat.mul_zero k⟩, Nat.mul_add k⟩
  left_inv f := AddMonoidHom.ext fun n => by
    change f 1 * n = f n
    simpa [Nat.mul_comm] using (map_nsmul f n 1).symm
  right_inv k := Nat.mul_one k
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    simpa [Nat.mul_comm] using map_nsmul f (g 1) 1
  map_add' _ _ := rfl

/-- Saturation subspace operator `satSubspace k n = min n k` on `ℕ`. -/
def satSubspace (k n : ℕ) : ℕ := min n k

/-- Modular arithmetic subspace operator `modSubspace p n = n % p` on `ℕ`. -/
def modSubspace (p n : ℕ) : ℕ := n % p

/-- General monogenic subspace operator `remSubspace p q n` (`while n >= p, q: remove p from n`):
for `n < max p q` it returns `n`, and for `n ≥ max p q` it returns
`(max p q - p) + (n - (max p q - p)) % p`. -/
def remSubspace (p q n : ℕ) : ℕ :=
  if n < max p q then n else (max p q - p) + (n - (max p q - p)) % p

/-- The data operator on `Multiplicative ℕ` induced by `remSubspace p q`. -/
def remSpaceOp (p q : ℕ) : DataOp (Multiplicative ℕ) :=
  fun x => Multiplicative.ofAdd (remSubspace p q (Multiplicative.toAdd x))

/-- When `max p q - p ≤ n`, `remSubspace p q n` equals `(max p q - p) + (n - (max p q - p)) % p` in
both branches of the conditional. -/
lemma remSubspace_eq_of_sub_le {p q n : ℕ} (hn : max p q - p ≤ n) :
    remSubspace p q n = (max p q - p) + (n - (max p q - p)) % p := by
  dsimp [remSubspace]; split_ifs with hlt
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rfl

/-- For `1 ≤ p`, `remSubspace p q n` is strictly bounded by `max p q`. -/
lemma remSubspace_lt_max {p q : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    remSubspace p q n < max p q := by
  dsimp [remSubspace]; split_ifs with hlt
  · exact hlt
  · have hmod : (n - (max p q - p)) % p < p := Nat.mod_lt _ hp; omega

/-- `remSubspace p q` is idempotent for `1 ≤ p`. -/
theorem remSubspace_idempotent {p q : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    remSubspace p q (remSubspace p q n) = remSubspace p q n :=
  if_true_of (remSubspace_lt_max hp n) _ _

/-- Left absorption under addition for `remSubspace p q`. -/
lemma remSubspace_add_left {p q : ℕ} (m n : ℕ) :
    remSubspace p q (remSubspace p q m + n) = remSubspace p q (m + n) := by
  by_cases hm : m < max p q
  · have h1 : remSubspace p q m = m := if_true_of hm _ _; rw [h1]
  · have h1 : remSubspace p q m = (max p q - p) + (m - (max p q - p)) % p := if_false_of hm _ _
    have hle1 : max p q - p ≤ remSubspace p q m + n := by omega
    have hle2 : max p q - p ≤ m + n := by omega
    rw [remSubspace_eq_of_sub_le hle1, remSubspace_eq_of_sub_le hle2]; congr 1
    have hsub1 : remSubspace p q m + n - (max p q - p) = (m - (max p q - p)) % p + n := by omega
    have hsub2 : m + n - (max p q - p) = (m - (max p q - p)) + n := by omega
    rw [hsub1, hsub2, Nat.mod_add_mod]

/-- `remSubspace p q` satisfies the space equation on `(ℕ, +)`. -/
theorem remSubspace_add_eq (p q m n : ℕ) :
    remSubspace p q (m + n) = remSubspace p q (remSubspace p q m + remSubspace p q n) := by
  calc
    remSubspace p q (m + n) = remSubspace p q (remSubspace p q m + n) :=
      (remSubspace_add_left m n).symm
    _ = remSubspace p q (n + remSubspace p q m) := by rw [Nat.add_comm]
    _ = remSubspace p q (remSubspace p q n + remSubspace p q m) :=
      (remSubspace_add_left n _).symm
    _ = remSubspace p q (remSubspace p q m + remSubspace p q n) := by rw [Nat.add_comm]

/-- For every `1 ≤ p`, `remSpaceOp p q` is an algebraic space on `Multiplicative ℕ`. -/
theorem isSpace_remSpaceOp {p q : ℕ} (hp : 1 ≤ p) :
    IsSpace (remSpaceOp p q) ∧ DataOp.IsAlgebraic (remSpaceOp p q) := by
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨⟨DataOp.ext fun x => congrArg Multiplicative.ofAdd
    (remSubspace_idempotent hp (Multiplicative.toAdd x)), fun x y => ?_⟩, fun x y => ?_⟩
  · exact congrArg Multiplicative.ofAdd
      (remSubspace_add_eq p q (Multiplicative.toAdd x) (Multiplicative.toAdd y))
  · exact congrArg Multiplicative.ofAdd
      (congrArg (remSubspace p q) (Nat.add_comm (Multiplicative.toAdd x) (Multiplicative.toAdd y)))

/-- Specializations of `remSubspace`: `remSubspace p p n = n % p` (`modSubspace p n`), and
`remSubspace 1 q n = min n (q - 1)` (`satSubspace (q - 1) n`) for `1 ≤ q`. -/
theorem remSubspace_specializations :
    (∀ (p n : ℕ), remSubspace p p n = modSubspace p n) ∧
      (∀ {q : ℕ}, 1 ≤ q → ∀ n : ℕ, remSubspace 1 q n = satSubspace (q - 1) n) := by
  refine ⟨fun p n => by rw [remSubspace_eq_of_sub_le (by simp)]; simp [modSubspace],
    fun {q} hq n => ?_⟩
  dsimp [remSubspace, satSubspace]; rw [Nat.max_eq_right hq]
  split_ifs with hlt
  · omega
  · simp only [Nat.mod_one, Nat.add_zero]; omega

/-- Verification of the three example curves `rem(3, 3)`, `rem(2, 2)`, and `rem(1, 4)`. -/
theorem remSubspace_figure4_examples (n : ℕ) :
    remSubspace 3 3 n = n % 3 ∧
      remSubspace 2 2 n = n % 2 ∧
      remSubspace 1 4 n = min n 3 :=
  ⟨remSubspace_specializations.1 3 n,
   remSubspace_specializations.1 2 n,
   remSubspace_specializations.2 (by decide) n⟩

/-- The literal inline formula `min (n % p) (q - 1)` printed in the prose for `rem(p, q)`. -/
def proseRemFormula (p q n : ℕ) : ℕ := min (n % p) (q - 1)

/-- Counterexample showing that `proseRemFormula` disagrees with `remSubspace 1 4` at `n = 2`
(`0 ≠ 2`) and fails the space equation at `(p, q) = (3, 2)` for `1 + 2`. -/
theorem proseRemFormula_counterexample :
    proseRemFormula 1 4 2 = 0 ∧ remSubspace 1 4 2 = 2 ∧ proseRemFormula 1 4 2 ≠ remSubspace 1 4 2 ∧
      proseRemFormula 3 2 (1 + 2) = 0 ∧
      proseRemFormula 3 2 (proseRemFormula 3 2 1 + proseRemFormula 3 2 2) = 1 ∧
      proseRemFormula 3 2 (1 + 2) ≠
        proseRemFormula 3 2 (proseRemFormula 3 2 1 + proseRemFormula 3 2 2) := by
  decide

private lemma nat_subspace_eq_remSubspace_of_threshold {s : ℕ → ℕ} {q : ℕ}
    (hadd : ∀ x y : ℕ, s (x + y) = s (s x + s y))
    (hlt : ∀ n < q, s n = n) (hq : s q < q) (n : ℕ) :
    s n = remSubspace (q - s q) q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set p := q - s q
    have hmax : max p q = q := Nat.max_eq_right (Nat.sub_le q (s q))
    by_cases hn : n < q
    · have hrem : remSubspace p q n = n := if_true_of (by omega) _ _; rw [hlt n hn, hrem]
    · have hsq_id : s (s q) = s q := hlt (s q) hq
      have hstep : s n = s (n - p) := by
        have hdecomp : n = q + (n - q) := by omega
        have hsubp : s q + (n - q) = n - p := by omega
        calc
          s n = s (q + (n - q)) := by rw [← hdecomp]
          _ = s (s q + s (n - q)) := hadd q (n - q)
          _ = s (s (s q) + s (n - q)) := by rw [hsq_id]
          _ = s (s q + (n - q)) := (hadd (s q) (n - q)).symm
          _ = s (n - p) := by rw [hsubp]
      have hrem_step : remSubspace p q n = remSubspace p q (n - p) := by
        rw [remSubspace_eq_of_sub_le (by omega), remSubspace_eq_of_sub_le (by omega)]; congr 1
        have hmod : n - (max p q - p) = (n - p - (max p q - p)) + p := by omega
        rw [hmod, Nat.add_mod_right]
      rw [hstep, hrem_step, ih (n - p) (by omega)]

/-- Classification of all reductive subspaces of `(ℕ, +)`: every function `s : ℕ → ℕ` satisfying the
space equation `s (x + y) = s (s x + s y)` and reductive condition `s n ≤ n` is either the identity
`s n = n` or equals `remSubspace p q` for parameters `1 ≤ p ≤ q` (namely where `q` is the least
threshold with `s q < q` and `p = q - s q`). -/
theorem nat_subspace_classification (s : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, s (x + y) = s (s x + s y))
    (hle : ∀ n : ℕ, s n ≤ n) :
    (∀ n : ℕ, s n = n) ∨
      ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ ∀ n : ℕ, s n = remSubspace p q n := by
  by_cases hall : ∀ n : ℕ, s n = n
  · exact Or.inl hall
  · right; push Not at hall
    have hex : ∃ m : ℕ, s m < m := by
      rcases hall with ⟨m, hm⟩; exact ⟨m, Nat.lt_of_le_of_ne (hle m) hm⟩
    classical
    let q := Nat.find hex
    have hq : s q < q := Nat.find_spec hex
    have hlt : ∀ n < q, s n = n := fun n hn =>
      Nat.le_antisymm (hle n) (Nat.not_lt.mp (Nat.find_min hex hn))
    exact ⟨q - s q, q, by omega, Nat.sub_le q (s q),
      nat_subspace_eq_remSubspace_of_threshold hadd hlt hq⟩

/-- Counterexample showing that without the reductive assumption `s n ≤ n`, the non-reductive
operator `s n = if n % 2 = 0 then 2 else 3` is a space on `Multiplicative ℕ` that is neither the
identity, nor a constant operator, nor equal to `remSubspace p q` for any `p, q : ℕ`. -/
theorem nonReductiveNatSubspace_counterexample :
    let s : ℕ → ℕ := fun n => if n % 2 = 0 then 2 else 3
    IsSpace (fun x : Multiplicative ℕ => Multiplicative.ofAdd (s (Multiplicative.toAdd x))) ∧
      ¬ (∀ n : ℕ, s n = n) ∧
      ¬ (∃ c : ℕ, ∀ n : ℕ, s n = c) ∧
      ¬ (∃ p q : ℕ, ∀ n : ℕ, s n = remSubspace p q n) := by
  dsimp
  set s : ℕ → ℕ := fun n => if n % 2 = 0 then 2 else 3
  have hmod : ∀ n : ℕ, s n % 2 = n % 2 := fun n => by
    dsimp [s]; split_ifs with h <;> omega
  have hidemp : ∀ n : ℕ, s (s n) = s n := fun n => by
    by_cases h : n % 2 = 0 <;> simp [s, h]
  have hadd : ∀ x y : ℕ, s (x + y) = s (s x + s y) := fun x y => by
    have hxy : (s x + s y) % 2 = (x + y) % 2 := by
      rw [Nat.add_mod, hmod x, hmod y, ← Nat.add_mod]
    dsimp [s]; rw [hxy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isSpace_iff_idempotent_and_eq5
      (fun x : Multiplicative ℕ => Multiplicative.ofAdd (s (Multiplicative.toAdd x)))).mpr
      ⟨DataOp.ext fun x => congrArg Multiplicative.ofAdd (hidemp (Multiplicative.toAdd x)),
        fun x y => congrArg Multiplicative.ofAdd
          (hadd (Multiplicative.toAdd x) (Multiplicative.toAdd y))⟩
  · intro hid; have h0 := hid 0; simp at h0
  · rintro ⟨c, hc⟩
    have h0 := hc 0; have h1 := hc 1
    simp at h0 h1; omega
  · rintro ⟨p, q, hpq⟩
    have h0 := hpq 0
    have hrem0 : remSubspace p q 0 = 0 := by
      dsimp [remSubspace]; split_ifs with hlt
      · rfl
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        simp [hp0, hq0]
    rw [hrem0] at h0; simp at h0

private lemma remSubspace_step_sub {p q n : ℕ} (hpq : p ≤ q) (hn : q ≤ n) :
    remSubspace p q n = remSubspace p q (n - p) := by
  have hmax : max p q = q := Nat.max_eq_right hpq
  rw [remSubspace_eq_of_sub_le (by omega), remSubspace_eq_of_sub_le (by omega)]; congr 1
  have hmod : n - (max p q - p) = (n - p - (max p q - p)) + p := by omega
  rw [hmod, Nat.add_mod_right]

/-- Unrestricted classification of all subspaces of `(ℕ, +)`: every idempotent function `s : ℕ → ℕ`
satisfying `s (x + y) = s (s x + s y)` is either the identity `s n = n` or factors through
`remSubspace p q` for some `1 ≤ p ≤ q` via a section `f : ℕ → ℕ` (with `p = 1, q = 1` covering all
constant subspaces `s n = f 0`), and the induced space operator is both `~ᵢ`-equivalent
(`Endo.idempEquiv`) and isomorphic (`SpaceIso`) to `remSpaceOp p q`. -/
theorem nat_subspace_unrestricted_classification (s : ℕ → ℕ)
    (hidemp : ∀ n : ℕ, s (s n) = s n)
    (hadd : ∀ x y : ℕ, s (x + y) = s (s x + s y)) :
    (∀ n : ℕ, s n = n) ∨
      ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧
        ∃ f : ℕ → ℕ,
          (∀ k < q, remSubspace p q (f k) = k) ∧
          (∀ n : ℕ, s n = f (remSubspace p q n)) ∧
          Endo.idempEquiv
            (passEndo (fun x : Multiplicative ℕ =>
              Multiplicative.ofAdd (s (Multiplicative.toAdd x))))
            (passEndo (remSpaceOp p q)) ∧
          Nonempty (SpaceIso
            (fun x : Multiplicative ℕ =>
              Multiplicative.ofAdd (s (Multiplicative.toAdd x)))
            (remSpaceOp p q)) := by
  by_cases hinj : Function.Injective s
  · exact Or.inl fun n => hinj (hidemp n)
  · right
    have hex : ∃ b : ℕ, ∃ a < b, s a = s b := by
      unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨x, y, hxy, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨y, x, hlt, hxy⟩
      · exact ⟨x, y, hgt, hxy.symm⟩
    classical
    let q := Nat.find hex
    obtain ⟨a, haq, has⟩ := Nat.find_spec hex
    have hinj_lt : ∀ i j : ℕ, i < q → j < q → s i = s j → i = j := fun i j hi hj hij => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min hex hj ⟨i, hlt, hij⟩
      · exact Nat.find_min hex hi ⟨j, hgt, hij.symm⟩
    let p := q - a
    have hp : 1 ≤ p := by omega
    have hpq : p ≤ q := Nat.sub_le q a
    have hmax : max p q = q := Nat.max_eq_right hpq
    have hs_factor : ∀ n : ℕ, s n = s (remSubspace p q n) := fun n => by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : n < q
        · have hrem : remSubspace p q n = n := if_true_of (by omega) _ _; rw [hrem]
        · have hstep : s n = s (n - p) := by
            have hdecomp : n = q + (n - q) := by omega
            have hsubp : a + (n - q) = n - p := by omega
            calc
              s n = s (q + (n - q)) := by rw [← hdecomp]
              _ = s (s q + s (n - q)) := hadd q (n - q)
              _ = s (s a + s (n - q)) := by rw [has]
              _ = s (a + (n - q)) := (hadd a (n - q)).symm
              _ = s (n - p) := by rw [hsubp]
          rw [hstep, remSubspace_step_sub hpq (by omega), ih (n - p) (by omega)]
    have hsec : ∀ k < q, remSubspace p q (s k) = k := fun k hk => by
      have hlt_rem : remSubspace p q (s k) < q := by
        simpa [hmax] using remSubspace_lt_max (q := q) hp (s k)
      exact hinj_lt _ _ hlt_rem hk ((hs_factor (s k)).symm.trans (hidemp k))
    let S_s : DataOp (Multiplicative ℕ) :=
      fun x => Multiplicative.ofAdd (s (Multiplicative.toAdd x))
    have hSs : IsSpace S_s := (isSpace_iff_idempotent_and_eq5 S_s).mpr
      ⟨DataOp.ext fun x => congrArg Multiplicative.ofAdd (hidemp (Multiplicative.toAdd x)),
       fun x y => congrArg Multiplicative.ofAdd
         (hadd (Multiplicative.toAdd x) (Multiplicative.toAdd y))⟩
    have hR : IsSpace (remSpaceOp p q) := (isSpace_remSpaceOp hp).1
    have hSR : S_s * remSpaceOp p q = S_s := DataOp.ext fun x =>
      congrArg Multiplicative.ofAdd (hs_factor (Multiplicative.toAdd x)).symm
    have hRS : remSpaceOp p q * S_s = remSpaceOp p q := DataOp.ext fun x => by
      apply congrArg Multiplicative.ofAdd
      change remSubspace p q (s (Multiplicative.toAdd x)) =
        remSubspace p q (Multiplicative.toAdd x)
      rw [hs_factor (Multiplicative.toAdd x)]
      exact hsec _ (by simpa [hmax] using remSubspace_lt_max (q := q) hp (Multiplicative.toAdd x))
    have hIso : SpaceIso S_s (remSpaceOp p q) :=
      { hom := remSpaceOp p q
        inv := S_s
        isHom_hom := (isHomomorphism_iff_apply hSs).mpr
          ⟨⟨hRS, hR.mul_self⟩, fun x y => by
            change (remSpaceOp p q * S_s) (x * y) =
              remSpaceOp p q (remSpaceOp p q x * remSpaceOp p q y)
            rw [hRS]; exact hR.eq5 x y⟩
        isHom_inv := (isHomomorphism_iff_apply hR).mpr
          ⟨⟨hSR, hSs.mul_self⟩, fun x y => by
            change (S_s * remSpaceOp p q) (x * y) = S_s (S_s x * S_s y)
            rw [hSR]; exact hSs.eq5 x y⟩
        inv_mul_hom := hSR
        hom_mul_inv := hRS }
    exact ⟨p, q, hp, hpq, s, hsec, hs_factor, ⟨Endo.ext hSR, Endo.ext hRS⟩, ⟨hIso⟩⟩

/-- Canonical ring equivalence `AddMonoid.End (ZMod p) ≃+* ZMod p` identifying additive
endomorphisms of `ZMod p` (`rem(p, p)` for `p ≠ 0`) with scalar multiplication. -/
def zmodAddMonoidEndEquiv (p : ℕ) [NeZero p] : AddMonoid.End (ZMod p) ≃+* ZMod p where
  toFun f := f 1
  invFun a := AddMonoidHom.mulLeft a
  left_inv f := AddMonoidHom.ext fun x => by
    change f 1 * x = f x; have hx : x = x.val • (1 : ZMod p) := by simp
    calc
      f 1 * x = x.val • f 1 := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
      _ = f (x.val • (1 : ZMod p)) := (map_nsmul f x.val 1).symm
      _ = f x := by rw [← hx]
  right_inv a := mul_one a
  map_mul' f g := by
    change f (g 1) = f 1 * g 1; have hg : g 1 = (g 1).val • (1 : ZMod p) := by simp
    calc
      f (g 1) = f ((g 1).val • (1 : ZMod p)) := by rw [← hg]
      _ = (g 1).val • f 1 := map_nsmul f (g 1).val 1
      _ = f 1 * g 1 := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  map_add' _ _ := rfl

/-- On `ZMod p` (`2 ≤ p`), every nonzero additive endomorphism is invertible (so `rem(p, p)` is a
field subspace of `N`) if and only if `Nat.Prime p`. -/
theorem zmodAddMonoidEnd_isUnit_iff_prime {p : ℕ} (hp : 2 ≤ p) :
    (∀ f : AddMonoid.End (ZMod p), f ≠ 0 → IsUnit f) ↔ Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · intro h; by_contra hnot
    rcases Nat.exists_dvd_of_not_prime2 hp hnot with ⟨d, hdvd, hd2, hdp⟩
    let a : ZMod p := (d : ZMod p)
    have ha0 : a ≠ 0 := fun h0 =>
      Nat.not_le_of_gt hdp (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).mp h0))
    have hf0 : (zmodAddMonoidEndEquiv p).symm a ≠ 0 := fun h0 =>
      ha0 (by simpa using congrArg (zmodAddMonoidEndEquiv p) h0)
    have hunit : IsUnit a := by simpa using (h _ hf0).map (zmodAddMonoidEndEquiv p)
    rcases hdvd with ⟨k, hk⟩
    have hk0 : (k : ZMod p) ≠ 0 := fun h0 => by
      have hkdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; omega
      have hple : p ≤ k := Nat.le_of_dvd hkpos hkdvd
      nlinarith
    have hmul0 : a * (k : ZMod p) = 0 := by dsimp [a]; norm_cast; rw [← hk, ZMod.natCast_self]
    exact hk0 (hunit.mul_right_eq_zero.mp hmul0)
  · intro hprime f hf
    let a : ZMod p := zmodAddMonoidEndEquiv p f
    have hf1 : a ≠ 0 := fun h0 => hf ((zmodAddMonoidEndEquiv p).injective (by simpa [a] using h0))
    have hval0 : a.val ≠ 0 := fun h0 => hf1 (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
    have hnotdvd : ¬ p ∣ a.val :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval0) (ZMod.val_lt a)
    have hcop : Nat.gcd a.val p = 1 := (hprime.coprime_iff_not_dvd.mpr hnotdvd).symm
    have ha : a * a⁻¹ = 1 := by rw [ZMod.mul_inv_eq_gcd, hcop, Nat.cast_one]
    have hunit : IsUnit a := ⟨⟨a, a⁻¹, ha, by rw [mul_comm, ha]⟩, rfl⟩
    simpa [a] using hunit.map (zmodAddMonoidEndEquiv p).symm

/-- For `2 ≤ p`, the modular space `rem(p, p)` (`Multiplicative (ZMod p)` with `S = DataOp.pass`)
is a field space (`IsFieldSpace`) if and only if `Nat.Prime p`. -/
theorem isFieldSpace_zmod_iff_prime {p : ℕ} (hp : 2 ≤ p) :
    IsFieldSpace (isSpace_pass_null_const (1 : Multiplicative (ZMod p))).1 ↔ Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  set hPass := (isSpace_pass_null_const (1 : Multiplicative (ZMod p))).1
  constructor
  · intro hField; by_contra hnot
    rcases Nat.exists_dvd_of_not_prime2 hp hnot with ⟨d, hdvd, hd2, hdp⟩
    have hdpos : 0 < d := by omega
    let op : DataOp (Multiplicative (ZMod p)) := fun x =>
      Multiplicative.ofAdd (((Multiplicative.toAdd x).val % d : ℕ) : ZMod p)
    have hval : ∀ a : ZMod p, (((a.val % d : ℕ) : ZMod p)).val = a.val % d := fun a =>
      ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt a.val hdpos) hdp)
    have hop_space : IsSpace op := fun x y => by
      dsimp [op]
      have hmod : ∀ u v : ZMod p,
          (((u.val % d : ℕ) : ZMod p) + v).val % d = (u + v).val % d := fun u v => by
        rw [ZMod.val_add, ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
          hval, Nat.mod_add_mod]
      refine ⟨congrArg (fun n : ℕ => Multiplicative.ofAdd (n : ZMod p)) (hmod _ _).symm,
        congrArg (fun n : ℕ => Multiplicative.ofAdd (n : ZMod p)) ?_⟩
      rw [add_comm (Multiplicative.toAdd x), ← hmod, add_comm]
    have hsNe : passEndo op ≠ Endo.one hPass := fun heq => by
      have h2 := congrArg Multiplicative.toAdd
        (congrFun (congrArg Endo.op heq) (Multiplicative.ofAdd (d : ZMod p)))
      change (((d : ZMod p).val % d : ℕ) : ZMod p) = (d : ZMod p) at h2
      rw [ZMod.val_natCast_of_lt hdp, Nat.mod_self, Nat.cast_zero] at h2
      exact Nat.not_le_of_gt hdp (Nat.le_of_dvd hdpos ((ZMod.natCast_eq_zero_iff d p).mp h2.symm))
    have h2 := congrArg Multiplicative.toAdd (congrFun
      (congrArg Endo.op (hField (passEndo op) hop_space hsNe)) (Multiplicative.ofAdd (1 : ZMod p)))
    have h1val : (1 : ZMod p).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < p)
    change (((0 : ZMod p).val % d : ℕ) : ZMod p) =
      (((1 : ZMod p).val % d : ℕ) : ZMod p) at h2
    rw [ZMod.val_zero, Nat.zero_mod, h1val, Nat.mod_eq_of_lt (by omega)] at h2
    have h01 := congrArg ZMod.val h2
    rw [Nat.cast_zero, Nat.cast_one, ZMod.val_zero, h1val] at h01; omega
  · intro hprime s hsSub hsNe
    let g : ZMod p → ZMod p := fun a => Multiplicative.toAdd (s.op (Multiplicative.ofAdd a))
    have hg_left : ∀ a b : ZMod p, g (a + b) = g (g a + b) := fun a b => by
      simpa [g] using congrArg Multiplicative.toAdd
        (hsSub (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).1
    have hex : ∃ a₀ : ZMod p, g a₀ ≠ a₀ := by
      by_contra hall; push Not at hall
      exact hsNe (Endo.ext_apply fun x => by
        simpa [g] using congrArg Multiplicative.ofAdd (hall (Multiplicative.toAdd x)))
    rcases hex with ⟨y, hy⟩
    set x := g y; set d := y - x
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hy.symm
    have hshift : ∀ z : ZMod p, g (z + d) = g z := fun z => by
      have h1 : z + d = (x + d) + (z - x) := by ring
      have h2 : x + d = y := by ring
      have h3 : x + (z - x) = z := by ring
      have hxidem : g y = x := rfl
      rw [h1, hg_left (x + d) (z - x), h2, hxidem, h3]
    have hshift_nsmul : ∀ (k : ℕ) (z : ZMod p), g (z + k • d) = g z := fun k z => by
      induction k with
      | zero => simp
      | succ m ih => rw [succ_nsmul, ← add_assoc, hshift, ih]
    have hconst_g : ∀ w : ZMod p, g w = g 0 := fun w => by
      have hval0 : d.val ≠ 0 := fun h0 =>
        hd0 (by rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
      have hcop : Nat.gcd d.val p = 1 :=
        (hprime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval0) (ZMod.val_lt d))).symm
      have hinv : d⁻¹ * d = 1 := by rw [mul_comm, ZMod.mul_inv_eq_gcd, hcop, Nat.cast_one]
      have hk : (0 : ZMod p) + (w * d⁻¹).val • d = w := by
        rw [zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, hinv, mul_one]
      rw [← hk]; exact hshift_nsmul (w * d⁻¹).val 0
    refine Endo.ext_apply fun u => ?_
    simp only [Endo.mul_apply, Endo.zero_apply, DataOp.pass_apply]
    simpa [g] using (congrArg Multiplicative.ofAdd (hconst_g (Multiplicative.toAdd u))).symm

/-- Complete classification of field subspaces among `remSpaceOp p q` (`1 ≤ p ≤ q`): `rem(p, q)` is
a field space (`IsFieldSpace`) if and only if `(p, q) = (1, 1)` (the trivial 1-element constant
space), `(p, q) = (1, 2)` (the 2-element saturation space `bool`), or `p = q` with `Nat.Prime p`
(the prime modular spaces `ZMod p`). -/
theorem isFieldSpace_remSpaceOp_iff {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    IsFieldSpace (isSpace_remSpaceOp (q := q) hp).1 ↔
      (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = q ∧ Nat.Prime p) := by
  set hR := (isSpace_remSpaceOp (q := q) hp).1
  have hmax : max p q = q := Nat.max_eq_right hpq
  constructor
  · intro hField
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · by_cases hp1 : p = 1
      · exact Or.inl ⟨hp1, hp1⟩
      · right; right; refine ⟨rfl, ?_⟩
        by_contra hnot
        rcases Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ p) hnot with ⟨d, hdvd, hd2, hdp⟩
        let t : Endo (remSpaceOp p p) :=
          { op := remSpaceOp d d
            mul_space := DataOp.ext fun x => congrArg Multiplicative.ofAdd <| by
              change remSubspace d d (remSubspace p p (Multiplicative.toAdd x)) =
                remSubspace d d (Multiplicative.toAdd x)
              simp only [remSubspace_specializations.1, modSubspace]
              exact Nat.mod_mod_of_dvd _ hdvd
            space_mul := DataOp.ext fun x => congrArg Multiplicative.ofAdd <| by
              change remSubspace p p (remSubspace d d (Multiplicative.toAdd x)) =
                remSubspace d d (Multiplicative.toAdd x)
              simp only [remSubspace_specializations.1, modSubspace]
              exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hdp) }
        have htSub : Endo.IsSubspace t := (isSpace_remSpaceOp (by omega : 1 ≤ d)).1
        have htNe : t ≠ Endo.one hR := fun heq => by
          have h := congrArg Multiplicative.toAdd
            (congrFun (congrArg Endo.op heq) (Multiplicative.ofAdd d))
          change remSubspace d d d = remSubspace p p d at h
          simp only [remSubspace_specializations.1, modSubspace, Nat.mod_self,
            Nat.mod_eq_of_lt hdp] at h
          omega
        have hconst := congrArg Multiplicative.toAdd
          (congrFun (congrArg Endo.op (hField t htSub htNe)) (Multiplicative.ofAdd 1))
        simp only [Endo.mul_apply, Endo.zero_apply] at hconst
        change remSubspace d d (remSubspace p p 0) = remSubspace d d 1 at hconst
        simp only [remSubspace_specializations.1, modSubspace, Nat.zero_mod,
          Nat.mod_eq_of_lt (by omega : 1 < d)] at hconst
        omega
    · by_cases hq2 : q = 2
      · exact Or.inr (Or.inl ⟨by omega, hq2⟩)
      · exfalso
        have hq3 : 3 ≤ q := by omega
        have hrem0 : ∀ n : ℕ, remSubspace p q n = 0 ↔ n = 0 := fun n => by
          dsimp [remSubspace]; rw [hmax]; split_ifs with hn
          · rfl
          · constructor
            · intro h0; omega
            · rintro rfl; omega
        have hrem12 : ∀ n : ℕ, remSubspace 1 2 n = if n = 0 then 0 else 1 := fun n => by
          rw [remSubspace_specializations.2 (by decide : 1 ≤ 2)]; dsimp [satSubspace]
          split_ifs with h0 <;> omega
        let t : Endo (remSpaceOp p q) :=
          { op := remSpaceOp 1 2
            mul_space := DataOp.ext fun x => congrArg Multiplicative.ofAdd <| by
              change remSubspace 1 2 (remSubspace p q (Multiplicative.toAdd x)) =
                remSubspace 1 2 (Multiplicative.toAdd x)
              rw [hrem12, hrem12]; simp only [hrem0]
            space_mul := DataOp.ext fun x => congrArg Multiplicative.ofAdd <| by
              change remSubspace p q (remSubspace 1 2 (Multiplicative.toAdd x)) =
                remSubspace 1 2 (Multiplicative.toAdd x)
              have hlt2 : remSubspace 1 2 (Multiplicative.toAdd x) < q := by
                have := remSubspace_lt_max (p := 1) (q := 2) (by decide) (Multiplicative.toAdd x)
                omega
              exact if_true_of (by omega) _ _ }
        have htSub : Endo.IsSubspace t := (isSpace_remSpaceOp (p := 1) (q := 2) (by decide)).1
        have htNe : t ≠ Endo.one hR := fun heq => by
          have h := congrArg Multiplicative.toAdd
            (congrFun (congrArg Endo.op heq) (Multiplicative.ofAdd 2))
          change remSubspace 1 2 2 = remSubspace p q 2 at h
          rw [hrem12, if_false_of (by decide : ¬ (2 = 0))] at h
          have h2 : remSubspace p q 2 = 2 := if_true_of (by omega) _ _
          rw [h2] at h; omega
        have hconst := congrArg Multiplicative.toAdd
          (congrFun (congrArg Endo.op (hField t htSub htNe)) (Multiplicative.ofAdd 1))
        simp only [Endo.mul_apply, Endo.zero_apply] at hconst
        change remSubspace 1 2 (remSubspace p q 0) = remSubspace 1 2 1 at hconst
        have h0 : remSubspace p q 0 = 0 := (hrem0 0).mpr rfl
        rw [h0, hrem12, hrem12] at hconst; simp at hconst
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hprime⟩)
    · intro s _ _
      have h11 : ∀ n : ℕ, remSubspace 1 1 n = 0 := fun n => by
        rw [remSubspace_specializations.1]; simp [modSubspace, Nat.mod_one]
      refine Endo.ext_apply fun x => ?_
      simp only [Endo.mul_apply, Endo.zero_apply]
      calc
        s.op (remSpaceOp 1 1 1) = s.op (Multiplicative.ofAdd 0) :=
          congrArg s.op (congrArg Multiplicative.ofAdd (h11 0))
        _ = s.op (remSpaceOp 1 1 x) :=
          congrArg s.op (congrArg Multiplicative.ofAdd (h11 (Multiplicative.toAdd x))).symm
        _ = s.op x := s.apply_space x
    · intro s hsSub hsNe
      let g : ℕ → ℕ := fun n => Multiplicative.toAdd (s.op (Multiplicative.ofAdd n))
      have hrem12 : ∀ n : ℕ, remSubspace 1 2 n = if n = 0 then 0 else 1 := fun n => by
        rw [remSubspace_specializations.2 (by decide : 1 ≤ 2)]; dsimp [satSubspace]
        split_ifs with h0 <;> omega
      have hg_rem : ∀ n : ℕ, g (remSubspace 1 2 n) = g n := fun n =>
        congrArg Multiplicative.toAdd (s.apply_space (Multiplicative.ofAdd n))
      have hg_lt : ∀ n : ℕ, g n < 2 := fun n => by
        have h1 : remSubspace 1 2 (g n) = g n :=
          congrArg Multiplicative.toAdd (s.space_apply (Multiplicative.ofAdd n))
        rw [← h1]; simpa using remSubspace_lt_max (p := 1) (q := 2) (by decide) (g n)
      have hg_idem : ∀ n : ℕ, g (g n) = g n := fun n =>
        congrArg Multiplicative.toAdd (hsSub.apply_apply (Multiplicative.ofAdd n))
      have hg0_lt : g 0 < 2 := hg_lt 0
      have hg1_lt : g 1 < 2 := hg_lt 1
      have hg_eq : g 0 = g 1 := by
        by_contra hne
        have hcases : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · apply hsNe; refine Endo.ext_apply fun x => ?_
          apply Multiplicative.toAdd.injective
          change g (Multiplicative.toAdd x) = remSubspace 1 2 (Multiplicative.toAdd x)
          rw [← hg_rem (Multiplicative.toAdd x), hrem12]
          split_ifs <;> assumption
        · have hid := hg_idem 0; rw [h0, h1] at hid; omega
      refine Endo.ext_apply fun x => ?_
      simp only [Endo.mul_apply, Endo.zero_apply]
      apply Multiplicative.toAdd.injective
      change g (remSubspace 1 2 0) = g (Multiplicative.toAdd x)
      rw [← hg_rem (Multiplicative.toAdd x), hrem12 0, hrem12]
      split_ifs <;> simp [hg_eq]
    · intro s hsSub hsNe
      have hp2 : 2 ≤ p := hprime.two_le
      have : NeZero p := ⟨by omega⟩
      let sZ : Endo (DataOp.pass : DataOp (Multiplicative (ZMod p))) :=
        passEndo fun x => Multiplicative.ofAdd
          (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd (Multiplicative.toAdd x).val)) : ℕ) :
            ZMod p))
      have hs_lt : ∀ n : ℕ, Multiplicative.toAdd (s.op (Multiplicative.ofAdd n)) < p := fun n => by
        have h1 : remSubspace p p (Multiplicative.toAdd (s.op (Multiplicative.ofAdd n))) =
            Multiplicative.toAdd (s.op (Multiplicative.ofAdd n)) :=
          congrArg Multiplicative.toAdd (s.space_apply (Multiplicative.ofAdd n))
        rw [← h1]; simpa using remSubspace_lt_max (p := p) (q := p) hp _
      have hs_mod : ∀ n : ℕ, s.op (Multiplicative.ofAdd (n % p)) = s.op (Multiplicative.ofAdd n) :=
        fun n => by
          have := s.apply_space (Multiplicative.ofAdd n)
          simpa [remSpaceOp, remSubspace_specializations.1, modSubspace] using this
      have hsZ_sub : Endo.IsSubspace sZ := by
        change IsSpace sZ.op; rw [isSpace_iff_idempotent_and_eq5]
        refine ⟨DataOp.ext fun x => congrArg Multiplicative.ofAdd <| ?_, fun x y =>
          congrArg Multiplicative.ofAdd <| ?_⟩
        · change (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
            (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
              (Multiplicative.toAdd x).val)) : ℕ) : ZMod p).val))) : ℕ) : ZMod p)) =
            (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
              (Multiplicative.toAdd x).val)) : ℕ) : ZMod p))
          rw [ZMod.val_natCast_of_lt (hs_lt _)]
          congr 1; exact congrArg Multiplicative.toAdd (hsSub.apply_apply _)
        · change (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
            ((Multiplicative.toAdd x + Multiplicative.toAdd y).val))) : ℕ) : ZMod p)) =
            (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
              ((((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
                (Multiplicative.toAdd x).val)) : ℕ) : ZMod p) +
              ((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
                (Multiplicative.toAdd y).val)) : ℕ) : ZMod p)).val))) : ℕ) : ZMod p))
          rw [ZMod.val_add, ZMod.val_add, hs_mod, hs_mod,
            ZMod.val_natCast_of_lt (hs_lt _), ZMod.val_natCast_of_lt (hs_lt _)]
          congr 1
          exact congrArg Multiplicative.toAdd
            (hsSub.eq5 (Multiplicative.ofAdd (Multiplicative.toAdd x).val)
              (Multiplicative.ofAdd (Multiplicative.toAdd y).val))
      have hsZ_ne : sZ ≠ Endo.one (isSpace_pass_null_const (1 : Multiplicative (ZMod p))).1 := by
        intro heq; apply hsNe; refine Endo.ext_apply fun x => ?_
        apply Multiplicative.toAdd.injective
        have h1 := congrArg (fun u : Multiplicative (ZMod p) => (Multiplicative.toAdd u).val)
          (congrFun (congrArg Endo.op heq)
            (Multiplicative.ofAdd ((Multiplicative.toAdd x : ℕ) : ZMod p)))
        change (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
          (((Multiplicative.toAdd x : ℕ) : ZMod p).val))) : ℕ) : ZMod p).val) =
          (((Multiplicative.toAdd x : ℕ) : ZMod p).val) at h1
        rw [ZMod.val_natCast_of_lt (hs_lt _), ZMod.val_natCast] at h1
        have h2 := congrArg Multiplicative.toAdd (hs_mod (Multiplicative.toAdd x))
        rw [h2] at h1
        change Multiplicative.toAdd (s.op x) = remSubspace p p (Multiplicative.toAdd x)
        rw [remSubspace_specializations.1, modSubspace]; exact h1
      have hsZ_const := (isFieldSpace_zmod_iff_prime hp2).mpr hprime sZ hsZ_sub hsZ_ne
      refine Endo.ext_apply fun x => ?_
      simp only [Endo.mul_apply, Endo.zero_apply]
      apply Multiplicative.toAdd.injective
      have h1 := congrArg (fun u : Multiplicative (ZMod p) => (Multiplicative.toAdd u).val)
        (congrFun (congrArg Endo.op hsZ_const)
          (Multiplicative.ofAdd ((Multiplicative.toAdd x : ℕ) : ZMod p)))
      change (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd (0 : ZMod p).val)) : ℕ) :
        ZMod p).val) = (((Multiplicative.toAdd (s.op (Multiplicative.ofAdd
          (((Multiplicative.toAdd x : ℕ) : ZMod p).val))) : ℕ) : ZMod p).val) at h1
      rw [ZMod.val_natCast_of_lt (hs_lt _), ZMod.val_natCast_of_lt (hs_lt _),
        ZMod.val_zero, ZMod.val_natCast] at h1
      have h0 : remSpaceOp p p 1 = Multiplicative.ofAdd 0 :=
        congrArg Multiplicative.ofAdd (by rw [remSubspace_specializations.1]; rfl)
      rw [h0]; rw [hs_mod (Multiplicative.toAdd x)] at h1; exact h1

/-- Explicit refutation of the Section 10.1 / Section 11 claim that only `rem(p, p)` for prime `p`
are field subspaces of `N`: the 2-element saturation subspace `rem(1, 2)` (`bool`) is a non-constant
field subspace of `N`. -/
theorem isFieldSpace_remSpaceOp_one_two :
    IsFieldSpace (isSpace_remSpaceOp (p := 1) (q := 2) (by decide)).1 :=
  (isFieldSpace_remSpaceOp_iff (p := 1) (q := 2) (by decide) (by decide)).mpr
    (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-! ### Section 10.2: Organic Numbers `is a b` (`N₂`) -/

/-- On `N₂ = is a b`, the projections `isOp [a]` and `isOp [b]` absorb `isOp [a, b]`, and the
atom-replacement operator `apConstA a` (`b ↦ a`) maps any sequence `X` to
`List.replicate X.length a` (capturing the total number of atoms as an absolute-value analog),
defines an algebraic distributive space on `FreeMonoid Coda`, and has the exact same fixed-point
carrier `{List.replicate n a | n : ℕ} ≃ ℕ` as `isOp [a]`. -/
theorem n2_projections_and_length_subspaces (a b : Coda) :
    let lenOp : DataOp (FreeMonoid Coda) := fun X => FreeMonoid.ofList (apConstA a X.toList)
    (∀ X : PureData, isOp [a] (isOp [a, b] X) = isOp [a] X) ∧
      (∀ X : PureData, isOp [b] (isOp [a, b] X) = isOp [b] X) ∧
      (∀ X : PureData, apConstA a X = List.replicate X.length a) ∧
      (∀ X : PureData, (apConstA a X).length = X.length) ∧
      IsSpace lenOp ∧
      DataOp.IsDistributive lenOp ∧
      DataOp.IsAlgebraic lenOp ∧
      (∀ X : PureData, apConstA a X = X ↔ isOp [a] X = X) := by
  have hrep : ∀ X : PureData, apConstA a X = List.replicate X.length a := fun X => by
    change X.map (fun _ => a) = List.replicate X.length a; simp
  have hidemp :
      DataOp.IsIdempotent
        (fun X : FreeMonoid Coda => FreeMonoid.ofList (apConstA a X.toList)) :=
    DataOp.ext fun X => FreeMonoid.ext <| by
      change apConstA a (apConstA a X.toList) = apConstA a X.toList
      rw [hrep (apConstA a X.toList), hrep X.toList, List.length_replicate]
  have hdist :
      DataOp.IsDistributive
        (fun X : FreeMonoid Coda => FreeMonoid.ofList (apConstA a X.toList)) :=
    fun X Y => FreeMonoid.ext <| by
      change apConstA a (X.toList ++ Y.toList) = apConstA a X.toList ++ apConstA a Y.toList
      rw [hrep (X.toList ++ Y.toList), hrep X.toList, hrep Y.toList, List.length_append,
        List.replicate_add]
  refine ⟨fun X => ?_, fun X => ?_, hrep, fun X => by rw [hrep X, List.length_replicate],
    isSpace_of_idempotent_of_distributive hidemp hdist, hdist, fun X Y => ?_, fun X => ?_⟩
  · simp only [isOp_def, List.filter_filter]; congr 1; ext c
    simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, Bool.and_eq_left_iff_imp,
      decide_eq_true_eq, Bool.or_eq_true]
    intro h; exact Or.inl h
  · simp only [isOp_def, List.filter_filter]; congr 1; ext c
    simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, Bool.and_eq_left_iff_imp,
      decide_eq_true_eq, Bool.or_eq_true]
    intro h; exact Or.inr h
  · apply FreeMonoid.ext
    change apConstA a (X.toList ++ Y.toList) = apConstA a (Y.toList ++ X.toList)
    rw [hrep (X.toList ++ Y.toList), hrep (Y.toList ++ X.toList)]; congr 1; simp [Nat.add_comm]
  · refine ⟨fun h => by rw [← h, hrep X]; simp, fun h => ?_⟩
    have h1 := (isAtomSpace_properties a).2.2.2 X; rw [h] at h1; rw [hrep X]; exact h1.symm

/-- Canonical ring equivalence `AddMonoid.End ℤ ≃+* ℤ` identifying additive endomorphisms of the
`reduce` subspace ($a b = b a = ()$) with integer multiplication. -/
def intAddMonoidEndEquiv : AddMonoid.End ℤ ≃+* ℤ where
  toFun f := f 1
  invFun k := AddMonoidHom.mulLeft k
  left_inv f := AddMonoidHom.ext fun n => by
    change f 1 * n = f n
    simpa [Int.mul_comm] using (map_zsmul f n 1).symm
  right_inv k := Int.mul_one k
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    simpa [Int.mul_comm] using map_zsmul f (g 1) 1
  map_add' _ _ := rfl

/-- The `a ↔ b` swap involution `x ↦ -x` on `ℤ`, and proof that every additive homomorphism of `ℤ`
commutes with it (so all homomorphisms of `reduce` are central). -/
theorem intAddMonoidEnd_comm_swap :
    let swap : AddMonoid.End ℤ := -(1 : AddMonoid.End ℤ)
    swap * swap = 1 ∧
      ∀ f : AddMonoid.End ℤ, f * swap = swap * f :=
  ⟨by simp, fun _ => by simp⟩

/-- The `2 × 2` swap matrix `![![0, 1], ![1, 0]]` over `ℕ` representing the `a ↔ b` generator swap
on `sort · (is a b)`. -/
def swapMatrix2 : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 1], ![1, 0]]

/-- `swapMatrix2` is an involution (`swapMatrix2 * swapMatrix2 = 1`), and a `2 × 2` matrix `M` over
`ℕ` commutes with `swapMatrix2` if and only if `M 0 0 = M 1 1 ∧ M 0 1 = M 1 0`. -/
theorem natMatrix2_comm_swap_iff (M : Matrix (Fin 2) (Fin 2) ℕ) :
    swapMatrix2 * swapMatrix2 = 1 ∧
      (M * swapMatrix2 = swapMatrix2 * M ↔ M 0 0 = M 1 1 ∧ M 0 1 = M 1 0) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨fun h => ?_, ?_⟩⟩
  · have h01 : M 0 0 = M 1 1 := by
      simpa [swapMatrix2, Matrix.mul_apply, sum_fin2] using congrFun (congrFun h 0) 1
    have h00 : M 0 1 = M 1 0 := by
      simpa [swapMatrix2, Matrix.mul_apply, sum_fin2] using congrFun (congrFun h 0) 0
    exact ⟨h01, h00⟩
  · rintro ⟨hdiag, hoff⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMatrix2, Matrix.mul_apply, hdiag, hoff]

/-- Characterization of units `GL₂(ℕ)` in `Matrix (Fin 2) (Fin 2) ℕ`: a `2 × 2` natural-number
matrix `M` is invertible if and only if `M = 1` or `M = swapMatrix2` (Figure 5 Row 3). -/
theorem isUnit_matrix2_nat_iff (M : Matrix (Fin 2) (Fin 2) ℕ) :
    IsUnit M ↔ M = 1 ∨ M = swapMatrix2 := by
  constructor
  · rintro ⟨⟨M, N, hMN, _⟩, rfl⟩
    have hent : ∀ i j : Fin 2, M i 0 * N 0 j + M i 1 * N 1 j = (1 : Matrix (Fin 2) (Fin 2) ℕ) i j :=
      fun i j => by simpa [Matrix.mul_apply, sum_fin2] using congrFun (congrFun hMN i) j
    have h00 := hent 0 0; have h01 := hent 0 1; have h10 := hent 1 0; have h11 := hent 1 1
    simp only [Matrix.one_apply_eq, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      Matrix.one_apply_ne] at h00 h01 h10 h11
    rcases Nat.add_eq_one_iff.mp h00 with ⟨_, hb⟩ | ⟨ha, _⟩
    · obtain ⟨hM01, hN10⟩ := mul_eq_one.mp hb
      simp only [hM01, one_mul, hN10, mul_one, Nat.add_eq_zero_iff, mul_eq_zero] at h01 h10
      rcases h01 with ⟨h01l, _⟩; rcases h10 with ⟨_, hM11⟩
      simp only [hM11, zero_mul, add_zero] at h11
      obtain ⟨hM10, _⟩ := mul_eq_one.mp h11
      have hM00 : M 0 0 = 0 := h01l.resolve_right (by omega)
      right; ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatrix2, hM00, hM01, hM10, hM11]
    · obtain ⟨hM00, hN00⟩ := mul_eq_one.mp ha
      simp only [hM00, one_mul, hN00, mul_one, Nat.add_eq_zero_iff, mul_eq_zero] at h01 h10
      rcases h01 with ⟨_, h01r⟩; rcases h10 with ⟨hM10, _⟩
      simp only [hM10, zero_mul, zero_add] at h11
      obtain ⟨hM11, _⟩ := mul_eq_one.mp h11
      have hM01 : M 0 1 = 0 := h01r.resolve_right (by omega)
      left; ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10, hM11]
  · rintro (rfl | rfl)
    · exact isUnit_one
    · have hsq := (natMatrix2_comm_swap_iff swapMatrix2).1
      exact ⟨⟨swapMatrix2, swapMatrix2, hsq, hsq⟩, rfl⟩

/-- The commutative 2-parameter subsemiring of `Matrix (Fin 2) (Fin 2) ℕ` consisting of symmetric
bisymmetric matrices `![![m, n], ![n, m]]` commuting with `GL₂(ℕ)` (Figure 5 Row 3). -/
def symMatrix2NatSubsemiring : Subsemiring (Matrix (Fin 2) (Fin 2) ℕ) where
  carrier := {M | M 0 0 = M 1 1 ∧ M 0 1 = M 1 0}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA1, hA2⟩; rcases hB with ⟨hB1, hB2⟩
    change (A * B) 0 0 = (A * B) 1 1 ∧ (A * B) 0 1 = (A * B) 1 0
    simp only [Matrix.mul_apply, sum_fin2]; rw [hA1, hA2, hB1, hB2]
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩

/-- Membership in `symMatrix2NatSubsemiring` is equivalent to commuting with all units in
`GL₂(ℕ)` (and multiplication in `symMatrix2NatSubsemiring` is commutative). -/
theorem mem_symMatrix2NatSubsemiring_iff_central (M : Matrix (Fin 2) (Fin 2) ℕ) :
    (M ∈ symMatrix2NatSubsemiring ↔
      ∀ U : Matrix (Fin 2) (Fin 2) ℕ, IsUnit U → M * U = U * M) ∧
      ∀ A B : symMatrix2NatSubsemiring, A * B = B * A := by
  refine ⟨⟨fun hM U hU => ?_, fun hU => ?_⟩, ?_⟩
  · rcases (isUnit_matrix2_nat_iff U).mp hU with rfl | rfl
    · simp
    · exact (natMatrix2_comm_swap_iff M).2.mpr hM
  · exact (natMatrix2_comm_swap_iff M).2.mp
      (hU swapMatrix2 ((isUnit_matrix2_nat_iff swapMatrix2).mpr (Or.inr rfl)))
  · rintro ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hA1, hA2, hB1, hB2] <;> ring

/-- Bijection between `ℕ × ℕ` and the central subsemiring `symMatrix2NatSubsemiring` mapping
`(m, n) ↦ ![![m, n], ![n, m]]` (Figure 5 Row 3). -/
def symMatrix2NatEquiv : ℕ × ℕ ≃ symMatrix2NatSubsemiring where
  toFun p := ⟨Matrix.of ![![p.1, p.2], ![p.2, p.1]], ⟨rfl, rfl⟩⟩
  invFun M := (M.1 0 0, M.1 0 1)
  left_inv _ := rfl
  right_inv M := Subtype.ext <| by
    ext i j; rcases M.2 with ⟨hdiag, hoff⟩
    fin_cases i <;> fin_cases j <;> simp [hdiag, hoff]

/-- Carrier for the `sort` + `(b b ↦ b)` subspace of `N₂`, isomorphic to `ℕ × Bool` with addition
`(n, α) + (m, β) = (n + m, α || β)`. -/
structure NatBoolSort where
  /-- Count of `a` atoms. -/
  natPart : ℕ
  /-- Presence of a reduced `b` atom (`false` for `0`, `true` for `1`). -/
  boolPart : Bool
  deriving DecidableEq, Repr

namespace NatBoolSort

@[ext]
lemma ext {x y : NatBoolSort} (h₁ : x.natPart = y.natPart) (h₂ : x.boolPart = y.boolPart) :
    x = y := by cases x; cases y; congr

/-- Commutative monoid structure on `NatBoolSort` under `(n, α) + (m, β) = (n + m, α || β)`. -/
instance instAddCommMonoid : AddCommMonoid NatBoolSort where
  add x y := ⟨x.natPart + y.natPart, x.boolPart || y.boolPart⟩
  add_assoc _ _ _ := ext (Nat.add_assoc _ _ _) (Bool.or_assoc _ _ _)
  zero := ⟨0, false⟩
  zero_add _ := ext (Nat.zero_add _) (Bool.false_or _)
  add_zero _ := ext (Nat.add_zero _) (Bool.or_false _)
  add_comm _ _ := ext (Nat.add_comm _ _) (Bool.or_comm _ _)
  nsmul := @nsmulRec NatBoolSort ⟨⟨0, false⟩⟩
    ⟨fun x y => ⟨x.natPart + y.natPart, x.boolPart || y.boolPart⟩⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

@[simp] lemma zero_natPart : (0 : NatBoolSort).natPart = 0 := rfl
@[simp] lemma zero_boolPart : (0 : NatBoolSort).boolPart = false := rfl
@[simp] lemma add_natPart (x y : NatBoolSort) : (x + y).natPart = x.natPart + y.natPart := rfl
@[simp] lemma add_boolPart (x y : NatBoolSort) :
    (x + y).boolPart = (x.boolPart || y.boolPart) := rfl

end NatBoolSort

private lemma nsmul_natBoolSort (n k : ℕ) (β : Bool) :
    (n • (⟨k, β⟩ : NatBoolSort)) = ⟨k * n, decide (n ≠ 0) && β⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [succ_nsmul, ih]; apply NatBoolSort.ext
    · simp [Nat.mul_succ]
    · simp only [NatBoolSort.add_boolPart]; cases decide (m ≠ 0) <;> cases β <;> rfl

/-- Classification of additive endomorphisms of `NatBoolSort` (Section 10.2 `bb = b`): every
`f : AddMonoid.End NatBoolSort` satisfies `(f ⟨0, true⟩).natPart = 0` and is uniquely determined by
a triple `t = (k, β, δ) : ℕ × Bool × Bool` via
`f ⟨n, α⟩ = ⟨k * n, (decide (n ≠ 0) && β) || (α && δ)⟩`. -/
theorem natBoolSortEndo_classification (f : AddMonoid.End NatBoolSort) :
    (f ⟨0, true⟩).natPart = 0 ∧
      ∃! t : ℕ × Bool × Bool, ∀ (n : ℕ) (α : Bool),
        f ⟨n, α⟩ = ⟨t.1 * n, (decide (n ≠ 0) && t.2.1) || (α && t.2.2)⟩ := by
  have hidemp : (f ⟨0, true⟩).natPart = 0 := by
    have hf := congrArg NatBoolSort.natPart (map_add f ⟨0, true⟩ ⟨0, true⟩)
    change (f ⟨0, true⟩).natPart = (f ⟨0, true⟩).natPart + (f ⟨0, true⟩).natPart at hf; omega
  refine ⟨hidemp, ⟨((f ⟨1, false⟩).natPart, (f ⟨1, false⟩).boolPart, (f ⟨0, true⟩).boolPart),
    fun n α => ?_, ?_⟩⟩
  · have hdecomp : (⟨n, α⟩ : NatBoolSort) = n • ⟨1, false⟩ + ⟨0, α⟩ := by
      rw [nsmul_natBoolSort]; apply NatBoolSort.ext <;> simp
    rw [hdecomp, map_add, map_nsmul]
    have h1 : f ⟨1, false⟩ = ⟨(f ⟨1, false⟩).natPart, (f ⟨1, false⟩).boolPart⟩ := rfl
    have hns : (n • f ⟨1, false⟩) =
        ⟨(f ⟨1, false⟩).natPart * n, decide (n ≠ 0) && (f ⟨1, false⟩).boolPart⟩ := by
      conv_lhs => rw [h1]; exact nsmul_natBoolSort n _ _
    have h0 : f ⟨0, α⟩ = ⟨0, α && (f ⟨0, true⟩).boolPart⟩ := by
      cases α
      · change f 0 = 0; exact map_zero f
      · exact NatBoolSort.ext hidemp (Bool.true_and _).symm
    rw [hns, h0]; apply NatBoolSort.ext <;> simp
  · rintro ⟨k', β', δ'⟩ ht
    have h1 := ht 1 false; have h0 := ht 0 true
    simp only [Nat.mul_one, Bool.true_and, Bool.false_and, Bool.or_false, Nat.mul_zero] at h1 h0
    have hk : k' = (f ⟨1, false⟩).natPart := congrArg NatBoolSort.natPart h1.symm
    have hβ : β' = (f ⟨1, false⟩).boolPart := congrArg NatBoolSort.boolPart h1.symm
    have hδ : δ' = (f ⟨0, true⟩).boolPart := congrArg NatBoolSort.boolPart h0.symm
    subst hk hβ hδ; rfl

/-- Subsemiring of block-diagonal additive endomorphisms of `NatBoolSort`
(`(f ⟨1, false⟩).boolPart = false`, i.e., `f ⟨n, α⟩ = ⟨k * n, α && δ⟩`). -/
def natBoolBlockDiagSubsemiring : Subsemiring (AddMonoid.End NatBoolSort) where
  carrier := {f : AddMonoid.End NatBoolSort | (f ⟨1, false⟩).boolPart = false}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {f g} hf hg := by
    change (f ⟨1, false⟩ + g ⟨1, false⟩).boolPart = false
    simp only [NatBoolSort.add_boolPart]; rw [hf, hg]; rfl
  mul_mem' {f g} hf hg := by
    rcases (natBoolSortEndo_classification f).2 with ⟨⟨k₁, β₁, _⟩, hf_spec, _⟩
    rcases (natBoolSortEndo_classification g).2 with ⟨⟨k₂, β₂, _⟩, hg_spec, _⟩
    have hβ₁ : β₁ = false := by
      simpa using hf.symm.trans (congrArg NatBoolSort.boolPart (hf_spec 1 false))
    have hβ₂ : β₂ = false := by
      simpa using hg.symm.trans (congrArg NatBoolSort.boolPart (hg_spec 1 false))
    change (f (g ⟨1, false⟩)).boolPart = false
    rw [hg_spec 1 false]; simp only [hβ₂, Bool.and_false, Bool.false_and, Bool.or_self]
    rw [hf_spec (k₂ * 1) false]; simp [hβ₁]

/-- Equivalence identifying the block-diagonal endomorphisms of `NatBoolSort` (`t.2.1 = false`)
with `ℕ × Bool`. -/
def natBoolBlockDiagEquiv : natBoolBlockDiagSubsemiring ≃ ℕ × Bool where
  toFun f := ((f.1 ⟨1, false⟩).natPart, (f.1 ⟨0, true⟩).boolPart)
  invFun p :=
    ⟨{ toFun := fun x => ⟨p.1 * x.natPart, x.boolPart && p.2⟩
       map_zero' := rfl
       map_add' := fun ⟨nx, bx⟩ ⟨ny, by_⟩ => NatBoolSort.ext (Nat.mul_add p.1 nx ny)
         (by cases bx <;> cases by_ <;> cases p.2 <;> rfl) }, rfl⟩
  left_inv f := Subtype.ext <| AddMonoidHom.ext fun ⟨n, α⟩ => by
    rcases (natBoolSortEndo_classification f.1).2 with ⟨⟨k, β, δ⟩, hf_spec, _⟩
    have hβ : β = false := by
      simpa using f.2.symm.trans (congrArg NatBoolSort.boolPart (hf_spec 1 false))
    have hk : (f.1 ⟨1, false⟩).natPart = k := by
      simpa using congrArg NatBoolSort.natPart (hf_spec 1 false)
    have hδ : (f.1 ⟨0, true⟩).boolPart = δ := by
      simpa using congrArg NatBoolSort.boolPart (hf_spec 0 true)
    change (⟨(f.1 ⟨1, false⟩).natPart * n, α && (f.1 ⟨0, true⟩).boolPart⟩ : NatBoolSort) =
      f.1 ⟨n, α⟩
    rw [hk, hδ, hf_spec n α, hβ]; simp
  right_inv p := by rcases p with ⟨k, δ⟩; exact Prod.ext (Nat.mul_one k) (Bool.true_and δ)

/-- `natBoolBlockDiagEquiv` preserves `0`, `1`, `+`, and `*`, identifying
`natBoolBlockDiagSubsemiring` with `ℕ × Bool` where `(k₁, δ₁) + (k₂, δ₂) = (k₁ + k₂, δ₁ || δ₂)`
and `(k₁, δ₁) * (k₂, δ₂) = (k₁ * k₂, δ₁ && δ₂)`. -/
theorem natBoolBlockDiagEquiv_ops (f g : natBoolBlockDiagSubsemiring) (n : ℕ) (α : Bool) :
    f.1 ⟨n, α⟩ = ⟨(natBoolBlockDiagEquiv f).1 * n, α && (natBoolBlockDiagEquiv f).2⟩ ∧
      natBoolBlockDiagEquiv 0 = (0, false) ∧
      natBoolBlockDiagEquiv 1 = (1, true) ∧
      natBoolBlockDiagEquiv (f + g) =
        ((natBoolBlockDiagEquiv f).1 + (natBoolBlockDiagEquiv g).1,
         (natBoolBlockDiagEquiv f).2 || (natBoolBlockDiagEquiv g).2) ∧
      natBoolBlockDiagEquiv (f * g) =
        ((natBoolBlockDiagEquiv f).1 * (natBoolBlockDiagEquiv g).1,
         (natBoolBlockDiagEquiv f).2 && (natBoolBlockDiagEquiv g).2) := by
  have happly : ∀ h : natBoolBlockDiagSubsemiring, ∀ m : ℕ, ∀ γ : Bool,
      h.1 ⟨m, γ⟩ = ⟨(natBoolBlockDiagEquiv h).1 * m, γ && (natBoolBlockDiagEquiv h).2⟩ :=
    fun h m γ => (congrArg (fun x : natBoolBlockDiagSubsemiring => x.1 ⟨m, γ⟩)
      (natBoolBlockDiagEquiv.left_inv h)).symm
  refine ⟨happly f n α, rfl, rfl, rfl, ?_⟩
  ext
  · change (f.1 (g.1 ⟨1, false⟩)).natPart =
      (natBoolBlockDiagEquiv f).1 * (natBoolBlockDiagEquiv g).1
    rw [happly g 1 false, happly f]; simp
  · dsimp [natBoolBlockDiagEquiv]; rw [happly g 0 true, happly f]; simp [Bool.and_comm]; rfl

/-- Carrier for the `sort` + `(b b ↦ ())` subspace of `N₂` (Figure 5 Row 4), namely `ℕ × ZMod 2`
with componentwise addition `(n, a) + (m, b) = (n + m, a + b)`. -/
abbrev NatZMod2Sort : Type := ℕ × ZMod 2

/-- Classification of additive endomorphisms of `NatZMod2Sort` (Figure 5 Row 4 `bb = ()`): every
`f : AddMonoid.End NatZMod2Sort` satisfies `(f (0, 1)).1 = 0` and is uniquely determined by a triple
`t = (k, β, δ) : ℕ × ZMod 2 × ZMod 2` via `f (n, a) = (k * n, (n : ZMod 2) * β + a * δ)`. -/
theorem natZMod2SortEndo_classification (f : AddMonoid.End NatZMod2Sort) :
    (f (0, 1)).1 = 0 ∧
      ∃! t : ℕ × ZMod 2 × ZMod 2, ∀ (n : ℕ) (a : ZMod 2),
        f (n, a) = (t.1 * n, (n : ZMod 2) * t.2.1 + a * t.2.2) := by
  have htwo : (f (0, 1)).1 = 0 := by
    have h01 : ((0, 1) : NatZMod2Sort) + (0, 1) = (0, 0) := by decide
    have hf := congrArg Prod.fst (map_add f (0, 1) (0, 1))
    rw [h01] at hf
    change (f 0).1 = (f (0, 1)).1 + (f (0, 1)).1 at hf
    rw [map_zero] at hf; change 0 = (f (0, 1)).1 + (f (0, 1)).1 at hf; omega
  refine ⟨htwo, ⟨((f (1, 0)).1, (f (1, 0)).2, (f (0, 1)).2), fun n a => ?_, ?_⟩⟩
  · have hdecomp : ((n, a) : NatZMod2Sort) = n • (1, 0) + a.val • (0, 1) := by
      ext
      · simp
      · simp
    rw [hdecomp, map_add, map_nsmul, map_nsmul]
    ext
    · simp [htwo, Nat.mul_comm]
    · simp [nsmul_eq_mul]
  · rintro ⟨k', β', δ'⟩ ht
    have h1 := ht 1 0; have h0 := ht 0 1
    simp only [Nat.mul_one, Nat.cast_one, one_mul, zero_mul, add_zero, Nat.mul_zero, Nat.cast_zero,
      zero_add] at h1 h0
    have hk : k' = (f (1, 0)).1 := congrArg Prod.fst h1.symm
    have hβ : β' = (f (1, 0)).2 := congrArg Prod.snd h1.symm
    have hδ : δ' = (f (0, 1)).2 := congrArg Prod.snd h0.symm
    subst hk hβ hδ; rfl

/-- Subsemiring of block-diagonal additive endomorphisms of `NatZMod2Sort` (`(f (1, 0)).2 = 0`,
i.e., `f (n, a) = (k * n, a * δ)`, Figure 5 Row 4 `bb = ()`). -/
def natZMod2BlockDiagSubsemiring : Subsemiring (AddMonoid.End NatZMod2Sort) where
  carrier := {f : AddMonoid.End NatZMod2Sort | (f (1, 0)).2 = 0}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {f g} hf hg := by
    change (f (1, 0)).2 + (g (1, 0)).2 = 0; rw [hf, hg, add_zero]
  mul_mem' {f g} hf hg := by
    rcases (natZMod2SortEndo_classification f).2 with ⟨⟨k₁, β₁, _⟩, hf_spec, _⟩
    rcases (natZMod2SortEndo_classification g).2 with ⟨⟨k₂, β₂, _⟩, hg_spec, _⟩
    have hβ₁ : β₁ = 0 := by simpa using (congrArg Prod.snd (hf_spec 1 0)).symm.trans hf
    have hβ₂ : β₂ = 0 := by simpa using (congrArg Prod.snd (hg_spec 1 0)).symm.trans hg
    change (f (g (1, 0))).2 = 0
    rw [hg_spec 1 0]; simp only [hβ₂, Nat.mul_one, Nat.cast_one, mul_zero, zero_mul, add_zero]
    rw [hf_spec k₂ 0]; simp [hβ₁]

/-- Semiring equivalence identifying the block-diagonal endomorphisms of `NatZMod2Sort` with
`ℕ × ZMod 2` (Figure 5 Row 4 `bb = ()`). -/
def natZMod2BlockDiagEquiv : natZMod2BlockDiagSubsemiring ≃+* NatZMod2Sort where
  toFun f := ((f.1 (1, 0)).1, (f.1 (0, 1)).2)
  invFun p :=
    ⟨{ toFun := fun x => (p.1 * x.1, p.2 * x.2)
       map_zero' := by ext <;> simp
       map_add' := fun x y => by ext <;> simp [mul_add] },
     show p.2 * (0 : ZMod 2) = 0 from mul_zero p.2⟩
  left_inv f := Subtype.ext <| AddMonoidHom.ext fun ⟨n, a⟩ => by
    rcases (natZMod2SortEndo_classification f.1).2 with ⟨⟨k, β, δ⟩, hf_spec, _⟩
    have hβ : β = 0 := by simpa using (congrArg Prod.snd (hf_spec 1 0)).symm.trans f.2
    have hk : (f.1 (1, 0)).1 = k := by simpa using congrArg Prod.fst (hf_spec 1 0)
    have hδ : (f.1 (0, 1)).2 = δ := by simpa using congrArg Prod.snd (hf_spec 0 1)
    change ((f.1 (1, 0)).1 * n, (f.1 (0, 1)).2 * a) = f.1 (n, a)
    rw [hk, hδ, hf_spec n a, hβ]; simp [mul_comm]
  right_inv p := by rcases p with ⟨k, δ⟩; exact Prod.ext (Nat.mul_one k) (mul_one δ)
  map_mul' f g := by
    have happly : ∀ (h : natZMod2BlockDiagSubsemiring) (x : NatZMod2Sort),
        h.1 x = ((h.1 (1, 0)).1 * x.1, (h.1 (0, 1)).2 * x.2) := fun h x => by
      rcases (natZMod2SortEndo_classification h.1).2 with ⟨⟨k, β, δ⟩, hh_spec, _⟩
      have hβ : β = 0 := by simpa using (congrArg Prod.snd (hh_spec 1 0)).symm.trans h.2
      have hk : (h.1 (1, 0)).1 = k := by simpa using congrArg Prod.fst (hh_spec 1 0)
      have hδ : (h.1 (0, 1)).2 = δ := by simpa using congrArg Prod.snd (hh_spec 0 1)
      rw [hh_spec x.1 x.2, hβ, hk, hδ]; simp [mul_comm]
    ext
    · change (f.1 (g.1 (1, 0))).1 = (f.1 (1, 0)).1 * (g.1 (1, 0)).1
      rw [happly g (1, 0), happly f, Nat.mul_one]
    · change (f.1 (g.1 (0, 1))).2 = (f.1 (0, 1)).2 * (g.1 (0, 1)).2
      rw [happly g (0, 1), happly f, mul_one]
  map_add' _ _ := rfl

/-- GCD reduction `a^n b^m ↦ a^(n / gcd(n, m)) b^(m / gcd(n, m))` on `ℕ × ℕ`. -/
def gcdReduce (n m : ℕ) : ℕ × ℕ := (n / Nat.gcd n m, m / Nat.gcd n m)

/-- For any `(n, m) ≠ (0, 0)`, `gcdReduce n m` produces a coprime pair. -/
theorem gcdReduce_coprime {n m : ℕ} (h : n ≠ 0 ∨ m ≠ 0) :
    Nat.Coprime (gcdReduce n m).1 (gcdReduce n m).2 := by
  dsimp [gcdReduce]
  refine Nat.coprime_div_gcd_div_gcd (h.elim (fun hn => ?_) (fun hm => ?_))
  · exact Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
  · exact Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hm)

/-- `gcdReduce` is idempotent on `ℕ × ℕ`. -/
theorem gcdReduce_idempotent (n m : ℕ) :
    gcdReduce (gcdReduce n m).1 (gcdReduce n m).2 = gcdReduce n m := by
  by_cases h : n ≠ 0 ∨ m ≠ 0
  · have hcop : Nat.gcd (gcdReduce n m).1 (gcdReduce n m).2 = 1 := gcdReduce_coprime h
    dsimp [gcdReduce] at hcop ⊢; simp [hcop]
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := ⟨by omega, by omega⟩; rfl

/-- Counterexample showing that `gcdReduce` does not satisfy the space equation under componentwise
(mediant) addition on `ℕ × ℕ`: at `X = (2, 4)` and `Y = (1, 1)`, `gcdReduce (X + Y) = (3, 5)`
whereas `gcdReduce (gcdReduce X + gcdReduce Y) = (2, 3)`. -/
theorem gcdReduce_not_space_counterexample :
    gcdReduce (2 + 1) (4 + 1) = (3, 5) ∧
      gcdReduce ((gcdReduce 2 4).1 + (gcdReduce 1 1).1)
        ((gcdReduce 2 4).2 + (gcdReduce 1 1).2) = (2, 3) ∧
      gcdReduce (2 + 1) (4 + 1) ≠
        gcdReduce ((gcdReduce 2 4).1 + (gcdReduce 1 1).1)
          ((gcdReduce 2 4).2 + (gcdReduce 1 1).2) := by
  decide

end Papers.arxiv_2508_14271
