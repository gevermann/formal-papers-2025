module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05507.AxiomSystems

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Local Finiteness Counterexamples for Un-repaired Section 4 Claims

This module constructs genuine lattice counterexamples under standard Lean axioms demonstrating
that without the local finiteness hypothesis `(PS1⁻)` (`IsLffc`), the un-repaired Section 4
statements in Dale R. Worley's *On the structure of modular lattices -- Axioms for gluing*
(`arXiv:2504.05507v1`) fail even when every remaining minimal axiom holds:

- **`InfiniteSpineCoatom` and `spineOmega`**: an infinite bounded lattice consisting of a bottom
  spine `spine n` (`n : ℕ`), coatoms `coatom n`, and top `top`, equipped with constant
  `Bool × Bool` blocks and cover maps `spineOmega` swapping coordinates on `coatom n ⋖ top` for
  odd `n`. We verify `IsFmc (Bool × Bool)`, `(PS3⁻)`, `(PS6⁻∧)`, `(PS7⁻∧)`, and `(PS8⁻∨)`, while
  `IsLffc InfiniteSpineCoatom` fails since `Set.Icc (spine 0) top` is infinite.
- **Refutations of un-repaired Section 4 claims**:
  - `lem:chain-indep-meet` (`counterexample_lem_chain_indep_meet`): `chainEven0` and `chainOdd1`
    join `spine 0` to `top` with unequal evaluations under `spineOmega`.
  - `lem:chain-indep-join` (`counterexample_lem_chain_indep_join`): dualizing via `omegaDual`
    on `InfiniteSpineCoatomᵒᵈ` refutes the join alternative.
  - `def:phi-from-omega` (`counterexample_def_phi_from_omega_nonunique` and
    `counterexample_def_phi_from_omega_nonexistent`): on `InfiniteSpineCoatom`, the chain
    evaluation is not independent of the chosen chain, while on `WithTop ℕ` all minimal axioms
    other than `(PS1⁻)` hold yet no saturated chain joins `↑(0 : ℕ)` to `⊤`.
  - `lem:phi-concat` (`counterexample_lem_phi_concat`): any map family `φ` formed by picking a
    saturated chain per comparable pair violates `φ (x ≤ z) = φ (y ≤ z) ∘ φ (x ≤ y)`.

## Main declarations

- `Papers.arxiv_2504_05507.InfiniteSpineCoatom`,
  `Papers.arxiv_2504_05507.InfiniteSpineCoatom.covBy_iff`,
  `Papers.arxiv_2504_05507.infinite_icc_spine_zero_top`,
  `Papers.arxiv_2504_05507.not_isLffc_infiniteSpineCoatom`
- `Papers.arxiv_2504_05507.isFmc_boolProdBool`,
  `Papers.arxiv_2504_05507.prodSwap`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_prodSwap`,
  `Papers.arxiv_2504_05507.prodSwap_ne_refl`
- `Papers.arxiv_2504_05507.spineOmega`,
  `Papers.arxiv_2504_05507.satisfiesPS3Minus_spineOmega`,
  `Papers.arxiv_2504_05507.satisfiesPS6MinusMeet_spineOmega`,
  `Papers.arxiv_2504_05507.satisfiesPS7MinusMeet_spineOmega`,
  `Papers.arxiv_2504_05507.satisfiesPS8MinusJoin_spineOmega`
- `Papers.arxiv_2504_05507.chainEven0`,
  `Papers.arxiv_2504_05507.chainOdd1`,
  `Papers.arxiv_2504_05507.counterexample_lem_chain_indep_meet`,
  `Papers.arxiv_2504_05507.counterexample_lem_chain_indep_join`,
  `Papers.arxiv_2504_05507.counterexample_def_phi_from_omega_nonunique`,
  `Papers.arxiv_2504_05507.withTopOmega`,
  `Papers.arxiv_2504_05507.counterexample_def_phi_from_omega_nonexistent`,
  `Papers.arxiv_2504_05507.counterexample_lem_phi_concat`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`), Section 4:
  - `\label{lem:chain-indep-meet}`: `counterexample_lem_chain_indep_meet`
  - `\label{lem:chain-indep-join}`: `counterexample_lem_chain_indep_join`
  - `\label{def:phi-from-omega}`: `counterexample_def_phi_from_omega_nonunique`,
    `counterexample_def_phi_from_omega_nonexistent`
  - `\label{lem:phi-concat}`: `counterexample_lem_phi_concat`

## Formalization Notes

In `arXiv:2504.05507v1`, and `\label{lem:phi-concat}` omit the local finiteness assumption
`(PS1⁻)` (`IsLffc`). The counterexamples in this module establish that all four un-repaired
statements are false without local finiteness, even when `(PS2⁻)`, `(PS3⁻)`, `(PS6⁻)`,
`(PS7⁻∧)`, and `(PS8⁻∨)` all hold.
-/

public section

namespace Papers.arxiv_2504_05507

/-! ### Genuine Non-Locally-Finite Lattice `InfiniteSpineCoatom` -/

/-- An infinite bounded lattice with an ascending spine `spine n`, pairwise incomparable coatoms
`coatom n` above `spine k` for `k ≤ n`, and a greatest element `top`. -/
inductive InfiniteSpineCoatom : Type
  | spine : ℕ → InfiniteSpineCoatom
  | coatom : ℕ → InfiniteSpineCoatom
  | top : InfiniteSpineCoatom
  deriving DecidableEq

namespace InfiniteSpineCoatom

/-- Order relation underlying `PartialOrder InfiniteSpineCoatom`. -/
@[expose] def leRel : InfiniteSpineCoatom → InfiniteSpineCoatom → Prop
  | .spine n, .spine m => n ≤ m
  | .spine n, .coatom m => n ≤ m
  | .coatom n, .coatom m => n = m
  | _, .top => True
  | _, _ => False

/-- Join operation underlying `Lattice InfiniteSpineCoatom`. -/
@[expose] def supOp : InfiniteSpineCoatom → InfiniteSpineCoatom → InfiniteSpineCoatom
  | .spine n, .spine m => .spine (max n m)
  | .spine n, .coatom m => if n ≤ m then .coatom m else .top
  | .coatom m, .spine n => if n ≤ m then .coatom m else .top
  | .coatom n, .coatom m => if n = m then .coatom n else .top
  | .top, _ => .top
  | _, .top => .top

/-- Meet operation underlying `Lattice InfiniteSpineCoatom`. -/
@[expose] def infOp : InfiniteSpineCoatom → InfiniteSpineCoatom → InfiniteSpineCoatom
  | .spine n, .spine m => .spine (min n m)
  | .spine n, .coatom m => .spine (min n m)
  | .coatom m, .spine n => .spine (min m n)
  | .coatom n, .coatom m => if n = m then .coatom n else .spine (min n m)
  | .top, y => y
  | x, .top => x

/-- Partial order instance on `InfiniteSpineCoatom`. -/
instance instPartialOrderInfiniteSpineCoatom : PartialOrder InfiniteSpineCoatom where
  le := leRel
  le_refl | .spine _ => le_rfl | .coatom _ => rfl | .top => trivial
  le_trans
    | .spine _, .spine _, .spine _, hxy, hyz => Nat.le_trans hxy hyz
    | .spine _, .spine _, .coatom _, hxy, hyz => Nat.le_trans hxy hyz
    | .spine _, .coatom _, .coatom _, hxy, hyz => hyz ▸ hxy
    | .coatom _, .coatom _, .coatom _, hxy, hyz => hxy.trans hyz
    | .spine _, _, .top, _, _ | .coatom _, _, .top, _, _ | .top, _, .top, _, _ => trivial
    | .coatom _, .spine _, _, hxy, _ | .top, .spine _, _, hxy, _
    | .top, .coatom _, _, hxy, _ => False.elim hxy
    | _, .top, .spine _, _, hyz | _, .top, .coatom _, _, hyz => False.elim hyz
  le_antisymm
    | .spine _, .spine _, hxy, hyx => congrArg spine (Nat.le_antisymm hxy hyx)
    | .coatom _, .coatom _, hxy, _ => congrArg coatom hxy
    | .top, .top, _, _ => rfl
    | .spine _, .coatom _, _, h | .coatom _, .spine _, h, _
    | .spine _, .top, _, h | .top, .spine _, h, _
    | .coatom _, .top, _, h | .top, .coatom _, h, _ => False.elim h

/-- Lattice instance on `InfiniteSpineCoatom`. -/
instance instLatticeInfiniteSpineCoatom : Lattice InfiniteSpineCoatom where
  sup := supOp
  le_sup_left
    | .spine n, .spine m => Nat.le_max_left n m
    | .spine n, .coatom m => by
      change leRel (.spine n) (if n ≤ m then .coatom m else .top)
      split_ifs with h <;> [exact h; exact trivial]
    | .coatom m, .spine n => by
      change leRel (.coatom m) (if n ≤ m then .coatom m else .top)
      split_ifs <;> [rfl; exact trivial]
    | .coatom n, .coatom m => by
      change leRel (.coatom n) (if n = m then .coatom n else .top)
      split_ifs <;> [rfl; exact trivial]
    | .top, _ | .spine _, .top | .coatom _, .top => trivial
  le_sup_right
    | .spine n, .spine m => Nat.le_max_right n m
    | .spine n, .coatom m => by
      change leRel (.coatom m) (if n ≤ m then .coatom m else .top)
      split_ifs <;> [rfl; exact trivial]
    | .coatom m, .spine n => by
      change leRel (.spine n) (if n ≤ m then .coatom m else .top)
      split_ifs with h <;> [exact h; exact trivial]
    | .coatom n, .coatom m => by
      change leRel (.coatom m) (if n = m then .coatom n else .top)
      split_ifs with h <;> [exact h.symm; exact trivial]
    | .top, .spine _ | .top, .coatom _ | .top, .top | .spine _, .top | .coatom _, .top => trivial
  sup_le x y z hxz hyz := by
    cases z with
    | top => cases supOp x y <;> exact trivial
    | spine k =>
      cases x with
      | spine n =>
        cases y with
        | spine m => exact Nat.max_le.mpr ⟨hxz, hyz⟩
        | coatom _ | top => exact False.elim hyz
      | coatom _ | top => exact False.elim hxz
    | coatom k =>
      cases x with
      | spine n =>
        cases y with
        | spine m => exact Nat.max_le.mpr ⟨hxz, hyz⟩
        | coatom m =>
          change m = k at hyz; subst hyz
          change leRel (if n ≤ m then .coatom m else .top) (.coatom m)
          split_ifs with h <;> [rfl; exact absurd hxz h]
        | top => exact False.elim hyz
      | coatom m =>
        change m = k at hxz; subst hxz
        cases y with
        | spine n =>
          change leRel (if n ≤ m then .coatom m else .top) (.coatom m)
          split_ifs with h <;> [rfl; exact absurd hyz h]
        | coatom l =>
          change l = m at hyz; subst l
          change leRel (if m = m then .coatom m else .top) (.coatom m); simp [leRel]
        | top => exact False.elim hyz
      | top => exact False.elim hxz
  inf := infOp
  inf_le_left
    | .spine n, .spine m | .spine n, .coatom m => Nat.min_le_left n m
    | .coatom m, .spine n => Nat.min_le_left m n
    | .coatom n, .coatom m => by
      change leRel (if n = m then .coatom n else .spine (min n m)) (.coatom n)
      split_ifs <;> [rfl; exact Nat.min_le_left n m]
    | .top, .spine _ | .top, .coatom _ | .top, .top => trivial
    | .spine _, .top => le_rfl
    | .coatom _, .top => rfl
  inf_le_right
    | .spine n, .spine m | .spine n, .coatom m => Nat.min_le_right n m
    | .coatom m, .spine n => Nat.min_le_right m n
    | .coatom n, .coatom m => by
      change leRel (if n = m then .coatom n else .spine (min n m)) (.coatom m)
      split_ifs with h <;> [exact h; exact Nat.min_le_right n m]
    | .top, .spine _ => le_rfl
    | .top, .coatom _ => rfl
    | .top, .top | .spine _, .top | .coatom _, .top => trivial
  le_inf x y z hxy hxz := by
    cases x with
    | top =>
      cases y with
      | spine _ | coatom _ => exact False.elim hxy
      | top => exact hxz
    | coatom k =>
      cases y with
      | spine _ => exact False.elim hxy
      | top => exact hxz
      | coatom n =>
        change k = n at hxy; subst hxy
        cases z with
        | spine _ => exact False.elim hxz
        | top => rfl
        | coatom m =>
          change k = m at hxz; subst hxz
          change leRel (.coatom k) (if k = k then .coatom k else .spine (min k k)); simp [leRel]
    | spine k =>
      cases y with
      | top => exact hxz
      | spine n =>
        cases z with
        | top => exact hxy
        | spine m | coatom m => exact Nat.le_min.mpr ⟨hxy, hxz⟩
      | coatom n =>
        cases z with
        | top => exact hxy
        | spine m => exact Nat.le_min.mpr ⟨hxy, hxz⟩
        | coatom m =>
          change leRel (.spine k) (if n = m then .coatom n else .spine (min n m))
          split_ifs <;> [exact hxy; exact Nat.le_min.mpr ⟨hxy, hxz⟩]

/-- Bounded order instance on `InfiniteSpineCoatom` with `⊥ = spine 0` and `⊤ = top`. -/
instance instBoundedOrderInfiniteSpineCoatom : BoundedOrder InfiniteSpineCoatom where
  top := .top
  le_top x := by cases x <;> trivial
  bot := .spine 0
  bot_le | .spine n | .coatom n => Nat.zero_le n | .top => trivial

/-- `spine n ≤ spine m` holds if and only if `n ≤ m`. -/
@[simp] theorem spine_le_spine_iff (n m : ℕ) : spine n ≤ spine m ↔ n ≤ m := by rfl

/-- `spine n ≤ coatom m` holds if and only if `n ≤ m`. -/
@[simp] theorem spine_le_coatom_iff (n m : ℕ) : spine n ≤ coatom m ↔ n ≤ m := by rfl

/-- `coatom n ≤ coatom m` holds if and only if `n = m`. -/
@[simp] theorem coatom_le_coatom_iff (n m : ℕ) : coatom n ≤ coatom m ↔ n = m := by rfl

/-- No coatom lies below a spine element. -/
@[simp] theorem not_coatom_le_spine (n m : ℕ) : ¬ coatom n ≤ spine m := by exact not_false

/-- `top` does not lie below any spine element. -/
@[simp] theorem not_top_le_spine (n : ℕ) : ¬ top ≤ spine n := by exact not_false

/-- `top` does not lie below any coatom. -/
@[simp] theorem not_top_le_coatom (n : ℕ) : ¬ top ≤ coatom n := by exact not_false

/-- Every element lies below `top`. -/
@[simp] theorem le_top_isc (x : InfiniteSpineCoatom) : x ≤ top := le_top

/-- Bottom element of `InfiniteSpineCoatom`. -/
@[simp] theorem bot_eq_spine_zero : (⊥ : InfiniteSpineCoatom) = spine 0 := by rfl

/-- Top element of `InfiniteSpineCoatom`. -/
@[simp] theorem top_eq_top : (⊤ : InfiniteSpineCoatom) = top := by rfl

/-- `spine n < spine m` holds if and only if `n < m`. -/
@[simp] theorem spine_lt_spine_iff (n m : ℕ) : spine n < spine m ↔ n < m := by
  rw [lt_iff_le_not_ge, spine_le_spine_iff, spine_le_spine_iff]
  exact Nat.lt_iff_le_and_not_ge.symm

/-- `spine n < coatom m` holds if and only if `n ≤ m`. -/
@[simp] theorem spine_lt_coatom_iff (n m : ℕ) : spine n < coatom m ↔ n ≤ m := by
  simp only [lt_iff_le_not_ge, spine_le_coatom_iff, not_coatom_le_spine, not_false_eq_true,
    and_true]

/-- Every spine element is strictly below `top`. -/
@[simp] theorem spine_lt_top (n : ℕ) : spine n < top := by simp [lt_iff_le_not_ge]

/-- Every coatom is strictly below `top`. -/
@[simp] theorem coatom_lt_top (n : ℕ) : coatom n < top := by simp [lt_iff_le_not_ge]

/-- No coatom is strictly below another coatom. -/
@[simp] theorem not_coatom_lt_coatom (n m : ℕ) : ¬ coatom n < coatom m := by
  simp only [lt_iff_le_not_ge, coatom_le_coatom_iff]; rintro ⟨rfl, hne⟩; exact hne rfl

/-- Supremum of `spine (n + 1)` and `coatom n` is `top`. -/
@[simp] theorem spine_succ_sup_coatom (n : ℕ) : spine (n + 1) ⊔ coatom n = top := by
  change supOp (spine (n + 1)) (coatom n) = top; simp [supOp]

/-- Infimum of `spine (n + 1)` and `coatom n` is `spine n`. -/
@[simp] theorem spine_succ_inf_coatom (n : ℕ) : spine (n + 1) ⊓ coatom n = spine n := by
  change infOp (spine (n + 1)) (coatom n) = spine n; simp [infOp]

/-- Infimum of two distinct coatoms `coatom n` and `coatom m` is `spine (min n m)`. -/
@[simp] theorem coatom_inf_coatom_of_ne {n m : ℕ} (hnm : n ≠ m) :
    coatom n ⊓ coatom m = spine (min n m) := by
  change infOp (coatom n) (coatom m) = spine (min n m); simp [infOp, hnm]

/-- Exact characterization of the covering relation `x ⋖ y` in `InfiniteSpineCoatom`. -/
theorem covBy_iff (x y : InfiniteSpineCoatom) :
    x ⋖ y ↔
      (∃ n, x = spine n ∧ y = spine (n + 1)) ∨
        (∃ n, x = spine n ∧ y = coatom n) ∨
        (∃ n, x = coatom n ∧ y = top) := by
  constructor
  · intro ⟨hxy, hno⟩
    cases x with
    | spine n =>
      cases y with
      | spine m =>
        have hnm : n < m := (spine_lt_spine_iff n m).mp hxy
        by_cases hm : m = n + 1
        · exact Or.inl ⟨n, rfl, hm ▸ rfl⟩
        · exact absurd ((spine_lt_spine_iff (n + 1) m).mpr (by omega))
            (hno ((spine_lt_spine_iff n (n + 1)).mpr (Nat.lt_succ_self n)))
      | coatom m =>
        have hnm : n ≤ m := (spine_lt_coatom_iff n m).mp hxy
        by_cases hm : n = m
        · exact Or.inr (Or.inl ⟨n, rfl, hm ▸ rfl⟩)
        · exact absurd ((spine_lt_coatom_iff m m).mpr le_rfl)
            (hno ((spine_lt_spine_iff n m).mpr (by omega)))
      | top => exact absurd (coatom_lt_top n) (hno ((spine_lt_coatom_iff n n).mpr le_rfl))
    | coatom n =>
      cases y with
      | spine m => exact absurd hxy.le (not_coatom_le_spine n m)
      | coatom m => exact absurd hxy (not_coatom_lt_coatom n m)
      | top => exact Or.inr (Or.inr ⟨n, rfl, rfl⟩)
    | top =>
      cases y with
      | spine m => exact absurd hxy.le (not_top_le_spine m)
      | coatom m => exact absurd hxy.le (not_top_le_coatom m)
      | top => exact absurd hxy (lt_irrefl top)
  · rintro (⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · refine ⟨(spine_lt_spine_iff n (n + 1)).mpr (Nat.lt_succ_self n), fun {c} h1 h2 ↦ ?_⟩
      cases c with
      | spine k => rw [spine_lt_spine_iff] at h1 h2; omega
      | coatom k => exact not_coatom_le_spine k (n + 1) h2.le
      | top => exact not_top_le_spine (n + 1) h2.le
    · refine ⟨(spine_lt_coatom_iff n n).mpr le_rfl, fun {c} h1 h2 ↦ ?_⟩
      cases c with
      | spine k => rw [spine_lt_spine_iff] at h1; rw [spine_lt_coatom_iff] at h2; omega
      | coatom k => exact not_coatom_lt_coatom k n h2
      | top => exact not_top_le_coatom n h2.le
    · refine ⟨coatom_lt_top n, fun {c} h1 h2 ↦ ?_⟩
      cases c with
      | spine k => exact not_coatom_le_spine n k h1.le
      | coatom k => exact not_coatom_lt_coatom n k h1
      | top => exact lt_irrefl top h2

/-- Each spine step `spine n ⋖ spine (n + 1)` is a cover. -/
@[simp] theorem spine_covBy_spine_succ (n : ℕ) : spine n ⋖ spine (n + 1) :=
  (covBy_iff _ _).mpr (Or.inl ⟨n, rfl, rfl⟩)

/-- Each spine-to-coatom edge `spine n ⋖ coatom n` is a cover. -/
@[simp] theorem spine_covBy_coatom (n : ℕ) : spine n ⋖ coatom n :=
  (covBy_iff _ _).mpr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))

/-- Each coatom-to-top edge `coatom n ⋖ top` is a cover. -/
@[simp] theorem coatom_covBy_top (n : ℕ) : coatom n ⋖ top :=
  (covBy_iff _ _).mpr (Or.inr (Or.inr ⟨n, rfl, rfl⟩))

end InfiniteSpineCoatom

/-- The interval `[spine 0, top]` in `InfiniteSpineCoatom` is infinite. -/
theorem infinite_icc_spine_zero_top :
    ¬ (Set.Icc (InfiniteSpineCoatom.spine 0) InfiniteSpineCoatom.top).Finite := by
  intro hfin
  have hinj : Function.Injective InfiniteSpineCoatom.spine := fun _ _ h ↦ by cases h; rfl
  have hmem : ∀ n : ℕ,
      InfiniteSpineCoatom.spine n ∈ Set.Icc (InfiniteSpineCoatom.spine 0)
        InfiniteSpineCoatom.top :=
    fun n ↦ ⟨(InfiniteSpineCoatom.spine_le_spine_iff 0 n).mpr (Nat.zero_le n), le_top⟩
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-- `InfiniteSpineCoatom` is not locally finite with finite covers (`¬ IsLffc`). -/
theorem not_isLffc_infiniteSpineCoatom : ¬ IsLffc InfiniteSpineCoatom :=
  fun h ↦ infinite_icc_spine_zero_top (h.icc_finite _ _)

/-! ### `Bool × Bool` Blocks and the Cover Family `spineOmega` -/

/-- The four-element Boolean algebra `Bool × Bool` is finite, modular, and complemented
(`IsFmc`). -/
theorem isFmc_boolProdBool : IsFmc (Bool × Bool) := by
  rw [isFmc_iff]; exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The coordinate-swapping partial bijection on `Bool × Bool`. -/
def prodSwap : Bool × Bool ≃. Bool × Bool :=
  (Equiv.prodComm Bool Bool).toPEquiv

/-- Definitional equality for `prodSwap`. -/
theorem prodSwap_def : prodSwap = (Equiv.prodComm Bool Bool).toPEquiv := by rfl

/-- Evaluation of `prodSwap` swaps the two Boolean coordinates. -/
@[simp, grind =] theorem prodSwap_apply (p : Bool × Bool) : prodSwap p = some (p.2, p.1) := by rfl

/-- The domain of `prodSwap` is `Set.univ`. -/
@[simp, grind =] theorem pequivDom_prodSwap : pequivDom prodSwap = Set.univ := by ext p; simp

/-- The image of `prodSwap` is `Set.univ`. -/
@[simp, grind =] theorem pequivIm_prodSwap : pequivIm prodSwap = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun p ↦ (mem_pequivIm_iff_exists prodSwap p).mpr ⟨(p.2, p.1), rfl⟩

/-- Composing `prodSwap` with itself gives the identity `PEquiv.refl (Bool × Bool)`. -/
@[simp] theorem prodSwap_trans_prodSwap : prodSwap.trans prodSwap = PEquiv.refl (Bool × Bool) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [PEquiv.trans_eq_some]

/-- `prodSwap` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_prodSwap : IsPartialLatticeIso prodSwap := by
  refine IsPartialLatticeIso.mk' ?_ ?_ ?_
  · rw [pequivDom_prodSwap]
    exact Order.IsPFilter.of_def ⟨(false, false), Set.mem_univ _⟩
      (fun x _ y _ ↦ ⟨x ⊓ y, Set.mem_univ _, inf_le_left, inf_le_right⟩)
      (@fun x y _ _ ↦ Set.mem_univ y)
  · rw [pequivIm_prodSwap]
    exact ⟨@fun x y _ _ ↦ Set.mem_univ y, ⟨(false, false), Set.mem_univ _⟩,
      fun x _ y _ ↦ ⟨x ⊔ y, Set.mem_univ _, le_sup_left, le_sup_right⟩⟩
  · intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨a₁', a₂'⟩ ⟨b₁', b₂'⟩ ha hb
    simp only [prodSwap_apply, Option.some.injEq, Prod.mk.injEq] at ha hb
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    simp only [Prod.mk_le_mk, and_comm]

/-- `prodSwap` is distinct from `PEquiv.refl (Bool × Bool)`. -/
theorem prodSwap_ne_refl : prodSwap ≠ PEquiv.refl (Bool × Bool) := by
  intro h; have htf := PEquiv.ext_iff.mp h (true, false); simp at htf

/-- Cover-map family on `InfiniteSpineCoatom` with constant `Bool × Bool` blocks: swaps coordinates
on `coatom n ⋖ top` when `n` is odd and acts as `PEquiv.refl` on all other covers. -/
def spineOmega ⦃x y : InfiniteSpineCoatom⦄ (_ : x ⋖ y) : Bool × Bool ≃. Bool × Bool :=
  match x with
  | .coatom n => if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool)
  | _ => PEquiv.refl (Bool × Bool)

/-- Definitional unfolding of `spineOmega` on `spine n ⋖ spine m`. -/
@[simp] theorem spineOmega_spine_spine {n m : ℕ}
    (h : InfiniteSpineCoatom.spine n ⋖ InfiniteSpineCoatom.spine m) :
    spineOmega h = PEquiv.refl (Bool × Bool) := by rfl

/-- Definitional unfolding of `spineOmega` on `spine n ⋖ coatom m`. -/
@[simp] theorem spineOmega_spine_coatom {n m : ℕ}
    (h : InfiniteSpineCoatom.spine n ⋖ InfiniteSpineCoatom.coatom m) :
    spineOmega h = PEquiv.refl (Bool × Bool) := by rfl

/-- Definitional unfolding of `spineOmega` on `coatom n ⋖ top`. -/
@[simp] theorem spineOmega_coatom_top {n : ℕ}
    (h : InfiniteSpineCoatom.coatom n ⋖ InfiniteSpineCoatom.top) :
    spineOmega h = if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool) := by rfl

/-- On any cover whose upper endpoint is not `top`, `spineOmega` equals `PEquiv.refl`. -/
theorem spineOmega_eq_refl_of_ne_top {x y : InfiniteSpineCoatom} (h : x ⋖ y)
    (hy : y ≠ InfiniteSpineCoatom.top) : spineOmega h = PEquiv.refl (Bool × Bool) := by
  rcases (InfiniteSpineCoatom.covBy_iff x y).mp h with
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · exact spineOmega_spine_spine h
  · exact spineOmega_spine_coatom h
  · exact absurd rfl hy

/-- Every cover map in `spineOmega` has domain `Set.univ`. -/
@[simp] theorem pequivDom_spineOmega {x y : InfiniteSpineCoatom} (h : x ⋖ y) :
    pequivDom (spineOmega h) = Set.univ := by
  rcases (InfiniteSpineCoatom.covBy_iff x y).mp h with
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · simp
  · simp
  · rw [spineOmega_coatom_top]; split_ifs <;> simp

/-- Every cover map in `spineOmega` has image `Set.univ`. -/
@[simp] theorem pequivIm_spineOmega {x y : InfiniteSpineCoatom} (h : x ⋖ y) :
    pequivIm (spineOmega h) = Set.univ := by
  rcases (InfiniteSpineCoatom.covBy_iff x y).mp h with
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · simp
  · simp
  · rw [spineOmega_coatom_top]; split_ifs <;> simp

private theorem pequivCast_const {T : Type*} {hA hB : T = T} (f : T ≃. T) :
    pequivCast hA hB f = f := by
  rw [Subsingleton.elim hA rfl, Subsingleton.elim hB rfl, pequivCast_rfl]

private theorem chainEvalBetween_const_eq_chainEval {S T : Type*} [Preorder S]
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (T ≃. T)) (s : SatChain S) {a b : S}
    (ha : s.head = a) (hb : s.last = b) :
    chainEvalBetween (L := fun _ : S ↦ T) ω s ha hb = chainEval (L := fun _ : S ↦ T) ω s := by
  rw [chainEvalBetween_eq_pequivCast, pequivCast_const]

private theorem chainEvalBetween_const_congr_any {S T : Type*} [Preorder S]
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (T ≃. T)) (s : SatChain S) {a₁ b₁ a₂ b₂ : S}
    (ha₁ : s.head = a₁) (hb₁ : s.last = b₁) (ha₂ : s.head = a₂) (hb₂ : s.last = b₂) :
    chainEvalBetween (L := fun _ : S ↦ T) ω s ha₁ hb₁ =
      chainEvalBetween (L := fun _ : S ↦ T) ω s ha₂ hb₂ := by
  rw [chainEvalBetween_const_eq_chainEval, chainEvalBetween_const_eq_chainEval]

private theorem pequivDom_chainEval_spineOmega (s : SatChain InfiniteSpineCoatom) :
    pequivDom (chainEval spineOmega s) = Set.univ := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc s x hx ih =>
    have hsnoc := chainEval_snoc spineOmega s hx
    rw [chainEvalBetween_const_eq_chainEval] at hsnoc; rw [hsnoc]
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    rw [pequivDom_trans, Set.mem_ofPred_eq]
    obtain ⟨q, hq⟩ := (mem_pequivDom_iff_exists _ p).mp (ih ▸ Set.mem_univ p)
    exact ⟨q, hq, (pequivDom_spineOmega hx).symm ▸ Set.mem_univ q⟩

private theorem pequivIm_chainEval_spineOmega (s : SatChain InfiniteSpineCoatom) :
    pequivIm (chainEval spineOmega s) = Set.univ := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc s x hx ih =>
    have hsnoc := chainEval_snoc spineOmega s hx
    rw [chainEvalBetween_const_eq_chainEval] at hsnoc; rw [hsnoc]
    refine Set.eq_univ_iff_forall.mpr fun r ↦ ?_
    rw [pequivIm_trans, Set.mem_ofPred_eq]
    obtain ⟨q, hq⟩ := (mem_pequivIm_iff_exists _ r).mp
      ((pequivIm_spineOmega hx).symm ▸ Set.mem_univ r)
    exact ⟨q, ih ▸ Set.mem_univ q, hq⟩

/-- `spineOmega` satisfies `(PS3⁻)`. -/
theorem satisfiesPS3Minus_spineOmega : SatisfiesPS3Minus spineOmega := by
  rw [satisfiesPS3Minus_iff]; intro x y h
  rcases (InfiniteSpineCoatom.covBy_iff x y).mp h with
    ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · rw [spineOmega_spine_spine]; exact IsPartialLatticeIso.refl (Bool × Bool)
  · rw [spineOmega_spine_coatom]; exact IsPartialLatticeIso.refl (Bool × Bool)
  · rw [spineOmega_coatom_top]; split_ifs
    · exact isPartialLatticeIso_prodSwap
    · exact IsPartialLatticeIso.refl (Bool × Bool)

private def twoStepSpineCoatomTop (n : ℕ) : SatChain InfiniteSpineCoatom :=
  (satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n)).cons (.spine n) (by
    rw [head_satChainOfCovBy]; exact InfiniteSpineCoatom.spine_covBy_coatom n)

private theorem twoStepSpineCoatomTop_head (n : ℕ) :
    (twoStepSpineCoatomTop n).head = .spine n := by
  unfold twoStepSpineCoatomTop; exact RelSeries.head_cons _ _ _

private theorem twoStepSpineCoatomTop_last (n : ℕ) :
    (twoStepSpineCoatomTop n).last = .top := by
  unfold twoStepSpineCoatomTop; rw [RelSeries.last_cons, last_satChainOfCovBy]

private theorem chainEvalBetween_twoStepSpineCoatomTop (n : ℕ) :
    chainEvalBetween spineOmega (twoStepSpineCoatomTop n)
        (twoStepSpineCoatomTop_head n) (twoStepSpineCoatomTop_last n) =
      if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool) := by
  let s₁ := satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n)
  have h1 : s₁.head = .coatom n := head_satChainOfCovBy _
  have hc := chainEvalBetween_cons_mid spineOmega s₁
    (by rw [h1]; exact InfiniteSpineCoatom.spine_covBy_coatom n)
    (twoStepSpineCoatomTop_head n) h1 (twoStepSpineCoatomTop_last n)
  have hcongr : chainEvalBetween spineOmega (twoStepSpineCoatomTop n)
      (twoStepSpineCoatomTop_head n) (twoStepSpineCoatomTop_last n) =
      chainEvalBetween spineOmega (s₁.cons (.spine n) _)
        (twoStepSpineCoatomTop_head n) (twoStepSpineCoatomTop_last n) :=
    chainEvalBetween_congr_chain spineOmega (by unfold twoStepSpineCoatomTop; rfl) _ _ _ _
  rw [hcongr, hc, pequivCast_const,
    spineOmega_eq_refl_of_ne_top _ (by rw [h1]; intro h; cases h), PEquiv.refl_trans]
  exact (chainEvalBetween_satChainOfCovBy spineOmega (InfiniteSpineCoatom.coatom_covBy_top n)
    ).trans (spineOmega_coatom_top _)

private def threeStepSpineTop (n : ℕ) : SatChain InfiniteSpineCoatom :=
  (twoStepSpineCoatomTop (n + 2)).cons (.spine (n + 1)) (by
    rw [twoStepSpineCoatomTop_head]; exact InfiniteSpineCoatom.spine_covBy_spine_succ (n + 1))

private theorem threeStepSpineTop_head (n : ℕ) :
    (threeStepSpineTop n).head = .spine (n + 1) := by
  unfold threeStepSpineTop; exact RelSeries.head_cons _ _ _

private theorem threeStepSpineTop_last (n : ℕ) :
    (threeStepSpineTop n).last = .top := by
  unfold threeStepSpineTop; exact (RelSeries.last_cons _ _ _).trans (twoStepSpineCoatomTop_last _)

private theorem chainEvalBetween_threeStepSpineTop (n : ℕ) :
    chainEvalBetween spineOmega (threeStepSpineTop n)
        (threeStepSpineTop_head n) (threeStepSpineTop_last n) =
      if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool) := by
  have hc := chainEvalBetween_cons_mid spineOmega (twoStepSpineCoatomTop (n + 2))
    (by rw [twoStepSpineCoatomTop_head]; exact InfiniteSpineCoatom.spine_covBy_spine_succ (n + 1))
    (threeStepSpineTop_head n) (twoStepSpineCoatomTop_head (n + 2)) (threeStepSpineTop_last n)
  have hcongr : chainEvalBetween spineOmega (threeStepSpineTop n)
      (threeStepSpineTop_head n) (threeStepSpineTop_last n) =
      chainEvalBetween spineOmega ((twoStepSpineCoatomTop (n + 2)).cons (.spine (n + 1)) _)
        (threeStepSpineTop_head n) (threeStepSpineTop_last n) :=
    chainEvalBetween_congr_chain spineOmega (by unfold threeStepSpineTop; rfl) _ _ _ _
  rw [hcongr, hc, pequivCast_const,
    spineOmega_eq_refl_of_ne_top _ (by rw [twoStepSpineCoatomTop_head]; intro h; cases h),
    PEquiv.refl_trans]
  have htail := chainEvalBetween_twoStepSpineCoatomTop (n + 2)
  rwa [Nat.add_mod_right] at htail

private theorem lowerCovers_of_covBy_both {x y : InfiniteSpineCoatom}
    (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y) :
    ∃ n : ℕ, x ⊓ y = .spine n ∧
      ((x = .spine (n + 1) ∧ y = .coatom n) ∨ (x = .coatom n ∧ y = .spine (n + 1))) := by
  have hne : x ≠ y := fun hxy ↦ by subst hxy; exact hx.lt.ne (by simp)
  rcases (InfiniteSpineCoatom.covBy_iff (x ⊓ y) x).mp hx with
    ⟨n, hzn, hxn⟩ | ⟨n, hzn, hxn⟩ | ⟨n, hzn, hxn⟩ <;>
  rcases (InfiniteSpineCoatom.covBy_iff (x ⊓ y) y).mp hy with
    ⟨m, hzm, hym⟩ | ⟨m, hzm, hym⟩ | ⟨m, hzm, hym⟩
  · cases hzn.symm.trans hzm; exact absurd (hxn.trans hym.symm) hne
  · cases hzn.symm.trans hzm; exact ⟨n, hzn, Or.inl ⟨hxn, hym⟩⟩
  · cases hzn.symm.trans hzm
  · cases hzn.symm.trans hzm; exact ⟨n, hzn, Or.inr ⟨hxn, hym⟩⟩
  · cases hzn.symm.trans hzm; exact absurd (hxn.trans hym.symm) hne
  · cases hzn.symm.trans hzm
  · cases hzn.symm.trans hzm
  · cases hzn.symm.trans hzm
  · exact absurd (hxn.trans hym.symm) hne

/-- `spineOmega` satisfies `(PS6⁻∧)`. -/
theorem satisfiesPS6MinusMeet_spineOmega : SatisfiesPS6MinusMeet spineOmega := by
  rw [satisfiesPS6MinusMeet_iff]; intro x y hx hy
  obtain ⟨n, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := lowerCovers_of_covBy_both hx hy
  · refine ⟨threeStepSpineTop n, satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n),
      threeStepSpineTop_head n, (threeStepSpineTop_last n).trans
        (InfiniteSpineCoatom.spine_succ_sup_coatom n).symm,
      head_satChainOfCovBy _, (last_satChainOfCovBy _).trans
        (InfiniteSpineCoatom.spine_succ_sup_coatom n).symm, ?_⟩
    rw [spineOmega_eq_refl_of_ne_top hx (by intro h; cases h),
      spineOmega_eq_refl_of_ne_top hy (by intro h; cases h), PEquiv.refl_trans, PEquiv.refl_trans,
      chainEvalBetween_const_congr_any spineOmega (threeStepSpineTop n) _ _
        (threeStepSpineTop_head n) (threeStepSpineTop_last n),
      chainEvalBetween_const_congr_any spineOmega
        (satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n)) _ _
        (head_satChainOfCovBy _) (last_satChainOfCovBy _),
      chainEvalBetween_threeStepSpineTop, chainEvalBetween_satChainOfCovBy, spineOmega_coatom_top]
  · have hsup : InfiniteSpineCoatom.coatom n ⊔ InfiniteSpineCoatom.spine (n + 1) =
        InfiniteSpineCoatom.top :=
      (sup_comm _ _).trans (InfiniteSpineCoatom.spine_succ_sup_coatom n)
    refine ⟨satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n), threeStepSpineTop n,
      head_satChainOfCovBy _, (last_satChainOfCovBy _).trans hsup.symm,
      threeStepSpineTop_head n, (threeStepSpineTop_last n).trans hsup.symm, ?_⟩
    rw [spineOmega_eq_refl_of_ne_top hx (by intro h; cases h),
      spineOmega_eq_refl_of_ne_top hy (by intro h; cases h), PEquiv.refl_trans, PEquiv.refl_trans,
      chainEvalBetween_const_congr_any spineOmega (threeStepSpineTop n) _ _
        (threeStepSpineTop_head n) (threeStepSpineTop_last n),
      chainEvalBetween_const_congr_any spineOmega
        (satChainOfCovBy (InfiniteSpineCoatom.coatom_covBy_top n)) _ _
        (head_satChainOfCovBy _) (last_satChainOfCovBy _),
      chainEvalBetween_threeStepSpineTop, chainEvalBetween_satChainOfCovBy, spineOmega_coatom_top]

/-- `spineOmega` satisfies `(PS6⁻)`. -/
theorem satisfiesPS6Minus_spineOmega : SatisfiesPS6Minus spineOmega :=
  (satisfiesPS6Minus_iff spineOmega).mpr (Or.inl satisfiesPS6MinusMeet_spineOmega)

/-- `spineOmega` satisfies `(PS7⁻∧)`. -/
theorem satisfiesPS7MinusMeet_spineOmega : SatisfiesPS7MinusMeet spineOmega := by
  rw [satisfiesPS7MinusMeet_iff]; intro x y hx hy
  obtain ⟨n, hzn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := lowerCovers_of_covBy_both hx hy
  · refine ⟨twoStepSpineCoatomTop n, (twoStepSpineCoatomTop_head n).trans hzn.symm,
      (twoStepSpineCoatomTop_last n).trans
        (InfiniteSpineCoatom.spine_succ_sup_coatom n).symm, ?_⟩
    rw [chainEvalBetween_const_eq_chainEval, pequivDom_chainEval_spineOmega]
    exact Set.subset_univ _
  · have hsup : InfiniteSpineCoatom.coatom n ⊔ InfiniteSpineCoatom.spine (n + 1) =
        InfiniteSpineCoatom.top :=
      (sup_comm _ _).trans (InfiniteSpineCoatom.spine_succ_sup_coatom n)
    refine ⟨twoStepSpineCoatomTop n, (twoStepSpineCoatomTop_head n).trans hzn.symm,
      (twoStepSpineCoatomTop_last n).trans hsup.symm, ?_⟩
    rw [chainEvalBetween_const_eq_chainEval, pequivDom_chainEval_spineOmega]
    exact Set.subset_univ _

/-- `spineOmega` satisfies `(PS8⁻∨)`. -/
theorem satisfiesPS8MinusJoin_spineOmega : SatisfiesPS8MinusJoin spineOmega := by
  rw [satisfiesPS8MinusJoin_iff]; intro x y hx hy
  have hne : x ≠ y := fun hxy ↦ by subst hxy; exact hx.lt.ne (by simp)
  rcases (InfiniteSpineCoatom.covBy_iff x (x ⊔ y)).mp hx with
    ⟨n, rfl, hxn⟩ | ⟨n, rfl, hxn⟩ | ⟨n, rfl, hxn⟩ <;>
  rcases (InfiniteSpineCoatom.covBy_iff y (_ ⊔ y)).mp hy with
    ⟨m, rfl, hym⟩ | ⟨m, rfl, hym⟩ | ⟨m, rfl, hym⟩
  · cases hxn.symm.trans hym; exact absurd rfl hne
  · cases hxn.symm.trans hym
  · cases hxn.symm.trans hym
  · cases hxn.symm.trans hym
  · cases hxn.symm.trans hym; exact absurd rfl hne
  · cases hxn.symm.trans hym
  · cases hxn.symm.trans hym
  · cases hxn.symm.trans hym
  · have hinf_lt : InfiniteSpineCoatom.coatom n ⊓ InfiniteSpineCoatom.coatom m =
        InfiniteSpineCoatom.spine (min n m) :=
      InfiniteSpineCoatom.coatom_inf_coatom_of_ne
        (fun h ↦ hne (congrArg InfiniteSpineCoatom.coatom h))
    refine ⟨twoStepSpineCoatomTop (min n m),
      (twoStepSpineCoatomTop_head (min n m)).trans hinf_lt.symm,
      (twoStepSpineCoatomTop_last (min n m)).trans hxn.symm, ?_⟩
    rw [chainEvalBetween_const_eq_chainEval, pequivIm_chainEval_spineOmega]
    exact Set.subset_univ _

/-! ### Counterexamples to the Un-repaired Section 4 Statements -/

/-- Two-step saturated chain `spine 0 ⋖ coatom 0 ⋖ top` in `InfiniteSpineCoatom`. -/
def chainEven0 : SatChain InfiniteSpineCoatom :=
  twoStepSpineCoatomTop 0

/-- Head of `chainEven0` is `spine 0`. -/
@[simp] theorem chainEven0_head : chainEven0.head = .spine 0 := by
  unfold chainEven0; exact twoStepSpineCoatomTop_head 0

/-- Last element of `chainEven0` is `top`. -/
@[simp] theorem chainEven0_last : chainEven0.last = .top := by
  unfold chainEven0; exact twoStepSpineCoatomTop_last 0

/-- Three-step saturated chain `spine 0 ⋖ spine 1 ⋖ coatom 1 ⋖ top` in `InfiniteSpineCoatom`. -/
def chainOdd1 : SatChain InfiniteSpineCoatom :=
  (twoStepSpineCoatomTop 1).cons (.spine 0) (by
    rw [twoStepSpineCoatomTop_head]; exact InfiniteSpineCoatom.spine_covBy_spine_succ 0)

/-- Head of `chainOdd1` is `spine 0`. -/
@[simp] theorem chainOdd1_head : chainOdd1.head = .spine 0 := by
  unfold chainOdd1; exact RelSeries.head_cons _ _ _

/-- Last element of `chainOdd1` is `top`. -/
@[simp] theorem chainOdd1_last : chainOdd1.last = .top := by
  unfold chainOdd1; exact (RelSeries.last_cons _ _ _).trans (twoStepSpineCoatomTop_last 1)

private theorem chainEvalBetween_chainEven0 :
    chainEvalBetween spineOmega chainEven0 chainEven0_head chainEven0_last =
      PEquiv.refl (Bool × Bool) := by
  rw [chainEvalBetween_congr_chain spineOmega (by unfold chainEven0; rfl) _ _
    (twoStepSpineCoatomTop_head 0) (twoStepSpineCoatomTop_last 0),
    chainEvalBetween_twoStepSpineCoatomTop 0]
  simp

private theorem chainEvalBetween_chainOdd1 :
    chainEvalBetween spineOmega chainOdd1 chainOdd1_head chainOdd1_last = prodSwap := by
  have hc := chainEvalBetween_cons_mid spineOmega (twoStepSpineCoatomTop 1)
    (by rw [twoStepSpineCoatomTop_head]; exact InfiniteSpineCoatom.spine_covBy_spine_succ 0)
    chainOdd1_head (twoStepSpineCoatomTop_head 1) chainOdd1_last
  have hcongr : chainEvalBetween spineOmega chainOdd1 chainOdd1_head chainOdd1_last =
      chainEvalBetween spineOmega ((twoStepSpineCoatomTop 1).cons (.spine 0) _)
        chainOdd1_head chainOdd1_last :=
    chainEvalBetween_congr_chain spineOmega (by unfold chainOdd1; rfl) _ _ _ _
  rw [hcongr, hc, pequivCast_const,
    spineOmega_eq_refl_of_ne_top _ (by rw [twoStepSpineCoatomTop_head]; intro h; cases h),
    PEquiv.refl_trans, chainEvalBetween_twoStepSpineCoatomTop 1]
  simp

/-- Counterexample refuting the un-repaired `\label{lem:chain-indep-meet}`: every minimal axiom
other than `(PS1⁻)` holds for `spineOmega` on `InfiniteSpineCoatom` with `Bool × Bool` blocks,
yet `chainEven0` and `chainOdd1` share endpoints `(spine 0, top)` with unequal evaluations. -/
theorem counterexample_lem_chain_indep_meet :
    (∀ _ : InfiniteSpineCoatom, IsFmc (Bool × Bool)) ∧
      SatisfiesPS3Minus spineOmega ∧
      SatisfiesPS6MinusMeet spineOmega ∧
      SatisfiesPS7MinusMeet spineOmega ∧
      SatisfiesPS8MinusJoin spineOmega ∧
      chainEvalBetween spineOmega chainEven0 chainEven0_head chainEven0_last ≠
        chainEvalBetween spineOmega chainOdd1 chainOdd1_head chainOdd1_last := by
  refine ⟨fun _ ↦ isFmc_boolProdBool, satisfiesPS3Minus_spineOmega,
    satisfiesPS6MinusMeet_spineOmega, satisfiesPS7MinusMeet_spineOmega,
    satisfiesPS8MinusJoin_spineOmega, ?_⟩
  rw [chainEvalBetween_chainEven0, chainEvalBetween_chainOdd1]
  exact prodSwap_ne_refl.symm

/-- Counterexample refuting the un-repaired `\label{lem:chain-indep-join}`: via `omegaDual` on
`InfiniteSpineCoatomᵒᵈ`, every minimal axiom other than `(PS1⁻)` (including `(PS6⁻∨)`) holds, yet
`chainEven0.dual` and `chainOdd1.dual` share endpoints `(toDual top, toDual (spine 0))` with
unequal evaluations. -/
theorem counterexample_lem_chain_indep_join :
    (∀ _ : InfiniteSpineCoatomᵒᵈ, IsFmc (Bool × Bool)ᵒᵈ) ∧
      SatisfiesPS3Minus (omegaDual spineOmega) ∧
      SatisfiesPS6MinusJoin (omegaDual spineOmega) ∧
      SatisfiesPS7MinusMeet (omegaDual spineOmega) ∧
      SatisfiesPS8MinusJoin (omegaDual spineOmega) ∧
      chainEvalBetween (omegaDual spineOmega) chainEven0.dual
          ((SatChain.head_dual chainEven0).trans (congrArg OrderDual.toDual chainEven0_last))
          ((SatChain.last_dual chainEven0).trans (congrArg OrderDual.toDual chainEven0_head)) ≠
        chainEvalBetween (omegaDual spineOmega) chainOdd1.dual
          ((SatChain.head_dual chainOdd1).trans (congrArg OrderDual.toDual chainOdd1_last))
          ((SatChain.last_dual chainOdd1).trans (congrArg OrderDual.toDual chainOdd1_head)) := by
  refine ⟨fun _ ↦ isFmc_boolProdBool.dual, satisfiesPS3Minus_spineOmega.dual,
    satisfiesPS6MinusMeet_spineOmega.dual, satisfiesPS8MinusJoin_spineOmega.dual,
    satisfiesPS7MinusMeet_spineOmega.dual, ?_⟩
  have he0 := chainEvalBetween_dual spineOmega chainEven0 chainEven0_head chainEven0_last
  have ho1 := chainEvalBetween_dual spineOmega chainOdd1 chainOdd1_head chainOdd1_last
  change chainEvalBetween (omegaDual spineOmega) chainEven0.dual _ _ = _ at he0
  change chainEvalBetween (omegaDual spineOmega) chainOdd1.dual _ _ = _ at ho1
  rw [he0, ho1]
  exact fun h ↦ counterexample_lem_chain_indep_meet.2.2.2.2.2 (pequivDual_injective h)

/-- Counterexample refuting well-definedness in `\label{def:phi-from-omega}`: without local
finiteness, `spineOmega` satisfies `(PS3⁻)`, `(PS6⁻)`, `(PS7⁻∧)`, and `(PS8⁻∨)`, yet no single
partial bijection equals `chainEvalBetween spineOmega s ha hb` for all saturated chains from
`spine 0` to `top`. -/
theorem counterexample_def_phi_from_omega_nonunique :
    (∀ _ : InfiniteSpineCoatom, IsFmc (Bool × Bool)) ∧
      SatisfiesPS3Minus spineOmega ∧
      SatisfiesPS6Minus spineOmega ∧
      SatisfiesPS7MinusMeet spineOmega ∧
      SatisfiesPS8MinusJoin spineOmega ∧
      ¬ ∃ f : Bool × Bool ≃. Bool × Bool,
        ∀ (s : SatChain InfiniteSpineCoatom)
          (ha : s.head = .spine 0) (hb : s.last = .top),
          chainEvalBetween spineOmega s ha hb = f := by
  refine ⟨fun _ ↦ isFmc_boolProdBool, satisfiesPS3Minus_spineOmega,
    satisfiesPS6Minus_spineOmega, satisfiesPS7MinusMeet_spineOmega,
    satisfiesPS8MinusJoin_spineOmega, fun ⟨f, hf⟩ ↦ ?_⟩
  exact counterexample_lem_chain_indep_meet.2.2.2.2.2
    ((hf chainEven0 chainEven0_head chainEven0_last).trans
      (hf chainOdd1 chainOdd1_head chainOdd1_last).symm)

/-- Constant identity cover-map family on `WithTop ℕ` with `Bool × Bool` blocks. -/
def withTopOmega ⦃x y : WithTop ℕ⦄ (_ : x ⋖ y) : Bool × Bool ≃. Bool × Bool :=
  PEquiv.refl (Bool × Bool)

private theorem withTopOmega_apply {x y : WithTop ℕ} (h : x ⋖ y) :
    withTopOmega h = PEquiv.refl (Bool × Bool) := by rfl

private theorem not_covBy_both_linear {S : Type*} [LinearOrder S] {x y : S}
    (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y) : False := by
  rcases le_total x y with hxy | hyx
  · rw [inf_eq_left.mpr hxy] at hx; exact hx.lt.ne rfl
  · rw [inf_eq_right.mpr hyx] at hy; exact hy.lt.ne rfl

private theorem not_covBy_join_linear {S : Type*} [LinearOrder S] {x y : S}
    (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y) : False := by
  rcases le_total x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy] at hy; exact hy.lt.ne rfl
  · rw [sup_eq_left.mpr hyx] at hx; exact hx.lt.ne rfl

private theorem satChain_withTop_last_ne_top (s : SatChain (WithTop ℕ))
    (hs : s.head ≠ ⊤) : s.last ≠ ⊤ := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simpa using hs
  | snoc s x hx ih =>
    rw [RelSeries.head_snoc] at hs; rw [RelSeries.last_snoc]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ih hs)
    rintro rfl; rw [← hn] at hx
    exact hx.2 (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) (WithTop.coe_lt_top (n + 1))

/-- Counterexample refuting existence in `\label{def:phi-from-omega}`: on `WithTop ℕ` with
constant `Bool × Bool` blocks and `withTopOmega`, `(PS2⁻)`, `(PS3⁻)`, `(PS6⁻∧)`, `(PS6⁻∨)`,
`(PS7⁻∧)`, and `(PS8⁻∨)` all hold and `(0 : ℕ) ≤ ⊤`, yet no saturated chain connects `↑(0 : ℕ)`
to `⊤`. -/
theorem counterexample_def_phi_from_omega_nonexistent :
    (∀ _ : WithTop ℕ, IsFmc (Bool × Bool)) ∧
      SatisfiesPS3Minus withTopOmega ∧
      SatisfiesPS6MinusMeet withTopOmega ∧
      SatisfiesPS6MinusJoin withTopOmega ∧
      SatisfiesPS7MinusMeet withTopOmega ∧
      SatisfiesPS8MinusJoin withTopOmega ∧
      ((0 : ℕ) : WithTop ℕ) ≤ ⊤ ∧
      ¬ ∃ s : SatChain (WithTop ℕ), s.head = ((0 : ℕ) : WithTop ℕ) ∧ s.last = ⊤ := by
  rw [satisfiesPS3Minus_iff, satisfiesPS6MinusMeet_iff, satisfiesPS6MinusJoin_iff,
    satisfiesPS7MinusMeet_iff, satisfiesPS8MinusJoin_iff]
  exact ⟨fun _ ↦ isFmc_boolProdBool,
    fun _ _ h ↦ (withTopOmega_apply h) ▸ IsPartialLatticeIso.refl (Bool × Bool),
    fun _ _ hx hy ↦ False.elim (not_covBy_both_linear hx hy),
    fun _ _ hx hy ↦ False.elim (not_covBy_join_linear hx hy),
    fun _ _ hx hy ↦ False.elim (not_covBy_both_linear hx hy),
    fun _ _ hx hy ↦ False.elim (not_covBy_join_linear hx hy),
    le_top, fun ⟨s, hhd, hlt⟩ ↦ satChain_withTop_last_ne_top s (by simp [hhd]) hlt⟩

private theorem head_lt_last_of_pos {S : Type*} [PartialOrder S] (s : SatChain S)
    (hpos : 0 < s.length) : s.head < s.last := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simp at hpos
  | snoc s y hy ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc]
    rcases Nat.eq_zero_or_pos s.length with h0 | hspos
    · have hsing := eq_singleton_of_head_eq_last s
        (congrArg s (show (0 : Fin (s.length + 1)) = Fin.last s.length by ext; simp [h0]))
      have heq : s.head = s.last := by
        calc s.head = (RelSeries.singleton _ s.head).head := by rw [← hsing]
          _ = (RelSeries.singleton _ s.head).last := by simp
          _ = s.last := by rw [← hsing]
      exact heq ▸ hy.lt
    · exact (ih hspos).trans hy.lt

private theorem chainEval_spineOmega_eq_refl_of_last_ne_top (s : SatChain InfiniteSpineCoatom)
    (hne : s.last ≠ .top) : chainEval spineOmega s = PEquiv.refl (Bool × Bool) := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc s x hx ih =>
    rw [RelSeries.last_snoc] at hne
    have hsl : s.last ≠ .top := fun h ↦ hne (top_unique (by rw [h] at hx; exact hx.le))
    have hsnoc := chainEval_snoc spineOmega s hx
    rwa [ih hsl, spineOmega_eq_refl_of_ne_top hx hne, PEquiv.refl_trans,
      chainEvalBetween_const_eq_chainEval] at hsnoc

private theorem spineOmega_of_eq_coatom {x y : InfiniteSpineCoatom} (h : x ⋖ y)
    {n : ℕ} (hx : x = .coatom n) :
    spineOmega h = if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool) := by
  subst hx
  rcases (InfiniteSpineCoatom.covBy_iff _ y).mp h with
    ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨m, h1, rfl⟩ <;> cases h1
  exact spineOmega_coatom_top h

private theorem chainEvalBetween_spineOmega_coatom_top (s : SatChain InfiniteSpineCoatom)
    (n : ℕ) (ha : s.head = .coatom n) (hb : s.last = .top) :
    chainEvalBetween spineOmega s ha hb =
      if n % 2 = 1 then prodSwap else PEquiv.refl (Bool × Bool) := by
  induction s using RelSeries.inductionOn' with
  | singleton x =>
    rw [RelSeries.head_singleton] at ha; rw [RelSeries.last_singleton] at hb
    exact absurd (ha.symm.trans hb) (by simp)
  | snoc s y hy _ =>
    have ha₀ : s.head = .coatom n := (RelSeries.head_snoc s y hy).symm.trans ha
    have hy₀ : y = .top := (RelSeries.last_snoc s y hy).symm.trans hb
    subst hy₀
    rcases Nat.eq_zero_or_pos s.length with hlen0 | hlenpos
    · have hsing := eq_singleton_of_head_eq_last s
        (congrArg s (show (0 : Fin (s.length + 1)) = Fin.last s.length by ext; simp [hlen0]))
      have hsl : s.last = .coatom n := by
        calc s.last = (RelSeries.singleton _ s.head).last := by rw [← hsing]
          _ = s.head := by simp
          _ = .coatom n := ha₀
      rw [chainEvalBetween_snoc_mid spineOmega s hy ha hsl hb,
        chainEvalBetween_eq_refl_of_eq spineOmega s ha₀ hsl, PEquiv.refl_trans,
        pequivCast_const]
      exact spineOmega_of_eq_coatom hy hsl
    · have hlt : s.head < s.last := head_lt_last_of_pos s hlenpos
      rw [ha₀] at hlt
      have htop : s.last = .top := by
        cases hlast : s.last with
        | spine k =>
          rw [hlast] at hlt; exact absurd hlt.le (InfiniteSpineCoatom.not_coatom_le_spine _ _)
        | coatom k =>
          rw [hlast] at hlt; exact absurd hlt (InfiniteSpineCoatom.not_coatom_lt_coatom _ _)
        | top => rfl
      rw [htop] at hy; exact absurd hy.lt (lt_irrefl _)

/-- Counterexample refuting `\label{lem:phi-concat}` without local finiteness: for any choice of
`φ` formed by evaluating `spineOmega` along some saturated chain per comparable pair `x ≤ y`,
there exist `x ≤ y ≤ z` in `InfiniteSpineCoatom` where
`φ (hxy.trans hyz) ≠ (φ hxy).trans (φ hyz)`. -/
theorem counterexample_lem_phi_concat
    (φ : ∀ ⦃x y : InfiniteSpineCoatom⦄, x ≤ y → (Bool × Bool ≃. Bool × Bool))
    (hφ : ∀ ⦃x y : InfiniteSpineCoatom⦄ (h : x ≤ y),
      ∃ (s : SatChain InfiniteSpineCoatom) (ha : s.head = x) (hb : s.last = y),
        φ h = chainEvalBetween spineOmega s ha hb) :
    ∃ (x y z : InfiniteSpineCoatom) (hxy : x ≤ y) (hyz : y ≤ z),
      φ (hxy.trans hyz) ≠ (φ hxy).trans (φ hyz) := by
  have h0c0 : InfiniteSpineCoatom.spine 0 ≤ .coatom 0 := by simp
  have hc0t : InfiniteSpineCoatom.coatom 0 ≤ .top := le_top
  have h0c1 : InfiniteSpineCoatom.spine 0 ≤ .coatom 1 := by simp
  have hc1t : InfiniteSpineCoatom.coatom 1 ≤ .top := le_top
  obtain ⟨s00, _, hb00, hφ00⟩ := hφ h0c0
  obtain ⟨sc0, hac0, hbc0, hφc0⟩ := hφ hc0t
  obtain ⟨s01, _, hb01, hφ01⟩ := hφ h0c1
  obtain ⟨sc1, hac1, hbc1, hφc1⟩ := hφ hc1t
  have hv00 : φ h0c0 = PEquiv.refl (Bool × Bool) := by
    rw [hφ00, chainEvalBetween_const_eq_chainEval,
      chainEval_spineOmega_eq_refl_of_last_ne_top s00 (by simp [hb00])]
  have hv01 : φ h0c1 = PEquiv.refl (Bool × Bool) := by
    rw [hφ01, chainEvalBetween_const_eq_chainEval,
      chainEval_spineOmega_eq_refl_of_last_ne_top s01 (by simp [hb01])]
  have hvc0 : φ hc0t = PEquiv.refl (Bool × Bool) := by
    rw [hφc0, chainEvalBetween_spineOmega_coatom_top sc0 0 hac0 hbc0]; simp
  have hvc1 : φ hc1t = prodSwap := by
    rw [hφc1, chainEvalBetween_spineOmega_coatom_top sc1 1 hac1 hbc1]; simp
  by_cases h0t : φ (h0c0.trans hc0t) = PEquiv.refl (Bool × Bool)
  · refine ⟨.spine 0, .coatom 1, .top, h0c1, hc1t, ?_⟩
    rw [hv01, hvc1, PEquiv.refl_trans]
    have heq : φ (h0c1.trans hc1t) = φ (h0c0.trans hc0t) := rfl
    rw [heq, h0t]; exact prodSwap_ne_refl.symm
  · refine ⟨.spine 0, .coatom 0, .top, h0c0, hc0t, ?_⟩
    rw [hv00, hvc0, PEquiv.refl_trans]; exact h0t

end Papers.arxiv_2504_05507
