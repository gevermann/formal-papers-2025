module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Algebraic Structure, Presentation, and Core Subgroups of $V_{8n}$

This module constructs the non-abelian group $V_{8n}$ of order $8n$ (`arXiv:2505.03952v1`) under
standard Lean axioms as an explicit semidirect product `(ZMod (2 * n) × ZMod 2) ⋊ ZMod 2` (in
multiplicative form), proves its isomorphism with the group presentation
`⟨a, b | a^(2n) = 1, b^4 = 1, b * a = a⁻¹ * b⁻¹, b⁻¹ * a = a⁻¹ * b⟩`, and develops its normal form,
multiplication and inversion formulas, element orders, involution classification, cyclic and
maximal abelian subgroups, and center.

## Main declarations

* `Papers.arxiv_2505_03952.V8nGroup`: the group $V_{8n}$ constructed via `SemidirectProduct`.
* `Papers.arxiv_2505_03952.v8nA`, `Papers.arxiv_2505_03952.v8nB`: canonical generators $a, b$.
* `Papers.arxiv_2505_03952.v8nElem`, `Papers.arxiv_2505_03952.v8nNormalFormEquiv`: normal form
  $(i, j) \in \mathbb{Z}/2n\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \mapsto a^i b^j$.
* `Papers.arxiv_2505_03952.v8nPresentedMulEquiv`: group isomorphism from the presented group on
  relators `v8nRelators n` to `V8nGroup n`.
* `Papers.arxiv_2505_03952.v8nOrderTwoSet`, `Papers.arxiv_2505_03952.natCard_v8nOrderTwoSet`:
  classification and count ($2n + 3$) of elements of order $2$ in $V_{8n}$ for odd $n$.
* `Papers.arxiv_2505_03952.v8nSubgroupA`, `Papers.arxiv_2505_03952.v8nSubgroupB`,
  `Papers.arxiv_2505_03952.v8nSubgroupBSq`, `Papers.arxiv_2505_03952.v8nAbelianMaxSubgroup`,
  `Papers.arxiv_2505_03952.center_v8nGroup_eq`: canonical cyclic subgroups, index-two abelian
  subgroup $\langle a, b^2\rangle$, and center $Z(V_{8n}) = \langle b^2\rangle$.

## Source correspondence

* Section 3 (`main.tex`, lines 363–385): presentation of $V_{8n}$, element orders, order-$2$
  elements, and center for odd $n$.
* Section 4 Appendix (`main.tex`, lines 470–495): normal-form commutation identities in $V_{8n}$.
-/

public section

namespace Papers.arxiv_2505_03952

/-! ### Parity maps and `ZMod` arithmetic bridges -/

/-- The canonical parity homomorphism `ZMod (2 * n) →+* ZMod 2` reducing modulo `2`. -/
def v8nParity (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

/-- The canonical parity homomorphism `ZMod 4 →+* ZMod 2` reducing modulo `2`. -/
def v8nMod4Parity : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

@[simp, grind =]
theorem v8nParity_zero (n : ℕ) : v8nParity n 0 = 0 :=
  map_zero _

@[simp, grind =]
theorem v8nParity_one (n : ℕ) : v8nParity n 1 = 1 :=
  map_one _

@[simp, grind =]
theorem v8nParity_add (n : ℕ) (i₁ i₂ : ZMod (2 * n)) :
    v8nParity n (i₁ + i₂) = v8nParity n i₁ + v8nParity n i₂ :=
  map_add _ i₁ i₂

@[simp, grind =]
theorem v8nParity_sub (n : ℕ) (i₁ i₂ : ZMod (2 * n)) :
    v8nParity n (i₁ - i₂) = v8nParity n i₁ + v8nParity n i₂ := by
  rw [map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

@[simp, grind =]
theorem v8nParity_neg (n : ℕ) (i : ZMod (2 * n)) :
    v8nParity n (-i) = v8nParity n i := by
  rw [map_neg, ZMod.neg_eq_self_mod_two]

@[grind =]
theorem v8nParity_natCast (n k : ℕ) : v8nParity n k = (k : ZMod 2) := by
  simp [v8nParity]

@[grind =]
theorem v8nParity_intCast (n : ℕ) (k : ℤ) : v8nParity n k = (k : ZMod 2) := by
  simp [v8nParity]

theorem v8nParity_eq_val_cast (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    v8nParity n i = (i.val : ZMod 2) := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val i]
  exact v8nParity_natCast n i.val

@[simp]
theorem v8nParity_eq_zero_iff (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    v8nParity n i = 0 ↔ Even i.val := by
  rw [v8nParity_eq_val_cast, ZMod.natCast_eq_zero_iff_even]

@[simp]
theorem v8nParity_eq_one_iff (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    v8nParity n i = 1 ↔ Odd i.val := by
  rw [v8nParity_eq_val_cast, ZMod.natCast_eq_one_iff_odd]

theorem v8nParity_natCast_of_odd {n : ℕ} (hn : Odd n) : v8nParity n n = 1 := by
  rw [v8nParity_natCast, ZMod.natCast_eq_one_iff_odd]
  exact hn

@[simp, grind =]
theorem v8nMod4Parity_zero : v8nMod4Parity 0 = 0 := map_zero _

@[simp, grind =]
theorem v8nMod4Parity_one : v8nMod4Parity 1 = 1 := map_one _

@[simp, grind =]
theorem v8nMod4Parity_two : v8nMod4Parity 2 = 0 := by decide

@[simp, grind =]
theorem v8nMod4Parity_three : v8nMod4Parity 3 = 1 := by decide

@[simp, grind =]
theorem v8nMod4Parity_add (j₁ j₂ : ZMod 4) :
    v8nMod4Parity (j₁ + j₂) = v8nMod4Parity j₁ + v8nMod4Parity j₂ :=
  map_add _ j₁ j₂

@[simp, grind =]
theorem v8nMod4Parity_neg (j : ZMod 4) :
    v8nMod4Parity (-j) = v8nMod4Parity j := by
  rw [map_neg, ZMod.neg_eq_self_mod_two]

@[grind =]
theorem v8nMod4Parity_natCast (k : ℕ) : v8nMod4Parity k = (k : ZMod 2) := by
  simp [v8nMod4Parity]

@[grind =]
theorem v8nMod4Parity_intCast (k : ℤ) : v8nMod4Parity k = (k : ZMod 2) := by
  simp [v8nMod4Parity]

private theorem mod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem mod2_cases (q : ZMod 2) : q = 0 ∨ q = 1 := by
  rcases q with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

theorem v8nMod4Parity_eq_zero_iff (j : ZMod 4) :
    v8nMod4Parity j = 0 ↔ j = 0 ∨ j = 2 := by
  rcases mod4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two, v8nMod4Parity_three] <;>
    decide

theorem v8nMod4Parity_eq_one_iff (j : ZMod 4) :
    v8nMod4Parity j = 1 ↔ j = 1 ∨ j = 3 := by
  rcases mod4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two, v8nMod4Parity_three] <;>
    decide

/-- Sign action of `ZMod 2` on an additive group: `0` acts trivially and `1` negates. -/
def v8nSign {A : Type*} [AddGroup A] (q : ZMod 2) (x : A) : A :=
  if q = 0 then x else -x

@[simp, grind =]
theorem v8nSign_zero {A : Type*} [AddGroup A] (x : A) :
    v8nSign 0 x = x := by simp [v8nSign]

@[simp, grind =]
theorem v8nSign_one {A : Type*} [AddGroup A] (x : A) :
    v8nSign 1 x = -x := by simp [v8nSign]

@[simp, grind =]
theorem v8nSign_zero_right {A : Type*} [AddGroup A] (q : ZMod 2) :
    v8nSign q (0 : A) = 0 := by
  rcases mod2_cases q with rfl | rfl <;> simp

theorem v8nSign_add_right {A : Type*} [AddCommGroup A] (q : ZMod 2) (x y : A) :
    v8nSign q (x + y) = v8nSign q x + v8nSign q y := by
  rcases mod2_cases q with rfl | rfl <;> simp [neg_add_rev, add_comm]

theorem v8nSign_neg_right {A : Type*} [AddGroup A] (q : ZMod 2) (x : A) :
    v8nSign q (-x) = -v8nSign q x := by
  rcases mod2_cases q with rfl | rfl <;> simp

@[simp]
theorem v8nSign_v8nSign {A : Type*} [AddGroup A] (q₁ q₂ : ZMod 2) (x : A) :
    v8nSign q₁ (v8nSign q₂ x) = v8nSign (q₁ + q₂) x := by
  rcases mod2_cases q₁ with rfl | rfl <;> rcases mod2_cases q₂ with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

/-- Embedding `ZMod 2 → ZMod 4` sending `0 ↦ 0` and `1 ↦ 2`. -/
def v8nHalfTurn (q : ZMod 2) : ZMod 4 :=
  if q = 0 then 0 else 2

@[simp, grind =]
theorem v8nHalfTurn_zero : v8nHalfTurn 0 = 0 := by simp [v8nHalfTurn]

@[simp, grind =]
theorem v8nHalfTurn_one : v8nHalfTurn 1 = 2 := by simp [v8nHalfTurn]

@[simp]
theorem v8nHalfTurn_add (q₁ q₂ : ZMod 2) :
    v8nHalfTurn (q₁ + q₂) = v8nHalfTurn q₁ + v8nHalfTurn q₂ := by
  rcases mod2_cases q₁ with rfl | rfl <;> rcases mod2_cases q₂ with rfl | rfl
  · simp
  · simp
  · simp
  · simp only [CharTwo.add_self_eq_zero, v8nHalfTurn_zero, v8nHalfTurn_one]
    decide

@[simp]
theorem v8nMod4Parity_v8nHalfTurn (q : ZMod 2) :
    v8nMod4Parity (v8nHalfTurn q) = 0 := by
  rcases mod2_cases q with rfl | rfl <;> simp

/-! ### Semidirect product construction of `V8nGroup` -/

/-- Abelian base `ZMod (2 * n) × ZMod 2` written multiplicatively for `V8nGroup n`. -/
abbrev V8nBase (n : ℕ) : Type :=
  Multiplicative (ZMod (2 * n) × ZMod 2)

/-- Quotient factor `ZMod 2` written multiplicatively for `V8nGroup n`. -/
abbrev V8nQuot : Type :=
  Multiplicative (ZMod 2)

/-- The order-2 additive automorphism `(u, v) ↦ (-u, v + v8nParity n u)` on
`ZMod (2 * n) × ZMod 2`. -/
def v8nTwistAddEquiv (n : ℕ) : AddAut (ZMod (2 * n) × ZMod 2) where
  toFun p := (-p.1, p.2 + v8nParity n p.1)
  invFun p := (-p.1, p.2 + v8nParity n p.1)
  left_inv p := by
    ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  right_inv p := by
    ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  map_add' p₁ p₂ := by
    ext
    · simp [add_comm]
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring

@[simp]
theorem v8nTwistAddEquiv_apply (n : ℕ) (p : ZMod (2 * n) × ZMod 2) :
    v8nTwistAddEquiv n p = (-p.1, p.2 + v8nParity n p.1) := by
  rfl

theorem v8nTwistAddEquiv_trans_self (n : ℕ) :
    (v8nTwistAddEquiv n).trans (v8nTwistAddEquiv n) = AddEquiv.refl _ := by
  ext p <;> simp [add_assoc, CharTwo.add_self_eq_zero]

/-- Multiplicative automorphism of `V8nBase n` corresponding to `v8nTwistAddEquiv n`. -/
def v8nTwistMulAut (n : ℕ) : MulAut (V8nBase n) :=
  (MulAutMultiplicative (ZMod (2 * n) × ZMod 2)).symm (Multiplicative.ofAdd (v8nTwistAddEquiv n))

@[simp]
theorem v8nTwistMulAut_ofAdd (n : ℕ) (u : ZMod (2 * n)) (v : ZMod 2) :
    v8nTwistMulAut n (Multiplicative.ofAdd (u, v)) =
      Multiplicative.ofAdd (-u, v + v8nParity n u) := by
  rfl

theorem v8nTwistMulAut_sq (n : ℕ) : v8nTwistMulAut n * v8nTwistMulAut n = 1 := by
  apply MulEquiv.ext
  intro x
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rw [hx]
  rcases Multiplicative.toAdd x with ⟨u, v⟩
  rw [MulAut.mul_apply, v8nTwistMulAut_ofAdd, v8nTwistMulAut_ofAdd]
  apply Multiplicative.toAdd.injective
  simp [add_assoc, CharTwo.add_self_eq_zero]

/-- Action homomorphism `Multiplicative (ZMod 2) →* MulAut (V8nBase n)` defining `V8nGroup n`. -/
def v8nAction (n : ℕ) : V8nQuot →* MulAut (V8nBase n) where
  toFun q := if Multiplicative.toAdd q = 0 then 1 else v8nTwistMulAut n
  map_one' := rfl
  map_mul' q₁ q₂ := by
    have h1 : q₁ = Multiplicative.ofAdd (Multiplicative.toAdd q₁) := rfl
    have h2 : q₂ = Multiplicative.ofAdd (Multiplicative.toAdd q₂) := rfl
    rw [h1, h2, ← ofAdd_add]
    rcases mod2_cases (Multiplicative.toAdd q₁) with hq₁ | hq₁ <;>
      rcases mod2_cases (Multiplicative.toAdd q₂) with hq₂ | hq₂
    all_goals
      simp [hq₁, hq₂, CharTwo.add_self_eq_zero, v8nTwistMulAut_sq]

theorem v8nAction_ofAdd_zero (n : ℕ) :
    v8nAction n (Multiplicative.ofAdd 0) = 1 := by
  simp [v8nAction]

@[simp]
theorem v8nAction_ofAdd_one (n : ℕ) :
    v8nAction n (Multiplicative.ofAdd 1) = v8nTwistMulAut n := by
  simp [v8nAction]

theorem v8nAction_ofAdd_apply (n : ℕ) (q : ZMod 2) (u : ZMod (2 * n)) (v : ZMod 2) :
    v8nAction n (Multiplicative.ofAdd q) (Multiplicative.ofAdd (u, v)) =
      Multiplicative.ofAdd (v8nSign q u, v + q * v8nParity n u) := by
  rcases mod2_cases q with rfl | rfl <;> simp

/-- The group $V_{8n}$ of order $8n$, realized as the semidirect product
`Multiplicative (ZMod (2 * n) × ZMod 2) ⋊[v8nAction n] Multiplicative (ZMod 2)`. -/
abbrev V8nGroup (n : ℕ) : Type :=
  V8nBase n ⋊[v8nAction n] V8nQuot

/-- Canonical generator $a \in V_{8n}$ of order $2n$. -/
def v8nA (n : ℕ) : V8nGroup n :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))

/-- Canonical generator $b \in V_{8n}$ of order $4$. -/
def v8nB (n : ℕ) : V8nGroup n :=
  SemidirectProduct.inl (Multiplicative.ofAdd (-1, 0)) *
    SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem v8nA_def (n : ℕ) :
    v8nA n = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by
  rfl

theorem v8nB_def (n : ℕ) :
    v8nB n = SemidirectProduct.inl (Multiplicative.ofAdd (-1, 0)) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  rfl

theorem v8nA_mul_v8nB (n : ℕ) :
    v8nA n * v8nB n = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp [v8nA, v8nB, ← ofAdd_add]
  · apply Multiplicative.toAdd.injective
    simp [v8nA, v8nB]

/-! ### Normal form `v8nElem` and bijective coordinate equivalence -/

/-- Half-quotient of `j : ZMod 4` in `ZMod 2`: sends `0, 1 ↦ 0` and `2, 3 ↦ 1` so that
`j` corresponds to `(v8nMod4Half j, v8nMod4Parity j)` under the $b$-power law. -/
private def v8nMod4Half (j : ZMod 4) : ZMod 2 :=
  (j.val / 2 : ℕ)

@[simp] private theorem v8nMod4Half_zero : v8nMod4Half 0 = 0 := by decide
@[simp] private theorem v8nMod4Half_one : v8nMod4Half 1 = 0 := by decide
@[simp] private theorem v8nMod4Half_two : v8nMod4Half 2 = 1 := by decide
@[simp] private theorem v8nMod4Half_three : v8nMod4Half 3 = 1 := by decide

/-- Normal-form element $a^i b^j \in V_{8n}$ indexed by `i : ZMod (2 * n)` and `j : ZMod 4`.
Explicitly, `b^0 = 1`, `b^1 = ((-1, 0), 1)`, `b^2 = ((0, 1), 0)`, and `b^3 = ((-1, 1), 1)`. -/
def v8nElem (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) : V8nGroup n :=
  ⟨Multiplicative.ofAdd
      (i - (v8nMod4Parity j).val, v8nMod4Half j),
    Multiplicative.ofAdd (v8nMod4Parity j)⟩

/-- Inverse coordinate map extracting `(i, j) : ZMod (2 * n) × ZMod 4` from `g : V8nGroup n`. -/
private def v8nCoords (n : ℕ) (g : V8nGroup n) : ZMod (2 * n) × ZMod 4 :=
  let uv := Multiplicative.toAdd g.left
  let q := Multiplicative.toAdd g.right
  (uv.1 + q.val, 2 * (uv.2.val : ZMod 4) + (q.val : ZMod 4))

/-- Equivalence `(i, j) ↦ v8nElem n i j` identifying `ZMod (2 * n) × ZMod 4` with `V8nGroup n`. -/
def v8nNormalFormEquiv (n : ℕ) : ZMod (2 * n) × ZMod 4 ≃ V8nGroup n where
  toFun p := v8nElem n p.1 p.2
  invFun := v8nCoords n
  left_inv := by
    rintro ⟨i, j⟩
    rcases mod4_cases j with rfl | rfl | rfl | rfl
    all_goals
      refine Prod.ext ?_ ?_
      · simp [v8nCoords, v8nElem]
      · simp only [v8nCoords, v8nElem, toAdd_ofAdd, v8nMod4Half_zero, v8nMod4Half_one,
          v8nMod4Half_two, v8nMod4Half_three, v8nMod4Parity_zero, v8nMod4Parity_one,
          v8nMod4Parity_two, v8nMod4Parity_three]
        decide
  right_inv g := by
    rcases g with ⟨l, r⟩
    have hl : l = Multiplicative.ofAdd (Multiplicative.toAdd l) := rfl
    have hr : r = Multiplicative.ofAdd (Multiplicative.toAdd r) := rfl
    rw [hl, hr]
    rcases Multiplicative.toAdd l with ⟨u, v⟩
    rcases mod2_cases v with rfl | rfl <;>
      rcases mod2_cases (Multiplicative.toAdd r) with hq | hq
    all_goals
      rw [hq]
      refine SemidirectProduct.ext ?_ ?_
      · apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ ?_
        · dsimp only [v8nCoords, v8nElem]
          simp only [toAdd_ofAdd, ZMod.val_zero, ZMod.val_one,
            Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero, zero_add,
            show (2 + 1 : ZMod 4) = 3 by decide, v8nMod4Parity_zero,
            v8nMod4Parity_one, v8nMod4Parity_two, v8nMod4Parity_three]
          ring
        · simp only [v8nCoords, v8nElem, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one,
            Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero, zero_add]
          decide
      · apply Multiplicative.toAdd.injective
        simp only [v8nCoords, v8nElem, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one,
          Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero, zero_add]
        decide

instance instFintypeV8nGroup (n : ℕ) [NeZero n] : Fintype (V8nGroup n) := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  exact Fintype.ofEquiv (ZMod (2 * n) × ZMod 4) (v8nNormalFormEquiv n)

@[simp, grind =]
theorem v8nNormalFormEquiv_apply (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nNormalFormEquiv n (i, j) = v8nElem n i j := by
  simp [v8nNormalFormEquiv]

@[simp]
theorem v8nElem_inj {n : ℕ} {i₁ i₂ : ZMod (2 * n)} {j₁ j₂ : ZMod 4} :
    v8nElem n i₁ j₁ = v8nElem n i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  have h := (v8nNormalFormEquiv n).injective.eq_iff (a := (i₁, j₁)) (b := (i₂, j₂))
  simpa [Prod.mk.injEq] using h

theorem v8nGroup_cases {n : ℕ} {P : V8nGroup n → Prop}
    (h : ∀ (i : ZMod (2 * n)) (j : ZMod 4), P (v8nElem n i j)) (g : V8nGroup n) : P g := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (v8nNormalFormEquiv n).surjective g
  exact h i j

@[simp, grind =]
theorem v8nElem_zero_zero (n : ℕ) : v8nElem n 0 0 = 1 := by
  refine SemidirectProduct.ext ?_ rfl
  apply Multiplicative.toAdd.injective
  simp [v8nElem]

theorem v8nA_eq_v8nElem (n : ℕ) : v8nA n = v8nElem n 1 0 := by
  refine SemidirectProduct.ext ?_ rfl
  apply Multiplicative.toAdd.injective
  simp [v8nA, v8nElem]

theorem v8nB_eq_v8nElem (n : ℕ) : v8nB n = v8nElem n 0 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_
    · change (-1 : ZMod (2 * n)) + 0 = 0 - (1 : ℕ)
      simp
    · simp [v8nB, v8nElem]
  · apply Multiplicative.toAdd.injective
    simp [v8nB, v8nElem]

@[simp, grind =]
theorem v8nElem_mul (n : ℕ) (i₁ i₂ : ZMod (2 * n)) (j₁ j₂ : ZMod 4) :
    v8nElem n i₁ j₁ * v8nElem n i₂ j₂ =
      v8nElem n (i₁ + v8nSign (v8nMod4Parity j₁) i₂)
        (j₁ + j₂ + v8nHalfTurn (v8nMod4Parity j₁ * v8nParity n i₂)) := by
  rcases mod2_cases (v8nParity n i₂) with hi₂ | hi₂ <;>
    rcases mod4_cases j₁ with rfl | rfl | rfl | rfl <;>
    rcases mod4_cases j₂ with rfl | rfl | rfl | rfl
  all_goals
    refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp only [v8nElem, SemidirectProduct.mul_left, v8nAction_ofAdd_apply, ← ofAdd_add,
        toAdd_ofAdd, v8nParity_sub, v8nParity_natCast, hi₂]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add]
        simp only [map_add, v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two,
          v8nMod4Parity_three, v8nHalfTurn_zero, v8nHalfTurn_one,
          v8nSign_zero, v8nSign_one, mul_zero, mul_one, add_zero, zero_add,
          CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]
        ring
      · rw [Prod.snd_add]
        dsimp only [v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two,
          v8nMod4Parity_three, v8nMod4Half_zero, v8nMod4Half_one, v8nMod4Half_two,
          v8nMod4Half_three, v8nHalfTurn_zero, v8nHalfTurn_one]
        decide
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (v8nElem n i₁ _).right +
          Multiplicative.toAdd (v8nElem n i₂ _).right =
        Multiplicative.toAdd (v8nElem n _ _).right
      dsimp only [v8nElem]
      rw [toAdd_ofAdd, hi₂, toAdd_ofAdd]
      decide

@[simp, grind =]
theorem v8nElem_inv (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    (v8nElem n i j)⁻¹ =
      v8nElem n (-v8nSign (v8nMod4Parity j) i)
        (-j + v8nHalfTurn (v8nMod4Parity j * v8nParity n i)) := by
  rw [inv_eq_iff_mul_eq_one, v8nElem_mul]
  rcases mod2_cases (v8nParity n i) with hi | hi <;>
    rcases mod4_cases j with rfl | rfl | rfl | rfl
  all_goals
    rw [← v8nElem_zero_zero n, v8nElem_inj]
    constructor
    · simp
    · simp only [v8nParity_neg, v8nSign_zero, v8nSign_one, v8nMod4Parity_zero,
        v8nMod4Parity_one, v8nMod4Parity_two, v8nMod4Parity_three, hi]
      decide

@[simp]
theorem v8nElem_sq (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ^ 2 =
      v8nElem n (i + v8nSign (v8nMod4Parity j) i)
        (j + j + v8nHalfTurn (v8nMod4Parity j * v8nParity n i)) := by
  rw [sq, v8nElem_mul]

/-! ### Generator relations, powers, and cardinality -/

@[simp]
theorem v8nA_pow (n : ℕ) (k : ℕ) : v8nA n ^ k = v8nElem n k 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, v8nA_eq_v8nElem, v8nElem_mul]
    simp [Nat.cast_add]

@[simp]
theorem v8nA_zpow (n : ℕ) (k : ℤ) : v8nA n ^ k = v8nElem n k 0 := by
  cases k with
  | ofNat k => simp [v8nA_pow]
  | negSucc k =>
    rw [zpow_negSucc, v8nA_pow, v8nElem_inv]
    simp [Int.negSucc_eq]

@[simp]
theorem v8nB_pow (n : ℕ) (k : ℕ) : v8nB n ^ k = v8nElem n 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, v8nB_eq_v8nElem, v8nElem_mul]
    simp [Nat.cast_add]

@[simp]
theorem v8nB_zpow (n : ℕ) (k : ℤ) : v8nB n ^ k = v8nElem n 0 k := by
  cases k with
  | ofNat k => simp [v8nB_pow]
  | negSucc k =>
    rw [zpow_negSucc, v8nB_pow, v8nElem_inv]
    simp [Int.negSucc_eq]

theorem v8nB_sq_eq_inl (n : ℕ) :
    v8nB n ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  rw [v8nB_pow]
  refine SemidirectProduct.ext ?_ rfl
  apply Multiplicative.toAdd.injective
  simp [v8nElem]

theorem v8nA_pow_two_mul (n : ℕ) : v8nA n ^ (2 * n) = 1 := by
  rw [v8nA_pow, ZMod.natCast_self, v8nElem_zero_zero]

theorem v8nB_pow_four (n : ℕ) : v8nB n ^ 4 = 1 := by
  rw [v8nB_pow]
  have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  rw [h4, v8nElem_zero_zero]

theorem v8nB_mul_v8nA (n : ℕ) : v8nB n * v8nA n = (v8nA n)⁻¹ * (v8nB n)⁻¹ := by
  rw [v8nB_eq_v8nElem, v8nA_eq_v8nElem, v8nElem_inv, v8nElem_inv, v8nElem_mul, v8nElem_mul,
    v8nElem_inj]
  constructor
  · simp
  · simp only [v8nMod4Parity_one, v8nParity_one, mul_one, v8nHalfTurn_one, v8nMod4Parity_zero,
      v8nParity_zero, mul_zero, zero_mul, v8nHalfTurn_zero, add_zero, map_neg,
      ZMod.neg_eq_self_mod_two]
    decide

theorem v8nB_inv_mul_v8nA (n : ℕ) : (v8nB n)⁻¹ * v8nA n = (v8nA n)⁻¹ * v8nB n := by
  rw [v8nB_eq_v8nElem, v8nA_eq_v8nElem, v8nElem_inv, v8nElem_inv, v8nElem_mul, v8nElem_mul,
    v8nElem_inj]
  constructor
  · simp
  · simp only [v8nMod4Parity_one, v8nParity_zero, mul_zero, v8nHalfTurn_zero, add_zero, map_neg,
      ZMod.neg_eq_self_mod_two, v8nParity_one, mul_one, v8nHalfTurn_one, v8nMod4Parity_zero]
    decide

theorem v8nA_pow_mul_v8nB_pow (n : ℕ) (k m : ℕ) :
    v8nA n ^ k * v8nB n ^ m = v8nElem n k m := by
  rw [v8nA_pow, v8nB_pow, v8nElem_mul]
  simp

theorem v8nA_zpow_mul_v8nB_zpow (n : ℕ) (k m : ℤ) :
    v8nA n ^ k * v8nB n ^ m = v8nElem n k m := by
  rw [v8nA_zpow, v8nB_zpow, v8nElem_mul]
  simp

theorem v8nElem_eq_pow_mul_pow (n : ℕ) [NeZero n] (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j = v8nA n ^ i.val * v8nB n ^ j.val := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [v8nA_pow_mul_v8nB_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

@[simp]
theorem fintypeCard_v8nGroup (n : ℕ) [NeZero n] :
    Fintype.card (V8nGroup n) = 8 * n := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [← Fintype.card_congr (v8nNormalFormEquiv n), Fintype.card_prod, ZMod.card, ZMod.card]
  ring

theorem natCard_v8nGroup (n : ℕ) [NeZero n] :
    Nat.card (V8nGroup n) = 8 * n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_v8nGroup]

theorem not_isMulCommutative_v8nGroup {n : ℕ} (hn : Odd n) :
    ¬ IsMulCommutative (V8nGroup n) := by
  intro hcomm
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have hba : v8nA n * v8nB n = v8nB n * v8nA n := hcomm.is_comm.comm (v8nA n) (v8nB n)
  rw [v8nA_eq_v8nElem, v8nB_eq_v8nElem, v8nElem_mul, v8nElem_mul, v8nElem_inj] at hba
  have h4 := hba.2
  simp only [v8nMod4Parity_zero, zero_add, zero_mul, v8nHalfTurn_zero, add_zero, v8nMod4Parity_one,
    v8nParity_one, mul_one, v8nHalfTurn_one] at h4
  revert h4
  decide

/-! ### Group presentation isomorphism -/

/-- Relators `{a^(2n), b^4, b * a * b * a, b⁻¹ * a * b⁻¹ * a}` on `FreeGroup (Fin 2)` presenting
$V_{8n} = \langle a, b \mid a^{2n} = b^4 = 1,\, ba = a^{-1}b^{-1},\, b^{-1}a = a^{-1}b\rangle$. -/
def v8nRelators (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (2 * n),
   FreeGroup.of 1 ^ 4,
   FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0,
   (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0}

private lemma v8nLift_relators (n : ℕ) :
    ∀ r ∈ v8nRelators n, FreeGroup.lift (Fin.cases (v8nA n) (fun _ => v8nB n)) r = 1 := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, Fin.cases_zero, v8nA_pow_two_mul]
  · simp only [map_pow, FreeGroup.lift_apply_of]
    change v8nB n ^ 4 = 1
    exact v8nB_pow_four n
  · simp only [map_mul, FreeGroup.lift_apply_of]
    change v8nB n * v8nA n * v8nB n * v8nA n = 1
    rw [v8nB_mul_v8nA]
    group
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change (v8nB n)⁻¹ * v8nA n * (v8nB n)⁻¹ * v8nA n = 1
    rw [v8nB_inv_mul_v8nA]
    group

/-- Canonical group homomorphism `PresentedGroup (v8nRelators n) →* V8nGroup n`. -/
def v8nPresentedToGroup (n : ℕ) : PresentedGroup (v8nRelators n) →* V8nGroup n :=
  PresentedGroup.toGroup (v8nLift_relators n)

@[simp]
theorem v8nPresentedToGroup_of_zero (n : ℕ) :
    v8nPresentedToGroup n (PresentedGroup.of 0) = v8nA n :=
  PresentedGroup.toGroup.of (v8nLift_relators n)

@[simp]
theorem v8nPresentedToGroup_of_one (n : ℕ) :
    v8nPresentedToGroup n (PresentedGroup.of 1) = v8nB n :=
  PresentedGroup.toGroup.of (v8nLift_relators n)

section PresentationProof

private abbrev pA (n : ℕ) : PresentedGroup (v8nRelators n) := PresentedGroup.of 0
private abbrev pB (n : ℕ) : PresentedGroup (v8nRelators n) := PresentedGroup.of 1

private lemma pA_pow_two_mul (n : ℕ) : pA n ^ (2 * n) = 1 := by
  change (PresentedGroup.mk (v8nRelators n) (FreeGroup.of 0)) ^ (2 * n) = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl rfl)

private lemma pB_pow_four (n : ℕ) : pB n ^ 4 = 1 := by
  change (PresentedGroup.mk (v8nRelators n) (FreeGroup.of 1)) ^ 4 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (Or.inr (Or.inl rfl))

private lemma pB_mul_pA_rel (n : ℕ) : pB n * pA n = (pA n)⁻¹ * (pB n)⁻¹ := by
  have h : pB n * pA n * pB n * pA n = 1 := by
    simpa [PresentedGroup.of] using
      PresentedGroup.one_of_mem (rels := v8nRelators n) (Or.inr (Or.inr (Or.inl rfl)))
  calc
    pB n * pA n = (pB n * pA n * pB n * pA n) * (pA n)⁻¹ * (pB n)⁻¹ := by group
    _ = (pA n)⁻¹ * (pB n)⁻¹ := by rw [h, one_mul]

private lemma pB_inv_mul_pA_rel (n : ℕ) : (pB n)⁻¹ * pA n = (pA n)⁻¹ * pB n := by
  have h : (pB n)⁻¹ * pA n * (pB n)⁻¹ * pA n = 1 := by
    simpa [PresentedGroup.of] using
      PresentedGroup.one_of_mem (rels := v8nRelators n) (Or.inr (Or.inr (Or.inr rfl)))
  calc
    (pB n)⁻¹ * pA n = ((pB n)⁻¹ * pA n * (pB n)⁻¹ * pA n) * (pA n)⁻¹ * pB n := by group
    _ = (pA n)⁻¹ * pB n := by rw [h, one_mul]

private lemma pB_pow_three_eq_inv (n : ℕ) : pB n ^ 3 = (pB n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  simpa [pow_succ] using pB_pow_four n

private lemma pB_inv_sq_eq_sq (n : ℕ) : (pB n)⁻¹ ^ 2 = pB n ^ 2 := by
  calc
    (pB n)⁻¹ ^ 2 = (pB n)⁻¹ ^ 2 * pB n ^ 4 := by rw [pB_pow_four, mul_one]
    _ = pB n ^ 2 := by group

private lemma pB_sq_comm_pA (n : ℕ) : pB n ^ 2 * pA n = pA n * pB n ^ 2 := by
  have h1 : pB n ^ 2 * pA n = pB n * (pB n * pA n) := by rw [sq, mul_assoc]
  have h2 : pB n * ((pA n)⁻¹ * (pB n)⁻¹) = (pA n * (pB n)⁻¹)⁻¹ * (pB n)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_assoc]
  have h3 : (pB n * (pA n)⁻¹)⁻¹ * (pB n)⁻¹ = pA n * (pB n)⁻¹ ^ 2 := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← sq]
  have h4 : pA n * (pB n)⁻¹ = pB n * (pA n)⁻¹ := by
    calc
      pA n * (pB n)⁻¹ = pB n * ((pB n)⁻¹ * pA n) * (pB n)⁻¹ := by group
      _ = pB n * ((pA n)⁻¹ * pB n) * (pB n)⁻¹ := by rw [pB_inv_mul_pA_rel]
      _ = pB n * (pA n)⁻¹ := by group
  rw [h1, pB_mul_pA_rel, h2, h4, h3, pB_inv_sq_eq_sq]

private lemma pB_sq_comm_pA_inv (n : ℕ) : pB n ^ 2 * (pA n)⁻¹ = (pA n)⁻¹ * pB n ^ 2 := by
  calc
    pB n ^ 2 * (pA n)⁻¹ = (pA n)⁻¹ * (pA n * pB n ^ 2) * (pA n)⁻¹ := by group
    _ = (pA n)⁻¹ * (pB n ^ 2 * pA n) * (pA n)⁻¹ := by rw [← pB_sq_comm_pA]
    _ = (pA n)⁻¹ * pB n ^ 2 := by group

private lemma pB_mul_pA_inv (n : ℕ) : pB n * (pA n)⁻¹ = pA n * (pB n)⁻¹ := by
  calc
    pB n * (pA n)⁻¹ = pB n * ((pA n)⁻¹ * pB n) * (pB n)⁻¹ := by group
    _ = pB n * ((pB n)⁻¹ * pA n) * (pB n)⁻¹ := by rw [← pB_inv_mul_pA_rel]
    _ = pA n * (pB n)⁻¹ := by group

private lemma pB_pow_three_mul_pA (n : ℕ) : pB n ^ 3 * pA n = (pA n)⁻¹ * pB n := by
  rw [pB_pow_three_eq_inv, pB_inv_mul_pA_rel]

private lemma pB_pow_three_mul_pA_inv (n : ℕ) : pB n ^ 3 * (pA n)⁻¹ = pA n * pB n := by
  rw [pB_pow_three_eq_inv]
  calc
    (pB n)⁻¹ * (pA n)⁻¹ = (pB n)⁻¹ * ((pA n)⁻¹ * (pB n)⁻¹) * pB n := by group
    _ = (pB n)⁻¹ * (pB n * pA n) * pB n := by rw [← pB_mul_pA_rel]
    _ = pA n * pB n := by group

private lemma pA_zpow_mod (n : ℕ) [NeZero n] (k : ℤ) :
    pA n ^ k = pA n ^ (k : ZMod (2 * n)).val := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  set r := (k % (2 * n : ℕ)).toNat
  have hk : 0 ≤ k % (2 * n : ℕ) :=
    Int.emod_nonneg k (Nat.cast_ne_zero.mpr (NeZero.ne (2 * n)))
  have hr_eq : (r : ℤ) = k % (2 * n : ℕ) := Int.toNat_of_nonneg hk
  have hlt : r < 2 * n := by
    have := Int.emod_lt_of_pos k (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (2 * n))))
    omega
  have hcast : (k : ZMod (2 * n)) = (r : ZMod (2 * n)) := by
    have hdiv : k = (r : ℤ) + (2 * n : ℕ) * (k / (2 * n : ℕ)) := by
      rw [hr_eq, Int.emod_add_mul_ediv]
    conv_lhs => rw [hdiv]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
  have hval : (k : ZMod (2 * n)).val = r := by
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  conv_lhs => rw [← Int.emod_add_mul_ediv k (2 * n : ℕ), ← hr_eq]
  rw [hval, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pA_pow_two_mul, one_zpow, mul_one]

private lemma pB_zpow_mod (n : ℕ) (k : ℤ) :
    pB n ^ k = pB n ^ (k : ZMod 4).val := by
  set r := (k % (4 : ℕ)).toNat
  have hk : 0 ≤ k % (4 : ℕ) := Int.emod_nonneg k (by decide)
  have hr_eq : (r : ℤ) = k % (4 : ℕ) := Int.toNat_of_nonneg hk
  have hlt : r < 4 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < (4 : ℕ))
    omega
  have hcast : (k : ZMod 4) = (r : ZMod 4) := by
    have hdiv : k = (r : ℤ) + (4 : ℕ) * (k / (4 : ℕ)) := by
      rw [hr_eq, Int.emod_add_mul_ediv]
    conv_lhs => rw [hdiv]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [h4, zero_mul, add_zero]
  have hval : (k : ZMod 4).val = r := by
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  conv_lhs => rw [← Int.emod_add_mul_ediv k (4 : ℕ), ← hr_eq]
  rw [hval, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pB_pow_four, one_zpow, mul_one]

private lemma pB_pow_val_mul_pA (n : ℕ) [NeZero n] (j : ZMod 4) :
    ∃ i' : ZMod (2 * n), ∃ j' : ZMod 4,
      pB n ^ j.val * pA n = pA n ^ i'.val * pB n ^ j'.val := by
  have h2n : 1 < 2 * n := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  rcases mod4_cases j with rfl | rfl | rfl | rfl
  · refine ⟨1, 0, ?_⟩
    simp [ZMod.val_one'' h2n.ne']
  · refine ⟨-1, 3, ?_⟩
    change pB n ^ 1 * pA n = pA n ^ (-1 : ZMod (2 * n)).val * pB n ^ 3
    rw [pow_one, pB_mul_pA_rel, ← zpow_neg_one, pA_zpow_mod, ← pB_pow_three_eq_inv]
    simp
  · refine ⟨1, 2, ?_⟩
    change pB n ^ 2 * pA n = pA n ^ (1 : ZMod (2 * n)).val * pB n ^ 2
    rw [ZMod.val_one'' h2n.ne', pow_one, pB_sq_comm_pA]
  · refine ⟨-1, 1, ?_⟩
    change pB n ^ 3 * pA n = pA n ^ (-1 : ZMod (2 * n)).val * pB n ^ 1
    rw [pB_pow_three_mul_pA, ← zpow_neg_one, pA_zpow_mod, pow_one]
    simp

private lemma pB_pow_val_mul_pA_inv (n : ℕ) [NeZero n] (j : ZMod 4) :
    ∃ i' : ZMod (2 * n), ∃ j' : ZMod 4,
      pB n ^ j.val * (pA n)⁻¹ = pA n ^ i'.val * pB n ^ j'.val := by
  have h2n : 1 < 2 * n := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  rcases mod4_cases j with rfl | rfl | rfl | rfl
  · refine ⟨-1, 0, ?_⟩
    change pB n ^ 0 * (pA n)⁻¹ = pA n ^ (-1 : ZMod (2 * n)).val * pB n ^ 0
    rw [pow_zero, one_mul, mul_one, ← zpow_neg_one, pA_zpow_mod]
    simp
  · refine ⟨1, 3, ?_⟩
    change pB n ^ 1 * (pA n)⁻¹ = pA n ^ (1 : ZMod (2 * n)).val * pB n ^ 3
    rw [pow_one, pB_mul_pA_inv, ← pB_pow_three_eq_inv, ZMod.val_one'' h2n.ne', pow_one]
  · refine ⟨-1, 2, ?_⟩
    change pB n ^ 2 * (pA n)⁻¹ = pA n ^ (-1 : ZMod (2 * n)).val * pB n ^ 2
    rw [pB_sq_comm_pA_inv, ← zpow_neg_one, pA_zpow_mod]
    simp
  · refine ⟨1, 1, ?_⟩
    change pB n ^ 3 * (pA n)⁻¹ = pA n ^ (1 : ZMod (2 * n)).val * pB n ^ 1
    rw [pB_pow_three_mul_pA_inv, ZMod.val_one'' h2n.ne', pow_one, pow_one]

private lemma presented_word_normal_form (n : ℕ) [NeZero n] :
    ∀ x : PresentedGroup (v8nRelators n),
      ∃ (i : ZMod (2 * n)) (j : ZMod 4), x = pA n ^ i.val * pB n ^ j.val := by
  let S : Subgroup (PresentedGroup (v8nRelators n)) :=
    { carrier := {x | ∃ (i : ZMod (2 * n)) (j : ZMod 4), x = pA n ^ i.val * pB n ^ j.val}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
        have hpush : ∀ k : ℕ, ∃ (i : ZMod (2 * n)) (j : ZMod 4),
            pA n ^ i₁.val * pB n ^ j₁.val * pA n ^ k = pA n ^ i.val * pB n ^ j.val := by
          intro k
          induction k with
          | zero => exact ⟨i₁, j₁, by simp⟩
          | succ k ih =>
            obtain ⟨ik, jk, hk⟩ := ih
            rw [pow_succ, ← mul_assoc, hk, mul_assoc (pA n ^ ik.val)]
            obtain ⟨i', j', hj'⟩ := pB_pow_val_mul_pA n jk
            rw [hj', ← mul_assoc, ← pow_add]
            refine ⟨ik + i', j', ?_⟩
            have hmod := pA_zpow_mod n (ik.val + i'.val : ℕ)
            have hcast : (((ik.val + i'.val : ℕ) : ℤ) : ZMod (2 * n)) = ik + i' := by
              have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [zpow_natCast, hcast] at hmod
            rw [hmod]
        obtain ⟨i₃, j₃, h₃⟩ := hpush i₂.val
        refine ⟨i₃, j₃ + j₂, ?_⟩
        rw [← mul_assoc, h₃, mul_assoc, ← pow_add]
        have hmod := pB_zpow_mod n (j₃.val + j₂.val : ℕ)
        have hcast : (((j₃.val + j₂.val : ℕ) : ℤ) : ZMod 4) = j₃ + j₂ := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [zpow_natCast, hcast] at hmod
        rw [hmod]
      inv_mem' := by
        rintro x ⟨i, j, rfl⟩
        have hb : (pB n ^ j.val)⁻¹ = pB n ^ (-j).val := by
          rcases mod4_cases j with rfl | rfl | rfl | rfl
          · simp
          · change (pB n ^ 1)⁻¹ = pB n ^ 3
            rw [pow_one, pB_pow_three_eq_inv]
          · change (pB n ^ 2)⁻¹ = pB n ^ 2
            rw [← inv_pow, pB_inv_sq_eq_sq]
          · change (pB n ^ 3)⁻¹ = pB n ^ 1
            rw [pB_pow_three_eq_inv, inv_inv, pow_one]
        rw [mul_inv_rev, hb]
        have hpush : ∀ k : ℕ, ∃ (i' : ZMod (2 * n)) (j' : ZMod 4),
            pB n ^ (-j).val * (pA n ^ k)⁻¹ = pA n ^ i'.val * pB n ^ j'.val := by
          intro k
          induction k with
          | zero => exact ⟨0, -j, by simp⟩
          | succ k ih =>
            obtain ⟨ik, jk, hk⟩ := ih
            rw [pow_succ', mul_inv_rev, ← mul_assoc, hk, mul_assoc (pA n ^ ik.val)]
            obtain ⟨i', j', hj'⟩ := pB_pow_val_mul_pA_inv n jk
            rw [hj', ← mul_assoc, ← pow_add]
            refine ⟨ik + i', j', ?_⟩
            have hmod := pA_zpow_mod n (ik.val + i'.val : ℕ)
            have hcast : (((ik.val + i'.val : ℕ) : ℤ) : ZMod (2 * n)) = ik + i' := by
              have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [zpow_natCast, hcast] at hmod
            rw [hmod]
        exact hpush i.val }
  apply PresentedGroup.generated_by (v8nRelators n) S
  intro idx
  have hidx : idx = 0 ∨ idx = 1 := by
    rcases idx with ⟨val, hlt⟩
    interval_cases val
    · left; rfl
    · right; rfl
  rcases hidx with rfl | rfl
  · refine ⟨1, 0, ?_⟩
    have h2n : 1 < 2 * n := by
      have := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    simp [pA, ZMod.val_one'' h2n.ne']
  · refine ⟨0, 1, ?_⟩
    have hval1 : (1 : ZMod 4).val = 1 := rfl
    rw [ZMod.val_zero, hval1, pow_zero, pow_one, one_mul]

end PresentationProof

/-- Group isomorphism between the group presented by `v8nRelators n` and `V8nGroup n`. -/
noncomputable def v8nPresentedMulEquiv (n : ℕ) [NeZero n] :
    PresentedGroup (v8nRelators n) ≃* V8nGroup n :=
  MulEquiv.ofBijective (v8nPresentedToGroup n) <| by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      obtain ⟨i, j, rfl⟩ := presented_word_normal_form n x
      have himg : v8nPresentedToGroup n (PresentedGroup.of 0 ^ i.val *
          PresentedGroup.of 1 ^ j.val) = v8nElem n i j := by
        rw [map_mul, map_pow, map_pow, v8nPresentedToGroup_of_zero, v8nPresentedToGroup_of_one,
          ← v8nElem_eq_pow_mul_pow]
      rw [himg, ← v8nElem_zero_zero n, v8nElem_inj] at hx
      rcases hx with ⟨rfl, rfl⟩
      simp
    · intro y
      obtain ⟨⟨i, j⟩, rfl⟩ := (v8nNormalFormEquiv n).surjective y
      refine ⟨PresentedGroup.of 0 ^ i.val * PresentedGroup.of 1 ^ j.val, ?_⟩
      rw [map_mul, map_pow, map_pow, v8nPresentedToGroup_of_zero, v8nPresentedToGroup_of_one,
        ← v8nElem_eq_pow_mul_pow]
      rfl

@[simp]
theorem v8nPresentedMulEquiv_of_zero (n : ℕ) [NeZero n] :
    v8nPresentedMulEquiv n (PresentedGroup.of 0) = v8nA n :=
  v8nPresentedToGroup_of_zero n

@[simp]
theorem v8nPresentedMulEquiv_of_one (n : ℕ) [NeZero n] :
    v8nPresentedMulEquiv n (PresentedGroup.of 1) = v8nB n :=
  v8nPresentedToGroup_of_one n

/-! ### Element orders, involutions, cyclic subgroups, and center -/

theorem orderOf_v8nA (n : ℕ) [NeZero n] : orderOf (v8nA n) = 2 * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  refine orderOf_eq_iff h2n |>.mpr ⟨v8nA_pow_two_mul n, ?_⟩
  intro m hm_lt hm_pos hp
  rw [v8nA_pow, ← v8nElem_zero_zero n, v8nElem_inj] at hp
  have hm0 : (m : ZMod (2 * n)) = 0 := hp.1
  have hdvd : 2 * n ∣ m := (ZMod.natCast_eq_zero_iff m (2 * n)).mp hm0
  exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)

theorem orderOf_v8nB (n : ℕ) : orderOf (v8nB n) = 4 := by
  refine orderOf_eq_iff (by decide : 0 < 4) |>.mpr ⟨v8nB_pow_four n, ?_⟩
  intro m hm_lt hm_pos hp
  rw [v8nB_pow, ← v8nElem_zero_zero n, v8nElem_inj] at hp
  have hm0 : (m : ZMod 4) = 0 := hp.2
  interval_cases m <;> revert hm0 <;> decide

theorem orderOf_v8nElem_zero_two (n : ℕ) : orderOf (v8nElem n 0 2) = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [v8nElem_sq]
    simp only [v8nMod4Parity_two, v8nSign_zero_right, add_zero, zero_mul, v8nHalfTurn_zero]
    rw [← v8nElem_zero_zero n, v8nElem_inj]
    exact ⟨rfl, by decide⟩
  · rw [ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]
    rintro ⟨_, h⟩
    revert h
    decide

theorem orderOf_v8nElem_odd_b (n : ℕ) (i : ZMod (2 * n)) {j : ZMod 4}
    (hj : v8nMod4Parity j = 1) :
    orderOf (v8nElem n i j) =
      if v8nParity n i = 0 then 4 else 2 := by
  have hj_cases : j = 1 ∨ j = 3 := (v8nMod4Parity_eq_one_iff j).mp hj
  split_ifs with hi
  · refine orderOf_eq_iff (by decide : 0 < 4) |>.mpr ⟨?_, ?_⟩
    · have hsq : v8nElem n i j ^ 2 = v8nElem n 0 2 := by
        rw [v8nElem_sq, hj, hi, v8nSign_one, add_neg_cancel, mul_zero, v8nHalfTurn_zero, add_zero]
        rcases hj_cases with rfl | rfl <;> rw [v8nElem_inj] <;> exact ⟨rfl, by decide⟩
      have h4 : v8nElem n i j ^ 4 = (v8nElem n i j ^ 2) ^ 2 := by group
      rw [h4, hsq, v8nElem_sq]
      simp only [v8nMod4Parity_two, v8nSign_zero_right, add_zero, zero_mul, v8nHalfTurn_zero]
      rw [← v8nElem_zero_zero n, v8nElem_inj]
      exact ⟨rfl, by decide⟩
    · intro m hm_lt hm_pos hp
      interval_cases m
      · rw [pow_one, ← v8nElem_zero_zero n, v8nElem_inj] at hp
        rcases hj_cases with rfl | rfl <;> exact absurd hp.2 (by decide)
      · rw [v8nElem_sq, hj, hi, v8nSign_one, add_neg_cancel, mul_zero, v8nHalfTurn_zero,
          add_zero, ← v8nElem_zero_zero n, v8nElem_inj] at hp
        rcases hj_cases with rfl | rfl <;> exact absurd hp.2 (by decide)
      · have h3 : v8nElem n i j ^ 3 = v8nElem n i j ^ 2 * v8nElem n i j := by group
        rw [h3, v8nElem_sq, hj, hi, v8nSign_one, add_neg_cancel, mul_zero, v8nHalfTurn_zero,
          add_zero, v8nElem_mul] at hp
        rcases hj_cases with rfl | rfl
        · have hp2 : ((1 + 1 : ZMod 4) + 1 +
              v8nHalfTurn (v8nMod4Parity (1 + 1) * v8nParity n i)) = 0 := by
            rw [← v8nElem_zero_zero n, v8nElem_inj] at hp
            exact hp.2
          rw [hi, mul_zero, v8nHalfTurn_zero, add_zero] at hp2
          exact absurd hp2 (by decide)
        · have hp2 : ((3 + 3 : ZMod 4) + 3 +
              v8nHalfTurn (v8nMod4Parity (3 + 3) * v8nParity n i)) = 0 := by
            rw [← v8nElem_zero_zero n, v8nElem_inj] at hp
            exact hp.2
          rw [hi, mul_zero, v8nHalfTurn_zero, add_zero] at hp2
          exact absurd hp2 (by decide)
  · have hi1 : v8nParity n i = 1 := by
      rcases mod2_cases (v8nParity n i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    refine orderOf_eq_prime ?_ ?_
    · rw [v8nElem_sq, hj, hi1, v8nSign_one, add_neg_cancel, mul_one, v8nHalfTurn_one,
        ← v8nElem_zero_zero n, v8nElem_inj]
      rcases hj_cases with rfl | rfl <;> exact ⟨rfl, by decide⟩
    · rw [ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]
      rintro ⟨_, h⟩
      rcases hj_cases with rfl | rfl <;> exact absurd h (by decide)

private lemma zmod_add_self_eq_zero_iff (n : ℕ) [NeZero n] (x : ZMod (2 * n)) :
    x + x = 0 ↔ x = 0 ∨ x = n := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro hxx
    have hdvd : 2 * n ∣ x.val + x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hxx
    have hlt : x.val < 2 * n := x.val_lt
    rcases hdvd with ⟨q, hq⟩
    have hq_lt : q < 2 := by
      by_contra hge
      have hge2 : 2 ≤ q := Nat.le_of_not_lt hge
      have hprod : 2 * n * 2 ≤ 2 * n * q := Nat.mul_le_mul_left (2 * n) hge2
      omega
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      have hx0 : x.val = 0 := by omega
      exact ZMod.val_injective (2 * n) (by simpa [ZMod.val_zero] using hx0)
    · right
      have hxn : x.val = n := by omega
      rw [← ZMod.natCast_zmod_val x, hxn]
  · rintro (rfl | rfl)
    · simp
    · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem v8nElem_sq_eq_one_iff {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ^ 2 = 1 ↔
      (j = 0 ∧ (i = 0 ∨ i = n)) ∨
      (j = 2 ∧ (i = 0 ∨ i = n)) ∨
      ((j = 1 ∨ j = 3) ∧ v8nParity n i = 1) := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  rw [v8nElem_sq, ← v8nElem_zero_zero n, v8nElem_inj]
  rcases mod4_cases j with rfl | rfl | rfl | rfl
  · simp only [v8nMod4Parity_zero, v8nSign_zero, zero_mul, v8nHalfTurn_zero, add_zero, and_true,
      zmod_add_self_eq_zero_iff, true_and, show (0 : ZMod 4) ≠ 1 by decide,
      show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 3 by decide, false_and, or_false]
  · rcases mod2_cases (v8nParity n i) with hi | hi
    · simp only [v8nMod4Parity_one, v8nSign_one, add_neg_cancel, one_mul, hi, v8nHalfTurn_zero,
        add_zero, true_and, show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (0 : ZMod 2) ≠ 1 by decide, false_and, and_false, or_false]
      decide
    · simp only [v8nMod4Parity_one, v8nSign_one, add_neg_cancel, one_mul, hi, v8nHalfTurn_one,
        true_and, show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        false_and, false_or, true_or, and_true, iff_true]
      decide
  · simp only [v8nMod4Parity_two, v8nSign_zero, zero_mul, v8nHalfTurn_zero, add_zero,
      zmod_add_self_eq_zero_iff, show (2 + 2 : ZMod 4) = 0 by decide, and_true,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (2 : ZMod 4) ≠ 3 by decide, false_and, true_and, false_or, or_false]
  · rcases mod2_cases (v8nParity n i) with hi | hi
    · simp only [v8nMod4Parity_three, v8nSign_one, add_neg_cancel, one_mul, hi, v8nHalfTurn_zero,
        add_zero, true_and, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide,
        show (0 : ZMod 2) ≠ 1 by decide, false_and, and_false, or_false]
      decide
    · simp only [v8nMod4Parity_three, v8nSign_one, add_neg_cancel, one_mul, hi, v8nHalfTurn_one,
        true_and, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide,
        false_and, or_true, and_true, iff_true]
      decide

theorem v8nElem_ne_one_and_sq_eq_one_iff {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) (j : ZMod 4) :
    (v8nElem n i j ≠ 1 ∧ v8nElem n i j ^ 2 = 1) ↔
      (i = n ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = n ∧ j = 2) ∨
      ((j = 1 ∨ j = 3) ∧ v8nParity n i = 1) := by
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
    have hn_pos := hn.pos; omega
  rw [v8nElem_sq_eq_one_iff hn, ne_eq, ← v8nElem_zero_zero n, v8nElem_inj]
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  rcases mod4_cases j with rfl | rfl | rfl | rfl
  · by_cases hi0 : i = 0
    · subst hi0; simp only [h01, h02, h03, hn_ne.symm]; tauto
    · by_cases hin : i = n
      · subst hin; simp only [h01, h02, h03, hn_ne]; tauto
      · simp only [h01, h02, h03, hi0, hin]; tauto
  · simp only [h10, h12]; tauto
  · simp only [h20, h21, h23]; tauto
  · simp only [h30, h32]; tauto

/-- Set of elements of exact order `2` in `V8nGroup n`. -/
def v8nOrderTwoSet (n : ℕ) : Set (V8nGroup n) :=
  {g | orderOf g = 2}

theorem mem_v8nOrderTwoSet_iff_orderOf (n : ℕ) (g : V8nGroup n) :
    g ∈ v8nOrderTwoSet n ↔ orderOf g = 2 := by rfl

theorem mem_v8nOrderTwoSet_iff (n : ℕ) (g : V8nGroup n) :
    g ∈ v8nOrderTwoSet n ↔ g ≠ 1 ∧ g ^ 2 = 1 := by
  change orderOf g = 2 ↔ g ≠ 1 ∧ g ^ 2 = 1
  rw [orderOf_eq_prime_iff, and_comm]

theorem natCard_v8nOrderTwoSet {n : ℕ} (hn : Odd n) :
    Nat.card (v8nOrderTwoSet n) = 2 * n + 3 := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  classical
  let P : ZMod (2 * n) × ZMod 4 → Prop := fun p =>
    v8nElem n p.1 p.2 ≠ 1 ∧ v8nElem n p.1 p.2 ^ 2 = 1
  have hequiv : {p : ZMod (2 * n) × ZMod 4 // P p} ≃ v8nOrderTwoSet n :=
    { toFun := fun ⟨p, hp⟩ => ⟨v8nElem n p.1 p.2, (mem_v8nOrderTwoSet_iff n _).mpr hp⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨(v8nNormalFormEquiv n).symm g, by
          have hfg : v8nElem n ((v8nNormalFormEquiv n).symm g).1
              ((v8nNormalFormEquiv n).symm g).2 = g :=
            (v8nNormalFormEquiv n).apply_symm_apply g
          change v8nElem n _ _ ≠ 1 ∧ v8nElem n _ _ ^ 2 = 1
          rw [hfg]
          exact (mem_v8nOrderTwoSet_iff n g).mp hg⟩
      left_inv := fun ⟨⟨i, j⟩, _⟩ => Subtype.ext ((v8nNormalFormEquiv n).symm_apply_apply (i, j))
      right_inv := fun ⟨g, _⟩ => Subtype.ext ((v8nNormalFormEquiv n).apply_symm_apply g) }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S0 : Finset (ZMod (2 * n) × ZMod 4) := {((n : ZMod (2 * n)), (0 : ZMod 4))}
  let S2 : Finset (ZMod (2 * n) × ZMod 4) :=
    {((0 : ZMod (2 * n)), (2 : ZMod 4)), ((n : ZMod (2 * n)), (2 : ZMod 4))}
  let OddIdx : Finset (ZMod (2 * n)) := Finset.univ.filter (fun i => v8nParity n i = 1)
  let S1 : Finset (ZMod (2 * n) × ZMod 4) := OddIdx ×ˢ ({1} : Finset (ZMod 4))
  let S3 : Finset (ZMod (2 * n) × ZMod 4) := OddIdx ×ˢ ({3} : Finset (ZMod 4))
  have hfilter : Finset.univ.filter P = (S0 ∪ S2) ∪ (S1 ∪ S3) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P,
      v8nElem_ne_one_and_sq_eq_one_iff hn, S0, S2, S1, S3, OddIdx, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq]
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h02 : (0 : ZMod 4) ≠ 2 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    rcases mod4_cases j with rfl | rfl | rfl | rfl
    · simp only [h01, h02, h03]; tauto
    · simp only [h10, h12, h13]; tauto
    · simp only [h20, h21, h23]; tauto
    · simp only [h30, h31, h32]; tauto
  have hodd_card : OddIdx.card = n := by
    let f : Fin n → ZMod (2 * n) := fun k => ((2 * k.val + 1 : ℕ) : ZMod (2 * n))
    have hf_inj : Function.Injective f := fun a b hab => by
      have hlt_a : 2 * a.val + 1 < 2 * n := by omega
      have hlt_b : 2 * b.val + 1 < 2 * n := by omega
      have hval := congrArg ZMod.val hab
      change (((2 * a.val + 1 : ℕ) : ZMod (2 * n))).val =
        (((2 * b.val + 1 : ℕ) : ZMod (2 * n))).val at hval
      rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hval
      ext; omega
    have hodd_eq : OddIdx = Finset.univ.map ⟨f, hf_inj⟩ := by
      ext i
      simp only [OddIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, f, v8nParity_eq_one_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hk_lt : k < n := by have := i.val_lt; omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        dsimp only []; rw [← hk, ZMod.natCast_zmod_val]
      · rintro ⟨k, rfl⟩
        have hlt_k : 2 * k.val + 1 < 2 * n := by omega
        rw [ZMod.val_natCast_of_lt hlt_k]; exact ⟨k.val, rfl⟩
    rw [hodd_eq, Finset.card_map, Finset.card_fin]
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
    have hn_pos := hn.pos; omega
  have hS0_card : S0.card = 1 := Finset.card_singleton ((n : ZMod (2 * n)), (0 : ZMod 4))
  have hS2_card : S2.card = 2 := Finset.card_pair (by simp [hn_ne.symm])
  have hS1_card : S1.card = n := by simp [S1, hodd_card]
  have hS3_card : S3.card = n := by simp [S3, hodd_card]
  have hdisj02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp0 hp2
    simp only [S0, S2, Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq] at hp0 hp2
    rcases hp0 with ⟨_, rfl⟩
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp1 hp3
    simp only [S1, S3, Finset.mem_product, Finset.mem_singleton] at hp1 hp3
    rw [hp1.2] at hp3; exact absurd hp3.2 (by decide)
  have hdisj_all : Disjoint (S0 ∪ S2) (S1 ∪ S3) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp02 hp13
    simp only [S0, S2, S1, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_product, Prod.mk.injEq] at hp02 hp13
    rcases hp02 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hp13 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  rw [hfilter, Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj02,
    Finset.card_union_of_disjoint hdisj13, hS0_card, hS2_card, hS1_card, hS3_card]
  omega

/-- The cyclic subgroup $\langle a \rangle \le V_{8n}$ of order $2n$. -/
def v8nSubgroupA (n : ℕ) : Subgroup (V8nGroup n) := Subgroup.zpowers (v8nA n)

theorem v8nSubgroupA_def (n : ℕ) : v8nSubgroupA n = Subgroup.zpowers (v8nA n) := by rfl

instance instIsCyclicV8nSubgroupA (n : ℕ) : IsCyclic (v8nSubgroupA n) := by
  rw [v8nSubgroupA]; infer_instance

/-- The cyclic subgroup $\langle b \rangle \le V_{8n}$ of order $4$. -/
def v8nSubgroupB (n : ℕ) : Subgroup (V8nGroup n) := Subgroup.zpowers (v8nB n)

theorem v8nSubgroupB_def (n : ℕ) : v8nSubgroupB n = Subgroup.zpowers (v8nB n) := by rfl

/-- The central order-2 subgroup $\langle b^2 \rangle \le V_{8n}$. -/
def v8nSubgroupBSq (n : ℕ) : Subgroup (V8nGroup n) := Subgroup.zpowers (v8nB n ^ 2)

theorem v8nSubgroupBSq_def (n : ℕ) : v8nSubgroupBSq n = Subgroup.zpowers (v8nB n ^ 2) := by rfl

/-- The index-2 abelian subgroup $\langle a, b^2 \rangle \cong C_{2n} \times C_2$ of $V_{8n}$. -/
def v8nAbelianMaxSubgroup (n : ℕ) : Subgroup (V8nGroup n) :=
  (SemidirectProduct.inl : V8nBase n →* V8nGroup n).range

theorem mem_v8nSubgroupA_iff (n : ℕ) [NeZero n] (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nSubgroupA n ↔ j = 0 := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [v8nSubgroupA, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩; rw [v8nA_zpow, v8nElem_inj] at hk; exact hk.2.symm
  · rintro rfl; refine ⟨(i.val : ℤ), ?_⟩; rw [v8nA_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mem_v8nSubgroupB_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nSubgroupB n ↔ i = 0 := by
  rw [v8nSubgroupB, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩; rw [v8nB_zpow, v8nElem_inj] at hk; exact hk.1.symm
  · rintro rfl; refine ⟨(j.val : ℤ), ?_⟩; rw [v8nB_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mem_v8nSubgroupBSq_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nSubgroupBSq n ↔ i = 0 ∧ (j = 0 ∨ j = 2) := by
  rw [v8nSubgroupBSq, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpow : (v8nB n ^ 2) ^ k = v8nElem n 0 (2 * (k : ZMod 4)) := by
      rw [← zpow_natCast (v8nB n) 2, ← zpow_mul, v8nB_zpow]; simp
    rw [hpow, v8nElem_inj] at hk
    refine ⟨hk.1.symm, ?_⟩
    have h2x : ∀ x : ZMod 4, 2 * x = 0 ∨ 2 * x = 2 := fun x => by
      rcases mod4_cases x with rfl | rfl | rfl | rfl <;> decide
    simpa [← hk.2] using h2x (k : ZMod 4)
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩; rw [zpow_one, v8nB_pow]; rfl

theorem mem_v8nAbelianMaxSubgroup_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nAbelianMaxSubgroup n ↔ j = 0 ∨ j = 2 := by
  rw [v8nAbelianMaxSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hright := congrArg SemidirectProduct.right hx
    dsimp only [SemidirectProduct.inl, v8nElem] at hright
    have hj : v8nMod4Parity j = 0 := by simpa using congrArg Multiplicative.toAdd hright.symm
    exact (v8nMod4Parity_eq_zero_iff j).mp hj
  · rintro (rfl | rfl)
    · refine ⟨Multiplicative.ofAdd (i, 0), SemidirectProduct.ext ?_ rfl⟩
      apply Multiplicative.toAdd.injective; simp [v8nElem]
    · refine ⟨Multiplicative.ofAdd (i, 1), SemidirectProduct.ext ?_ rfl⟩
      apply Multiplicative.toAdd.injective; simp [v8nElem]

theorem v8nSubgroupA_inf_v8nSubgroupB (n : ℕ) [NeZero n] :
    v8nSubgroupA n ⊓ v8nSubgroupB n = ⊥ := by
  rw [eq_bot_iff]
  refine v8nGroup_cases (fun i j hg => ?_)
  rw [Subgroup.mem_inf, mem_v8nSubgroupA_iff, mem_v8nSubgroupB_iff] at hg
  rcases hg with ⟨rfl, rfl⟩; simp

theorem natCard_v8nSubgroupA (n : ℕ) [NeZero n] :
    Nat.card (v8nSubgroupA n) = 2 * n := by
  rw [v8nSubgroupA, Nat.card_zpowers, orderOf_v8nA]

theorem natCard_v8nSubgroupB (n : ℕ) : Nat.card (v8nSubgroupB n) = 4 := by
  rw [v8nSubgroupB, Nat.card_zpowers, orderOf_v8nB]

theorem natCard_v8nSubgroupBSq (n : ℕ) : Nat.card (v8nSubgroupBSq n) = 2 := by
  rw [v8nSubgroupBSq, Nat.card_zpowers, v8nB_pow]
  exact orderOf_v8nElem_zero_two n

theorem natCard_v8nAbelianMaxSubgroup (n : ℕ) [NeZero n] :
    Nat.card (v8nAbelianMaxSubgroup n) = 4 * n := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  let e : (ZMod (2 * n) × ZMod 2) ≃ v8nAbelianMaxSubgroup n :=
    Multiplicative.ofAdd.trans <|
      Equiv.ofInjective (SemidirectProduct.inl : V8nBase n →* V8nGroup n)
        SemidirectProduct.inl_injective
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
  ring

theorem v8nAbelianMaxSubgroup_eq_sup (n : ℕ) [NeZero n] :
    v8nAbelianMaxSubgroup n = v8nSubgroupA n ⊔ v8nSubgroupBSq n := by
  apply le_antisymm
  · refine v8nGroup_cases (fun i j hg => ?_)
    rw [mem_v8nAbelianMaxSubgroup_iff] at hg
    rcases hg with rfl | rfl
    · exact Subgroup.mem_sup_left ((mem_v8nSubgroupA_iff n i 0).mpr rfl)
    · have hdecomp : v8nElem n i 2 = v8nElem n i 0 * v8nElem n 0 2 := by rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (Subgroup.mem_sup_left ((mem_v8nSubgroupA_iff n i 0).mpr rfl))
        (Subgroup.mem_sup_right ((mem_v8nSubgroupBSq_iff n 0 2).mpr ⟨rfl, Or.inr rfl⟩))
  · rw [sup_le_iff]
    refine ⟨v8nGroup_cases (fun i j hg => ?_), v8nGroup_cases (fun i j hg => ?_)⟩
    · rw [mem_v8nSubgroupA_iff] at hg; rw [mem_v8nAbelianMaxSubgroup_iff]; exact Or.inl hg
    · rw [mem_v8nSubgroupBSq_iff] at hg; rw [mem_v8nAbelianMaxSubgroup_iff]; exact hg.2

instance instIsMulCommutativeV8nAbelianMaxSubgroup (n : ℕ) :
    IsMulCommutative (v8nAbelianMaxSubgroup n) := by
  refine ⟨⟨?_⟩⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  ext1
  have hxy : x * y = y * x := mul_comm x y
  change (SemidirectProduct.inl : V8nBase n →* V8nGroup n) x *
      (SemidirectProduct.inl : V8nBase n →* V8nGroup n) y =
    (SemidirectProduct.inl : V8nBase n →* V8nGroup n) y *
      (SemidirectProduct.inl : V8nBase n →* V8nGroup n) x
  rw [← map_mul, ← map_mul, hxy]

instance instNormalV8nAbelianMaxSubgroup (n : ℕ) :
    (v8nAbelianMaxSubgroup n).Normal := by
  rw [v8nAbelianMaxSubgroup, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

/-- The subgroup $\langle a^2 \rangle \le V_{8n}$ of even powers of $a$ (order $n$). -/
def v8nEvenASubgroup (n : ℕ) : Subgroup (V8nGroup n) := Subgroup.zpowers (v8nA n ^ 2)

theorem v8nEvenASubgroup_def (n : ℕ) : v8nEvenASubgroup n = Subgroup.zpowers (v8nA n ^ 2) := by
  rfl

theorem mem_v8nEvenASubgroup_iff (n : ℕ) [NeZero n] (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nEvenASubgroup n ↔ v8nParity n i = 0 ∧ j = 0 := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [v8nEvenASubgroup, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpow : (v8nA n ^ 2) ^ k = v8nElem n (2 * (k : ZMod (2 * n))) 0 := by
      rw [← zpow_natCast (v8nA n) 2, ← zpow_mul, v8nA_zpow]; simp
    rw [hpow, v8nElem_inj] at hk
    refine ⟨?_, hk.2.symm⟩
    have hp2 : v8nParity n ((2 : ℕ) : ZMod (2 * n)) = 0 := by rw [v8nParity_natCast]; decide
    rw [← hk.1, map_mul]
    change v8nParity n ((2 : ℕ) : ZMod (2 * n)) * v8nParity n (k : ZMod (2 * n)) = 0
    rw [hp2, zero_mul]
  · rintro ⟨hi, rfl⟩
    rw [v8nParity_eq_zero_iff] at hi
    rcases hi with ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    have hpow : (v8nA n ^ 2) ^ (m : ℤ) = v8nElem n ((2 * m : ℕ) : ZMod (2 * n)) 0 := by
      rw [← zpow_natCast (v8nA n) 2, ← zpow_mul, v8nA_zpow]; simp
    rw [hpow]
    have hm' : 2 * m = i.val := by omega
    rw [hm', ZMod.natCast_zmod_val]

instance instNormalV8nEvenASubgroup (n : ℕ) [NeZero n] :
    (v8nEvenASubgroup n).Normal := by
  constructor
  refine v8nGroup_cases (fun i j hx => v8nGroup_cases (fun u v => ?_))
  rw [mem_v8nEvenASubgroup_iff] at hx
  rcases hx with ⟨hi, rfl⟩
  rw [v8nElem_inv, v8nElem_mul, v8nElem_mul, mem_v8nEvenASubgroup_iff]
  refine ⟨?_, ?_⟩
  · rcases mod4_cases v with rfl | rfl | rfl | rfl <;> simp [hi]
  · rcases mod2_cases (v8nParity n u) with hu | hu <;>
      rcases mod4_cases v with rfl | rfl | rfl | rfl
    all_goals
      simp only [v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two, v8nMod4Parity_three,
        v8nSign_zero, v8nSign_one, v8nParity_neg, hi, hu, add_zero, zero_add,
        mul_zero, mul_one, v8nHalfTurn_zero, v8nHalfTurn_one]
      decide

theorem mem_center_v8nGroup_iff {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ Subgroup.center (V8nGroup n) ↔ i = 0 ∧ (j = 0 ∨ j = 2) := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc
    have hca := hc (v8nElem n 1 0)
    rw [v8nElem_mul, v8nElem_mul, v8nElem_inj] at hca
    have hj_even : j = 0 ∨ j = 2 := by
      have h2 := hca.2
      rcases mod4_cases j with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp only [v8nMod4Parity_zero, zero_add, zero_mul, v8nHalfTurn_zero, add_zero,
          v8nMod4Parity_one, v8nParity_one, mul_one, v8nHalfTurn_one] at h2
        exact absurd h2 (by decide)
      · exact Or.inr rfl
      · simp only [v8nMod4Parity_zero, zero_add, zero_mul, v8nHalfTurn_zero, add_zero,
          v8nMod4Parity_three, v8nParity_one, mul_one, v8nHalfTurn_one] at h2
        exact absurd h2 (by decide)
    have hcb := hc (v8nElem n 0 1)
    rw [v8nElem_mul, v8nElem_mul, v8nElem_inj] at hcb
    have hpar_j : v8nMod4Parity j = 0 := (v8nMod4Parity_eq_zero_iff j).mpr hj_even
    have hi_neg : -i = i := by
      have h1 := hcb.1
      simp only [hpar_j, v8nSign_zero_right, add_zero, zero_add, v8nMod4Parity_one,
        v8nSign_one] at h1
      exact h1
    have hpar_i : v8nParity n i = 0 := by
      have h2 := hcb.2
      simp only [hpar_j, zero_mul, v8nHalfTurn_zero, add_zero, v8nMod4Parity_one, one_mul] at h2
      rcases mod2_cases (v8nParity n i) with hi0 | hi1
      · exact hi0
      · rw [hi1, v8nHalfTurn_one] at h2
        rcases hj_even with rfl | rfl <;> exact absurd h2 (by decide)
    have hi0 : i = 0 := by
      have hxx : i + i = 0 := by
        calc
          i + i = i + (-i) := by rw [hi_neg]
          _ = 0 := add_neg_cancel i
      rcases (zmod_add_self_eq_zero_iff n i).mp hxx with rfl | rfl
      · rfl
      · exfalso
        have hip := v8nParity_natCast_of_odd hn
        rw [hpar_i] at hip
        exact absurd hip (by decide)
    exact ⟨hi0, hj_even⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact v8nGroup_cases (fun u v => by simp)
    · refine v8nGroup_cases (fun u v => ?_)
      rw [v8nElem_mul, v8nElem_mul, v8nElem_inj]
      simp [add_comm]

theorem center_v8nGroup_eq {n : ℕ} (hn : Odd n) :
    Subgroup.center (V8nGroup n) = v8nSubgroupBSq n := by
  ext g
  exact v8nGroup_cases (P := fun x => x ∈ Subgroup.center (V8nGroup n) ↔ x ∈ v8nSubgroupBSq n)
    (fun i j => by rw [mem_center_v8nGroup_iff hn, mem_v8nSubgroupBSq_iff]) g

theorem natCard_center_v8nGroup {n : ℕ} (hn : Odd n) :
    Nat.card (Subgroup.center (V8nGroup n)) = 2 := by
  rw [center_v8nGroup_eq hn, natCard_v8nSubgroupBSq]

end Papers.arxiv_2505_03952
