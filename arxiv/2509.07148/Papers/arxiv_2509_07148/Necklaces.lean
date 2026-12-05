module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Necklaces and Neck Messes

This module formalizes Section 3 ("Necklaces and neck messes") of Yury A. Neretin,
*On algebras of conjugacy classes of symmetric groups with respect to Young subgroups*
(`arXiv:2509.07148v1`).

## Main declarations

- `Necklace`: a finite nonempty cyclic sequence of colored beads of length `lenPred + 1`.
- `Necklace.Iso` and `Necklace.Aut`: color- and rotation-preserving bijections between necklaces,
  together with the cyclic automorphism group `Necklace.Aut p`.
- `Necklace.autEmbedZpowers`, `Necklace.isCyclic_aut`, and `Necklace.card_aut_dvd_length`:
  injective embedding of `Necklace.Aut p` into `Subgroup.zpowers (finRotate p.length)`, proving
  that `Necklace.Aut p` is cyclic and its order divides the necklace length.
- `NeckMess`, `NeckMess.Iso`, and `NeckMess.Aut`: finite collections of necklaces, their
  isomorphisms, and their automorphism groups.
- `NeckMess.ofBlocks`, `NeckMess.autOfBlocksMulEquiv`, and `NeckMess.card_aut_ofBlocks`:
  decomposition of the automorphism group of a neck mess grouped into pairwise non-isomorphic
  necklace types as a direct product of canonical wreath products
  `TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l))`, along with the cardinality formula
  `∏ l, (α l)! * (#Aut(r l)) ^ (α l)`.
- `NeckMessClass` and `NeckMessClassWithMult`: isomorphism classes of neck messes and the
  subclass with prescribed total bead color multiplicities.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Section 3 ("Necklaces and neck messes"): `Necklace`, `Necklace.Iso`, `Necklace.Aut`,
  `Necklace.isCyclic_aut`, `Necklace.card_aut_dvd_length`, `NeckMess`, `NeckMess.Iso`,
  `NeckMess.Aut`, `NeckMess.autOfBlocksMulEquiv`, `NeckMess.card_aut_ofBlocks`, `NeckMessClass`
  (see `Papers.arxiv_2509_07148.Figure1` for the five necklaces and neck mess of Figure 1).
-/

@[expose] public section

namespace Papers.arxiv_2509_07148

open scoped Finset

/-! ### Necklaces and their cyclic automorphism groups -/

/-- A cyclic necklace of `lenPred + 1` colored beads, indexed modulo `lenPred + 1` with step
`finRotate (lenPred + 1)`. -/
@[ext]
structure Necklace (ι : Type*) where
  /-- One less than the number of beads, ensuring every necklace has length at least `1`. -/
  lenPred : ℕ
  /-- The color assigned to each bead around the cycle. -/
  bead : Fin (lenPred + 1) → ι

namespace Necklace

/-- The number of beads in a necklace, always at least `1`. -/
def length {ι : Type*} (p : Necklace ι) : ℕ :=
  p.lenPred + 1

lemma length_def {ι : Type*} (p : Necklace ι) : p.length = p.lenPred + 1 :=
  rfl

@[simp]
lemma length_pos {ι : Type*} (p : Necklace ι) : 0 < p.length :=
  Nat.succ_pos p.lenPred

instance instNeZeroLength {ι : Type*} (p : Necklace ι) : NeZero p.length :=
  ⟨p.length_pos.ne'⟩

/-- An isomorphism `p ≃ q` of necklaces: a bijection between bead indices preserving bead colors
and cyclic step `finRotate`. -/
structure Iso {ι : Type*} (p q : Necklace ι) where
  /-- Underlying bijection between bead index sets. -/
  toEquiv : Fin (p.lenPred + 1) ≃ Fin (q.lenPred + 1)
  /-- Preservation of bead colors. -/
  bead_apply : ∀ i : Fin (p.lenPred + 1), q.bead (toEquiv i) = p.bead i
  /-- Equivariance under one-step cyclic rotation. -/
  rotate_apply : ∀ i : Fin (p.lenPred + 1),
    toEquiv (finRotate (p.lenPred + 1) i) = finRotate (q.lenPred + 1) (toEquiv i)

namespace Iso

instance instEquivLike {ι : Type*} (p q : Necklace ι) :
    EquivLike (Iso p q) (Fin (p.lenPred + 1)) (Fin (q.lenPred + 1)) where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' φ ψ h₁ _ := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h₁

@[simp]
lemma coe_toEquiv {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    (φ.toEquiv : Fin (p.lenPred + 1) → Fin (q.lenPred + 1)) = φ :=
  rfl

@[ext]
theorem ext {ι : Type*} {p q : Necklace ι} {φ ψ : Iso p q} (h : ∀ i, φ i = ψ i) :
    φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem map_bead {ι : Type*} {p q : Necklace ι} (φ : Iso p q) (i : Fin (p.lenPred + 1)) :
    q.bead (φ i) = p.bead i :=
  φ.bead_apply i

@[grind =]
theorem map_finRotate {ι : Type*} {p q : Necklace ι} (φ : Iso p q)
    (i : Fin (p.lenPred + 1)) :
    φ (finRotate (p.lenPred + 1) i) = finRotate (q.lenPred + 1) (φ i) :=
  φ.rotate_apply i

/-- Identity isomorphism of a necklace. -/
def refl {ι : Type*} (p : Necklace ι) : Iso p p where
  toEquiv := Equiv.refl _
  bead_apply _ := rfl
  rotate_apply _ := rfl

@[simp]
lemma refl_apply {ι : Type*} (p : Necklace ι) (i : Fin (p.lenPred + 1)) :
    refl p i = i :=
  rfl

/-- Inverse of a necklace isomorphism. -/
def symm {ι : Type*} {p q : Necklace ι} (φ : Iso p q) : Iso q p where
  toEquiv := φ.toEquiv.symm
  bead_apply j := by
    have h := φ.bead_apply (φ.toEquiv.symm j)
    simpa using h.symm
  rotate_apply j := by
    apply φ.toEquiv.injective
    have h1 : φ.toEquiv (φ.toEquiv.symm (finRotate (q.lenPred + 1) j)) =
        finRotate (q.lenPred + 1) j :=
      φ.toEquiv.apply_symm_apply _
    have h2 : φ.toEquiv (finRotate (p.lenPred + 1) (φ.toEquiv.symm j)) =
        finRotate (q.lenPred + 1) j := by
      change φ (finRotate (p.lenPred + 1) (φ.toEquiv.symm j)) = finRotate (q.lenPred + 1) j
      rw [φ.map_finRotate]
      exact congrArg (finRotate (q.lenPred + 1)) (φ.toEquiv.apply_symm_apply j)
    exact h1.trans h2.symm

@[simp]
lemma symm_apply {ι : Type*} {p q : Necklace ι} (φ : Iso p q) (j : Fin (q.lenPred + 1)) :
    φ.symm j = φ.toEquiv.symm j :=
  rfl

lemma symm_self_apply {ι : Type*} {p q : Necklace ι} (φ : Iso p q)
    (i : Fin (p.lenPred + 1)) :
    φ.symm (φ i) = i :=
  φ.toEquiv.symm_apply_apply i

lemma self_symm_apply {ι : Type*} {p q : Necklace ι} (φ : Iso p q)
    (j : Fin (q.lenPred + 1)) :
    φ (φ.symm j) = j :=
  φ.toEquiv.apply_symm_apply j

@[simp]
lemma symm_symm {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    φ.symm.symm = φ :=
  ext fun _ => rfl

/-- Composition of necklace isomorphisms (`φ` followed by `ψ`). -/
def trans {ι : Type*} {p q r : Necklace ι} (φ : Iso p q) (ψ : Iso q r) : Iso p r where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  bead_apply i := by
    change r.bead (ψ (φ i)) = p.bead i
    rw [ψ.map_bead, φ.map_bead]
  rotate_apply i := by
    change ψ (φ (finRotate (p.lenPred + 1) i)) = finRotate (r.lenPred + 1) (ψ (φ i))
    rw [φ.map_finRotate, ψ.map_finRotate]

@[simp]
lemma trans_apply {ι : Type*} {p q r : Necklace ι} (φ : Iso p q) (ψ : Iso q r)
    (i : Fin (p.lenPred + 1)) :
    (φ.trans ψ) i = ψ (φ i) :=
  rfl

@[simp]
lemma refl_trans {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    (refl p).trans φ = φ :=
  ext fun _ => rfl

@[simp]
lemma trans_refl {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    φ.trans (refl q) = φ :=
  ext fun _ => rfl

@[simp]
lemma symm_trans_self {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    φ.symm.trans φ = refl q :=
  ext fun j => φ.self_symm_apply j

@[simp]
lemma self_trans_symm {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    φ.trans φ.symm = refl p :=
  ext fun i => φ.symm_self_apply i

lemma trans_assoc {ι : Type*} {p q r s : Necklace ι}
    (φ : Iso p q) (ψ : Iso q r) (χ : Iso r s) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) :=
  ext fun _ => rfl

/-- Transport a necklace isomorphism along equalities of source and target necklaces. -/
def congr {ι : Type*} {p₁ p₂ q₁ q₂ : Necklace ι} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (φ : Iso p₁ q₁) : Iso p₂ q₂ :=
  hp ▸ hq ▸ φ

@[simp]
lemma congr_rfl {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    φ.congr rfl rfl = φ :=
  rfl

lemma val_congr_apply {ι : Type*} {p₁ p₂ q₁ q₂ : Necklace ι} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (φ : Iso p₁ q₁) (i : Fin (p₂.lenPred + 1)) :
    ((φ.congr hp hq i : Fin (q₂.lenPred + 1)) : ℕ) =
      ((φ (Fin.cast (by rw [hp]) i) : Fin (q₁.lenPred + 1)) : ℕ) := by
  subst hp
  subst hq
  rfl

lemma congr_symm {ι : Type*} {p₁ p₂ q₁ q₂ : Necklace ι} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (φ : Iso p₁ q₁) :
    (φ.congr hp hq).symm = φ.symm.congr hq hp := by
  subst hp
  subst hq
  rfl

lemma congr_congr {ι : Type*} {p₁ p₂ p₃ q₁ q₂ q₃ : Necklace ι}
    (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
    (φ : Iso p₁ q₁) :
    (φ.congr hp₁ hq₁).congr hp₂ hq₂ = φ.congr (hp₁.trans hp₂) (hq₁.trans hq₂) := by
  subst hp₁
  subst hp₂
  subst hq₁
  subst hq₂
  rfl

instance instDecidableEq {ι : Type*} (p q : Necklace ι) : DecidableEq (Iso p q) :=
  fun φ ψ =>
    decidable_of_iff (φ.toEquiv = ψ.toEquiv)
      ⟨fun h => by cases φ; cases ψ; subst h; rfl, congrArg _⟩

noncomputable instance instFintype {ι : Type*} (p q : Necklace ι) : Fintype (Iso p q) :=
  Fintype.ofInjective Iso.toEquiv fun φ ψ h => by
    cases φ
    cases ψ
    subst h
    rfl

/-- Any necklace isomorphism forces the two necklaces to have identical `lenPred`. -/
theorem lenPred_eq {ι : Type*} {p q : Necklace ι} (φ : Iso p q) :
    p.lenPred = q.lenPred := by
  have h := Fintype.card_congr φ.toEquiv
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.succ.inj h

/-- A necklace isomorphism commutes with arbitrary iterates of `finRotate`. -/
theorem apply_iterate_finRotate {ι : Type*} {p q : Necklace ι} (φ : Iso p q)
    (k : ℕ) (i : Fin (p.lenPred + 1)) :
    φ ((finRotate (p.lenPred + 1))^[k] i) = (finRotate (q.lenPred + 1))^[k] (φ i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', φ.map_finRotate, ih]

/-- Every value `φ i` of a necklace isomorphism is determined by `φ 0` via `i.1` cyclic steps. -/
theorem apply_eq_finRotate_iterate {ι : Type*} {p q : Necklace ι} (φ : Iso p q)
    (i : Fin (p.lenPred + 1)) :
    φ i = (finRotate (q.lenPred + 1))^[i.1] (φ 0) := by
  have hi : (finRotate (p.lenPred + 1))^[i.1] 0 = i := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  conv_lhs => rw [← hi]
  exact φ.apply_iterate_finRotate i.1 0

/-- Two necklace isomorphisms `p ≃ q` agreeing at `0` are equal. -/
theorem ext_zero {ι : Type*} {p q : Necklace ι} {φ ψ : Iso p q} (h0 : φ 0 = ψ 0) :
    φ = ψ := by
  ext i
  rw [φ.apply_eq_finRotate_iterate, ψ.apply_eq_finRotate_iterate, h0]

end Iso

/-- The automorphism group `Aut(p)` of a necklace `p`. -/
abbrev Aut {ι : Type*} (p : Necklace ι) : Type _ :=
  Iso p p

namespace Aut

instance instGroup {ι : Type*} (p : Necklace ι) : Group (Aut p) where
  mul φ ψ := ψ.trans φ
  one := Iso.refl p
  inv φ := φ.symm
  mul_assoc φ ψ χ := Iso.trans_assoc χ ψ φ
  one_mul φ := Iso.trans_refl φ
  mul_one φ := Iso.refl_trans φ
  inv_mul_cancel φ := Iso.self_trans_symm φ

@[simp]
lemma one_apply {ι : Type*} (p : Necklace ι) (i : Fin (p.lenPred + 1)) :
    (1 : Aut p) i = i :=
  rfl

@[simp]
lemma mul_apply {ι : Type*} {p : Necklace ι} (φ ψ : Aut p) (i : Fin (p.lenPred + 1)) :
    (φ * ψ) i = φ (ψ i) :=
  rfl

@[simp]
lemma inv_apply {ι : Type*} {p : Necklace ι} (φ : Aut p) (i : Fin (p.lenPred + 1)) :
    φ⁻¹ i = φ.toEquiv.symm i :=
  rfl

@[simp]
lemma toEquiv_one {ι : Type*} (p : Necklace ι) :
    (1 : Aut p).toEquiv = 1 :=
  rfl

@[simp]
lemma toEquiv_mul {ι : Type*} {p : Necklace ι} (φ ψ : Aut p) :
    (φ * ψ).toEquiv = φ.toEquiv * ψ.toEquiv :=
  rfl

@[simp]
lemma toEquiv_inv {ι : Type*} {p : Necklace ι} (φ : Aut p) :
    φ⁻¹.toEquiv = φ.toEquiv⁻¹ :=
  rfl

private lemma perm_pow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    (σ ^ k) i = σ^[k] i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma finRotate_pow_length (n : ℕ) :
    finRotate (n + 1) ^ (n + 1) = 1 := by
  refine Equiv.ext fun i => ?_
  rw [perm_pow_apply, Equiv.Perm.one_apply]
  have hi : (finRotate (n + 1))^[i.1] 0 = i := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have hlast : (finRotate (n + 1))^[n] 0 = ⟨n, Nat.lt_succ_self n⟩ := by
    change (finRotate (n + 1))^[(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1] 0 =
      ⟨n, Nat.lt_succ_self n⟩
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have hlen : (finRotate (n + 1))^[n + 1] 0 = 0 := by
    rw [Function.iterate_succ_apply', hlast]
    exact finRotate_last'
  calc
    (finRotate (n + 1))^[n + 1] i
      = (finRotate (n + 1))^[n + 1] ((finRotate (n + 1))^[i.1] 0) := by rw [hi]
    _ = (finRotate (n + 1))^[n + 1 + i.1] 0 := by rw [← Function.iterate_add_apply]
    _ = (finRotate (n + 1))^[i.1 + (n + 1)] 0 := by rw [Nat.add_comm (n + 1) i.1]
    _ = (finRotate (n + 1))^[i.1] ((finRotate (n + 1))^[n + 1] 0) := by
      rw [Function.iterate_add_apply]
    _ = (finRotate (n + 1))^[i.1] 0 := by rw [hlen]
    _ = i := hi

/-- Every automorphism `φ` of `p` acts on bead indices as `(finRotate (p.lenPred + 1)) ^ (φ 0).1`.
-/
theorem toEquiv_eq_finRotate_pow {ι : Type*} {p : Necklace ι} (φ : Aut p) :
    φ.toEquiv = finRotate (p.lenPred + 1) ^ (φ 0).1 := by
  refine Equiv.ext fun i => ?_
  change φ i = (finRotate (p.lenPred + 1) ^ (φ 0).1) i
  rw [perm_pow_apply]
  have hi : (finRotate (p.lenPred + 1))^[i.1] 0 = i := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have h0 : (finRotate (p.lenPred + 1))^[(φ 0).1] 0 = φ 0 := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  calc
    φ i = (finRotate (p.lenPred + 1))^[i.1] (φ 0) := φ.apply_eq_finRotate_iterate i
    _ = (finRotate (p.lenPred + 1))^[i.1] ((finRotate (p.lenPred + 1))^[(φ 0).1] 0) := by rw [h0]
    _ = (finRotate (p.lenPred + 1))^[i.1 + (φ 0).1] 0 := by rw [← Function.iterate_add_apply]
    _ = (finRotate (p.lenPred + 1))^[(φ 0).1 + i.1] 0 := by rw [Nat.add_comm i.1 (φ 0).1]
    _ = (finRotate (p.lenPred + 1))^[(φ 0).1] ((finRotate (p.lenPred + 1))^[i.1] 0) := by
      rw [Function.iterate_add_apply]
    _ = (finRotate (p.lenPred + 1))^[(φ 0).1] i := by rw [hi]

end Aut

/-- Canonical injective group homomorphism embedding `Necklace.Aut p` into the cyclic subgroup
generated by `finRotate (p.lenPred + 1)`. -/
def autEmbedZpowers {ι : Type*} (p : Necklace ι) :
    Aut p →* Subgroup.zpowers (finRotate (p.lenPred + 1)) where
  toFun φ :=
    ⟨φ.toEquiv, ⟨((φ 0).1 : ℤ), by
      change finRotate (p.lenPred + 1) ^ ((φ 0).1 : ℤ) = φ.toEquiv
      rw [zpow_natCast, ← φ.toEquiv_eq_finRotate_pow]⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp]
lemma autEmbedZpowers_apply_coe {ι : Type*} (p : Necklace ι) (φ : Aut p) :
    ((autEmbedZpowers p φ : Subgroup.zpowers (finRotate (p.lenPred + 1))) :
      Equiv.Perm (Fin (p.lenPred + 1))) = φ.toEquiv :=
  rfl

/-- The embedding `Necklace.autEmbedZpowers p` is injective. -/
theorem autEmbedZpowers_injective {ι : Type*} (p : Necklace ι) :
    Function.Injective (autEmbedZpowers p) := by
  intro φ ψ h
  have h' : φ.toEquiv = ψ.toEquiv := congrArg Subtype.val h
  exact Iso.ext fun i => DFunLike.congr_fun h' i

/-- The automorphism group of any necklace is cyclic. -/
theorem isCyclic_aut {ι : Type*} (p : Necklace ι) : IsCyclic (Aut p) :=
  isCyclic_of_injective (autEmbedZpowers p) (autEmbedZpowers_injective p)

/-- The order of the automorphism group of any necklace divides its length. -/
theorem card_aut_dvd_length {ι : Type*} (p : Necklace ι) :
    Fintype.card (Aut p) ∣ p.length := by
  have h1 : Fintype.card (Aut p) ∣
      Fintype.card (Subgroup.zpowers (finRotate (p.lenPred + 1))) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_dvd_of_injective (autEmbedZpowers p) (autEmbedZpowers_injective p)
  rw [Fintype.card_zpowers] at h1
  have h2 : orderOf (finRotate (p.lenPred + 1)) ∣ p.lenPred + 1 :=
    orderOf_dvd_of_pow_eq_one (Aut.finRotate_pow_length p.lenPred)
  exact dvd_trans h1 h2

end Necklace

/-! ### Neck messes, wreath product automorphism decomposition, and isomorphism classes -/

/-- A finite collection of cyclic bead necklaces (a "neck mess"). -/
@[ext]
structure NeckMess (ι : Type*) where
  /-- Number of necklaces in the collection. -/
  count : ℕ
  /-- The `i`-th necklace in the collection. -/
  item : Fin count → Necklace ι

namespace NeckMess

/-- Total bead index set of a neck mess: pairs `(i, k)` where `i` indexes a necklace and `k`
indexes a bead on `P.item i`. -/
abbrev Bead {ι : Type*} (P : NeckMess ι) : Type _ :=
  Σ i : Fin P.count, Fin ((P.item i).lenPred + 1)

/-- Color of a bead in a neck mess. -/
def beadColor {ι : Type*} (P : NeckMess ι) (b : P.Bead) : ι :=
  (P.item b.1).bead b.2

lemma beadColor_def {ι : Type*} (P : NeckMess ι) (b : P.Bead) :
    P.beadColor b = (P.item b.1).bead b.2 :=
  rfl

/-- Total number of beads across all necklaces in `P`. -/
def totalLength {ι : Type*} (P : NeckMess ι) : ℕ :=
  ∑ i : Fin P.count, (P.item i).length

lemma totalLength_def {ι : Type*} (P : NeckMess ι) :
    P.totalLength = ∑ i : Fin P.count, (P.item i).length :=
  rfl

lemma card_bead {ι : Type*} (P : NeckMess ι) :
    Fintype.card P.Bead = P.totalLength := by
  simp [Bead, totalLength, Necklace.length]

/-- Number of beads of color `j` in the neck mess `P`. -/
def colorCount {ι : Type*} [DecidableEq ι] (P : NeckMess ι) (j : ι) : ℕ :=
  #{b : P.Bead | P.beadColor b = j}

lemma colorCount_def {ι : Type*} [DecidableEq ι] (P : NeckMess ι) (j : ι) :
    P.colorCount j = #{b : P.Bead | P.beadColor b = j} :=
  rfl

/-- Sum of color counts over all colors equals the total bead count. -/
theorem sum_colorCount {ι : Type*} [Fintype ι] [DecidableEq ι] (P : NeckMess ι) :
    ∑ j : ι, P.colorCount j = P.totalLength := by
  classical
  simp only [colorCount, ← card_bead]
  rw [← Finset.card_biUnion]
  · congr 1
    ext b
    simp
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    exact hne (hb₁.symm.trans hb₂)

/-- An isomorphism `P ≃ Q` of neck messes: a bijection `perm : Fin P.count ≃ Fin Q.count`
together with necklace isomorphisms `P.item i ≃ Q.item (perm i)`. -/
structure Iso {ι : Type*} (P Q : NeckMess ι) where
  /-- Bijection between necklace indices of `P` and `Q`. -/
  perm : Fin P.count ≃ Fin Q.count
  /-- Necklace isomorphism matching each necklace `P.item i` to `Q.item (perm i)`. -/
  beadIso : ∀ i : Fin P.count, Necklace.Iso (P.item i) (Q.item (perm i))

namespace Iso

@[ext]
theorem ext {ι : Type*} {P Q : NeckMess ι} {φ ψ : Iso P Q}
    (hperm : ∀ i, φ.perm i = ψ.perm i)
    (hbead : ∀ (i : Fin P.count) (k : Fin ((P.item i).lenPred + 1)),
      ((φ.beadIso i k : Fin ((Q.item (φ.perm i)).lenPred + 1)) : ℕ) =
        ((ψ.beadIso i k : Fin ((Q.item (ψ.perm i)).lenPred + 1)) : ℕ)) :
    φ = ψ := by
  have hp : φ.perm = ψ.perm := Equiv.ext hperm
  cases φ with
  | mk p₁ b₁ =>
    cases ψ with
    | mk p₂ b₂ =>
      dsimp at hp
      subst hp
      congr
      funext i
      ext k
      exact hbead i k

/-- Identity isomorphism of a neck mess. -/
def refl {ι : Type*} (P : NeckMess ι) : Iso P P where
  perm := Equiv.refl _
  beadIso i := Necklace.Iso.refl (P.item i)

@[simp]
lemma refl_perm {ι : Type*} (P : NeckMess ι) : (refl P).perm = Equiv.refl _ :=
  rfl

@[simp]
lemma refl_beadIso {ι : Type*} (P : NeckMess ι) (i : Fin P.count) :
    (refl P).beadIso i = Necklace.Iso.refl (P.item i) :=
  rfl

/-- Inverse of a neck mess isomorphism. -/
def symm {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) : Iso Q P where
  perm := φ.perm.symm
  beadIso j :=
    (φ.beadIso (φ.perm.symm j)).symm.congr (by rw [φ.perm.apply_symm_apply]) rfl

@[simp]
lemma symm_perm {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    φ.symm.perm = φ.perm.symm :=
  rfl

lemma val_symm_beadIso_apply {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q)
    (j : Fin Q.count) (k : Fin ((Q.item j).lenPred + 1)) :
    ((φ.symm.beadIso j k : Fin ((P.item (φ.perm.symm j)).lenPred + 1)) : ℕ) =
      (((φ.beadIso (φ.perm.symm j)).symm
        (Fin.cast (by rw [φ.perm.apply_symm_apply]) k) :
        Fin ((P.item (φ.perm.symm j)).lenPred + 1)) : ℕ) :=
  Necklace.Iso.val_congr_apply _ _ _ k

private lemma beadIso_symm_self_val {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q)
    {i i' : Fin P.count} (hi : i' = i) (k : Fin ((P.item i).lenPred + 1))
    (y : Fin ((Q.item (φ.perm i')).lenPred + 1))
    (hy : (y : ℕ) = ((φ.beadIso i k : Fin ((Q.item (φ.perm i)).lenPred + 1)) : ℕ)) :
    (((φ.beadIso i').symm y : Fin ((P.item i').lenPred + 1)) : ℕ) = (k : ℕ) := by
  subst hi
  have hy' : y = φ.beadIso i' k := Fin.ext hy
  rw [hy', Necklace.Iso.symm_self_apply]

@[simp]
lemma symm_symm {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    φ.symm.symm = φ := by
  ext i k
  · simp
  · rw [val_symm_beadIso_apply]
    have hj : φ.perm i = φ.symm.perm.symm i := by simp
    have hi' : φ.perm.symm (φ.symm.perm.symm i) = i := by simp
    let y : Fin ((Q.item (φ.symm.perm.symm i)).lenPred + 1) :=
      Fin.cast (by rw [hj]) (φ.beadIso i k)
    have hy : φ.symm.beadIso (φ.symm.perm.symm i) y =
        Fin.cast (by rw [φ.symm.perm.apply_symm_apply]) k := by
      ext
      rw [val_symm_beadIso_apply, Fin.val_cast]
      exact beadIso_symm_self_val φ hi' k _ rfl
    have hinv := congrArg (fun x =>
      (((φ.symm.beadIso (φ.symm.perm.symm i)).symm x :
        Fin ((Q.item (φ.symm.perm.symm i)).lenPred + 1)) : ℕ)) hy
    rw [Necklace.Iso.symm_self_apply] at hinv
    exact hinv.symm.trans (Fin.val_cast _ _)

/-- Composition of neck mess isomorphisms (`φ` followed by `ψ`). -/
def trans {ι : Type*} {P Q R : NeckMess ι} (φ : Iso P Q) (ψ : Iso Q R) : Iso P R where
  perm := φ.perm.trans ψ.perm
  beadIso i := (φ.beadIso i).trans (ψ.beadIso (φ.perm i))

@[simp]
lemma trans_perm {ι : Type*} {P Q R : NeckMess ι} (φ : Iso P Q) (ψ : Iso Q R) :
    (φ.trans ψ).perm = φ.perm.trans ψ.perm :=
  rfl

@[simp]
lemma trans_beadIso {ι : Type*} {P Q R : NeckMess ι} (φ : Iso P Q) (ψ : Iso Q R)
    (i : Fin P.count) :
    (φ.trans ψ).beadIso i = (φ.beadIso i).trans (ψ.beadIso (φ.perm i)) :=
  rfl

@[simp]
lemma refl_trans {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    (refl P).trans φ = φ := by
  ext i k <;> rfl

@[simp]
lemma trans_refl {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    φ.trans (refl Q) = φ := by
  ext i k <;> rfl

@[simp]
lemma symm_trans_self {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    φ.symm.trans φ = refl Q := by
  ext j k
  · simp
  · dsimp only [trans_beadIso, Necklace.Iso.trans_apply, refl_beadIso, Necklace.Iso.refl_apply]
    have h := congrArg (fun x => ((φ.beadIso (φ.perm.symm j) x :
      Fin ((Q.item (φ.perm (φ.perm.symm j))).lenPred + 1)) : ℕ))
      (Fin.ext (val_symm_beadIso_apply φ j k) :
        φ.symm.beadIso j k = (φ.beadIso (φ.perm.symm j)).symm
          (Fin.cast (by rw [φ.perm.apply_symm_apply]) k))
    rw [Necklace.Iso.self_symm_apply, Fin.val_cast] at h
    exact h

@[simp]
lemma self_trans_symm {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    φ.trans φ.symm = refl P := by
  have h := symm_trans_self φ.symm
  rwa [symm_symm] at h

lemma trans_assoc {ι : Type*} {P Q R S : NeckMess ι}
    (φ : Iso P Q) (ψ : Iso Q R) (χ : Iso R S) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := by
  ext i k <;> rfl

instance instDecidableEq {ι : Type*} (P Q : NeckMess ι) : DecidableEq (Iso P Q) :=
  fun φ ψ =>
    decidable_of_iff
      ((∀ i, φ.perm i = ψ.perm i) ∧
        ∀ (i : Fin P.count) (k : Fin ((P.item i).lenPred + 1)),
          ((φ.beadIso i k : Fin ((Q.item (φ.perm i)).lenPred + 1)) : ℕ) =
            ((ψ.beadIso i k : Fin ((Q.item (ψ.perm i)).lenPred + 1)) : ℕ))
      ⟨fun ⟨hp, hb⟩ => ext hp hb, fun h => h ▸ ⟨fun _ => rfl, fun _ _ => rfl⟩⟩

noncomputable instance instFintype {ι : Type*} (P Q : NeckMess ι) : Fintype (Iso P Q) := by
  let emb : Iso P Q → (σ : Fin P.count ≃ Fin Q.count) ×
      (∀ i : Fin P.count, Necklace.Iso (P.item i) (Q.item (σ i))) :=
    fun φ => ⟨φ.perm, φ.beadIso⟩
  refine Fintype.ofInjective emb fun φ ψ h => ?_
  cases φ with
  | mk p₁ b₁ =>
    cases ψ with
    | mk p₂ b₂ =>
      obtain ⟨hp', hb'⟩ := Sigma.mk.inj_iff.mp h
      subst hp'
      have hb'' := eq_of_heq hb'
      subst hb''
      rfl

private lemma fin_val_eqRec {α : Type*} (f : α → ℕ) {a b : α} (h : a = b) (x : Fin (f a)) :
    ((Eq.rec x (congrArg (fun idx => Fin (f idx)) h) : Fin (f b)) : ℕ) = (x : ℕ) := by
  cases h
  rfl

/-- The bijection `P.Bead ≃ Q.Bead` induced by a neck mess isomorphism `φ : Iso P Q`. -/
def toBeadEquiv {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) : P.Bead ≃ Q.Bead where
  toFun b := ⟨φ.perm b.1, φ.beadIso b.1 b.2⟩
  invFun b := ⟨φ.perm.symm b.1, φ.symm.beadIso b.1 b.2⟩
  left_inv b := by
    rcases b with ⟨i, k⟩
    have hi : φ.perm.symm (φ.perm i) = i := φ.perm.symm_apply_apply i
    refine Sigma.ext hi (heq_of_eqRec_eq
      (congrArg (fun idx => Fin ((P.item idx).lenPred + 1)) hi) (Fin.ext ?_))
    rw [fin_val_eqRec (fun idx => (P.item idx).lenPred + 1) hi]
    exact congrArg (fun ψ : Iso P P =>
      ((ψ.beadIso i k : Fin ((P.item (ψ.perm i)).lenPred + 1)) : ℕ)) (self_trans_symm φ)
  right_inv b := by
    rcases b with ⟨j, k⟩
    have hj : φ.perm (φ.perm.symm j) = j := φ.perm.apply_symm_apply j
    refine Sigma.ext hj (heq_of_eqRec_eq
      (congrArg (fun idx => Fin ((Q.item idx).lenPred + 1)) hj) (Fin.ext ?_))
    rw [fin_val_eqRec (fun idx => (Q.item idx).lenPred + 1) hj]
    exact congrArg (fun ψ : Iso Q Q =>
      ((ψ.beadIso j k : Fin ((Q.item (ψ.perm j)).lenPred + 1)) : ℕ)) (symm_trans_self φ)

@[simp]
lemma toBeadEquiv_apply_fst {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) (b : P.Bead) :
    (φ.toBeadEquiv b).1 = φ.perm b.1 :=
  rfl

@[simp]
lemma toBeadEquiv_apply_snd {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) (b : P.Bead) :
    (φ.toBeadEquiv b).2 = φ.beadIso b.1 b.2 :=
  rfl

@[simp, grind =]
theorem beadColor_toBeadEquiv {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) (b : P.Bead) :
    Q.beadColor (φ.toBeadEquiv b) = P.beadColor b := by
  unfold beadColor
  exact (φ.beadIso b.1).map_bead b.2

/-- Isomorphic neck messes have the same total bead count. -/
theorem totalLength_eq {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) :
    P.totalLength = Q.totalLength := by
  rw [← card_bead, ← card_bead]
  exact Fintype.card_congr φ.toBeadEquiv

/-- Isomorphic neck messes have identical bead counts for every color. -/
theorem colorCount_eq {ι : Type*} [DecidableEq ι] {P Q : NeckMess ι}
    (φ : Iso P Q) (j : ι) :
    P.colorCount j = Q.colorCount j := by
  simp only [colorCount]
  refine Finset.card_bij (fun b _ => φ.toBeadEquiv b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [beadColor_toBeadEquiv, hb]
  · intro b₁ _ b₂ _ h
    exact φ.toBeadEquiv.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨φ.toBeadEquiv.symm b, ?_, φ.toBeadEquiv.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← beadColor_toBeadEquiv φ, φ.toBeadEquiv.apply_symm_apply, hb]

end Iso

/-- The automorphism group `Aut(P)` of a neck mess `P`. -/
abbrev Aut {ι : Type*} (P : NeckMess ι) : Type _ :=
  Iso P P

namespace Aut

instance instGroup {ι : Type*} (P : NeckMess ι) : Group (Aut P) where
  mul φ ψ := ψ.trans φ
  one := Iso.refl P
  inv φ := φ.symm
  mul_assoc φ ψ χ := Iso.trans_assoc χ ψ φ
  one_mul φ := Iso.trans_refl φ
  mul_one φ := Iso.refl_trans φ
  inv_mul_cancel φ := Iso.self_trans_symm φ

@[simp]
lemma one_perm {ι : Type*} (P : NeckMess ι) : (1 : Aut P).perm = 1 :=
  rfl

@[simp]
lemma mul_perm {ι : Type*} {P : NeckMess ι} (φ ψ : Aut P) :
    (φ * ψ).perm = φ.perm * ψ.perm :=
  rfl

@[simp]
lemma inv_perm {ι : Type*} {P : NeckMess ι} (φ : Aut P) :
    φ⁻¹.perm = φ.perm⁻¹ :=
  rfl

@[simp]
lemma mul_beadIso {ι : Type*} {P : NeckMess ι} (φ ψ : Aut P) (i : Fin P.count) :
    (φ * ψ).beadIso i = (ψ.beadIso i).trans (φ.beadIso (ψ.perm i)) :=
  rfl

/-- An isomorphism `e : Iso P Q` induces a group isomorphism `Aut P ≃* Aut Q` by conjugation. -/
def mulEquivOfIso {ι : Type*} {P Q : NeckMess ι} (e : Iso P Q) :
    Aut P ≃* Aut Q where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by
    dsimp only
    rw [← Iso.trans_assoc, ← Iso.trans_assoc, Iso.self_trans_symm, Iso.refl_trans,
      Iso.trans_assoc, Iso.self_trans_symm, Iso.trans_refl]
  right_inv ψ := by
    dsimp only
    rw [← Iso.trans_assoc, ← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans,
      Iso.trans_assoc, Iso.symm_trans_self, Iso.trans_refl]
  map_mul' φ ψ := by
    dsimp only [Aut]
    change (e.symm.trans (ψ.trans φ)).trans e =
      ((e.symm.trans ψ).trans e).trans ((e.symm.trans φ).trans e)
    rw [Iso.trans_assoc (e.symm.trans ψ) e ((e.symm.trans φ).trans e),
      ← Iso.trans_assoc e (e.symm.trans φ) e,
      ← Iso.trans_assoc e e.symm φ,
      Iso.self_trans_symm, Iso.refl_trans,
      ← Iso.trans_assoc, ← Iso.trans_assoc]

end Aut

/-! ### Block decomposition and semidirect product structure of `NeckMess.Aut` -/

/-- Canonical equivalence indexing `(Σ l : L, Fin (α l))` by `Fin (∑ l : L, α l)`. -/
noncomputable def blockIndexEquiv {L : Type*} [Fintype L] (α : L → ℕ) :
    (Σ l : L, Fin (α l)) ≃ Fin (∑ l : L, α l) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The neck mess consisting of `α l` copies of `r l` for each type `l : L`. -/
noncomputable abbrev ofBlocks {ι L : Type*} [Fintype L] (α : L → ℕ) (r : L → Necklace ι) :
    NeckMess ι where
  count := ∑ l : L, α l
  item i := r ((blockIndexEquiv α).symm i).1

@[simp]
lemma ofBlocks_count {ι L : Type*} [Fintype L] (α : L → ℕ) (r : L → Necklace ι) :
    (ofBlocks α r).count = ∑ l : L, α l :=
  rfl

/-- Equivalence between `(Σ l : L, Fin (α l))` and `Fin (ofBlocks α r).count`. -/
noncomputable abbrev ofBlocksIndexEquiv {ι L : Type*} [Fintype L]
    (α : L → ℕ) (_r : L → Necklace ι) :
    (Σ l : L, Fin (α l)) ≃ Fin (ofBlocks α _r).count :=
  blockIndexEquiv α

lemma ofBlocks_item_indexEquiv {ι L : Type*} [Fintype L] (α : L → ℕ)
    (r : L → Necklace ι) (l : L) (b : Fin (α l)) :
    (ofBlocks α r).item (ofBlocksIndexEquiv α r ⟨l, b⟩) = r l := by
  simp [ofBlocks, ofBlocksIndexEquiv]

/-- Transport a block-structured automorphism along `ofBlocksIndexEquiv α r` to a permutation of
`Σ l : L, Fin (α l)`. -/
noncomputable def blockPermOfAut {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι) (φ : Aut (ofBlocks α r)) :
    Equiv.Perm (Σ l : L, Fin (α l)) :=
  ((ofBlocksIndexEquiv α r).trans φ.perm).trans (ofBlocksIndexEquiv α r).symm

lemma blockPermOfAut_fst {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (x : Σ l : L, Fin (α l)) :
    (blockPermOfAut α r φ x).1 = x.1 := by
  by_contra hne
  have iso : Necklace.Iso (r x.1) (r (blockPermOfAut α r φ x).1) := by
    simpa [ofBlocks, ofBlocksIndexEquiv, blockPermOfAut] using
      φ.beadIso (ofBlocksIndexEquiv α r x)
  exact (hrep hne).false iso.symm

lemma blockPermOfAut_symm_fst {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (x : Σ l : L, Fin (α l)) :
    ((blockPermOfAut α r φ).symm x).1 = x.1 := by
  have h := blockPermOfAut_fst α r hrep φ ((blockPermOfAut α r φ).symm x)
  simpa using h.symm

/-- Induced permutation on block `l` from an automorphism of `ofBlocks α r`. -/
noncomputable def autToBlockPerm {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (l : L) : Equiv.Perm (Fin (α l)) where
  toFun b := cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_fst α r hrep φ ⟨l, b⟩))
    (blockPermOfAut α r φ ⟨l, b⟩).2
  invFun b := cast
    (congrArg (fun l' => Fin (α l')) (blockPermOfAut_symm_fst α r hrep φ ⟨l, b⟩))
    ((blockPermOfAut α r φ).symm ⟨l, b⟩).2
  left_inv b := by
    have h1 : blockPermOfAut α r φ ⟨l, b⟩ =
        ⟨l, cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_fst α r hrep φ ⟨l, b⟩))
          (blockPermOfAut α r φ ⟨l, b⟩).2⟩ :=
      Sigma.ext (blockPermOfAut_fst α r hrep φ ⟨l, b⟩) (cast_heq _ _).symm
    have h2 : (blockPermOfAut α r φ).symm (blockPermOfAut α r φ ⟨l, b⟩) = ⟨l, b⟩ :=
      (blockPermOfAut α r φ).symm_apply_apply ⟨l, b⟩
    rw [h1] at h2
    have h3 : cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_symm_fst α r hrep φ
        ⟨l, cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_fst α r hrep φ ⟨l, b⟩))
          (blockPermOfAut α r φ ⟨l, b⟩).2⟩))
        ((blockPermOfAut α r φ).symm ⟨l,
          cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_fst α r hrep φ ⟨l, b⟩))
            (blockPermOfAut α r φ ⟨l, b⟩).2⟩).2 ≍ b :=
      (cast_heq _ _).trans (Sigma.mk.inj_iff.mp h2).2
    exact eq_of_heq h3
  right_inv b := by
    have h1 : (blockPermOfAut α r φ).symm ⟨l, b⟩ =
        ⟨l, cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_symm_fst α r hrep φ ⟨l, b⟩))
          ((blockPermOfAut α r φ).symm ⟨l, b⟩).2⟩ :=
      Sigma.ext (blockPermOfAut_symm_fst α r hrep φ ⟨l, b⟩) (cast_heq _ _).symm
    have h2 : blockPermOfAut α r φ ((blockPermOfAut α r φ).symm ⟨l, b⟩) = ⟨l, b⟩ :=
      (blockPermOfAut α r φ).apply_symm_apply ⟨l, b⟩
    rw [h1] at h2
    have h3 : cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_fst α r hrep φ
        ⟨l, cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_symm_fst α r hrep φ ⟨l, b⟩))
          ((blockPermOfAut α r φ).symm ⟨l, b⟩).2⟩))
        (blockPermOfAut α r φ ⟨l,
          cast (congrArg (fun l' => Fin (α l')) (blockPermOfAut_symm_fst α r hrep φ ⟨l, b⟩))
            ((blockPermOfAut α r φ).symm ⟨l, b⟩).2⟩).2 ≍ b :=
      (cast_heq _ _).trans (Sigma.mk.inj_iff.mp h2).2
    exact eq_of_heq h3

lemma blockPermOfAut_eq {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (l : L) (b : Fin (α l)) :
    blockPermOfAut α r φ ⟨l, b⟩ = ⟨l, autToBlockPerm α r hrep φ l b⟩ :=
  Sigma.ext (blockPermOfAut_fst α r hrep φ ⟨l, b⟩) (cast_heq _ _).symm

/-- Induced necklace automorphism on copy `b` of block `l` from an automorphism of `ofBlocks α r`.
-/
noncomputable def autToBlockBeadAut {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (l : L) (b : Fin (α l)) : Necklace.Aut (r l) :=
  (φ.beadIso (ofBlocksIndexEquiv α r ⟨l, b⟩)).congr
    (ofBlocks_item_indexEquiv α r l b)
    (by
      have hfst : ((ofBlocksIndexEquiv α r).symm (φ.perm (ofBlocksIndexEquiv α r ⟨l, b⟩))).1 = l :=
        blockPermOfAut_fst α r hrep φ ⟨l, b⟩
      dsimp only [ofBlocks, ofBlocksIndexEquiv]
      exact congrArg r hfst)

lemma autToBlockBeadAut_apply_val {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂)))
    (φ : Aut (ofBlocks α r)) (l : L) (b : Fin (α l)) (k : Fin ((r l).lenPred + 1)) :
    ((autToBlockBeadAut α r hrep φ l b k : Fin ((r l).lenPred + 1)) : ℕ) =
      ((φ.beadIso (ofBlocksIndexEquiv α r ⟨l, b⟩)
        (Fin.cast (by rw [ofBlocks_item_indexEquiv]) k) :
        Fin (((ofBlocks α r).item (φ.perm (ofBlocksIndexEquiv α r ⟨l, b⟩))).lenPred + 1)) : ℕ) :=
  Necklace.Iso.val_congr_apply _ _ _ k

/-- Assemble a family of wreath-product elements across blocks `l : L` into an automorphism of
`NeckMess.ofBlocks α r`. -/
noncomputable def blockFamilyToAut {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (w : ∀ l : L, TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l))) :
    Aut (ofBlocks α r) where
  perm := ((ofBlocksIndexEquiv α r).symm.trans
    (Equiv.sigmaCongrRight fun l => (w l).right)).trans (ofBlocksIndexEquiv α r)
  beadIso i :=
    let p := (ofBlocksIndexEquiv α r).symm i
    ((w p.1).left ((w p.1).right p.2)).congr rfl (by
      have hperm : (((ofBlocksIndexEquiv α r).symm.trans
          (Equiv.sigmaCongrRight fun l => (w l).right)).trans (ofBlocksIndexEquiv α r)) i =
          ofBlocksIndexEquiv α r ⟨p.1, (w p.1).right p.2⟩ := by
        simp [p]
      rw [hperm, ofBlocks_item_indexEquiv])

lemma blockFamilyToAut_perm_apply {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (w : ∀ l : L, TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l)))
    (l : L) (b : Fin (α l)) :
    (blockFamilyToAut α r w).perm (ofBlocksIndexEquiv α r ⟨l, b⟩) =
      ofBlocksIndexEquiv α r ⟨l, (w l).right b⟩ := by
  simp [blockFamilyToAut]

private lemma congr_left_apply_val {ι L : Type*}
    (α : L → ℕ) (r : L → Necklace ι)
    (w : ∀ l : L, TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l)))
    {q : Necklace ι} {p : Σ l : L, Fin (α l)} {l : L} {b : Fin (α l)}
    (hp : p = ⟨l, b⟩) (hq : r p.1 = q)
    (k : Fin ((r l).lenPred + 1)) (hk : (r l).lenPred + 1 = (r p.1).lenPred + 1) :
    ((Necklace.Iso.congr rfl hq ((w p.1).left ((w p.1).right p.2)) (Fin.cast hk k) :
      Fin (q.lenPred + 1)) : ℕ) =
      (((w l).left ((w l).right b) k : Fin ((r l).lenPred + 1)) : ℕ) := by
  subst hp
  subst hq
  rfl

lemma blockFamilyToAut_beadIso_apply_val {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (w : ∀ l : L, TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l)))
    (l : L) (b : Fin (α l)) (k : Fin ((r l).lenPred + 1)) :
    (((blockFamilyToAut α r w).beadIso (ofBlocksIndexEquiv α r ⟨l, b⟩)
      (Fin.cast (by rw [ofBlocks_item_indexEquiv]) k) :
      Fin (((ofBlocks α r).item
        ((blockFamilyToAut α r w).perm (ofBlocksIndexEquiv α r ⟨l, b⟩))).lenPred + 1)) : ℕ) =
      (((w l).left ((w l).right b) k : Fin ((r l).lenPred + 1)) : ℕ) :=
  congr_left_apply_val α r w ((ofBlocksIndexEquiv α r).symm_apply_apply ⟨l, b⟩) _ k _

private lemma beadIso_apply_val_congr {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q)
    {i₁ i₂ : Fin P.count} (hi : i₁ = i₂)
    (k₁ : Fin ((P.item i₁).lenPred + 1)) (k₂ : Fin ((P.item i₂).lenPred + 1))
    (hk : (k₁ : ℕ) = (k₂ : ℕ)) :
    ((φ.beadIso i₁ k₁ : Fin ((Q.item (φ.perm i₁)).lenPred + 1)) : ℕ) =
      ((φ.beadIso i₂ k₂ : Fin ((Q.item (φ.perm i₂)).lenPred + 1)) : ℕ) := by
  subst hi
  have hk' : k₁ = k₂ := Fin.ext hk
  subst hk'
  rfl

/-- Explicit group isomorphism decomposing `NeckMess.Aut (NeckMess.ofBlocks α r)` into a direct
product of canonical wreath products
`TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l))`. -/
noncomputable def autOfBlocksMulEquiv {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂))) :
    Aut (ofBlocks α r) ≃*
      ∀ l : L, TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l)) where
  toFun φ l :=
    ⟨fun a => autToBlockBeadAut α r hrep φ l ((autToBlockPerm α r hrep φ l).symm a),
      autToBlockPerm α r hrep φ l⟩
  invFun w := blockFamilyToAut α r w
  left_inv φ := by
    ext i k
    · obtain ⟨⟨l, b⟩, rfl⟩ := (ofBlocksIndexEquiv α r).surjective i
      rw [blockFamilyToAut_perm_apply]
      dsimp only
      have h := congrArg (ofBlocksIndexEquiv α r) (blockPermOfAut_eq α r hrep φ l b)
      dsimp only [blockPermOfAut, Equiv.trans_apply] at h
      rw [(ofBlocksIndexEquiv α r).apply_symm_apply] at h
      exact congrArg Fin.val h.symm
    · obtain ⟨⟨l, b⟩, rfl⟩ := (ofBlocksIndexEquiv α r).surjective i
      let k₀ : Fin ((r l).lenPred + 1) :=
        Fin.cast (by rw [ofBlocks_item_indexEquiv]) k
      have hk : k = Fin.cast (by rw [ofBlocks_item_indexEquiv]) k₀ := by
        ext
        rfl
      rw [hk, blockFamilyToAut_beadIso_apply_val]
      dsimp only
      rw [Equiv.symm_apply_apply, autToBlockBeadAut_apply_val]
  right_inv w := by
    funext l
    have hperm : autToBlockPerm α r hrep (blockFamilyToAut α r w) l = (w l).right := by
      ext b
      have h1 := blockPermOfAut_eq α r hrep (blockFamilyToAut α r w) l b
      have h2 : blockPermOfAut α r (blockFamilyToAut α r w) ⟨l, b⟩ = ⟨l, (w l).right b⟩ := by
        dsimp only [blockPermOfAut, Equiv.trans_apply]
        rw [blockFamilyToAut_perm_apply, (ofBlocksIndexEquiv α r).symm_apply_apply]
      rw [h2] at h1
      exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h1).2).symm
    refine SemidirectProduct.ext
      (funext fun a => Necklace.Iso.ext fun k => Fin.ext ?_)
      (Equiv.ext fun a => ?_)
    · dsimp only
      rw [hperm]
      have hval := autToBlockBeadAut_apply_val α r hrep (blockFamilyToAut α r w) l
        ((w l).right.symm a) k
      have hval2 := blockFamilyToAut_beadIso_apply_val α r w l ((w l).right.symm a) k
      rw [Equiv.apply_symm_apply] at hval2
      exact hval.trans hval2
    · exact congrArg (fun σ => σ a) hperm
  map_mul' φ ψ := by
    funext l
    have hperm : autToBlockPerm α r hrep (φ * ψ) l =
        autToBlockPerm α r hrep φ l * autToBlockPerm α r hrep ψ l := by
      ext b
      have h1 := blockPermOfAut_eq α r hrep (φ * ψ) l b
      have h2 : blockPermOfAut α r (φ * ψ) ⟨l, b⟩ =
          ⟨l, autToBlockPerm α r hrep φ l (autToBlockPerm α r hrep ψ l b)⟩ := by
        have hψ := blockPermOfAut_eq α r hrep ψ l b
        have hφ := blockPermOfAut_eq α r hrep φ l (autToBlockPerm α r hrep ψ l b)
        calc
          blockPermOfAut α r (φ * ψ) ⟨l, b⟩
            = blockPermOfAut α r φ (blockPermOfAut α r ψ ⟨l, b⟩) := by
              simp [blockPermOfAut]
          _ = blockPermOfAut α r φ ⟨l, autToBlockPerm α r hrep ψ l b⟩ := by rw [hψ]
          _ = ⟨l, autToBlockPerm α r hrep φ l (autToBlockPerm α r hrep ψ l b)⟩ := hφ
      rw [h2] at h1
      exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h1).2).symm
    refine SemidirectProduct.ext
      (funext fun a => Necklace.Iso.ext fun k => Fin.ext ?_)
      (Equiv.ext fun a => ?_)
    · rw [Pi.mul_apply, TauCeti.PermutationWreathProduct.mul_left, hperm]
      change (autToBlockBeadAut α r hrep (φ * ψ) l
        ((autToBlockPerm α r hrep ψ l).symm ((autToBlockPerm α r hrep φ l).symm a)) k : ℕ) =
          (autToBlockBeadAut α r hrep φ l ((autToBlockPerm α r hrep φ l).symm a)
            (autToBlockBeadAut α r hrep ψ l
              ((autToBlockPerm α r hrep ψ l).symm ((autToBlockPerm α r hrep φ l).symm a)) k) : ℕ)
      set b := (autToBlockPerm α r hrep φ l).symm a
      set c := (autToBlockPerm α r hrep ψ l).symm b
      have hbc : autToBlockPerm α r hrep ψ l c = b :=
        (autToBlockPerm α r hrep ψ l).apply_symm_apply b
      have hψperm : ψ.perm (ofBlocksIndexEquiv α r ⟨l, c⟩) = ofBlocksIndexEquiv α r ⟨l, b⟩ := by
        have h := congrArg (ofBlocksIndexEquiv α r) (blockPermOfAut_eq α r hrep ψ l c)
        simpa [blockPermOfAut, hbc] using h
      have h1 := autToBlockBeadAut_apply_val α r hrep (φ * ψ) l c k
      have h3 : (((ψ.beadIso (ofBlocksIndexEquiv α r ⟨l, c⟩)
        (Fin.cast (by rw [ofBlocks_item_indexEquiv]) k) :
        Fin (((ofBlocks α r).item (ψ.perm (ofBlocksIndexEquiv α r ⟨l, c⟩))).lenPred + 1)) : ℕ)) =
          ((autToBlockBeadAut α r hrep ψ l c k : Fin ((r l).lenPred + 1)) : ℕ) :=
        (autToBlockBeadAut_apply_val α r hrep ψ l c k).symm
      have h2 := beadIso_apply_val_congr φ hψperm
        (ψ.beadIso (ofBlocksIndexEquiv α r ⟨l, c⟩) (Fin.cast (by rw [ofBlocks_item_indexEquiv]) k))
        (Fin.cast (by rw [ofBlocks_item_indexEquiv]) (autToBlockBeadAut α r hrep ψ l c k))
        h3
      have h4 := autToBlockBeadAut_apply_val α r hrep φ l b (autToBlockBeadAut α r hrep ψ l c k)
      exact h1.trans (h2.trans h4.symm)
    · exact congrArg (fun σ => σ a) hperm

/-- Order formula for the automorphism group of a neck mess decomposed into pairwise
non-isomorphic necklace types `r : L → Necklace ι` with multiplicities `α : L → ℕ`:
`#Aut(P) = ∏ l, (α l)! * (#Aut(r l)) ^ (α l)`. -/
theorem card_aut_ofBlocks {ι L : Type*} [Fintype L]
    (α : L → ℕ) (r : L → Necklace ι)
    (hrep : Pairwise fun l₁ l₂ => IsEmpty (Necklace.Iso (r l₁) (r l₂))) :
    Fintype.card (Aut (ofBlocks α r)) =
      ∏ l : L, (α l).factorial * (Fintype.card (Necklace.Aut (r l))) ^ (α l) := by
  rw [Fintype.card_eq_nat_card,
    Nat.card_congr (autOfBlocksMulEquiv α r hrep).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [TauCeti.WreathProduct.card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.mul_comm]

/-! ### Isomorphism classes of neck messes -/

/-- Setoid on `NeckMess ι` induced by neck mess isomorphism `Nonempty (NeckMess.Iso P Q)`. -/
def isoSetoid (ι : Type*) : Setoid (NeckMess ι) where
  r P Q := Nonempty (Iso P Q)
  iseqv :=
    ⟨fun P => ⟨Iso.refl P⟩,
      fun ⟨φ⟩ => ⟨φ.symm⟩,
      fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

end NeckMess

/-- Isomorphism classes of neck messes with bead colors in `ι`. -/
def NeckMessClass (ι : Type*) : Type _ :=
  Quotient (NeckMess.isoSetoid ι)

namespace NeckMessClass

/-- The isomorphism class of a neck mess `P`. -/
def mk {ι : Type*} (P : NeckMess ι) : NeckMessClass ι :=
  Quotient.mk (NeckMess.isoSetoid ι) P

@[simp]
lemma mk_eq_mk_iff {ι : Type*} (P Q : NeckMess ι) :
    mk P = mk Q ↔ Nonempty (NeckMess.Iso P Q) :=
  Quotient.eq'

/-- Total number of beads in an isomorphism class of neck messes. -/
def totalLength {ι : Type*} : NeckMessClass ι → ℕ :=
  Quotient.lift NeckMess.totalLength fun _ _ h =>
    Nonempty.elim h fun φ => φ.totalLength_eq

@[simp]
lemma totalLength_mk {ι : Type*} (P : NeckMess ι) :
    (mk P).totalLength = P.totalLength :=
  rfl

/-- Number of beads of color `j` in an isomorphism class of neck messes. -/
def colorCount {ι : Type*} [DecidableEq ι] (θ : NeckMessClass ι) (j : ι) : ℕ :=
  Quotient.lift (fun P : NeckMess ι => P.colorCount j) (fun _ _ h =>
    Nonempty.elim h fun φ => φ.colorCount_eq j) θ

@[simp]
lemma colorCount_mk {ι : Type*} [DecidableEq ι] (P : NeckMess ι) (j : ι) :
    (mk P).colorCount j = P.colorCount j :=
  rfl

/-- The order `#Aut(θ)` of the automorphism group of a neck mess isomorphism class `θ`. -/
noncomputable def autCard {ι : Type*} : NeckMessClass ι → ℕ :=
  Quotient.lift (fun P : NeckMess ι => Nat.card (NeckMess.Aut P)) fun _ _ h =>
    Nonempty.elim h fun φ => Nat.card_congr (NeckMess.Aut.mulEquivOfIso φ).toEquiv

@[simp]
lemma autCard_mk {ι : Type*} (P : NeckMess ι) :
    (mk P).autCard = Nat.card (NeckMess.Aut P) :=
  rfl

/-- Every neck mess isomorphism class has a positive number of automorphisms. -/
theorem autCard_pos {ι : Type*} (θ : NeckMessClass ι) : 0 < θ.autCard :=
  Quotient.inductionOn θ fun P => by
    rw [show Quotient.mk (NeckMess.isoSetoid ι) P = mk P from rfl, autCard_mk]
    exact Nat.card_pos

end NeckMessClass

/-- Isomorphism classes of neck messes whose bead color counts equal `m : ι → ℕ`. -/
def NeckMessClassWithMult {ι : Type*} [DecidableEq ι] (m : ι → ℕ) : Type _ :=
  {θ : NeckMessClass ι // θ.colorCount = m}

end Papers.arxiv_2509_07148

end
