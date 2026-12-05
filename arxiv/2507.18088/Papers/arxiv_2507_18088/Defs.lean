module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekang Kwon, Jeong San Kim, "An
   Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem",
   arXiv:2507.18088, https://arxiv.org/abs/2507.18088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.ZMod.Multiples
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Preliminaries for Initialization-Free Abelian HSP

This module formalizes Section 2.1 (`sec:math`) of Sekang Kwon and Jeong San Kim,
*An Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem*
(`arXiv:2507.18088`):

- Definition 1 (`\label{HSP}`, Eq. `\eqref{separating}`): the Hidden Subgroup Problem separating
  condition (`HidesSubgroup`, `HidesAddSubgroup`), together with coset and quotient
  characterizations.
- Eqs. `\eqref{decompsG}`–`\eqref{decompsH}` and `\eqref{decompsY}`: finite abelian groups
  `G = ⨁_{j=1}^k ℤ_{N_j}` (`CyclicProd`), coordinate subgroups `H = ⨁_{j=1}^k ⟨h_j⟩`
  (`coordSubgroup`), and the quotient isomorphism `G ⧸ H ≃+ ⨁_{j=1}^k ℤ_{h_j}`.
- Definition 2 (`\label{defn:generalized_inner_product}`, Eq. `\eqref{generalized_inner_product}`):
  the generalized inner product `x · y ∈ ℤ_M` (`genInnerProd`), its bilinearity, symmetry,
  nondegeneracy, and exact factorization of `ZMod.stdAddChar (genInnerProd N x y)`.
- Definition 3 (`\label{defn:orthogonal_subgroup}`, Eq. `\eqref{orthogonal_subgroup}`): the
  orthogonal subgroup `H⊥` (`orthogonalSubgroup`), character orthogonality over any subgroup `H`,
  cardinality duality `|H| · |H⊥| = |G|`, and biduality `(H⊥)⊥ = H`.
- Lemma 1 (`\label{lem:H_perp}`, Eq. `\eqref{H_perp}`): explicit coordinate characterization of
  `(coordSubgroup N h)⊥` and computable GCD recovery of the generators `h_j` from any generating
  set of `H⊥`.
- Compiling counterexamples documenting two subtle source remarks in Section 2.1:
  (1) not every subgroup of a finite abelian group splits as a coordinate direct sum, even up to
  an arbitrary cyclic-decomposition isomorphism (witnessed by `⟨(2, 1)⟩ ≤ ℤ_8 × ℤ_2`);
  (2) for a trivial coordinate factor `{0} ≤ ℤ_{N_j}`, taking the literal smallest nonnegative
  generator `h_j = 0` makes `{t | 0 ≤ t < h_j}` empty while `H⊥` is nonempty, whereas taking the
  smallest positive divisor `h_j = N_j` makes Lemma 1 and all subsequent formulas hold uniformly.
-/

public section

namespace Papers.arxiv_2507_18088

open Finset
open scoped DirectSum Pointwise

/-! ### Definition 1: Hidden Subgroup Problem -/

/-- **Hidden Subgroup Problem separating condition** (Definition 1, Eq. (1) of `arXiv:2507.18088`):
a function `f : G → Y` hides a subgroup `H ≤ G` iff `f x = f y` exactly when `x` and `y` lie in
the same left coset of `H`. -/
def HidesSubgroup {G Y : Type*} [Group G] (H : Subgroup G) (f : G → Y) : Prop :=
  ∀ x y : G, f x = f y ↔ (x : G ⧸ H) = (y : G ⧸ H)

/-- Additive version of Definition 1 (Eq. (1) of `arXiv:2507.18088`): a function `f : G → Y` hides
an additive subgroup `H ≤ G` iff `f x = f y` exactly when `x + H = y + H`. -/
def HidesAddSubgroup {G Y : Type*} [AddGroup G] (H : AddSubgroup G) (f : G → Y) : Prop :=
  ∀ x y : G, f x = f y ↔ (x : G ⧸ H) = (y : G ⧸ H)

/-- Quotient-equality elimination for `HidesSubgroup`. -/
theorem HidesSubgroup.eq_iff {G Y : Type*} [Group G] {H : Subgroup G} {f : G → Y}
    (hf : HidesSubgroup H f) (x y : G) :
    f x = f y ↔ (x : G ⧸ H) = (y : G ⧸ H) :=
  hf x y

/-- Quotient-equality elimination for `HidesAddSubgroup`. -/
theorem HidesAddSubgroup.eq_iff {G Y : Type*} [AddGroup G] {H : AddSubgroup G} {f : G → Y}
    (hf : HidesAddSubgroup H f) (x y : G) :
    f x = f y ↔ (x : G ⧸ H) = (y : G ⧸ H) :=
  hf x y

/-- Equivalence of `HidesSubgroup` with literal left-coset equality `xH = yH`. -/
theorem hidesSubgroup_iff_leftCoset {G Y : Type*} [Group G] (H : Subgroup G) (f : G → Y) :
    HidesSubgroup H f ↔ ∀ x y : G, f x = f y ↔ x • (H : Set G) = y • (H : Set G) := by
  refine forall₂_congr fun x y ↦ iff_congr Iff.rfl ?_
  rw [QuotientGroup.eq, leftCoset_eq_iff]

/-- Equivalence of `HidesSubgroup` with `x⁻¹ * y ∈ H`. -/
theorem hidesSubgroup_iff_inv_mul_mem {G Y : Type*} [Group G] (H : Subgroup G) (f : G → Y) :
    HidesSubgroup H f ↔ ∀ x y : G, f x = f y ↔ x⁻¹ * y ∈ H := by
  refine forall₂_congr fun x y ↦ iff_congr Iff.rfl QuotientGroup.eq

/-- Equivalence of `HidesAddSubgroup` with literal left-coset equality `x + H = y + H`. -/
theorem hidesAddSubgroup_iff_leftAddCoset {G Y : Type*} [AddGroup G] (H : AddSubgroup G)
    (f : G → Y) :
    HidesAddSubgroup H f ↔ ∀ x y : G, f x = f y ↔ x +ᵥ (H : Set G) = y +ᵥ (H : Set G) := by
  refine forall₂_congr fun x y ↦ iff_congr Iff.rfl ?_
  rw [QuotientAddGroup.eq, leftAddCoset_eq_iff]

/-- Equivalence of `HidesAddSubgroup` on an abelian group with `x - y ∈ H`. -/
theorem hidesAddSubgroup_iff_sub_mem {G Y : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (f : G → Y) :
    HidesAddSubgroup H f ↔ ∀ x y : G, f x = f y ↔ x - y ∈ H := by
  refine forall₂_congr fun x y ↦ iff_congr Iff.rfl ?_
  rw [QuotientAddGroup.eq, ← neg_mem_iff]
  simp [sub_eq_add_neg, add_comm]

/-- A function hiding `H` is constant on every coset of `H`. -/
theorem HidesAddSubgroup.map_add_of_mem {G Y : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {f : G → Y} (hf : HidesAddSubgroup H f) (r : G) {h : G} (hh : h ∈ H) :
    f (r + h) = f r := by
  rw [(hidesAddSubgroup_iff_sub_mem H f).mp hf]
  simpa using hh

/-- A surjective function hiding `H` induces a bijection `G ⧸ H ≃ Y`. -/
noncomputable def HidesAddSubgroup.quotientEquiv {G Y : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {f : G → Y} (hf : HidesAddSubgroup H f) (hsurj : Function.Surjective f) :
    (G ⧸ H) ≃ Y :=
  let toFun : (G ⧸ H) → Y :=
    Quotient.lift f fun a b hab ↦
      (hf a b).mpr (Quotient.sound hab)
  Equiv.ofBijective toFun
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn' with
      | h a =>
        induction q₂ using Quotient.inductionOn' with
        | h b =>
          exact (hf a b).mp hq,
     fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨(x : G ⧸ H), rfl⟩⟩

/-- When `f : G → Y` is surjective and hides `H`, `|Y| = |G ⧸ H|`. -/
theorem HidesAddSubgroup.card_eq_card_quotient {G Y : Type*} [AddCommGroup G] [Fintype G]
    [Fintype Y] {H : AddSubgroup G} [DecidablePred (· ∈ H)] {f : G → Y}
    (hf : HidesAddSubgroup H f) (hsurj : Function.Surjective f) :
    Fintype.card Y = Fintype.card (G ⧸ H) :=
  (Fintype.card_congr (hf.quotientEquiv hsurj)).symm

/-- When `f : G → Y` is surjective and hides `H`, `|H| * |Y| = |G|`. -/
theorem HidesAddSubgroup.card_mul_card_eq {G Y : Type*} [AddCommGroup G] [Fintype G]
    [Fintype Y] {H : AddSubgroup G} [DecidablePred (· ∈ H)] {f : G → Y}
    (hf : HidesAddSubgroup H f) (hsurj : Function.Surjective f) :
    Fintype.card H * Fintype.card Y = Fintype.card G := by
  rw [hf.card_eq_card_quotient hsurj, mul_comm]
  simpa only [Nat.card_eq_fintype_card] using
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm

/-- When `f : G → Y` is surjective and hides `H`, `|Y| ≤ |G|` (used in Section 4 of
`arXiv:2507.18088` to bound the cost of `S_z`). -/
theorem HidesAddSubgroup.card_le {G Y : Type*} [AddCommGroup G] [Fintype G] [Fintype Y]
    {H : AddSubgroup G} {f : G → Y}
    (hf : HidesAddSubgroup H f) (hsurj : Function.Surjective f) :
    Fintype.card Y ≤ Fintype.card G := by
  classical
  have hmul := hf.card_mul_card_eq hsurj
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
  calc Fintype.card Y = 1 * Fintype.card Y := (one_mul _).symm
    _ ≤ Fintype.card H * Fintype.card Y := Nat.mul_le_mul_right _ hpos
    _ = Fintype.card G := hmul

/-! ### Equations (2)–(4) & (14): Cyclic Decompositions and Coordinate Subgroups -/

/-- The finite abelian group `G = ⨁_{j=1}^k ℤ_{N_j}` represented as dependent tuples
`(x_1, ..., x_k)` with `x_j ∈ ℤ_{N_j}` (Eqs. (2)–(3) of `arXiv:2507.18088`). -/
abbrev CyclicProd (k : ℕ) (N : Fin k → ℕ) : Type :=
  ∀ j : Fin k, ZMod (N j)

/-- Canonical additive isomorphism between `CyclicProd k N` and the Mathlib direct sum
`⨁ j : Fin k, ZMod (N j)`. -/
def cyclicProdEquivDirectSum {k : ℕ} (N : Fin k → ℕ) :
    CyclicProd k N ≃+ ⨁ j : Fin k, ZMod (N j) :=
  (DirectSum.linearEquivFunOnFintype ℤ (Fin k) (fun j ↦ ZMod (N j))).toAddEquiv.symm

/-- Cardinality of `G = ⨁_{j=1}^k ℤ_{N_j}` is `∏ j, N j`. -/
theorem card_cyclicProd {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    Fintype.card (CyclicProd k N) = ∏ j : Fin k, N j := by
  simp [Fintype.card_pi, ZMod.card]

/-- A coordinate-split subgroup `H = ⨁_{j=1}^k ⟨h_j⟩ ≤ ⨁_{j=1}^k ℤ_{N_j}`
(Eq. (4) of `arXiv:2507.18088`). -/
def coordSubgroup {k : ℕ} (N h : Fin k → ℕ) : AddSubgroup (CyclicProd k N) where
  carrier := {x | ∀ j : Fin k, x j ∈ AddSubgroup.zmultiples (h j : ZMod (N j))}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' ha hb j := AddSubgroup.add_mem _ (ha j) (hb j)
  neg_mem' ha j := AddSubgroup.neg_mem _ (ha j)

/-- Membership in `coordSubgroup N h`. -/
theorem mem_coordSubgroup_iff {k : ℕ} (N h : Fin k → ℕ) (x : CyclicProd k N) :
    x ∈ coordSubgroup N h ↔ ∀ j : Fin k, x j ∈ AddSubgroup.zmultiples (h j : ZMod (N j)) :=
  Iff.rfl

/-- In `ZMod n` (`n ≠ 0`), membership in `AddSubgroup.zmultiples a` is equivalent to being a
multiple `q * a` for some `q : ZMod n`. -/
theorem mem_zmultiples_zmod_iff_exists_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    b ∈ AddSubgroup.zmultiples a ↔ ∃ q : ZMod n, q * a = b := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ZMod n), ?_⟩
    change (m : ZMod n) * a = m • a
    rw [zsmul_eq_mul]
  · rintro ⟨q, rfl⟩
    refine ⟨(q.val : ℤ), ?_⟩
    change (q.val : ℤ) • a = q * a
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Computable decidable membership for `coordSubgroup N h`. -/
instance instDecidablePredMemCoordSubgroup {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)] :
    DecidablePred (· ∈ coordSubgroup N h) := fun x ↦
  decidable_of_iff (∀ j : Fin k, ∃ q : ZMod (N j), q * (h j : ZMod (N j)) = x j) <|
    (forall_congr' fun j ↦ (mem_zmultiples_zmod_iff_exists_mul (h j : ZMod (N j)) (x j)).symm).trans
      (mem_coordSubgroup_iff N h x).symm

/-- For `h j ∣ N j`, membership in `coordSubgroup N h` is equivalent to `∀ j, h j ∣ (x j).val`. -/
theorem mem_coordSubgroup_iff_dvd_val {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) (x : CyclicProd k N) :
    x ∈ coordSubgroup N h ↔ ∀ j : Fin k, h j ∣ (x j).val := by
  simp only [mem_coordSubgroup_iff, ZMod.mem_zmultiples_iff_dvd_val (hh _)]

/-- When `h j ∣ N j` and `N j ≠ 0`, each divisor `h j` is positive (`NeZero (h j)`). -/
theorem neZero_of_dvd {a b : ℕ} [NeZero b] (hab : a ∣ b) : NeZero a :=
  ⟨fun h0 ↦ NeZero.ne b (Nat.eq_zero_of_zero_dvd (h0 ▸ hab))⟩

/-- Cardinality of a coordinate subgroup `H = ⨁_{j=1}^k ⟨h_j⟩`:
`|H| = ∏_{j=1}^k (N_j / h_j)` (line 199 of `arXiv:2507.18088`). -/
theorem card_coordSubgroup {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) :
    Fintype.card (coordSubgroup N h) = ∏ j : Fin k, (N j / h j) := by
  let e : coordSubgroup N h ≃ ∀ j : Fin k, {a : ZMod (N j) // h j ∣ a.val} :=
    { toFun := fun x j ↦ ⟨x.1 j, (mem_coordSubgroup_iff_dvd_val N h hh x.1).mp x.2 j⟩
      invFun := fun y ↦ ⟨fun j ↦ (y j).1,
        (mem_coordSubgroup_iff_dvd_val N h hh _).mpr fun j ↦ (y j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_subtype, ZMod.card_filter_dvd_val (hh j)]

/-- **Equation (14) (`decompsY`) of `arXiv:2507.18088`**: for a coordinate subgroup
`H = ⨁_{j=1}^k ⟨h_j⟩` with `h_j ∣ N_j`, the quotient `G ⧸ H` is isomorphic to
`⨁_{j=1}^k ℤ_{h_j}`. -/
noncomputable def quotientCoordSubgroupEquiv {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) :
    (CyclicProd k N ⧸ coordSubgroup N h) ≃+ CyclicProd k h := by
  have : ∀ j, NeZero (h j) := fun j ↦ neZero_of_dvd (hh j)
  let φ : CyclicProd k N →+ CyclicProd k h :=
    { toFun := fun x j ↦ ZMod.castHom (hh j) (ZMod (h j)) (x j)
      map_zero' := by ext j; exact map_zero (ZMod.castHom (hh j) (ZMod (h j)))
      map_add' := fun x y ↦ by ext j; exact map_add (ZMod.castHom (hh j) (ZMod (h j))) (x j) (y j) }
  have hker : φ.ker = coordSubgroup N h := by
    ext x
    simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply,
      mem_coordSubgroup_iff_dvd_val N h hh]
    refine forall_congr' fun j ↦ ?_
    change ZMod.castHom (hh j) (ZMod (h j)) (x j) = 0 ↔ h j ∣ (x j).val
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨fun j ↦ ((y j).val : ZMod (N j)), ?_⟩
    ext j
    change ZMod.castHom (hh j) (ZMod (h j)) ((y j).val : ZMod (N j)) = y j
    rw [map_natCast, ZMod.natCast_zmod_val]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-! ### Definition 2: Generalized Inner Product -/

/-- Least common multiple `M = lcm(N_1, ..., N_k)` of the cyclic factor orders
(Definition 2 of `arXiv:2507.18088`). -/
def groupLCM {k : ℕ} (N : Fin k → ℕ) : ℕ :=
  Finset.univ.lcm N

/-- `groupLCM N` is nonzero whenever every `N j` is nonzero. -/
theorem groupLCM_ne_zero {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    groupLCM N ≠ 0 := by
  rw [groupLCM, Finset.lcm_ne_zero_iff]
  intro j _
  exact NeZero.ne (N j)

/-- `NeZero` instance for `groupLCM N`. -/
instance instNeZeroGroupLCM {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    NeZero (groupLCM N) :=
  ⟨groupLCM_ne_zero N⟩

/-- Each `N j` divides `groupLCM N`. -/
theorem dvd_groupLCM {k : ℕ} (N : Fin k → ℕ) (j : Fin k) : N j ∣ groupLCM N :=
  Finset.dvd_lcm (Finset.mem_univ j)

/-- Weight `α_j = M / N_j` in Definition 2 of `arXiv:2507.18088`. -/
def innerWeight {k : ℕ} (N : Fin k → ℕ) (j : Fin k) : ℕ :=
  groupLCM N / N j

/-- Fundamental identity `α_j * N_j = M`. -/
theorem innerWeight_mul {k : ℕ} (N : Fin k → ℕ) (j : Fin k) :
    innerWeight N j * N j = groupLCM N :=
  Nat.div_mul_cancel (dvd_groupLCM N j)

/-- Each weight `α_j = M / N_j` is nonzero when every `N j` is nonzero. -/
theorem innerWeight_ne_zero {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (j : Fin k) :
    innerWeight N j ≠ 0 := by
  intro h0
  have hmul := innerWeight_mul N j
  rw [h0, zero_mul] at hmul
  exact groupLCM_ne_zero N hmul.symm

/-- **Generalized inner product** on `G = ⨁_{j=1}^k ℤ_{N_j}` (Definition 2, Eq. (5) of
`arXiv:2507.18088`):
`x · y ≡ ∑_{j=1}^k α_j x_j y_j (mod M)` with `M = lcm(N_1, ..., N_k)` and `α_j = M / N_j`. -/
def genInnerProd {k : ℕ} (N : Fin k → ℕ) (x y : CyclicProd k N) : ZMod (groupLCM N) :=
  ∑ j : Fin k, ((innerWeight N j * (x j).val * (y j).val : ℕ) : ZMod (groupLCM N))

private theorem innerWeight_mul_val_natCast {k : ℕ} (N : Fin k → ℕ)
    (j : Fin k) (a b : ℕ) :
    ((innerWeight N j * (a : ZMod (N j)).val * b : ℕ) : ZMod (groupLCM N)) =
      ((innerWeight N j * a * b : ℕ) : ZMod (groupLCM N)) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  have hmod : a % N j ≡ a [MOD N j] := Nat.mod_modEq a (N j)
  have h1 : innerWeight N j * (a % N j) ≡ innerWeight N j * a [MOD innerWeight N j * N j] :=
    Nat.ModEq.mul_left' (innerWeight N j) hmod
  rw [innerWeight_mul N j] at h1
  exact h1.mul_right b

/-- Symmetry of the generalized inner product: `x · y = y · x`. -/
theorem genInnerProd_comm {k : ℕ} (N : Fin k → ℕ) (x y : CyclicProd k N) :
    genInnerProd N x y = genInnerProd N y x := by
  unfold genInnerProd
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- `0 · y = 0`. -/
@[simp]
theorem genInnerProd_zero_left {k : ℕ} (N : Fin k → ℕ)
    (y : CyclicProd k N) : genInnerProd N 0 y = 0 := by
  simp [genInnerProd]

/-- `x · 0 = 0`. -/
@[simp]
theorem genInnerProd_zero_right {k : ℕ} (N : Fin k → ℕ)
    (x : CyclicProd k N) : genInnerProd N x 0 = 0 := by
  rw [genInnerProd_comm, genInnerProd_zero_left]

/-- Additivity in the first argument: `(x₁ + x₂) · y = x₁ · y + x₂ · y`. -/
theorem genInnerProd_add_left {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x₁ x₂ y : CyclicProd k N) :
    genInnerProd N (x₁ + x₂) y = genInnerProd N x₁ y + genInnerProd N x₂ y := by
  unfold genInnerProd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : (x₁ j + x₂ j).val = (((x₁ j).val + (x₂ j).val : ℕ) : ZMod (N j)).val := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [Pi.add_apply, hval, innerWeight_mul_val_natCast, ← Nat.cast_add]
  congr 1
  ring

/-- Additivity in the second argument: `x · (y₁ + y₂) = x · y₁ + x · y₂`. -/
theorem genInnerProd_add_right {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y₁ y₂ : CyclicProd k N) :
    genInnerProd N x (y₁ + y₂) = genInnerProd N x y₁ + genInnerProd N x y₂ := by
  rw [genInnerProd_comm, genInnerProd_add_left, genInnerProd_comm N y₁ x, genInnerProd_comm N y₂ x]

/-- The generalized inner product packaged as an additive homomorphism in the second argument. -/
def genInnerProdHom {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)] (x : CyclicProd k N) :
    CyclicProd k N →+ ZMod (groupLCM N) where
  toFun := genInnerProd N x
  map_zero' := genInnerProd_zero_right N x
  map_add' := genInnerProd_add_right N x

/-- Negation in the second argument: `x · (-y) = -(x · y)`. -/
theorem genInnerProd_neg_right {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) : genInnerProd N x (-y) = -genInnerProd N x y :=
  (genInnerProdHom N x).map_neg y

/-- Negation in the first argument: `(-x) · y = -(x · y)`. -/
theorem genInnerProd_neg_left {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) : genInnerProd N (-x) y = -genInnerProd N x y := by
  rw [genInnerProd_comm, genInnerProd_neg_right, genInnerProd_comm]

/-- Subtraction in the first argument: `(x₁ - x₂) · y = x₁ · y - x₂ · y`. -/
theorem genInnerProd_sub_left {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x₁ x₂ y : CyclicProd k N) :
    genInnerProd N (x₁ - x₂) y = genInnerProd N x₁ y - genInnerProd N x₂ y := by
  rw [sub_eq_add_neg, genInnerProd_add_left, genInnerProd_neg_left, sub_eq_add_neg]

/-- Subtraction in the second argument: `x · (y₁ - y₂) = x · y₁ - x · y₂`. -/
theorem genInnerProd_sub_right {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y₁ y₂ : CyclicProd k N) :
    genInnerProd N x (y₁ - y₂) = genInnerProd N x y₁ - genInnerProd N x y₂ :=
  (genInnerProdHom N x).map_sub y₁ y₂

/-- Evaluation of `genInnerProd` against a single-coordinate vector `Pi.single j a`. -/
theorem genInnerProd_single_right {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x : CyclicProd k N) (j : Fin k) (a : ZMod (N j)) :
    genInnerProd N x (Pi.single j a) =
      ((innerWeight N j * (x j).val * a.val : ℕ) : ZMod (groupLCM N)) := by
  unfold genInnerProd
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Nondegeneracy of the generalized inner product: if `x · y = 0` for all `y ∈ G`, then `x = 0`. -/
theorem eq_zero_of_forall_genInnerProd_eq_zero {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    {x : CyclicProd k N} (hx : ∀ y : CyclicProd k N, genInnerProd N x y = 0) :
    x = 0 := by
  ext j
  have h1 := hx (Pi.single j (1 : ZMod (N j)))
  rw [genInnerProd_single_right] at h1
  by_cases hNj : N j = 1
  · have hlt : (x j).val < 1 := Nat.lt_of_lt_of_eq (ZMod.val_lt (x j)) hNj
    have hval0 : (x j).val = 0 := by omega
    rw [← ZMod.natCast_zmod_val (x j), hval0, Nat.cast_zero, Pi.zero_apply]
  · have h1val : (1 : ZMod (N j)).val = 1 := by
      have : Fact (1 < N j) := ⟨Nat.lt_of_le_of_ne (NeZero.pos (N j)) (Ne.symm hNj)⟩
      exact ZMod.val_one (N j)
    rw [h1val, mul_one, ZMod.natCast_eq_zero_iff] at h1
    rw [← innerWeight_mul N j] at h1
    have hdvd : N j ∣ (x j).val :=
      (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (innerWeight_ne_zero N j))).mp h1
    have hval0 : (x j).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (x j))
    rw [← ZMod.natCast_zmod_val (x j), hval0, Nat.cast_zero, Pi.zero_apply]

/-- **Character factorization bridge**: the standard additive character on `ℤ_M` evaluated at the
generalized inner product `x · y` equals the product of the cyclic characters
`∏ j, ω_{N_j}^{x_j y_j}`. -/
theorem stdAddChar_genInnerProd_eq_prod {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (x y : CyclicProd k N) :
    ZMod.stdAddChar (genInnerProd N x y) = ∏ j : Fin k, ZMod.stdAddChar (x j * y j) := by
  have hsum : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod (groupLCM N)),
      ZMod.stdAddChar (∑ j ∈ s, g j) = ∏ j ∈ s, ZMod.stdAddChar (g j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  unfold genInnerProd
  rw [hsum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hxy : x j * y j = (((x j).val * (y j).val : ℕ) : ZMod (N j)) := by simp
  rw [hxy, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.toCircle_natCast]
  congr 1
  have hw : (innerWeight N j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (innerWeight_ne_zero N j)
  have hN : (N j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N j))
  have hM : (groupLCM N : ℂ) = (innerWeight N j : ℂ) * (N j : ℂ) := by
    exact_mod_cast (innerWeight_mul N j).symm
  push_cast
  rw [hM]
  field_simp

/-! ### Definition 3: Orthogonal Subgroup and Duality -/

/-- **The orthogonal subgroup** `H⊥ = {x ∈ G | ∀ y ∈ H, x · y = 0}`
(Definition 3, Eq. (6) of `arXiv:2507.18088`). -/
def orthogonalSubgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) : AddSubgroup (CyclicProd k N) where
  carrier := {x | ∀ y ∈ H, genInnerProd N x y = 0}
  zero_mem' y _ := genInnerProd_zero_left N y
  add_mem' hx₁ hx₂ y hy := by rw [genInnerProd_add_left, hx₁ y hy, hx₂ y hy, add_zero]
  neg_mem' hx y hy := by rw [genInnerProd_neg_left, hx y hy, neg_zero]

/-- Membership characterization for `orthogonalSubgroup N H`. -/
theorem mem_orthogonalSubgroup_iff {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) (x : CyclicProd k N) :
    x ∈ orthogonalSubgroup N H ↔ ∀ y ∈ H, genInnerProd N x y = 0 :=
  Iff.rfl

/-- Computable decidable membership in `orthogonalSubgroup N H` given decidable membership
in `H`. -/
instance instDecidablePredMemOrthogonalSubgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] :
    DecidablePred (· ∈ orthogonalSubgroup N H) := fun x ↦
  decidable_of_iff (∀ y : CyclicProd k N, y ∈ H → genInnerProd N x y = 0)
    (mem_orthogonalSubgroup_iff N H x).symm

/-- **Character orthogonality over an arbitrary subgroup** `H ≤ G`:
`∑_{y ∈ H} ω_M^{x · y} = |H|` if `x ∈ H⊥`, and `0` otherwise. -/
theorem sum_stdAddChar_genInnerProd_subgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] (x : CyclicProd k N) :
    ∑ y : H, ZMod.stdAddChar (genInnerProd N x y.1) =
      if x ∈ orthogonalSubgroup N H then (Fintype.card H : ℂ) else 0 := by
  split_ifs with hx
  · have h1 : ∀ y : H, ZMod.stdAddChar (genInnerProd N x y.1) = 1 := fun y ↦ by
      rw [(mem_orthogonalSubgroup_iff N H x).mp hx y.1 y.2, AddChar.map_zero_eq_one]
    simp [h1]
  · rw [mem_orthogonalSubgroup_iff] at hx
    push Not at hx
    obtain ⟨y₀, hy₀, hne⟩ := hx
    have hchar : ZMod.stdAddChar (genInnerProd N x y₀) ≠ 1 := by
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := groupLCM N))] at h1
      exact hne (ZMod.injective_stdAddChar h1)
    refine eq_zero_of_mul_eq_self_left hchar ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (⟨y₀, hy₀⟩ : H)) _ _ fun y ↦ ?_
    simp only [Equiv.coe_addRight, AddSubgroup.coe_add, genInnerProd_add_right,
      AddChar.map_add_eq_mul, mul_comm]

/-- Character sum over all of `G`: `∑_{x ∈ G} ω_M^{x · y} = |G|` if `y = 0`, else `0`. -/
theorem sum_stdAddChar_genInnerProd_univ {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (y : CyclicProd k N) :
    ∑ x : CyclicProd k N, ZMod.stdAddChar (genInnerProd N x y) =
      if y = 0 then (Fintype.card (CyclicProd k N) : ℂ) else 0 := by
  split_ifs with hy
  · subst hy
    simp
  · have hne : ∃ x : CyclicProd k N, genInnerProd N x y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (eq_zero_of_forall_genInnerProd_eq_zero N fun x ↦ by
        rw [genInnerProd_comm]; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hne
    have hchar : ZMod.stdAddChar (genInnerProd N x₀ y) ≠ 1 := by
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := groupLCM N))] at h1
      exact hx₀ (ZMod.injective_stdAddChar h1)
    refine eq_zero_of_mul_eq_self_left hchar ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun x ↦ ?_
    simp [genInnerProd_add_left, AddChar.map_add_eq_mul, mul_comm]

/-- **Cardinality duality** for any subgroup `H ≤ G`: `|H| * |H⊥| = |G|`. -/
theorem card_mul_card_orthogonalSubgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] :
    Fintype.card H * Fintype.card (orthogonalSubgroup N H) =
      Fintype.card (CyclicProd k N) := by
  have hdouble :
      (∑ x : CyclicProd k N, ∑ y : H, ZMod.stdAddChar (genInnerProd N x y.1)) =
        (∑ y : H, ∑ x : CyclicProd k N, ZMod.stdAddChar (genInnerProd N x y.1)) :=
    Finset.sum_comm
  have hlhs :
      (∑ x : CyclicProd k N, ∑ y : H, ZMod.stdAddChar (genInnerProd N x y.1)) =
        (Fintype.card H : ℂ) * (Fintype.card (orthogonalSubgroup N H) : ℂ) := by
    simp only [sum_stdAddChar_genInnerProd_subgroup, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    exact (Fintype.card_subtype (· ∈ orthogonalSubgroup N H)).symm
  have hrhs :
      (∑ y : H, ∑ x : CyclicProd k N, ZMod.stdAddChar (genInnerProd N x y.1)) =
        (Fintype.card (CyclicProd k N) : ℂ) := by
    simp only [sum_stdAddChar_genInnerProd_univ]
    rw [Finset.sum_eq_single (0 : H)]
    · simp
    · intro y _ hy
      have hy1 : y.1 ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
      simp [hy1]
    · intro h0
      exact absurd (Finset.mem_univ (0 : H)) h0
  have hC : ((Fintype.card H * Fintype.card (orthogonalSubgroup N H) : ℕ) : ℂ) =
      (Fintype.card (CyclicProd k N) : ℂ) := by
    push_cast
    rw [← hlhs, hdouble, hrhs]
  exact Nat.cast_injective hC

/-- Every element of `H` lies in `(H⊥)⊥`. -/
theorem le_orthogonalSubgroup_orthogonalSubgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) :
    H ≤ orthogonalSubgroup N (orthogonalSubgroup N H) := by
  intro x hx y hy
  rw [genInnerProd_comm]
  exact hy x hx

/-- **Biduality** `(H⊥)⊥ = H` for every subgroup `H ≤ G`. -/
theorem orthogonalSubgroup_orthogonalSubgroup {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) :
    orthogonalSubgroup N (orthogonalSubgroup N H) = H := by
  classical
  have hle := le_orthogonalSubgroup_orthogonalSubgroup N H
  have hcard1 := card_mul_card_orthogonalSubgroup N H
  have hcard2 := card_mul_card_orthogonalSubgroup N (orthogonalSubgroup N H)
  have hpos : 0 < Fintype.card (orthogonalSubgroup N H) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, (orthogonalSubgroup N H).zero_mem⟩⟩
  have hcard_eq :
      Fintype.card (orthogonalSubgroup N (orthogonalSubgroup N H)) = Fintype.card H := by
    have hmul :
        Fintype.card (orthogonalSubgroup N H) *
          Fintype.card (orthogonalSubgroup N (orthogonalSubgroup N H)) =
        Fintype.card (orthogonalSubgroup N H) * Fintype.card H := by
      rw [hcard2, mul_comm, hcard1]
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hfin_eq :
      (Finset.univ.filter (· ∈ H)) =
        (Finset.univ.filter (· ∈ orthogonalSubgroup N (orthogonalSubgroup N H))) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hle hx
    · rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard_eq]
  ext x
  have hmem := Finset.ext_iff.mp hfin_eq x
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem.symm

/-- **Linear-system recovery of `H` from any generating set `S` of `H⊥`** (Section 3, line 268 of
`arXiv:2507.18088`): if `AddSubgroup.closure S = H⊥`, then `x ∈ H ↔ ∀ s ∈ S, x · s = 0`. -/
theorem mem_iff_forall_genInnerProd_eq_zero_of_closure_eq {k : ℕ} (N : Fin k → ℕ)
    [∀ j, NeZero (N j)] (H : AddSubgroup (CyclicProd k N)) (S : Set (CyclicProd k N))
    (hS : AddSubgroup.closure S = orthogonalSubgroup N H) (x : CyclicProd k N) :
    x ∈ H ↔ ∀ s ∈ S, genInnerProd N x s = 0 := by
  rw [← orthogonalSubgroup_orthogonalSubgroup N H, mem_orthogonalSubgroup_iff, ← hS]
  constructor
  · intro hx s hs
    exact hx s (AddSubgroup.subset_closure hs)
  · intro hx y hy
    refine AddSubgroup.closure_induction (p := fun y _ ↦ genInnerProd N x y = 0)
      (fun s hs ↦ hx s hs) (genInnerProd_zero_right N x)
      (fun a b _ _ ha hb ↦ by rw [genInnerProd_add_right, ha, hb, add_zero])
      (fun a _ ha ↦ by rw [genInnerProd_neg_right, ha, neg_zero]) hy

/-! ### Lemma 1 (`lem:H_perp`): Explicit Formula for `(coordSubgroup N h)⊥` -/

/-- **Lemma 1 (`\label{lem:H_perp}`, Eq. (7) of `arXiv:2507.18088`)**:
for `G = ⨁_{j=1}^k ℤ_{N_j}` and `H = ⨁_{j=1}^k ⟨h_j⟩` with positive divisors `h_j ∣ N_j`,
`H⊥ = { (t_1 N_1 / h_1, ..., t_k N_k / h_k) ∈ G | 0 ≤ t_j < h_j for all j }`. -/
theorem lem_H_perp {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)] (hh : ∀ j, h j ∣ N j) :
    (orthogonalSubgroup N (coordSubgroup N h) : Set (CyclicProd k N)) =
      {x : CyclicProd k N | ∃ t : Fin k → ℕ, (∀ j, t j < h j) ∧
        ∀ j, x j = ((t j * (N j / h j) : ℕ) : ZMod (N j))} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_orthogonalSubgroup_iff]
  constructor
  · intro hx
    have hdvd : ∀ j : Fin k, N j / h j ∣ (x j).val := by
      intro j
      have hgen_mem : Pi.single j (h j : ZMod (N j)) ∈ coordSubgroup N h := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp [AddSubgroup.mem_zmultiples]
        · simp [Pi.single_eq_of_ne hij]
      have horth := hx _ hgen_mem
      rw [genInnerProd_single_right] at horth
      have hcast :
          ((innerWeight N j * (x j).val * (h j : ZMod (N j)).val : ℕ) : ZMod (groupLCM N)) =
            ((innerWeight N j * (x j).val * h j : ℕ) : ZMod (groupLCM N)) := by
        have := innerWeight_mul_val_natCast N j (h j) (x j).val
        simpa only [mul_assoc, mul_left_comm, mul_comm] using this
      rw [hcast, ZMod.natCast_eq_zero_iff, ← innerWeight_mul N j, mul_assoc] at horth
      have hNj : N j ∣ (x j).val * h j :=
        (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (innerWeight_ne_zero N j))).mp horth
      have hhpos : 0 < h j :=
        Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j)))
      rw [mul_comm] at hNj
      exact (Nat.div_dvd_iff_dvd_mul (hh j) hhpos).mpr hNj
    refine ⟨fun j ↦ (x j).val / (N j / h j), fun j ↦ ?_, fun j ↦ ?_⟩
    · have hhpos : 0 < h j :=
        Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j)))
      have hdpos : 0 < N j / h j := Nat.div_pos (Nat.le_of_dvd (NeZero.pos (N j)) (hh j)) hhpos
      rw [Nat.div_lt_iff_lt_mul hdpos, Nat.mul_div_cancel' (hh j)]
      exact ZMod.val_lt (x j)
    · rw [Nat.div_mul_cancel (hdvd j), ZMod.natCast_zmod_val]
  · rintro ⟨t, _, hxt⟩ y hy
    have hydvd := (mem_coordSubgroup_iff_dvd_val N h hh y).mp hy
    unfold genInnerProd
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨q, hq⟩ := hydvd j
    have hxval :
        ((innerWeight N j * (x j).val * (y j).val : ℕ) : ZMod (groupLCM N)) =
          ((innerWeight N j * (t j * (N j / h j)) * (h j * q) : ℕ) : ZMod (groupLCM N)) := by
      rw [hxt j, hq]
      exact innerWeight_mul_val_natCast N j (t j * (N j / h j)) (h j * q)
    rw [hxval, ZMod.natCast_eq_zero_iff]
    have hmul :
        innerWeight N j * (t j * (N j / h j)) * (h j * q) =
          groupLCM N * (t j * q) := by
      have h1 : N j / h j * h j = N j := Nat.div_mul_cancel (hh j)
      have h2 : innerWeight N j * N j = groupLCM N := innerWeight_mul N j
      calc innerWeight N j * (t j * (N j / h j)) * (h j * q)
          = (innerWeight N j * (N j / h j * h j)) * (t j * q) := by ring
        _ = (innerWeight N j * N j) * (t j * q) := by rw [h1]
        _ = groupLCM N * (t j * q) := by rw [h2]
    rw [hmul]
    exact dvd_mul_right _ _

/-- Equivalent divisibility characterization of `(coordSubgroup N h)⊥`:
`x ∈ H⊥ ↔ ∀ j, (N j / h j) ∣ (x j).val`. -/
theorem mem_orthogonalSubgroup_coordSubgroup_iff {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) (x : CyclicProd k N) :
    x ∈ orthogonalSubgroup N (coordSubgroup N h) ↔ ∀ j : Fin k, N j / h j ∣ (x j).val := by
  have hset := Set.ext_iff.mp (lem_H_perp N h hh) x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq] at hset
  rw [hset]
  constructor
  · rintro ⟨t, ht, hxt⟩ j
    have hhpos : 0 < h j :=
      Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j)))
    have hdpos : 0 < N j / h j := Nat.div_pos (Nat.le_of_dvd (NeZero.pos (N j)) (hh j)) hhpos
    have hlt : t j * (N j / h j) < N j := by
      calc t j * (N j / h j) < h j * (N j / h j) := Nat.mul_lt_mul_of_pos_right (ht j) hdpos
        _ = N j := Nat.mul_div_cancel' (hh j)
    rw [hxt j, ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_left _ _
  · intro hdvd
    refine ⟨fun j ↦ (x j).val / (N j / h j), fun j ↦ ?_, fun j ↦ ?_⟩
    · have hhpos : 0 < h j :=
        Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j)))
      have hdpos : 0 < N j / h j := Nat.div_pos (Nat.le_of_dvd (NeZero.pos (N j)) (hh j)) hhpos
      rw [Nat.div_lt_iff_lt_mul hdpos, Nat.mul_div_cancel' (hh j)]
      exact ZMod.val_lt (x j)
    · rw [Nat.div_mul_cancel (hdvd j), ZMod.natCast_zmod_val]

/-- Cardinality of `(coordSubgroup N h)⊥` is `∏ j, h j`. -/
theorem card_orthogonalSubgroup_coordSubgroup {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) :
    Fintype.card (orthogonalSubgroup N (coordSubgroup N h)) = ∏ j : Fin k, h j := by
  have hmul := card_mul_card_orthogonalSubgroup N (coordSubgroup N h)
  rw [card_coordSubgroup N h hh, card_cyclicProd N] at hmul
  have hprod : (∏ j : Fin k, (N j / h j)) * (∏ j : Fin k, h j) = ∏ j : Fin k, N j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Nat.div_mul_cancel (hh j)
  have hpos : 0 < ∏ j : Fin k, (N j / h j) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    have hhpos : 0 < h j :=
      Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne (N j) (Nat.eq_zero_of_zero_dvd (h0 ▸ hh j)))
    exact Nat.div_pos (Nat.le_of_dvd (NeZero.pos (N j)) (hh j)) hhpos
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hprod.symm)

/-! ### Explicit Classical Recovery of Coordinate Generators from `H⊥` -/

/-- Classical recovery of the `j`-th generator `h_j` of a coordinate subgroup `H = ⨁ ⟨h_j⟩`
from a finite list `S` of samples in `H⊥`: `h_j = N_j / gcd(N_j, {s_j.val | s ∈ S})`. -/
def recoverCoordGenerators {k : ℕ} (N : Fin k → ℕ) (S : List (CyclicProd k N)) (j : Fin k) : ℕ :=
  N j / S.foldl (fun acc s ↦ Nat.gcd acc (s j).val) (N j)

private theorem foldl_gcd_dvd_left {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc s ↦ Nat.gcd acc (f s)) a ∣ a := by
  induction l generalizing a with
  | nil => exact dvd_refl a
  | cons x xs ih =>
    exact dvd_trans (ih (Nat.gcd a (f x))) (Nat.gcd_dvd_left a (f x))

private theorem foldl_gcd_dvd_mem {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    ∀ x ∈ l, l.foldl (fun acc s ↦ Nat.gcd acc (f s)) a ∣ f x := by
  induction l generalizing a with
  | nil => intro _ hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxs
    · exact dvd_trans (foldl_gcd_dvd_left f ys (Nat.gcd a (f x))) (Nat.gcd_dvd_right a (f x))
    · exact ih (Nat.gcd a (f y)) x hxs

private theorem dvd_foldl_gcd {α : Type*} (f : α → ℕ) (l : List α) (a d : ℕ)
    (ha : d ∣ a) (hl : ∀ x ∈ l, d ∣ f x) :
    d ∣ l.foldl (fun acc s ↦ Nat.gcd acc (f s)) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih (Nat.gcd a (f y)) (Nat.dvd_gcd ha (hl y List.mem_cons_self))
      (fun x hx ↦ hl x (List.mem_cons_of_mem y hx))

/-- Whenever a finite list `S` of samples generates `(coordSubgroup N h)⊥`,
`recoverCoordGenerators N S` recovers the exact generators `h` coordinatewise. -/
theorem recoverCoordGenerators_eq {k : ℕ} (N h : Fin k → ℕ) [∀ j, NeZero (N j)]
    (hh : ∀ j, h j ∣ N j) (S : List (CyclicProd k N))
    (hgen : AddSubgroup.closure {s | s ∈ S} = orthogonalSubgroup N (coordSubgroup N h))
    (j : Fin k) :
    recoverCoordGenerators N S j = h j := by
  set g := S.foldl (fun acc s ↦ Nat.gcd acc (s j).val) (N j)
  set d := N j / h j
  have hd_dvd_N : d ∣ N j := Nat.div_dvd_of_dvd (hh j)
  have hd_dvd_g : d ∣ g := by
    refine dvd_foldl_gcd (fun s : CyclicProd k N ↦ (s j).val) S (N j) d hd_dvd_N ?_
    intro s hs
    have hs_mem : s ∈ orthogonalSubgroup N (coordSubgroup N h) := by
      rw [← hgen]
      exact AddSubgroup.subset_closure hs
    exact (mem_orthogonalSubgroup_coordSubgroup_iff N h hh s).mp hs_mem j
  have hg_dvd_N : g ∣ N j := foldl_gcd_dvd_left (fun s : CyclicProd k N ↦ (s j).val) S (N j)
  have hg_dvd_mem : ∀ s ∈ S, g ∣ (s j).val :=
    foldl_gcd_dvd_mem (fun s : CyclicProd k N ↦ (s j).val) S (N j)
  have hsingle_mem : Pi.single j (d : ZMod (N j)) ∈ orthogonalSubgroup N (coordSubgroup N h) := by
    rw [mem_orthogonalSubgroup_coordSubgroup_iff N h hh]
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp only [Pi.single_eq_same]
      have hd_le : d ≤ N i := Nat.div_le_self (N i) (h i)
      rcases eq_or_lt_of_le hd_le with hEq | hLt
      · rw [hEq, ZMod.natCast_self, ZMod.val_zero]
        exact dvd_zero _
      · rw [ZMod.val_natCast_of_lt hLt]
    · simp [Pi.single_eq_of_ne hij]
  have hmem_closure : Pi.single j (d : ZMod (N j)) ∈ AddSubgroup.closure {s | s ∈ S} := by
    rw [hgen]; exact hsingle_mem
  have hg_dvd_coord :
      ∀ y ∈ AddSubgroup.closure {s | s ∈ S}, y j ∈ AddSubgroup.zmultiples (g : ZMod (N j)) := by
    intro y hy
    refine AddSubgroup.closure_induction
      (p := fun y _ ↦ y j ∈ AddSubgroup.zmultiples (g : ZMod (N j)))
      (fun s hs ↦ (ZMod.mem_zmultiples_iff_dvd_val hg_dvd_N (s j)).mpr (hg_dvd_mem s hs))
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using AddSubgroup.add_mem _ ha hb)
      (fun a _ ha ↦ by simpa using AddSubgroup.neg_mem _ ha) hy
  have hg_dvd_d_val : g ∣ (d : ZMod (N j)).val := by
    have h1 := hg_dvd_coord _ hmem_closure
    simpa only [Pi.single_eq_same, ZMod.mem_zmultiples_iff_dvd_val hg_dvd_N] using h1
  have hg_dvd_d : g ∣ d := by
    have hd_le : d ≤ N j := Nat.div_le_self (N j) (h j)
    rcases eq_or_lt_of_le hd_le with hEq | hLt
    · rw [hEq]; exact hg_dvd_N
    · rwa [ZMod.val_natCast_of_lt hLt] at hg_dvd_d_val
  have hgd : g = d := Nat.dvd_antisymm hg_dvd_d hd_dvd_g
  rw [recoverCoordGenerators]
  change N j / g = h j
  rw [hgd]
  exact Nat.div_div_self (hh j) (NeZero.ne (N j))

/-! ### Formalization Notes: Compiling Counterexamples to Two Subtle Source Remarks -/

/-- **Formalization note 1a** (`main.tex:102-107`, Eq. `\eqref{decompsH}`): for a fixed cyclic
decomposition `G = ℤ_2 × ℤ_2`, the diagonal subgroup `H = {(0,0), (1,1)}` is not of the coordinate
form `⟨h_1⟩ × ⟨h_2⟩`. -/
theorem exists_subgroup_not_coordSubgroup :
    ∃ H : AddSubgroup (CyclicProd 2 (fun _ ↦ 2)),
      ∀ h : Fin 2 → ℕ, H ≠ coordSubgroup (fun _ ↦ 2) h := by
  let diag : CyclicProd 2 (fun _ ↦ 2) := fun _ ↦ (1 : ZMod 2)
  refine ⟨AddSubgroup.zmultiples diag, fun h heq ↦ ?_⟩
  have hmem : diag ∈ coordSubgroup (fun _ ↦ 2) h := heq ▸ AddSubgroup.mem_zmultiples diag
  have h10 : (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) ∈
      coordSubgroup (fun _ ↦ 2) h := by
    intro j
    fin_cases j
    · simpa [diag] using hmem 0
    · exact AddSubgroup.zero_mem _
  have h10_diag :
      (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) ∈ AddSubgroup.zmultiples diag :=
    heq.symm ▸ h10
  obtain ⟨m, hm⟩ := h10_diag
  have h0 : (m : ℤ) • (1 : ZMod 2) = 1 := congrFun hm 0
  have h1 : (m : ℤ) • (1 : ZMod 2) = 0 := congrFun hm 1
  rw [h0] at h1
  exact one_ne_zero h1

/-- **Formalization note 1b** (`main.tex:102-107`, Eq. `\eqref{decompsH}`): even allowing an
arbitrary additive isomorphism `e : (ℤ_8 × ℤ_2) ≃+ ⨁_{j=1}^k ℤ_{N_j}` with `N_j ≥ 1`, the
subgroup `H = ⟨(2, 1)⟩ ≤ ℤ_8 × ℤ_2` cannot be carried to any coordinate-split subgroup
`coordSubgroup N h`. -/
theorem exists_subgroup_not_splittable_any_cyclic_decomp :
    ∃ (H : AddSubgroup (ZMod 8 × ZMod 2)),
      ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (h : Fin k → ℕ)
        (e : (ZMod 8 × ZMod 2) ≃+ CyclicProd k N),
        AddSubgroup.map e.toAddMonoidHom H ≠ coordSubgroup N h := by
  classical
  let g0 : ZMod 8 × ZMod 2 := (2, 1)
  refine ⟨AddSubgroup.zmultiples g0, fun k N _ h e heq ↦ ?_⟩
  have h2g0_ne : (2 : ℕ) • g0 ≠ 0 := by decide
  have h4g0 : (4 : ℕ) • g0 = 0 := by decide
  have hcardH : Fintype.card (AddSubgroup.zmultiples g0) = 4 := by
    have hord : addOrderOf g0 = 4 := by
      rw [addOrderOf_eq_iff (by norm_num)]
      refine ⟨h4g0, fun m hm hpos ↦ ?_⟩
      interval_cases m <;> decide
    simpa [Fintype.card_zmultiples] using hord
  have hmap_card : Fintype.card (coordSubgroup N h) = 4 := by
    let f : AddSubgroup.zmultiples g0 → coordSubgroup N h :=
      fun x ↦ ⟨e x.1, heq ▸ ⟨x.1, x.2, rfl⟩⟩
    have hbij : Function.Bijective f :=
      ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ by
         have hy' : y ∈ AddSubgroup.map e.toAddMonoidHom (AddSubgroup.zmultiples g0) :=
           heq.symm ▸ hy
         obtain ⟨x, hx, hxy⟩ := hy'
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    rw [← Fintype.card_of_bijective hbij, hcardH]
  have heg0_mem : e g0 ∈ coordSubgroup N h := by
    rw [← heq]
    exact ⟨g0, AddSubgroup.mem_zmultiples g0, rfl⟩
  have h2eg0_ne : (2 : ℕ) • e g0 ≠ 0 := by
    intro h0
    apply h2g0_ne
    apply e.injective
    rw [map_nsmul, h0, map_zero]
  have hex_j0 : ∃ j₀ : Fin k, (2 : ℕ) • (e g0 j₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h2eg0_ne
    ext j
    exact hall j
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have h4eg0_j0 : (4 : ℕ) • (e g0 j₀) = 0 := by
    have h4e : (4 : ℕ) • e g0 = 0 := by rw [← map_nsmul, h4g0, map_zero]
    exact congrFun h4e j₀
  have hord_j0 : addOrderOf (e g0 j₀) = 4 := by
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨h4eg0_j0, fun m hm hpos ↦ ?_⟩
    interval_cases m
    · intro h1
      rw [one_nsmul] at h1
      apply hj₀
      rw [h1, smul_zero]
    · exact hj₀
    · intro h3
      have h1 : e g0 j₀ = 0 := by
        have hsub : (4 : ℕ) • e g0 j₀ - (3 : ℕ) • e g0 j₀ = 0 := by
          rw [h4eg0_j0, h3, sub_self]
        have h43 : (4 : ℕ) • e g0 j₀ - (3 : ℕ) • e g0 j₀ = e g0 j₀ := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_left]
        exact h43.symm.trans hsub
      apply hj₀
      rw [h1, smul_zero]
  have hcoord_card :
      Fintype.card (coordSubgroup N h) =
        ∏ j : Fin k, Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j))) := by
    let e' : coordSubgroup N h ≃ ∀ j : Fin k, AddSubgroup.zmultiples (h j : ZMod (N j)) :=
      { toFun := fun x j ↦ ⟨x.1 j, x.2 j⟩
        invFun := fun y ↦ ⟨fun j ↦ (y j).1, fun j ↦ (y j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e', Fintype.card_pi]
  have hj₀_ge : 4 ≤ Fintype.card (AddSubgroup.zmultiples (h j₀ : ZMod (N j₀))) := by
    have hle : AddSubgroup.zmultiples (e g0 j₀) ≤ AddSubgroup.zmultiples (h j₀ : ZMod (N j₀)) :=
      AddSubgroup.zmultiples_le.mpr (heg0_mem j₀)
    have hcard_le := AddSubgroup.card_le_of_le hle
    simpa [Fintype.card_zmultiples, hord_j0] using hcard_le
  have hother_eq_one :
      ∀ j : Fin k, j ≠ j₀ → Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j))) = 1 := by
    intro j hj
    by_contra hne1
    have hge2 : 2 ≤ Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j))) := by
      have hpos : 0 < Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j))) :=
        Fintype.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
      omega
    have hprod_ge :
        Fintype.card (AddSubgroup.zmultiples (h j₀ : ZMod (N j₀))) *
          Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j))) ≤
        ∏ i : Fin k, Fintype.card (AddSubgroup.zmultiples (h i : ZMod (N i))) := by
      have hsub : ({j₀, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      calc Fintype.card (AddSubgroup.zmultiples (h j₀ : ZMod (N j₀))) *
            Fintype.card (AddSubgroup.zmultiples (h j : ZMod (N j)))
          = ∏ i ∈ ({j₀, j} : Finset (Fin k)),
              Fintype.card (AddSubgroup.zmultiples (h i : ZMod (N i))) := by
            rw [Finset.prod_pair (Ne.symm hj)]
        _ ≤ ∏ i : Fin k, Fintype.card (AddSubgroup.zmultiples (h i : ZMod (N i))) := by
            refine Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ ↦ ?_
            exact Fintype.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
    rw [← hcoord_card, hmap_card] at hprod_ge
    nlinarith
  have heg0_other : ∀ j : Fin k, j ≠ j₀ → e g0 j = 0 := by
    intro j hj
    have hsub : Subsingleton (AddSubgroup.zmultiples (h j : ZMod (N j))) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hother_eq_one j hj])
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨e g0 j, heg0_mem j⟩ : AddSubgroup.zmultiples (h j : ZMod (N j))) 0)
  have h2g0_eq : (2 : ℕ) • g0 = (4 : ℕ) • ((1, 0) : ZMod 8 × ZMod 2) := by decide
  have h24 : (2 : ℕ) • (e g0 j₀) = (4 : ℕ) • (e (1, 0) j₀) := by
    have h := congrArg e h2g0_eq
    rw [map_nsmul, map_nsmul] at h
    exact congrFun h j₀
  have hex_half : ∃ w : ZMod (N j₀), (2 : ℕ) • w = e g0 j₀ := by
    have h4dvd : 4 ∣ N j₀ := by
      rw [← hord_j0]
      simpa [ZMod.card] using addOrderOf_dvd_card (x := e g0 j₀)
    have h8dvd : 8 ∣ N j₀ := by
      have h8u : (8 : ℕ) • (e (1, 0) j₀) = 0 := by
        calc (8 : ℕ) • (e (1, 0) j₀) = (2 : ℕ) • ((4 : ℕ) • (e (1, 0) j₀)) := by
              rw [← mul_nsmul]
          _ = (2 : ℕ) • ((2 : ℕ) • (e g0 j₀)) := by rw [← h24]
          _ = (4 : ℕ) • (e g0 j₀) := by rw [← mul_nsmul]
          _ = 0 := h4eg0_j0
      have h4u_ne : (4 : ℕ) • (e (1, 0) j₀) ≠ 0 := by rw [← h24]; exact hj₀
      have hord_dvd_8 : addOrderOf (e (1, 0) j₀) ∣ 8 := addOrderOf_dvd_of_nsmul_eq_zero h8u
      have hord_ndvd_4 : ¬ addOrderOf (e (1, 0) j₀) ∣ 4 := fun hd ↦
        h4u_ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)
      have hord_eq_8 : addOrderOf (e (1, 0) j₀) = 8 := by
        have hle8 : addOrderOf (e (1, 0) j₀) ≤ 8 := Nat.le_of_dvd (by norm_num) hord_dvd_8
        have hpos : 0 < addOrderOf (e (1, 0) j₀) :=
          addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _)
        interval_cases hm : addOrderOf (e (1, 0) j₀) <;> simp_all
      rw [← hord_eq_8]
      simpa [ZMod.card] using addOrderOf_dvd_card (x := e (1, 0) j₀)
    have hdvd_val : N j₀ / 4 ∣ (e g0 j₀).val := by
      have h0 : ((4 * (e g0 j₀).val : ℕ) : ZMod (N j₀)) = 0 := by
        simpa [nsmul_eq_mul] using h4eg0_j0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact (Nat.div_dvd_iff_dvd_mul h4dvd (by norm_num)).mpr h0
    have h2dvd_q : 2 ∣ N j₀ / 4 := by
      obtain ⟨r, hr⟩ := h8dvd
      rw [hr]
      refine ⟨r, ?_⟩
      omega
    have h2dvd_val : 2 ∣ (e g0 j₀).val := dvd_trans h2dvd_q hdvd_val
    obtain ⟨m, hm⟩ := h2dvd_val
    refine ⟨(m : ZMod (N j₀)), ?_⟩
    rw [← ZMod.natCast_zmod_val (e g0 j₀), hm, Nat.cast_mul, nsmul_eq_mul, Nat.cast_ofNat]
  obtain ⟨w, hw⟩ := hex_half
  have heg0_even : e g0 = (2 : ℕ) • Pi.single j₀ w := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [hw]
    · simp [heg0_other j hj, Pi.single_eq_of_ne hj]
  have hg0_even : g0 = (2 : ℕ) • e.symm (Pi.single j₀ w) := by
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply, heg0_even]
  have h2nd := congrArg Prod.snd hg0_even
  change (1 : ZMod 2) = (2 : ℕ) • (e.symm (Pi.single j₀ w)).2 at h2nd
  have h2z : (2 : ℕ) • (e.symm (Pi.single j₀ w)).2 = (0 : ZMod 2) := by
    rw [nsmul_eq_mul]
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [Nat.cast_ofNat, h20, zero_mul]
  rw [h2z] at h2nd
  exact one_ne_zero h2nd

/-- **Formalization note 2** (`main.tex:108, 131-137`, Lemma `\ref{lem:H_perp}`):
for the trivial subgroup `H = {0} ≤ ℤ_2`, taking `h_1 = 0` (the literal smallest nonnegative
integer generating `{0}` in `ℤ_2`) makes the index set `{t : ℕ | t < h_1}` empty whereas
`H⊥ = ℤ_2` is nonempty (`0 ∈ H⊥`). Taking the smallest positive divisor `h_1 = 2 = N_1` makes
`lem_H_perp` hold for all coordinate subgroups, including trivial factors. -/
theorem nonneg_zero_generator_breaks_lem_H_perp :
    let N : Fin 1 → ℕ := fun _ ↦ 2
    let H : AddSubgroup (CyclicProd 1 N) := coordSubgroup N (fun _ ↦ 0)
    (0 : CyclicProd 1 N) ∈ orthogonalSubgroup N H ∧
      ¬∃ t : Fin 1 → ℕ, (∀ j, t j < (fun _ : Fin 1 ↦ 0) j) ∧
        ∀ j, (0 : CyclicProd 1 N) j = ((t j * (N j / (fun _ : Fin 1 ↦ 0) j) : ℕ) : ZMod (N j)) := by
  refine ⟨AddSubgroup.zero_mem _, ?_⟩
  rintro ⟨t, ht, _⟩
  exact Nat.not_lt_zero (t 0) (ht 0)

end Papers.arxiv_2507_18088
