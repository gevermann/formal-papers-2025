module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kinyon, J. D. Phillips, "Loops with
   squares in two nuclei", arXiv:2510.19961, https://arxiv.org/abs/2510.19961. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19961.CentralSquares
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Decomposition Theorem for Torsion Loops with Centralizing Endomorphic Squaring

Formalization of Section 6 (*Decomposition Theorem*) of *Loops with squares in two nuclei*
(Kinyon–Phillips, arXiv:2510.19961), proved entirely under standard Lean axioms on top of
`Papers.«arxiv-2510.19961».CentralSquares`, `Papers.«arxiv-2510.19961».Basics`, and
`PaperLib.Algebra.Loop`.

## Main declarations

- `iterSqHom`, `twoPowerSet`, `twoElementSet`, `twoPowerSubloop`, `twoElementSubloop`: iterated
  squaring endomorphisms `s^n` and the 2-power subloops `E_n = {a | a^(2^n) = 1}` and
  `E = ⋃ n, E_n`.
- `associator`, `isNormalSubloop_twoPowerSet`, `isNormalSubloop_twoElementSet`,
  `quotientTwoPowerOne_mul_assoc`, `quotientTwoPowerOne_mul_comm`,
  `quotientTwoPowerOneCommGroup`: normality of each `E_n` and `E`, and the abelian group structure
  on `Q / E_1`.
- `dihedral4_hasCentralSquares`, `dihedral4_not_isSubloop_twoPowerSet_one`,
  `dihedral4_not_isSqEndo`, `dihedral4_not_hasAIP`: the dihedral group `DihedralGroup 4` of order
  `8` showing that central squares alone do not make `E_1` a subloop (and do not force AIP or
  endomorphic squaring).
- `oddOrderSet`, `mem_oddOrderSet_iff_odd_orderOf`, `oddOrderSet_subset_center`,
  `isSubloop_oddOrderSet`, `oddOrderSubloop`, `isNormalSubloop_oddOrderSet`,
  `oddOrderSubloopCommGroup`: the set `O` of elements of finite odd order is a central, normal,
  abelian subloop.
- `IsTorsionLoop`, `isTorsionLoop_iff_exists_loopPow_eq_one`, `isTorsionLoop_of_finite`: torsion
  loops and their element-order characterization under power-associativity.
- `twoElementSet_inter_oddOrderSet`, `exists_mul_decomposition`, `decompMulHom`, `decompMulEquiv`:
  the direct product decomposition `Q ≃* (E × O)` for torsion loops in which squaring is a
  centralizing endomorphism.

## Source correspondence

- `two_nuclei.tex`, Section 6 (`\label{Sec:decomp}`):
  - `\eqref{Eqn:E}`: `twoPowerSet`, `twoElementSet`, `twoPowerSubloop`, `twoElementSubloop`.
  - `\label{Lem:E}`: `isNormalSubloop_twoPowerSet`, `isNormalSubloop_twoElementSet`,
    `quotientTwoPowerOne_mul_assoc`, `quotientTwoPowerOne_mul_comm`,
    `quotientTwoPowerOneCommGroup`.
  - Dihedral group remark (lines 848–849): `dihedral4_hasCentralSquares`,
    `dihedral4_not_isSubloop_twoPowerSet_one`.
  - `\eqref{Eqn:O}` and `\label{Lem:O}`: `oddOrderSet`, `mem_oddOrderSet_iff_odd_orderOf`,
    `oddOrderSet_subset_center`, `isNormalSubloop_oddOrderSet`, `oddOrderSubloopCommGroup`.
  - Torsion loop definition (line 860): `IsTorsionLoop`, `isTorsionLoop_iff_exists_loopPow_eq_one`.
  - `\label{Thm:ExO}`: `twoElementSet_inter_oddOrderSet`, `exists_mul_decomposition`,
    `decompMulEquiv`.
-/

public section

namespace Papers.arxiv_2510_19961

/-! ### Helper Power Identities for Power-Associative Loops and Central Elements -/

section PowerHelpers
variable {Q : Type*} [Loop Q]

private theorem zpow_one_base (n : ℤ) : Loop.zpow (1 : Q) n = 1 := by
  induction n using Int.induction_on with
  | zero => exact Loop.zpow_zero 1
  | succ k ih => rw [Loop.zpow_add_one, one_mul, ih]
  | pred k ih => rw [Loop.zpow_sub_one, ih, Loop.one_ldiv]

private theorem loopPow_one_base (n : ℕ) : loopPow (1 : Q) n = 1 :=
  zpow_one_base (Q := Q) n

private theorem zpow_neg_of_pa (hpa : Loop.IsPowerAssociative Q) (x : Q) (m : ℤ) :
    Loop.zpow x (-m) = Loop.rightInv (Loop.zpow x m) := by
  apply Quasigroup.mul_left_cancel (x := Loop.zpow x m)
  rw [hpa.zpow_add, add_neg_cancel, Loop.zpow_zero, Loop.mul_rightInv]

private theorem zpow_mul_of_pa (hpa : Loop.IsPowerAssociative Q) (x : Q) (m n : ℤ) :
    Loop.zpow (Loop.zpow x m) n = Loop.zpow x (m * n) := by
  induction n using Int.induction_on with
  | zero => rw [Loop.zpow_zero, mul_zero, Loop.zpow_zero]
  | succ k ih =>
    rw [Loop.zpow_add_one, ih, hpa.zpow_add, mul_add, mul_one, add_comm]
  | pred k ih =>
    apply Quasigroup.mul_left_cancel (x := Loop.zpow x m)
    rw [Loop.zpow_sub_one, Quasigroup.mul_ldiv_cancel, ih, hpa.zpow_add]
    congr 1; ring

private theorem loopPow_mul_of_pa (hpa : Loop.IsPowerAssociative Q) (x : Q) (m n : ℕ) :
    loopPow (loopPow x m) n = loopPow x (m * n) := by
  simpa only [loopPow_def, Nat.cast_mul] using zpow_mul_of_pa hpa x m n

private theorem loopPow_singleton_coe (hpa : Loop.IsPowerAssociative Q) (x : Q) (n : ℕ) :
    let _ := groupOfSingleton hpa x
    (((⟨x, Loop.subset_subloopClosure _ rfl⟩ : singletonSubloop x) ^ n : singletonSubloop x) : Q)
      = loopPow x n := by
  let _ := groupOfSingleton hpa x
  dsimp only
  induction n with
  | zero =>
    change ((1 : singletonSubloop x) : Q) = loopPow x 0
    rw [Subloop.coe_one, loopPow_zero]
  | succ k ih =>
    rw [pow_succ']
    change x * (((⟨x, Loop.subset_subloopClosure _ rfl⟩ : singletonSubloop x) ^ k :
      singletonSubloop x) : Q) = loopPow x (k + 1)
    rw [ih, loopPow_succ]

private theorem loopPow_mem_center_of_mem_center {a : Q} (ha : a ∈ Loop.center Q) (n : ℕ) :
    loopPow a n ∈ Loop.center Q := by
  induction n with
  | zero => rw [loopPow_zero]; exact Loop.one_mem_center
  | succ k ih => rw [loopPow_succ]; exact Loop.mul_mem_center ha ih

private theorem loopPow_mul_of_mem_center {a b : Q}
    (ha : a ∈ Loop.center Q) (hb : b ∈ Loop.center Q) (n : ℕ) :
    loopPow (a * b) n = loopPow a n * loopPow b n := by
  induction n with
  | zero => simp only [loopPow_zero, mul_one]
  | succ k ih =>
    have hak := loopPow_mem_center_of_mem_center ha k
    have haN := Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp ha).1
    have hbN := Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp hb).1
    have hbC := (Loop.mem_center_iff.mp hb).2
    have hakN := Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp hak).1
    rw [loopPow_succ, loopPow_succ, loopPow_succ, ih]
    calc (a * b) * (loopPow a k * loopPow b k)
        = a * (b * (loopPow a k * loopPow b k)) := haN.1 _ _
      _ = a * ((b * loopPow a k) * loopPow b k) := by rw [← hbN.1]
      _ = a * ((loopPow a k * b) * loopPow b k) := by rw [hbC (loopPow a k)]
      _ = a * (loopPow a k * (b * loopPow b k)) := by rw [hakN.1]
      _ = (a * loopPow a k) * (b * loopPow b k) := (haN.1 _ _).symm

private theorem loopPow_rightInv_of_mem_center {a : Q} (ha : a ∈ Loop.center Q) (n : ℕ) :
    loopPow (Loop.rightInv a) n = Loop.rightInv (loopPow a n) := by
  have ha_inv : Loop.rightInv a ∈ Loop.center Q :=
    Loop.isSubloop_center.ldiv_mem ha Loop.one_mem_center
  apply Quasigroup.mul_left_cancel (x := loopPow a n)
  rw [← loopPow_mul_of_mem_center ha ha_inv, Loop.mul_rightInv, loopPow_one_base,
    Loop.mul_rightInv]

private theorem nat_factor_two_pow_odd (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · rcases he with ⟨q, rfl⟩
      have hq : 0 < q := by omega
      have hqn : q < q + q := by omega
      rcases ih q hqn hq with ⟨k, m, hm, hqm⟩
      refine ⟨k + 1, m, hm, ?_⟩
      calc q + q = 2 * q := (two_mul q).symm
        _ = 2 * (2 ^ k * m) := by rw [hqm]
        _ = 2 ^ (k + 1) * m := by rw [pow_succ', mul_assoc]
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by simp only [pow_zero, one_mul]⟩

private theorem coprime_two_pow_of_odd {k m : ℕ} (hm : Odd m) : Nat.Coprime (2 ^ k) m :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)).pow_left k

/-- Helper constructing a `CommGroup` structure on an associative, commutative loop sharing
`Loop.toMulOneClass`. -/
@[instance_reducible]
def commGroupOfMulAssocComm {L : Type*} [Loop L]
    (hassoc : ∀ x y z : L, (x * y) * z = x * (y * z))
    (hcomm : ∀ x y : L, x * y = y * x) : CommGroup L where
  __ := Loop.groupOfMulAssoc hassoc
  mul_comm := hcomm

end PowerHelpers

/-! ### Iterated Squaring, Associators, and the 2-Element Subloops `E_n` and `E` -/

section TwoPowerSubloops
variable (Q : Type*) [Loop Q]

/-- The `n`-fold iterate `s^n : Q →* Q` of the squaring endomorphism `sqHom Q h`. -/
def iterSqHom (h : IsSqEndo Q) : ℕ → (Q →* Q)
  | 0 => MonoidHom.id Q
  | n + 1 => (sqHom Q h).comp (iterSqHom h n)

/-- The set `E_n = {a ∈ Q | a^(2^n) = 1}` of elements annihilated by `2^n`-th powering. -/
def twoPowerSet (n : ℕ) : Set Q :=
  {a : Q | loopPow a (2 ^ n) = 1}

/-- The set `E = ⋃ n, E_n` of 2-elements (elements annihilated by some `2^n`-th power). -/
def twoElementSet : Set Q :=
  ⋃ n : ℕ, twoPowerSet Q n

end TwoPowerSubloops

section TwoPowerAPI
variable {Q : Type*} [Loop Q]

/-- The associator `[x, y, z] = (x * (y * z)) \ ((x * y) * z)` in a loop `Q`. -/
def associator (x y z : Q) : Q :=
  Quasigroup.ldiv (x * (y * z)) ((x * y) * z)

@[simp]
theorem iterSqHom_zero (h : IsSqEndo Q) (x : Q) : iterSqHom Q h 0 x = x := by
  dsimp only [iterSqHom, MonoidHom.id_apply]

@[simp]
theorem iterSqHom_succ (h : IsSqEndo Q) (n : ℕ) (x : Q) :
    iterSqHom Q h (n + 1) x = iterSqHom Q h n x * iterSqHom Q h n x := by
  dsimp only [iterSqHom, MonoidHom.comp_apply, sqHom_apply]

theorem twoPowerSet_def (n : ℕ) : twoPowerSet Q n = {a : Q | loopPow a (2 ^ n) = 1} := by
  dsimp only [twoPowerSet]

theorem twoElementSet_def : twoElementSet Q = ⋃ n : ℕ, twoPowerSet Q n := by
  dsimp only [twoElementSet]

@[simp]
theorem mem_twoPowerSet_iff {n : ℕ} {a : Q} :
    a ∈ twoPowerSet Q n ↔ loopPow a (2 ^ n) = 1 :=
  Iff.rfl

@[simp]
theorem mem_twoElementSet_iff {a : Q} :
    a ∈ twoElementSet Q ↔ ∃ n : ℕ, loopPow a (2 ^ n) = 1 := by
  simp only [twoElementSet, Set.mem_iUnion, mem_twoPowerSet_iff]

theorem mem_twoPowerSet_one_iff {a : Q} :
    a ∈ twoPowerSet Q 1 ↔ a * a = 1 := by
  simp only [mem_twoPowerSet_iff, pow_one, loopPow_two]

theorem associator_def (x y z : Q) :
    associator x y z = Quasigroup.ldiv (x * (y * z)) ((x * y) * z) := by
  dsimp only [associator]

theorem mul_associator (x y z : Q) :
    (x * (y * z)) * associator x y z = (x * y) * z :=
  Quasigroup.mul_ldiv_cancel _ _

theorem associator_eq_one_iff {x y z : Q} :
    associator x y z = 1 ↔ (x * y) * z = x * (y * z) := by
  rw [associator_def, Quasigroup.ldiv_eq_iff, mul_one, eq_comm]

theorem map_associator {R : Type*} [Loop R] (f : Q →* R) (x y z : Q) :
    f (associator x y z) = associator (f x) (f y) (f z) := by
  simp only [associator_def, Loop.map_ldiv, map_mul]

/-- In a loop with centralizing endomorphic squaring, `s^n(x) = x^(2^n)` for every `n : ℕ`. -/
theorem HasCentralizingSqEndo.iterSqHom_eq_loopPow (h : HasCentralizingSqEndo Q) (n : ℕ) (x : Q) :
    iterSqHom Q h.2 n x = loopPow x (2 ^ n) := by
  induction n with
  | zero => simp only [iterSqHom_zero, pow_zero, loopPow_one]
  | succ k ih =>
    rw [iterSqHom_succ, ih, loopPow_add_of_isPowerAssociative h.1.isPowerAssociative,
      ← two_mul, ← pow_succ']

/-- For a loop with centralizing endomorphic squaring, `E_n` equals the kernel of `iterSqHom`. -/
theorem twoPowerSet_eq_ker_iterSqHom (h : HasCentralizingSqEndo Q) (n : ℕ) :
    twoPowerSet Q n = {a : Q | iterSqHom Q h.2 n a = 1} := by
  ext a
  simp only [mem_twoPowerSet_iff, Set.mem_ofPred_eq, h.iterSqHom_eq_loopPow]

/-- The subsets `E_n` form an ascending chain in `n` under centralizing endomorphic squaring. -/
theorem twoPowerSet_mono (h : HasCentralizingSqEndo Q) {m n : ℕ} (hmn : m ≤ n) :
    twoPowerSet Q m ⊆ twoPowerSet Q n := by
  intro a ha
  rw [twoPowerSet_eq_ker_iterSqHom h] at ha ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa only [add_zero] using ha
  | succ j ih =>
    simp only [Set.mem_ofPred_eq, ← Nat.add_assoc, iterSqHom_succ]
    rw [ih, one_mul]

/-- Each `E_n` is a normal subloop of `Q` when squaring is a centralizing endomorphism. -/
theorem isNormalSubloop_twoPowerSet (h : HasCentralizingSqEndo Q) (n : ℕ) :
    Loop.IsNormalSubloop (twoPowerSet Q n) := by
  rw [twoPowerSet_eq_ker_iterSqHom h]
  exact Loop.isNormalSubloop_ker (iterSqHom Q h.2 n)

/-- Bundled subloop `E_n` for a loop with centralizing endomorphic squaring. -/
def twoPowerSubloop (h : HasCentralizingSqEndo Q) (n : ℕ) : Subloop Q where
  carrier := twoPowerSet Q n
  isSubloop' := (isNormalSubloop_twoPowerSet h n).1

@[simp]
theorem mem_twoPowerSubloop_iff (h : HasCentralizingSqEndo Q) {n : ℕ} {a : Q} :
    a ∈ twoPowerSubloop h n ↔ loopPow a (2 ^ n) = 1 :=
  Iff.rfl

/-- The union `E = ⋃ n, E_n` is a normal subloop of `Q` when squaring is a centralizing
endomorphism. -/
theorem isNormalSubloop_twoElementSet (h : HasCentralizingSqEndo Q) :
    Loop.IsNormalSubloop (twoElementSet Q) := by
  rw [Loop.isNormalSubloop_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mem_twoElementSet_iff.mpr ⟨0, by simp only [pow_zero, loopPow_one]⟩
  · intro x y hx hy
    rcases mem_twoElementSet_iff.mp hx with ⟨m, hm⟩
    rcases mem_twoElementSet_iff.mp hy with ⟨n, hn⟩
    have hx' : x ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_left m n) hm
    have hy' : y ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_right m n) hn
    exact mem_twoElementSet_iff.mpr
      ⟨max m n, (isNormalSubloop_twoPowerSet h (max m n)).1.mul_mem hx' hy'⟩
  · intro x y hx hy
    rcases mem_twoElementSet_iff.mp hx with ⟨m, hm⟩
    rcases mem_twoElementSet_iff.mp hy with ⟨n, hn⟩
    have hx' : x ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_left m n) hm
    have hy' : y ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_right m n) hn
    exact mem_twoElementSet_iff.mpr
      ⟨max m n, (isNormalSubloop_twoPowerSet h (max m n)).1.ldiv_mem hx' hy'⟩
  · intro x y hx hy
    rcases mem_twoElementSet_iff.mp hx with ⟨m, hm⟩
    rcases mem_twoElementSet_iff.mp hy with ⟨n, hn⟩
    have hx' : x ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_left m n) hm
    have hy' : y ∈ twoPowerSet Q (max m n) := twoPowerSet_mono h (le_max_right m n) hn
    exact mem_twoElementSet_iff.mpr
      ⟨max m n, (isNormalSubloop_twoPowerSet h (max m n)).1.rdiv_mem hx' hy'⟩
  · intro φ hφ a ha
    rcases mem_twoElementSet_iff.mp ha with ⟨n, hn⟩
    exact mem_twoElementSet_iff.mpr
      ⟨n, (Loop.isNormalSubloop_iff.mp (isNormalSubloop_twoPowerSet h n)).2 φ hφ a hn⟩

/-- Bundled subloop `E = ⋃ n, E_n` for a loop with centralizing endomorphic squaring. -/
def twoElementSubloop (h : HasCentralizingSqEndo Q) : Subloop Q where
  carrier := twoElementSet Q
  isSubloop' := (isNormalSubloop_twoElementSet h).1

@[simp]
theorem mem_twoElementSubloop_iff (h : HasCentralizingSqEndo Q) {a : Q} :
    a ∈ twoElementSubloop h ↔ ∃ n : ℕ, loopPow a (2 ^ n) = 1 :=
  mem_twoElementSet_iff

/-- In a loop with centralizing endomorphic squaring, every associator lies in `E_1`. -/
theorem associator_mem_twoPowerSet_one (h : HasCentralizingSqEndo Q) (x y z : Q) :
    associator x y z ∈ twoPowerSet Q 1 := by
  rw [mem_twoPowerSet_one_iff]
  change sqHom Q h.2 (associator x y z) = 1
  rw [map_associator, associator_eq_one_iff]
  have hx : x * x ∈ Loop.leftNucleus Q := (Loop.mem_nucleus_iff.mp (h.1.1 x)).1
  exact hx (y * y) (z * z)

/-- The quotient `Q / E_1` is associative when squaring is a centralizing endomorphism. -/
theorem quotientTwoPowerOne_mul_assoc (h : HasCentralizingSqEndo Q)
    (a b c : Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1)) :
    (a * b) * c = a * (b * c) := by
  let hN := isNormalSubloop_twoPowerSet h 1
  refine Loop.Quotient.ind hN (p := fun a ↦ (a * b) * c = a * (b * c)) (fun x ↦ ?_) a
  refine Loop.Quotient.ind hN (p := fun b ↦ (Loop.Quotient.mk' hN x * b) * c =
    Loop.Quotient.mk' hN x * (b * c)) (fun y ↦ ?_) b
  refine Loop.Quotient.ind hN (p := fun c ↦ (Loop.Quotient.mk' hN x * Loop.Quotient.mk' hN y) * c =
    Loop.Quotient.mk' hN x * (Loop.Quotient.mk' hN y * c)) (fun z ↦ ?_) c
  have h1 : Loop.Quotient.mk' hN (associator x y z) = 1 :=
    (Loop.Quotient.mk'_eq_one_iff hN).mpr (associator_mem_twoPowerSet_one h x y z)
  calc (Loop.Quotient.mk' hN x * Loop.Quotient.mk' hN y) * Loop.Quotient.mk' hN z
      = Loop.Quotient.mk' hN ((x * y) * z) := by simp only [map_mul]
    _ = Loop.Quotient.mk' hN ((x * (y * z)) * associator x y z) := by rw [mul_associator]
    _ = Loop.Quotient.mk' hN (x * (y * z)) * Loop.Quotient.mk' hN (associator x y z) :=
        map_mul _ _ _
    _ = Loop.Quotient.mk' hN (x * (y * z)) := by rw [h1, mul_one]
    _ = Loop.Quotient.mk' hN x * (Loop.Quotient.mk' hN y * Loop.Quotient.mk' hN z) := by
        simp only [map_mul]

/-- The quotient `Q / E_1` satisfies the automorphic inverse property (AIP) when squaring is a
centralizing endomorphism. -/
theorem quotientTwoPowerOne_hasAIP (h : HasCentralizingSqEndo Q) :
    HasAIP (Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1)) := by
  let hN := isNormalSubloop_twoPowerSet h 1
  have haip : HasAIP Q := h.1.hasAIP_iff_isSqEndo.mpr h.2
  intro a b
  refine Loop.Quotient.ind hN (p := fun a ↦ Loop.rightInv (a * b) =
    Loop.rightInv a * Loop.rightInv b) (fun x ↦ ?_) a
  refine Loop.Quotient.ind hN (p := fun b ↦ Loop.rightInv (Loop.Quotient.mk' hN x * b) =
    Loop.rightInv (Loop.Quotient.mk' hN x) * Loop.rightInv b) (fun y ↦ ?_) b
  rw [← map_mul, ← Loop.map_rightInv, ← Loop.map_rightInv, ← Loop.map_rightInv, ← map_mul,
    haip x y]

/-- The quotient `Q / E_1` is commutative when squaring is a centralizing endomorphism. -/
theorem quotientTwoPowerOne_mul_comm (h : HasCentralizingSqEndo Q)
    (a b : Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1)) :
    a * b = b * a := by
  let _ : Group (Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1)) :=
    Loop.groupOfMulAssoc (quotientTwoPowerOne_mul_assoc h)
  have hrinv : ∀ u : Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1),
      Loop.rightInv u = u⁻¹ := fun u ↦ by
    apply Quasigroup.mul_left_cancel (x := u)
    rw [Loop.mul_rightInv, mul_inv_cancel]
  have haip := quotientTwoPowerOne_hasAIP h
  have hinv : ∀ u v : Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1),
      (u * v)⁻¹ = u⁻¹ * v⁻¹ := fun u v ↦ by
    simpa only [hrinv] using haip u v
  have hcomm_inv : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := by
    rw [← hinv a b, ← mul_inv_rev]
  calc a * b = (a⁻¹)⁻¹ * (b⁻¹)⁻¹ := by simp only [inv_inv]
    _ = (a⁻¹ * b⁻¹)⁻¹ := (hinv a⁻¹ b⁻¹).symm
    _ = (b⁻¹ * a⁻¹)⁻¹ := by rw [hcomm_inv]
    _ = (b⁻¹)⁻¹ * (a⁻¹)⁻¹ := hinv b⁻¹ a⁻¹
    _ = b * a := by simp only [inv_inv]

/-- Canonical `CommGroup` structure on `Q / E_1` sharing `Loop.Quotient.instLoop`'s
`MulOneClass`, showing that `Q / E_1` is an abelian group. -/
@[instance_reducible]
def quotientTwoPowerOneCommGroup (h : HasCentralizingSqEndo Q) :
    CommGroup (Loop.Quotient (twoPowerSet Q 1) (isNormalSubloop_twoPowerSet h 1)) :=
  commGroupOfMulAssocComm (quotientTwoPowerOne_mul_assoc h) (quotientTwoPowerOne_mul_comm h)

end TwoPowerAPI

/-! ### Dihedral Group `D_8` Sharpness Witness -/

section DihedralSharpness

/-- The dihedral group `DihedralGroup 4` of order `8` has central squares. -/
theorem dihedral4_hasCentralSquares : HasCentralSquares (DihedralGroup 4) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact Loop.mem_nucleus_iff.mpr
      ⟨fun a b ↦ mul_assoc _ _ _, fun a b ↦ mul_assoc _ _ _, fun a b ↦ mul_assoc _ _ _⟩
  · cases x with
    | r i =>
      cases y with
      | r j =>
        change DihedralGroup.r (i + i + j) = DihedralGroup.r (j + (i + i))
        congr 1; ring
      | sr j =>
        change DihedralGroup.sr (j - (i + i)) = DihedralGroup.sr (j + (i + i))
        congr 1
        fin_cases i <;> fin_cases j <;> decide
    | sr i =>
      have hsq : DihedralGroup.sr (n := 4) i * DihedralGroup.sr i = 1 := by
        change DihedralGroup.r (i - i) = DihedralGroup.r 0
        rw [sub_self]
      rw [hsq, one_mul, mul_one]

/-- In `DihedralGroup 4`, the elements of order dividing `2` (`E_1`) do not form a subloop. -/
theorem dihedral4_not_isSubloop_twoPowerSet_one :
    ¬ Loop.IsSubloop (twoPowerSet (DihedralGroup 4) 1) := by
  intro hsub
  have hs0 : DihedralGroup.sr (n := 4) 0 ∈ twoPowerSet (DihedralGroup 4) 1 := by
    rw [mem_twoPowerSet_one_iff]
    change DihedralGroup.r ((0 : ZMod 4) - 0) = DihedralGroup.r 0
    simp only [sub_self]
  have hs1 : DihedralGroup.sr (n := 4) 1 ∈ twoPowerSet (DihedralGroup 4) 1 := by
    rw [mem_twoPowerSet_one_iff]
    change DihedralGroup.r ((1 : ZMod 4) - 1) = DihedralGroup.r 0
    simp only [sub_self]
  have hprod : DihedralGroup.sr (n := 4) 0 * DihedralGroup.sr 1 ∈
      twoPowerSet (DihedralGroup 4) 1 := hsub.mul_mem hs0 hs1
  rw [mem_twoPowerSet_one_iff] at hprod
  have hval : (DihedralGroup.r (n := 4) ((1 - 0) + (1 - 0))) = DihedralGroup.r 0 := hprod
  have hz : ((1 : ZMod 4) - 0) + ((1 : ZMod 4) - 0) = 0 := by injection hval
  revert hz; decide

/-- `DihedralGroup 4` does not have endomorphic squaring. -/
theorem dihedral4_not_isSqEndo : ¬ IsSqEndo (DihedralGroup 4) := by
  intro hsq
  have h := hsq (DihedralGroup.sr 0) (DihedralGroup.sr 1)
  have hval : (DihedralGroup.r (n := 4) ((1 - 0) + (1 - 0))) =
      DihedralGroup.r ((0 - 0) + (1 - 1)) := h
  have hz : ((1 : ZMod 4) - 0) + ((1 : ZMod 4) - 0) = (0 - 0) + (1 - 1) := by injection hval
  revert hz; decide

/-- `DihedralGroup 4` does not satisfy the automorphic inverse property (AIP). -/
theorem dihedral4_not_hasAIP : ¬ HasAIP (DihedralGroup 4) := fun haip ↦
  dihedral4_not_isSqEndo (dihedral4_hasCentralSquares.hasAIP_iff_isSqEndo.mp haip)

end DihedralSharpness

/-! ### The Odd-Order Subloop `O` and Torsion Loops -/

section OddOrderAndTorsion
variable (Q : Type*) [Loop Q]

/-- The set `O = {a ∈ Q | a has finite odd order}`, expressed as elements annihilated by an odd
power `loopPow a m = 1`. Under power-associativity this coincides with `Odd (orderOf a)` in the
singly generated cyclic group `singletonSubloop a`. -/
def oddOrderSet : Set Q :=
  {a : Q | ∃ m : ℕ, Odd m ∧ loopPow a m = 1}

/-- A loop `Q` is torsion if every 1-generated subloop `⟨x⟩` is finite. -/
def IsTorsionLoop : Prop :=
  ∀ x : Q, (Loop.subloopClosure ({x} : Set Q)).Finite

end OddOrderAndTorsion

section OddOrderAPI
variable {Q : Type*} [Loop Q]

theorem oddOrderSet_def : oddOrderSet Q = {a : Q | ∃ m : ℕ, Odd m ∧ loopPow a m = 1} := by
  dsimp only [oddOrderSet]

@[simp]
theorem mem_oddOrderSet_iff {a : Q} :
    a ∈ oddOrderSet Q ↔ ∃ m : ℕ, Odd m ∧ loopPow a m = 1 :=
  Iff.rfl

theorem isTorsionLoop_iff :
    IsTorsionLoop Q ↔ ∀ x : Q, (Loop.subloopClosure ({x} : Set Q)).Finite :=
  Iff.rfl

/-- Every finite loop is torsion. -/
theorem isTorsionLoop_of_finite [Finite Q] : IsTorsionLoop Q :=
  fun _ ↦ Set.toFinite _

/-- In a power-associative loop, `a ∈ oddOrderSet Q` holds if and only if `a` has finite odd
order in the singly generated cyclic group `singletonSubloop a`. -/
theorem mem_oddOrderSet_iff_odd_orderOf (hpa : Loop.IsPowerAssociative Q) (a : Q) :
    a ∈ oddOrderSet Q ↔
      let _ := groupOfSingleton hpa a
      Odd (orderOf (⟨a, Loop.subset_subloopClosure _ rfl⟩ : singletonSubloop a)) := by
  let _ := groupOfSingleton hpa a
  let g : singletonSubloop a := ⟨a, Loop.subset_subloopClosure _ rfl⟩
  constructor
  · rintro ⟨m, hm_odd, hm_pow⟩
    have hgpow : g ^ m = 1 := Subtype.ext <| by
      rw [loopPow_singleton_coe hpa a m, hm_pow, Subloop.coe_one]
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgpow
    exact hm_odd.of_dvd_nat hdvd
  · intro hodd
    refine ⟨orderOf g, hodd, ?_⟩
    rw [← loopPow_singleton_coe hpa a (orderOf g), pow_orderOf_eq_one, Subloop.coe_one]

/-- In a power-associative loop, being torsion is equivalent to every element having finite
positive order `loopPow x n = 1`. -/
theorem isTorsionLoop_iff_exists_loopPow_eq_one (hpa : Loop.IsPowerAssociative Q) :
    IsTorsionLoop Q ↔ ∀ x : Q, ∃ n : ℕ, 0 < n ∧ loopPow x n = 1 := by
  constructor
  · intro htors x
    let _ := groupOfSingleton hpa x
    have : Finite (singletonSubloop x) := Set.Finite.to_subtype (htors x)
    let g : singletonSubloop x := ⟨x, Loop.subset_subloopClosure _ rfl⟩
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    refine ⟨orderOf g, hfin.orderOf_pos, ?_⟩
    rw [← loopPow_singleton_coe hpa x (orderOf g), pow_orderOf_eq_one, Subloop.coe_one]
  · intro hfin x
    rcases hfin x with ⟨n, hn_pos, hn_pow⟩
    rw [subloopClosure_singleton_eq_range hpa]
    have hsub : Set.range (Loop.zpow x) ⊆ loopPow x '' Set.Iio n := by
      rintro _ ⟨k, rfl⟩
      have hn_int : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos
      let q : ℤ := k / (n : ℤ)
      let r : ℤ := k % (n : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hn_int)
      have hrn : r < (n : ℤ) := Int.emod_lt_of_pos k hn_int
      have hdiv : (n : ℤ) * q + r = k := Int.mul_ediv_add_emod k (n : ℤ)
      have hr_toNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      refine ⟨r.toNat, ?_, ?_⟩
      · change r.toNat < n
        omega
      · rw [loopPow_def, hr_toNat, ← hdiv, ← hpa.zpow_add, ← zpow_mul_of_pa hpa,
          show Loop.zpow x (n : ℤ) = 1 from hn_pow, zpow_one_base, one_mul]
    exact ((Set.finite_Iio n).image (loopPow x)).subset hsub

/-- In a loop with central squares, every element of finite odd order is a square. -/
theorem exists_sq_eq_of_mem_oddOrderSet (h : HasCentralSquares Q) {a : Q}
    (ha : a ∈ oddOrderSet Q) : ∃ u : Q, u * u = a := by
  rcases mem_oddOrderSet_iff.mp ha with ⟨m, ⟨k, rfl⟩, hm⟩
  refine ⟨loopPow a (k + 1), ?_⟩
  have hpa := h.isPowerAssociative
  calc loopPow a (k + 1) * loopPow a (k + 1)
      = loopPow a ((k + 1) + (k + 1)) := loopPow_add_of_isPowerAssociative hpa a (k + 1) (k + 1)
    _ = loopPow a (1 + (2 * k + 1)) := by congr 1; omega
    _ = loopPow a 1 * loopPow a (2 * k + 1) :=
        (loopPow_add_of_isPowerAssociative hpa a 1 (2 * k + 1)).symm
    _ = a * 1 := by rw [loopPow_one, hm]
    _ = a := mul_one a

/-- In a loop with central squares, `O ⊆ Loop.center Q`. -/
theorem oddOrderSet_subset_center (h : HasCentralSquares Q) :
    oddOrderSet Q ⊆ Loop.center Q := by
  intro a ha
  rcases exists_sq_eq_of_mem_oddOrderSet h ha with ⟨u, rfl⟩
  exact (hasCentralSquares_iff_mem_center.mp h) u

/-- In a loop with central squares, `O` is a subloop of `Q`. -/
theorem isSubloop_oddOrderSet (h : HasCentralSquares Q) : Loop.IsSubloop (oddOrderSet Q) := by
  have hO_cent := oddOrderSet_subset_center h
  have hpa := h.isPowerAssociative
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mem_oddOrderSet_iff.mpr ⟨1, odd_one, loopPow_one 1⟩
  · intro a b ha hb
    rcases mem_oddOrderSet_iff.mp ha with ⟨m, hm_odd, hm⟩
    rcases mem_oddOrderSet_iff.mp hb with ⟨n, hn_odd, hn⟩
    refine mem_oddOrderSet_iff.mpr ⟨m * n, hm_odd.mul hn_odd, ?_⟩
    rw [loopPow_mul_of_mem_center (hO_cent ha) (hO_cent hb),
      ← loopPow_mul_of_pa hpa a m n, hm, loopPow_one_base, one_mul,
      mul_comm m n, ← loopPow_mul_of_pa hpa b n m, hn, loopPow_one_base]
  · intro a b ha hb
    have haC := hO_cent ha
    have hbC := hO_cent hb
    have haN := Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp haC).1
    have hldiv : Quasigroup.ldiv a b = Loop.rightInv a * b :=
      Quasigroup.ldiv_eq_iff.mpr <| by
        rw [← haN.1, Loop.mul_rightInv, one_mul]
    rw [hldiv]
    have ha_inv : Loop.rightInv a ∈ oddOrderSet Q := by
      rcases mem_oddOrderSet_iff.mp ha with ⟨m, hm_odd, hm⟩
      refine mem_oddOrderSet_iff.mpr ⟨m, hm_odd, ?_⟩
      rw [loopPow_rightInv_of_mem_center haC, hm, Loop.rightInv_one]
    rcases mem_oddOrderSet_iff.mp ha_inv with ⟨m, hm_odd, hm⟩
    rcases mem_oddOrderSet_iff.mp hb with ⟨n, hn_odd, hn⟩
    refine mem_oddOrderSet_iff.mpr ⟨m * n, hm_odd.mul hn_odd, ?_⟩
    rw [loopPow_mul_of_mem_center (hO_cent ha_inv) hbC,
      ← loopPow_mul_of_pa hpa (Loop.rightInv a) m n, hm, loopPow_one_base, one_mul,
      mul_comm m n, ← loopPow_mul_of_pa hpa b n m, hn, loopPow_one_base]
  · intro a b ha hb
    have haC := hO_cent ha
    have hbC := hO_cent hb
    have hbN := Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp hbC).1
    have hb_inv_mem : Loop.rightInv b ∈ Loop.center Q :=
      Loop.isSubloop_center.ldiv_mem hbC Loop.one_mem_center
    have hrdiv : Quasigroup.rdiv a b = a * Loop.rightInv b :=
      Quasigroup.rdiv_eq_iff.mpr <| by
        rw [hbN.2.2, (Loop.mem_center_iff.mp hb_inv_mem).2 b, Loop.mul_rightInv, mul_one]
    rw [hrdiv]
    have hb_inv : Loop.rightInv b ∈ oddOrderSet Q := by
      rcases mem_oddOrderSet_iff.mp hb with ⟨n, hn_odd, hn⟩
      refine mem_oddOrderSet_iff.mpr ⟨n, hn_odd, ?_⟩
      rw [loopPow_rightInv_of_mem_center hbC, hn, Loop.rightInv_one]
    rcases mem_oddOrderSet_iff.mp ha with ⟨m, hm_odd, hm⟩
    rcases mem_oddOrderSet_iff.mp hb_inv with ⟨n, hn_odd, hn⟩
    refine mem_oddOrderSet_iff.mpr ⟨m * n, hm_odd.mul hn_odd, ?_⟩
    rw [loopPow_mul_of_mem_center haC hb_inv_mem,
      ← loopPow_mul_of_pa hpa a m n, hm, loopPow_one_base, one_mul,
      mul_comm m n, ← loopPow_mul_of_pa hpa (Loop.rightInv b) n m, hn, loopPow_one_base]

/-- Bundled odd-order subloop `O` for a loop with central squares. -/
def oddOrderSubloop (h : HasCentralSquares Q) : Subloop Q where
  carrier := oddOrderSet Q
  isSubloop' := isSubloop_oddOrderSet h

@[simp]
theorem mem_oddOrderSubloop_iff (h : HasCentralSquares Q) {a : Q} :
    a ∈ oddOrderSubloop h ↔ ∃ m : ℕ, Odd m ∧ loopPow a m = 1 :=
  mem_oddOrderSet_iff

/-- In a loop with central squares, `O` is a normal subloop of `Q`. -/
theorem isNormalSubloop_oddOrderSet (h : HasCentralSquares Q) :
    Loop.IsNormalSubloop (oddOrderSet Q) := by
  rw [Loop.isNormalSubloop_iff]
  refine ⟨isSubloop_oddOrderSet h, fun φ hφ a ha ↦ ?_⟩
  rw [Loop.apply_eq_self_of_mem_center hφ (oddOrderSet_subset_center h ha)]
  exact ha

/-- Canonical `CommGroup` structure on `oddOrderSubloop h` sharing `Subloop.instLoop`'s
`MulOneClass`, showing that `O` is an abelian group. -/
@[instance_reducible]
def oddOrderSubloopCommGroup (h : HasCentralSquares Q) : CommGroup (oddOrderSubloop h) :=
  commGroupOfMulAssocComm
    (fun a b c ↦ Subtype.ext
      ((Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp (oddOrderSet_subset_center h a.2)).1).1
        b.1 c.1))
    (fun a b ↦ Subtype.ext ((Loop.mem_center_iff.mp (oddOrderSet_subset_center h a.2)).2 b.1))

end OddOrderAPI

/-! ### Direct Product Decomposition `Q ≃* E × O` -/

section DecompositionTheorem
variable {Q : Type*} [Loop Q]

/-- In any power-associative loop, `E ∩ O = {1}`. -/
theorem twoElementSet_inter_oddOrderSet (hpa : Loop.IsPowerAssociative Q) :
    twoElementSet Q ∩ oddOrderSet Q = {1} := by
  ext a
  simp only [Set.mem_inter_iff, mem_twoElementSet_iff, mem_oddOrderSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨m, hm_odd, hm⟩⟩
    have hcop : Nat.Coprime (2 ^ k) m := coprime_two_pow_of_odd hm_odd
    have hbez : (1 : ℤ) = (2 ^ k : ℕ) * Nat.gcdA (2 ^ k) m + (m : ℕ) * Nat.gcdB (2 ^ k) m := by
      have hg := Nat.gcd_eq_gcd_ab (2 ^ k) m
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg
    calc a = Loop.zpow a 1 := (Loop.zpow_one a).symm
      _ = Loop.zpow a ((2 ^ k : ℕ) * Nat.gcdA (2 ^ k) m + (m : ℕ) * Nat.gcdB (2 ^ k) m) := by
          rw [← hbez]
      _ = Loop.zpow a ((2 ^ k : ℕ) * Nat.gcdA (2 ^ k) m) *
            Loop.zpow a ((m : ℕ) * Nat.gcdB (2 ^ k) m) := (hpa.zpow_add a _ _).symm
      _ = Loop.zpow (loopPow a (2 ^ k)) (Nat.gcdA (2 ^ k) m) *
            Loop.zpow (loopPow a m) (Nat.gcdB (2 ^ k) m) := by
          rw [loopPow_def, loopPow_def, zpow_mul_of_pa hpa, zpow_mul_of_pa hpa]
      _ = 1 := by rw [hk, hm, zpow_one_base, zpow_one_base, mul_one]
  · rintro rfl
    exact ⟨⟨0, by simp only [pow_zero, loopPow_one]⟩, ⟨1, odd_one, loopPow_one 1⟩⟩

/-- In a torsion loop with centralizing endomorphic squaring, every element factors as `b * c`
with `b ∈ E` and `c ∈ O`. -/
theorem exists_mul_decomposition (h : HasCentralizingSqEndo Q) (htors : IsTorsionLoop Q) (a : Q) :
    ∃ b ∈ twoElementSet Q, ∃ c ∈ oddOrderSet Q, b * c = a := by
  have hpa := h.1.isPowerAssociative
  rcases (isTorsionLoop_iff_exists_loopPow_eq_one hpa).mp htors a with ⟨n, hn_pos, hn_pow⟩
  rcases nat_factor_two_pow_odd n hn_pos with ⟨k, m, hm_odd, rfl⟩
  have hcop : Nat.Coprime (2 ^ k) m := coprime_two_pow_of_odd hm_odd
  let i : ℤ := Nat.gcdA (2 ^ k) m
  let j : ℤ := Nat.gcdB (2 ^ k) m
  have hbez : i * (2 ^ k : ℕ) + j * (m : ℕ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab (2 ^ k) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    rw [mul_comm i, mul_comm j]
    exact hg.symm
  let b : Q := Loop.zpow a (j * (m : ℕ))
  let c : Q := Loop.zpow a (i * (2 ^ k : ℕ))
  refine ⟨b, ?_, c, ?_, ?_⟩
  · refine mem_twoElementSet_iff.mpr ⟨k, ?_⟩
    rw [loopPow_def, zpow_mul_of_pa hpa]
    have hexp : j * (m : ℕ) * (2 ^ k : ℕ) = ((2 ^ k * m : ℕ) : ℤ) * j := by
      push_cast; ring
    rw [hexp, ← zpow_mul_of_pa hpa, show Loop.zpow a (2 ^ k * m : ℕ) = 1 from hn_pow,
      zpow_one_base]
  · refine mem_oddOrderSet_iff.mpr ⟨m, hm_odd, ?_⟩
    rw [loopPow_def, zpow_mul_of_pa hpa]
    have hexp : i * (2 ^ k : ℕ) * (m : ℕ) = ((2 ^ k * m : ℕ) : ℤ) * i := by
      push_cast; ring
    rw [hexp, ← zpow_mul_of_pa hpa, show Loop.zpow a (2 ^ k * m : ℕ) = 1 from hn_pow,
      zpow_one_base]
  · calc b * c = Loop.zpow a (j * (m : ℕ) + i * (2 ^ k : ℕ)) := hpa.zpow_add a _ _
      _ = Loop.zpow a 1 := by rw [add_comm, hbez]
      _ = a := Loop.zpow_one a

/-- The canonical multiplication homomorphism `E × O →* Q`, `(b, c) ↦ b * c`, for a loop with
centralizing endomorphic squaring. -/
def decompMulHom (h : HasCentralizingSqEndo Q) :
    (twoElementSubloop h × oddOrderSubloop h.1) →* Q where
  toFun p := (p.1 : Q) * (p.2 : Q)
  map_one' := mul_one 1
  map_mul' p q := by
    have hc1 := Loop.mem_center_iff.mp (oddOrderSet_subset_center h.1 p.2.2)
    have hc2 := Loop.mem_center_iff.mp (oddOrderSet_subset_center h.1 q.2.2)
    have hn1 := Loop.mem_nucleus_iff.mp hc1.1
    have hn2 := Loop.mem_nucleus_iff.mp hc2.1
    change ((p.1 : Q) * (q.1 : Q)) * ((p.2 : Q) * (q.2 : Q)) =
      ((p.1 : Q) * (p.2 : Q)) * ((q.1 : Q) * (q.2 : Q))
    calc ((p.1 : Q) * (q.1 : Q)) * ((p.2 : Q) * (q.2 : Q))
        = (((p.1 : Q) * (q.1 : Q)) * (p.2 : Q)) * (q.2 : Q) := (hn2.2.2 _ _).symm
      _ = ((p.1 : Q) * ((q.1 : Q) * (p.2 : Q))) * (q.2 : Q) := by rw [hn1.2.2]
      _ = ((p.1 : Q) * ((p.2 : Q) * (q.1 : Q))) * (q.2 : Q) := by rw [hc1.2]
      _ = (((p.1 : Q) * (p.2 : Q)) * (q.1 : Q)) * (q.2 : Q) := by rw [← hn1.2.1]
      _ = ((p.1 : Q) * (p.2 : Q)) * ((q.1 : Q) * (q.2 : Q)) := hn2.2.2 _ _

@[simp]
theorem decompMulHom_apply (h : HasCentralizingSqEndo Q)
    (b : twoElementSubloop h) (c : oddOrderSubloop h.1) :
    decompMulHom h (b, c) = (b : Q) * (c : Q) := by
  dsimp only [decompMulHom, MonoidHom.coe_mk, OneHom.coe_mk]

theorem decompMulHom_injective (h : HasCentralizingSqEndo Q) :
    Function.Injective (decompMulHom h) := by
  rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq
  change (b₁ : Q) * (c₁ : Q) = (b₂ : Q) * (c₂ : Q) at heq
  have hc₂_inv_mem : Loop.rightInv (c₂ : Q) ∈ oddOrderSet Q :=
    (isSubloop_oddOrderSet h.1).ldiv_mem c₂.2 (isSubloop_oddOrderSet h.1).one_mem
  let d : Q := (c₁ : Q) * Loop.rightInv (c₂ : Q)
  have hdO : d ∈ oddOrderSet Q := (isSubloop_oddOrderSet h.1).mul_mem c₁.2 hc₂_inv_mem
  have hc₂_inv_nuc :=
    Loop.mem_nucleus_iff.mp (Loop.mem_center_iff.mp (oddOrderSet_subset_center h.1 hc₂_inv_mem)).1
  have hbd : (b₁ : Q) * d = (b₂ : Q) := by
    calc (b₁ : Q) * d
        = (b₁ : Q) * ((c₁ : Q) * Loop.rightInv (c₂ : Q)) := rfl
      _ = ((b₁ : Q) * (c₁ : Q)) * Loop.rightInv (c₂ : Q) := (hc₂_inv_nuc.2.2 _ _).symm
      _ = ((b₂ : Q) * (c₂ : Q)) * Loop.rightInv (c₂ : Q) := by rw [heq]
      _ = (b₂ : Q) * ((c₂ : Q) * Loop.rightInv (c₂ : Q)) := hc₂_inv_nuc.2.2 _ _
      _ = (b₂ : Q) := by rw [Loop.mul_rightInv, mul_one]
  have hdE : d ∈ twoElementSet Q := by
    have hld : d = Quasigroup.ldiv (b₁ : Q) (b₂ : Q) := Quasigroup.eq_ldiv_iff.mpr hbd
    rw [hld]
    exact (isNormalSubloop_twoElementSet h).1.ldiv_mem b₁.2 b₂.2
  have hd1 : d = 1 := by
    have hmem : d ∈ twoElementSet Q ∩ oddOrderSet Q := ⟨hdE, hdO⟩
    rw [twoElementSet_inter_oddOrderSet h.1.isPowerAssociative] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hb : b₁ = b₂ := Subtype.ext <| by rw [← hbd, hd1, mul_one]
  have hc : c₁ = c₂ := Subtype.ext <| by
    apply Quasigroup.mul_right_cancel (x := Loop.rightInv (c₂ : Q))
    rw [Loop.mul_rightInv]
    exact hd1
  exact Prod.ext hb hc

theorem decompMulHom_surjective (h : HasCentralizingSqEndo Q) (htors : IsTorsionLoop Q) :
    Function.Surjective (decompMulHom h) := by
  intro a
  rcases exists_mul_decomposition h htors a with ⟨b, hb, c, hc, hbc⟩
  exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), hbc⟩

/-- Decomposition theorem: a torsion loop `Q` in which squaring is a centralizing endomorphism is
multiplicatively isomorphic (hence isomorphic as a loop) to `E × O`, where `E` is the normal
subloop of 2-elements and `O` is the central abelian subloop of odd-order elements. -/
noncomputable def decompMulEquiv (h : HasCentralizingSqEndo Q) (htors : IsTorsionLoop Q) :
    Q ≃* (twoElementSubloop h × oddOrderSubloop h.1) :=
  (MulEquiv.ofBijective (decompMulHom h)
    ⟨decompMulHom_injective h, decompMulHom_surjective h htors⟩).symm

@[simp]
theorem decompMulEquiv_symm_apply (h : HasCentralizingSqEndo Q) (htors : IsTorsionLoop Q)
    (b : twoElementSubloop h) (c : oddOrderSubloop h.1) :
    (decompMulEquiv h htors).symm (b, c) = (b : Q) * (c : Q) := by
  dsimp only [decompMulEquiv, MulEquiv.symm_symm]
  exact decompMulHom_apply h b c

theorem mul_decompMulEquiv (h : HasCentralizingSqEndo Q) (htors : IsTorsionLoop Q) (a : Q) :
    ((decompMulEquiv h htors a).1 : Q) * ((decompMulEquiv h htors a).2 : Q) = a := by
  have h1 := (decompMulEquiv h htors).symm_apply_apply a
  rw [← decompMulEquiv_symm_apply h htors, Prod.mk.eta]
  exact h1

end DecompositionTheorem

end Papers.arxiv_2510_19961
