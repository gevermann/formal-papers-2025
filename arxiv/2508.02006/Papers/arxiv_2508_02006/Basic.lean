module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Al-Sulami, Hamza Fawzi, and Shengding
   Sun, "Exact algorithms for quadratic optimization over roots of unity", arXiv:2508.02006 (v1),
   https://arxiv.org/abs/2508.02006v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic Optimization over Roots of Unity: Basic Definitions

Shared canonical definitions for complex $m$-th roots of unity $B_m$, the product torus $B_m^n$,
the canonical parametrization by $\mathbb{Z}/m\mathbb{Z}$, Hermitian quadratic forms $z^* Q z$,
and the optimal value $\max_{z \in B_m^n} z^* Q z$ of the generalized QUBO problem.

## Main declarations

* `Papers.arxiv_2508_02006.primitiveRoot`: the principal primitive $m$-th root of unity
  $\omega = \exp(2\pi i / m)$, with `primitiveRoot_isPrimitiveRoot`, `primitiveRoot_pow_eq_one`,
  `norm_primitiveRoot`, and `star_primitiveRoot_pow`.
* `Papers.arxiv_2508_02006.rootsOfUnitySet`: the set $B_m = \{z \in \mathbb{C} : z^m = 1\}$,
  with finiteness, nonemptiness, unit-norm, conjugate-equals-inverse, and range API.
* `Papers.arxiv_2508_02006.zmodToRoot` and `Papers.arxiv_2508_02006.zmodEquivRootsOfUnity`:
  the canonical bijection $\mathbb{Z}/m\mathbb{Z} \simeq B_m$ mapping addition to multiplication,
  negation to conjugation/inversion, and $0$ to $1$.
* `Papers.arxiv_2508_02006.rootsOfUnityVecSet`, `Papers.arxiv_2508_02006.zmodVecToRootVec`,
  and `Papers.arxiv_2508_02006.zmodVecEquivRootsOfUnityVec`: the product set $B_m^n$ and its
  canonical bijection with $(\mathbb{Z}/m\mathbb{Z})^n$.
* `Papers.arxiv_2508_02006.hermitianQuadForm` and
  `Papers.arxiv_2508_02006.hermitianQuadFormReal`: the quadratic form $z^* Q z$ and its real
  part, with summation formulas and reality for Hermitian $Q$.
* `Papers.arxiv_2508_02006.genQuboOptVal`, `Papers.arxiv_2508_02006.isGreatest_genQuboOptVal`,
  and `Papers.arxiv_2508_02006.exists_isGreatest_genQuboOptVal`: the generalized QUBO optimal
  value and attainment of the maximum for $m > 0$.

## Source correspondence

Read against `draft.tex` (`arXiv:2508.02006v1`):

* Section 1: `rootsOfUnitySet`, `rootsOfUnityVecSet`,
  `hermitianQuadForm`, `hermitianQuadFormReal`, `hermitianQuadForm_eq_sum`,
  `hermitianQuadForm_eq_sum_inv`, and `genQuboOptVal`.
* Section 4.1: `primitiveRoot` and its algebraic identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02006

open scoped Matrix

/-! ### Primitive $m$-th root of unity -/

section PrimitiveRoot

/-- The principal primitive $m$-th root of unity $\omega = \exp(2\pi i / m)$. -/
noncomputable def primitiveRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

/-- Definitional unfolding of `primitiveRoot`. -/
theorem primitiveRoot_def (m : ℕ) :
    primitiveRoot m = Complex.exp (2 * Real.pi * Complex.I / m) := rfl

/-- For `0 < m`, `primitiveRoot m` is a primitive `m`-th root of unity. -/
theorem primitiveRoot_isPrimitiveRoot {m : ℕ} (hm : 0 < m) :
    IsPrimitiveRoot (primitiveRoot m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

/-- For `0 < m`, `(primitiveRoot m) ^ m = 1`. -/
theorem primitiveRoot_pow_eq_one {m : ℕ} (hm : 0 < m) :
    primitiveRoot m ^ m = 1 :=
  (primitiveRoot_isPrimitiveRoot hm).pow_eq_one

/-- Every `primitiveRoot m` has unit complex norm. -/
@[simp]
theorem norm_primitiveRoot (m : ℕ) : ‖primitiveRoot m‖ = 1 := by
  have h : (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [primitiveRoot, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / m)

/-- Every `primitiveRoot m` is nonzero. -/
@[simp]
theorem primitiveRoot_ne_zero (m : ℕ) : primitiveRoot m ≠ 0 :=
  Complex.exp_ne_zero _

/-- The complex conjugate of `primitiveRoot m` equals its multiplicative inverse. -/
theorem star_primitiveRoot (m : ℕ) : star (primitiveRoot m) = (primitiveRoot m)⁻¹ := by
  have hmul : primitiveRoot m * star (primitiveRoot m) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_primitiveRoot]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

/-- The complex conjugate of `primitiveRoot m ^ k` equals `(primitiveRoot m ^ k)⁻¹`. -/
theorem star_primitiveRoot_pow (m k : ℕ) :
    star (primitiveRoot m ^ k) = (primitiveRoot m ^ k)⁻¹ := by
  rw [star_pow, star_primitiveRoot, inv_pow]

/-- Integer-exponent form of `star (ω ^ j) * ω ^ l = ω ^ (l - j)`. -/
theorem star_primitiveRoot_pow_mul_pow (m j l : ℕ) :
    star (primitiveRoot m ^ j) * primitiveRoot m ^ l =
      primitiveRoot m ^ ((l : ℤ) - (j : ℤ)) := by
  rw [star_primitiveRoot_pow, sub_eq_add_neg, zpow_add₀ (primitiveRoot_ne_zero m), zpow_neg,
    zpow_natCast, zpow_natCast, mul_comm]

/-- Exponential expression for `primitiveRoot m ^ k`. -/
theorem primitiveRoot_pow_eq_exp (m k : ℕ) :
    primitiveRoot m ^ k = Complex.exp (2 * Real.pi * Complex.I * k / m) := by
  rw [primitiveRoot, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Reducing the exponent of `primitiveRoot m` modulo `m` leaves the value unchanged. -/
theorem primitiveRoot_pow_mod {m : ℕ} (hm : 0 < m) (k : ℕ) :
    primitiveRoot m ^ (k % m) = primitiveRoot m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, primitiveRoot_pow_eq_one hm, one_pow, one_mul]

/-- Distinct residues in `Fin m` yield distinct powers of `primitiveRoot m`. -/
theorem primitiveRoot_pow_injective_fin {m : ℕ} (hm : 0 < m) :
    Function.Injective fun k : Fin m ↦ primitiveRoot m ^ (k : ℕ) := by
  intro a b hab
  exact Fin.ext ((primitiveRoot_isPrimitiveRoot hm).injOn_pow
    (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)

end PrimitiveRoot

/-! ### Complex $m$-th roots of unity $B_m$ and $\mathbb{Z}/m\mathbb{Z}$ parametrization -/

section RootsOfUnitySet

/-- The set $B_m = \{z \in \mathbb{C} : z^m = 1\}$ of complex $m$-th roots of unity. -/
def rootsOfUnitySet (m : ℕ) : Set ℂ :=
  {z : ℂ | z ^ m = 1}

@[simp]
theorem mem_rootsOfUnitySet {m : ℕ} {z : ℂ} :
    z ∈ rootsOfUnitySet m ↔ z ^ m = 1 := Iff.rfl

/-- `1` is an `m`-th root of unity for every `m`. -/
theorem one_mem_rootsOfUnitySet (m : ℕ) : (1 : ℂ) ∈ rootsOfUnitySet m := by
  simp

/-- For `0 < m`, `primitiveRoot m` lies in `rootsOfUnitySet m`. -/
theorem primitiveRoot_mem_rootsOfUnitySet {m : ℕ} (hm : 0 < m) :
    primitiveRoot m ∈ rootsOfUnitySet m :=
  primitiveRoot_pow_eq_one hm

/-- For `0 < m`, every natural power of `primitiveRoot m` lies in `rootsOfUnitySet m`. -/
theorem primitiveRoot_pow_mem_rootsOfUnitySet {m : ℕ} (hm : 0 < m) (k : ℕ) :
    primitiveRoot m ^ k ∈ rootsOfUnitySet m := by
  rw [mem_rootsOfUnitySet, ← pow_mul, mul_comm, pow_mul, primitiveRoot_pow_eq_one hm, one_pow]

/-- The set `rootsOfUnitySet m` is closed under multiplication. -/
theorem mul_mem_rootsOfUnitySet {m : ℕ} {z w : ℂ}
    (hz : z ∈ rootsOfUnitySet m) (hw : w ∈ rootsOfUnitySet m) :
    z * w ∈ rootsOfUnitySet m := by
  rw [mem_rootsOfUnitySet, mul_pow, hz, hw, mul_one]

/-- The set `rootsOfUnitySet m` is closed under inversion. -/
theorem inv_mem_rootsOfUnitySet {m : ℕ} {z : ℂ} (hz : z ∈ rootsOfUnitySet m) :
    z⁻¹ ∈ rootsOfUnitySet m := by
  rw [mem_rootsOfUnitySet, inv_pow, hz, inv_one]

/-- The set `rootsOfUnitySet m` is closed under complex conjugation. -/
theorem star_mem_rootsOfUnitySet {m : ℕ} {z : ℂ} (hz : z ∈ rootsOfUnitySet m) :
    star z ∈ rootsOfUnitySet m := by
  rw [mem_rootsOfUnitySet, ← star_pow, hz, star_one]

/-- For `0 < m`, `rootsOfUnitySet m` equals the range of `k ↦ primitiveRoot m ^ k` on `Fin m`. -/
theorem rootsOfUnitySet_eq_range_fin {m : ℕ} (hm : 0 < m) :
    rootsOfUnitySet m = Set.range fun k : Fin m ↦ primitiveRoot m ^ (k : ℕ) := by
  ext z
  constructor
  · intro hz
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨k, hk, rfl⟩ := (primitiveRoot_isPrimitiveRoot hm).eq_pow_of_pow_eq_one hz
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact primitiveRoot_pow_mem_rootsOfUnitySet hm k

/-- For `0 < m`, `rootsOfUnitySet m` is finite. -/
theorem rootsOfUnitySet_finite {m : ℕ} (hm : 0 < m) : (rootsOfUnitySet m).Finite := by
  rw [rootsOfUnitySet_eq_range_fin hm]
  exact Set.finite_range _

/-- For every `m`, `rootsOfUnitySet m` is nonempty (containing `1`). -/
theorem rootsOfUnitySet_nonempty (m : ℕ) : (rootsOfUnitySet m).Nonempty :=
  ⟨1, one_mem_rootsOfUnitySet m⟩

/-- Every element of `rootsOfUnitySet m` (`0 < m`) has complex norm `1`. -/
theorem norm_eq_one_of_mem_rootsOfUnitySet {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ rootsOfUnitySet m) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hz hm.ne'

/-- Every element of `rootsOfUnitySet m` (`0 < m`) is nonzero. -/
theorem ne_zero_of_mem_rootsOfUnitySet {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ rootsOfUnitySet m) : z ≠ 0 := by
  intro h0
  have hnorm := norm_eq_one_of_mem_rootsOfUnitySet hm hz
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On `rootsOfUnitySet m` (`0 < m`), complex conjugation coincides with inversion. -/
theorem star_eq_inv_of_mem_rootsOfUnitySet {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ rootsOfUnitySet m) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_eq_one_of_mem_rootsOfUnitySet hm hz]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

/-- Canonical map `ZMod m → ℂ` sending `a ↦ primitiveRoot m ^ a.val`. -/
noncomputable def zmodToRoot (m : ℕ) (a : ZMod m) : ℂ :=
  primitiveRoot m ^ a.val

/-- Definitional unfolding of `zmodToRoot`. -/
theorem zmodToRoot_def (m : ℕ) (a : ZMod m) :
    zmodToRoot m a = primitiveRoot m ^ a.val := rfl

/-- `zmodToRoot m` maps `0` to `1` for `0 < m`. -/
@[simp]
theorem zmodToRoot_zero {m : ℕ} (hm : 0 < m) : zmodToRoot m 0 = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [zmodToRoot, ZMod.val_zero, pow_zero]

/-- For `0 < m`, `zmodToRoot m a` lies in `rootsOfUnitySet m`. -/
theorem zmodToRoot_mem {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    zmodToRoot m a ∈ rootsOfUnitySet m :=
  primitiveRoot_pow_mem_rootsOfUnitySet hm a.val

/-- For `0 < m` and `k : ℕ`, `zmodToRoot m (k : ZMod m) = primitiveRoot m ^ k`. -/
theorem zmodToRoot_natCast {m : ℕ} (hm : 0 < m) (k : ℕ) :
    zmodToRoot m (k : ZMod m) = primitiveRoot m ^ k := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [zmodToRoot, ZMod.val_natCast, primitiveRoot_pow_mod hm]

/-- For `0 < m`, `zmodToRoot m` converts addition in `ZMod m` to multiplication in `ℂ`. -/
theorem zmodToRoot_add {m : ℕ} (hm : 0 < m) (a b : ZMod m) :
    zmodToRoot m (a + b) = zmodToRoot m a * zmodToRoot m b := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [zmodToRoot, ZMod.val_add, primitiveRoot_pow_mod hm, pow_add, zmodToRoot, zmodToRoot]

/-- For `0 < m`, `zmodToRoot m (-a)` equals `star (zmodToRoot m a)`. -/
theorem zmodToRoot_neg {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    zmodToRoot m (-a) = star (zmodToRoot m a) := by
  have hmul : zmodToRoot m a * zmodToRoot m (-a) = 1 := by
    rw [← zmodToRoot_add hm, add_neg_cancel, zmodToRoot_zero hm]
  rw [star_eq_inv_of_mem_rootsOfUnitySet hm (zmodToRoot_mem hm a)]
  exact eq_inv_of_mul_eq_one_right hmul

/-- For `0 < m`, `zmodToRoot m (-a)` equals `(zmodToRoot m a)⁻¹`. -/
theorem zmodToRoot_neg_eq_inv {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    zmodToRoot m (-a) = (zmodToRoot m a)⁻¹ := by
  rw [zmodToRoot_neg hm, star_eq_inv_of_mem_rootsOfUnitySet hm (zmodToRoot_mem hm a)]

/-- For `0 < m`, `zmodToRoot m (a - b) = star (zmodToRoot m b) * zmodToRoot m a`. -/
theorem zmodToRoot_sub {m : ℕ} (hm : 0 < m) (a b : ZMod m) :
    zmodToRoot m (a - b) = star (zmodToRoot m b) * zmodToRoot m a := by
  rw [sub_eq_add_neg, zmodToRoot_add hm, zmodToRoot_neg hm, mul_comm]

/-- For `0 < m`, `zmodToRoot m (k • a) = zmodToRoot m a ^ k`. -/
theorem zmodToRoot_nsmul {m : ℕ} (hm : 0 < m) (k : ℕ) (a : ZMod m) :
    zmodToRoot m (k • a) = zmodToRoot m a ^ k := by
  induction k with
  | zero => simp [zmodToRoot_zero hm]
  | succ k ih =>
    rw [succ_nsmul, zmodToRoot_add hm, ih, pow_succ]

/-- For `0 < m`, `zmodToRoot m` is injective. -/
theorem zmodToRoot_injective {m : ℕ} (hm : 0 < m) : Function.Injective (zmodToRoot m) := by
  have : NeZero m := ⟨hm.ne'⟩
  intro a b hab
  have hval : a.val = b.val :=
    (primitiveRoot_isPrimitiveRoot hm).injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr a.val_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.val_lt)) hab
  exact ZMod.val_injective m hval

/-- For `0 < m`, the range of `zmodToRoot m` is `rootsOfUnitySet m`. -/
theorem range_zmodToRoot {m : ℕ} (hm : 0 < m) :
    Set.range (zmodToRoot m) = rootsOfUnitySet m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [rootsOfUnitySet_eq_range_fin hm]
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.val, a.val_lt⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ZMod m), ?_⟩
    exact zmodToRoot_natCast hm k

/-- For `0 < m`, `zmodToRoot m` is a bijection from `Set.univ` onto `rootsOfUnitySet m`. -/
theorem zmodToRoot_bijOn {m : ℕ} (hm : 0 < m) :
    Set.BijOn (zmodToRoot m) Set.univ (rootsOfUnitySet m) := by
  refine ⟨fun a _ ↦ zmodToRoot_mem hm a, (zmodToRoot_injective hm).injOn, ?_⟩
  intro z hz
  rw [← range_zmodToRoot hm] at hz
  obtain ⟨a, rfl⟩ := hz
  exact ⟨a, Set.mem_univ a, rfl⟩

/-- Canonical equivalence between `ZMod m` and the subtype `rootsOfUnitySet m` for `0 < m`. -/
noncomputable def zmodEquivRootsOfUnity {m : ℕ} (hm : 0 < m) :
    ZMod m ≃ rootsOfUnitySet m :=
  Equiv.ofBijective (fun a ↦ ⟨zmodToRoot m a, zmodToRoot_mem hm a⟩)
    ⟨fun _ _ h ↦ zmodToRoot_injective hm (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      rw [← range_zmodToRoot hm] at hz
      obtain ⟨a, rfl⟩ := hz
      exact ⟨a, rfl⟩⟩

@[simp]
theorem zmodEquivRootsOfUnity_apply {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    (zmodEquivRootsOfUnity hm a : ℂ) = zmodToRoot m a := rfl

@[simp]
theorem zmodToRoot_zmodEquivRootsOfUnity_symm {m : ℕ} (hm : 0 < m)
    (z : rootsOfUnitySet m) :
    zmodToRoot m ((zmodEquivRootsOfUnity hm).symm z) = z := by
  exact congrArg Subtype.val ((zmodEquivRootsOfUnity hm).apply_symm_apply z)

@[simp]
theorem zmodEquivRootsOfUnity_symm_zmodToRoot {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    (zmodEquivRootsOfUnity hm).symm ⟨zmodToRoot m a, zmodToRoot_mem hm a⟩ = a :=
  (zmodEquivRootsOfUnity hm).symm_apply_apply a

end RootsOfUnitySet

/-! ### Product torus $B_m^n$ -/

section RootsOfUnityVecSet

/-- The product set $B_m^n = \{z \in \mathbb{C}^n : z_i^m = 1 \text{ for all } i\}$. -/
def rootsOfUnityVecSet (m n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∀ i, z i ∈ rootsOfUnitySet m}

@[simp]
theorem mem_rootsOfUnityVecSet {m n : ℕ} {z : Fin n → ℂ} :
    z ∈ rootsOfUnityVecSet m n ↔ ∀ i, z i ∈ rootsOfUnitySet m := Iff.rfl

/-- For `0 < m`, `rootsOfUnityVecSet m n` is finite. -/
theorem rootsOfUnityVecSet_finite {m n : ℕ} (hm : 0 < m) :
    (rootsOfUnityVecSet m n).Finite := by
  have h : rootsOfUnityVecSet m n = Set.univ.pi fun _ : Fin n ↦ rootsOfUnitySet m := by
    ext z
    simp [rootsOfUnityVecSet]
  rw [h]
  exact Set.Finite.pi fun _ ↦ rootsOfUnitySet_finite hm

/-- For every `m` and `n`, `rootsOfUnityVecSet m n` is nonempty. -/
theorem rootsOfUnityVecSet_nonempty (m n : ℕ) : (rootsOfUnityVecSet m n).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ one_mem_rootsOfUnitySet m⟩

/-- Coordinatewise canonical map `(Fin n → ZMod m) → (Fin n → ℂ)` into $B_m^n$. -/
noncomputable def zmodVecToRootVec {n : ℕ} (m : ℕ) (x : Fin n → ZMod m) : Fin n → ℂ :=
  fun i ↦ zmodToRoot m (x i)

@[simp]
theorem zmodVecToRootVec_apply {n : ℕ} (m : ℕ) (x : Fin n → ZMod m) (i : Fin n) :
    zmodVecToRootVec m x i = zmodToRoot m (x i) := rfl

/-- For `0 < m`, `zmodVecToRootVec m x` lies in `rootsOfUnityVecSet m n`. -/
theorem zmodVecToRootVec_mem {m n : ℕ} (hm : 0 < m) (x : Fin n → ZMod m) :
    zmodVecToRootVec m x ∈ rootsOfUnityVecSet m n :=
  fun i ↦ zmodToRoot_mem hm (x i)

/-- For `0 < m`, `zmodVecToRootVec m` is injective. -/
theorem zmodVecToRootVec_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (zmodVecToRootVec (n := n) m) := by
  intro x y hxy
  funext i
  exact zmodToRoot_injective hm (congrFun hxy i)

/-- For `0 < m`, the range of `zmodVecToRootVec m` is `rootsOfUnityVecSet m n`. -/
theorem range_zmodVecToRootVec {m n : ℕ} (hm : 0 < m) :
    Set.range (zmodVecToRootVec (n := n) m) = rootsOfUnityVecSet m n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact zmodVecToRootVec_mem hm x
  · intro hz
    refine ⟨fun i ↦ (zmodEquivRootsOfUnity hm).symm ⟨z i, hz i⟩, ?_⟩
    funext i
    simp

/-- For `0 < m`, `zmodVecToRootVec m` is a bijection from `Set.univ` onto
`rootsOfUnityVecSet m n`. -/
theorem zmodVecToRootVec_bijOn {m n : ℕ} (hm : 0 < m) :
    Set.BijOn (zmodVecToRootVec (n := n) m) Set.univ (rootsOfUnityVecSet m n) := by
  refine ⟨fun x _ ↦ zmodVecToRootVec_mem hm x, (zmodVecToRootVec_injective hm).injOn, ?_⟩
  intro z hz
  rw [← range_zmodVecToRootVec hm] at hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨x, Set.mem_univ x, rfl⟩

/-- Canonical equivalence `(Fin n → ZMod m) ≃ rootsOfUnityVecSet m n` for `0 < m`. -/
noncomputable def zmodVecEquivRootsOfUnityVec {m n : ℕ} (hm : 0 < m) :
    (Fin n → ZMod m) ≃ rootsOfUnityVecSet m n :=
  Equiv.ofBijective (fun x ↦ ⟨zmodVecToRootVec m x, zmodVecToRootVec_mem hm x⟩)
    ⟨fun _ _ h ↦ zmodVecToRootVec_injective hm (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      rw [← range_zmodVecToRootVec hm] at hz
      obtain ⟨x, rfl⟩ := hz
      exact ⟨x, rfl⟩⟩

@[simp]
theorem zmodVecEquivRootsOfUnityVec_apply {m n : ℕ} (hm : 0 < m) (x : Fin n → ZMod m) :
    (zmodVecEquivRootsOfUnityVec hm x : Fin n → ℂ) = zmodVecToRootVec m x := rfl

@[simp]
theorem zmodVecToRootVec_zmodVecEquivRootsOfUnityVec_symm {m n : ℕ} (hm : 0 < m)
    (z : rootsOfUnityVecSet m n) :
    zmodVecToRootVec m ((zmodVecEquivRootsOfUnityVec hm).symm z) = z :=
  congrArg Subtype.val ((zmodVecEquivRootsOfUnityVec hm).apply_symm_apply z)

@[simp]
theorem zmodVecEquivRootsOfUnityVec_symm_zmodVecToRootVec {m n : ℕ} (hm : 0 < m)
    (x : Fin n → ZMod m) :
    (zmodVecEquivRootsOfUnityVec hm).symm ⟨zmodVecToRootVec m x, zmodVecToRootVec_mem hm x⟩ = x :=
  (zmodVecEquivRootsOfUnityVec hm).symm_apply_apply x

end RootsOfUnityVecSet

/-! ### Hermitian quadratic forms and generalized QUBO optimal value -/

section QuadForm

/-- The complex Hermitian quadratic form $z^* Q z$ for $Q \in \mathbb{C}^{n \times n}$ and
$z \in \mathbb{C}^n$. -/
def hermitianQuadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℂ :=
  star z ⬝ᵥ Q *ᵥ z

/-- Definitional unfolding of `hermitianQuadForm`. -/
theorem hermitianQuadForm_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    hermitianQuadForm Q z = star z ⬝ᵥ Q *ᵥ z := rfl

/-- The real part $\mathrm{Re}(z^* Q z)$ of the quadratic form `hermitianQuadForm Q z`. For
Hermitian `Q`, this equals `hermitianQuadForm Q z` as a complex number. -/
def hermitianQuadFormReal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  (hermitianQuadForm Q z).re

/-- Definitional unfolding of `hermitianQuadFormReal`. -/
theorem hermitianQuadFormReal_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    hermitianQuadFormReal Q z = (hermitianQuadForm Q z).re := rfl

/-- Double-sum expansion $z^* Q z = \sum_{i, j} Q_{ij} z_i^* z_j$. -/
theorem hermitianQuadForm_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    hermitianQuadForm Q z = ∑ i : Fin n, ∑ j : Fin n, Q i j * star (z i) * z j := by
  simp only [hermitianQuadForm, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inverse-coordinate expansion $z^* Q z = \sum_{i, j} Q_{ij} z_i^{-1} z_j$ on $B_m^n$
for $m > 0$. -/
theorem hermitianQuadForm_eq_sum_inv {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ)
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) :
    hermitianQuadForm Q z = ∑ i : Fin n, ∑ j : Fin n, Q i j * (z i)⁻¹ * z j := by
  rw [hermitianQuadForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_eq_inv_of_mem_rootsOfUnitySet hm (hz i)]

/-- For Hermitian `Q`, `hermitianQuadForm Q z` is fixed by complex conjugation. -/
theorem star_hermitianQuadForm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) (z : Fin n → ℂ) :
    star (hermitianQuadForm Q z) = hermitianQuadForm Q z := by
  rw [hermitianQuadForm_eq_sum, star_sum]
  simp only [star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hQ.apply i j]
  ring

/-- For Hermitian `Q`, the imaginary part of `hermitianQuadForm Q z` vanishes. -/
theorem hermitianQuadForm_im_eq_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) (z : Fin n → ℂ) :
    (hermitianQuadForm Q z).im = 0 := by
  have h := star_hermitianQuadForm hQ z
  rw [Complex.star_def, Complex.conj_eq_iff_im] at h
  exact h

/-- For Hermitian `Q`, casting `hermitianQuadFormReal Q z` to `ℂ` recovers
`hermitianQuadForm Q z`. -/
theorem ofReal_hermitianQuadFormReal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) (z : Fin n → ℂ) :
    (hermitianQuadFormReal Q z : ℂ) = hermitianQuadForm Q z := by
  apply Complex.ext
  · rfl
  · simp [hermitianQuadForm_im_eq_zero hQ z]

/-- Scaling invariance law `(c • z)^* Q (c • z) = (star c * c) * (z^* Q z)`. -/
theorem hermitianQuadForm_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (z : Fin n → ℂ) :
    hermitianQuadForm Q (c • z) = (star c * c) * hermitianQuadForm Q z := by
  simp only [hermitianQuadForm_eq_sum, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Real-part scaling law `Re((c • z)^* Q (c • z)) = ‖c‖ ^ 2 * Re(z^* Q z)`. -/
theorem hermitianQuadFormReal_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (z : Fin n → ℂ) :
    hermitianQuadFormReal Q (c • z) = ‖c‖ ^ 2 * hermitianQuadFormReal Q z := by
  have hsc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [hermitianQuadFormReal, hermitianQuadForm_smul, hsc, Complex.re_ofReal_mul]
  rfl

/-- The generalized QUBO optimal value $\max_{z \in B_m^n} \mathrm{Re}(z^* Q z)$, defined as the
supremum over $B_m^n$. For $m > 0$ this supremum is an attained maximum. -/
noncomputable def genQuboOptVal {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup (hermitianQuadFormReal Q '' rootsOfUnityVecSet m n)

/-- Definitional unfolding of `genQuboOptVal`. -/
theorem genQuboOptVal_def {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal m Q = sSup (hermitianQuadFormReal Q '' rootsOfUnityVecSet m n) := rfl

/-- For `0 < m`, `genQuboOptVal m Q` is the greatest element of the objective image on $B_m^n$. -/
theorem isGreatest_genQuboOptVal {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest (hermitianQuadFormReal Q '' rootsOfUnityVecSet m n) (genQuboOptVal m Q) :=
  ((rootsOfUnityVecSet_nonempty m n).image _).isGreatest_csSup
    ((rootsOfUnityVecSet_finite hm).image _)

/-- For `0 < m`, `genQuboOptVal m Q` is attained at some feasible vector `z ∈ B_m^n` and bounds
every other feasible value. -/
theorem exists_isGreatest_genQuboOptVal {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z ∈ rootsOfUnityVecSet m n,
      hermitianQuadFormReal Q z = genQuboOptVal m Q ∧
      ∀ w ∈ rootsOfUnityVecSet m n, hermitianQuadFormReal Q w ≤ genQuboOptVal m Q := by
  have hgr := isGreatest_genQuboOptVal hm Q
  obtain ⟨z, hz, hval⟩ := hgr.1
  exact ⟨z, hz, hval, fun w hw ↦ hgr.2 ⟨w, hw, rfl⟩⟩

/-- For `0 < m`, every feasible vector in $B_m^n$ has objective at most `genQuboOptVal m Q`. -/
theorem hermitianQuadFormReal_le_genQuboOptVal {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℂ) {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) :
    hermitianQuadFormReal Q z ≤ genQuboOptVal m Q :=
  (isGreatest_genQuboOptVal hm Q).2 ⟨z, hz, rfl⟩

end QuadForm

end Papers.arxiv_2508_02006
