module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2509_17587.WreathCommutator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Even-Weight `ZMod 2` Submodule, Rank-Nullity, and Orthogonal Duality

This module provides the `ZMod 2` linear-algebra and orthogonal-duality infrastructure over `Fin 22`
used to count commuting pairs in `GMacHale`:

* `Vec22`, `evenSubmodule`, `mem_evenSubmodule_iff`: the `21`-dimensional even-weight subspace of
  `Fin 22 → ZMod 2`.
* `commVecPairMap`, `commRank`, `natCard_ker_commVecPairMap`, `commRank_conj`, `commRank_symm`:
  the commutator-fiber linear map `(u, v) ↦ (1 + m)u + (1 + c)v`, its rank, kernel cardinality,
  conjugation invariance, and symmetry.
* `dualSpace`, `two_mul_pow_sub_commRank`, `natCard_zmod2_module`: the orthogonal dual space of
  `im(1 + m) + im(1 + c)` in `Vec22` and its cardinality formula `2 * 2 ^ (21 - commRank m c)`.
-/

public section

namespace Papers.arxiv_2509_17587

/-- The `22`-dimensional vector space `Fin 22 → ZMod 2`. -/
abbrev Vec22 : Type := Fin 22 → ZMod 2

/-- The `21`-dimensional even-weight subspace of `Vec22`. -/
def evenSubmodule : Submodule (ZMod 2) Vec22 where
  carrier := { v | ∑ i : Fin 22, v i = 0 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ i : Fin 22, (u i + v i) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change ∑ i : Fin 22, c * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Membership in `evenSubmodule` coincides with `IsEvenVec`. -/
theorem mem_evenSubmodule_iff (v : Vec22) : v ∈ evenSubmodule ↔ IsEvenVec v :=
  (isEvenVec_iff v).symm

private theorem evenBasisVec_succ_apply (i j : Fin 21) :
    evenBasisVec i j.succ = if i = j then 1 else 0 := by
  simp only [evenBasisVec_apply, Fin.val_succ]
  have h0 : (j.1 + 1 == 0) = false := beq_false_of_ne (by omega)
  rw [h0]
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : (j.1 + 1 == i.1 + 1) = false :=
      beq_false_of_ne (fun h ↦ hij (Fin.ext (by omega)))
    rw [hneq, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    decide

private theorem evenBasisVec_zero_apply (i : Fin 21) : evenBasisVec i 0 = 1 := by
  simp [evenBasisVec_apply]

private theorem sum_mul_evenBasisVec (f : Vec22) (k : Fin 21) :
    ∑ j : Fin 22, f j * evenBasisVec k j = f 0 + f k.succ := by
  rw [Fin.sum_univ_succ, evenBasisVec_zero_apply, mul_one]
  have htail : ∑ j : Fin 21, f j.succ * evenBasisVec k j.succ = f k.succ := by
    simp only [evenBasisVec_succ_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [htail]

private noncomputable def evenBasis : Module.Basis (Fin 21) (ZMod 2) evenSubmodule :=
  Module.Basis.mk
    (v := fun i : Fin 21 ↦
      ⟨evenBasisVec i, (mem_evenSubmodule_iff _).mpr (isEvenVec_evenBasisVec i)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hcoord := congrArg (fun x : evenSubmodule ↦ x.1 j.succ) hg
      change (∑ i : Fin 21, g i * evenBasisVec i j.succ) = 0 at hcoord
      simp only [evenBasisVec_succ_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcoord
      exact hcoord)
    (by
      intro x _
      have hx : x = ∑ i : Fin 21,
          x.1 i.succ •
            (⟨evenBasisVec i, (mem_evenSubmodule_iff _).mpr (isEvenVec_evenBasisVec i)⟩ :
              evenSubmodule) :=
        Subtype.ext (eq_sum_evenBasisVec ((mem_evenSubmodule_iff _).mp x.2))
      rw [hx]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem evenBasis_apply_val (k : Fin 21) : (evenBasis k).1 = evenBasisVec k := by
  simp [evenBasis]

private theorem finrank_evenSubmodule : Module.finrank (ZMod 2) evenSubmodule = 21 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Module.finrank_eq_card_basis evenBasis, Fintype.card_fin]

/-- Cardinality of a finite-dimensional `ZMod 2`-module in terms of its `finrank`. -/
theorem natCard_zmod2_module (K : Type*) [AddCommGroup K] [Module (ZMod 2) K]
    [Module.Finite (ZMod 2) K] :
    Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.finBasis (ZMod 2) K
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_fin]

/-- Linear map `(u, v) ↦ (1 + m)u + (1 + c)v` governing commuting pairs over `(c, m)`. -/
def commVecPairMap (m c : M22) :
    evenSubmodule × evenSubmodule →ₗ[ZMod 2] evenSubmodule where
  toFun p :=
    ⟨(p.1.1 + permActVec m p.1.1) + (p.2.1 + permActVec c p.2.1),
      (mem_evenSubmodule_iff _).mpr
        (isEvenVec_add (isEvenVec_add_permActVec m p.1.1) (isEvenVec_add_permActVec c p.2.1))⟩
  map_add' p q := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, permActVec_add, Pi.add_apply]
    have h8 : ∀ a b c d e f g h : ZMod 2,
        a + e + (b + f) + (c + g + (d + h)) = a + b + (c + d) + (e + f + (g + h)) := by decide
    exact h8 _ _ _ _ _ _ _ _
  map_smul' r p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, permActVec_smul, Pi.add_apply,
      Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Coordinate formula for `commVecPairMap`. -/
@[simp]
theorem commVecPairMap_apply (m c : M22) (p : evenSubmodule × evenSubmodule) :
    (commVecPairMap m c p).1 =
      (p.1.1 + permActVec m p.1.1) + (p.2.1 + permActVec c p.2.1) := by
  rfl

/-- Rank of `commVecPairMap m c`, i.e., `dim(im(1 + m) + im(1 + c))`. -/
noncomputable def commRank (m c : M22) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (commVecPairMap m c))

private theorem commRank_le (m c : M22) : commRank m c ≤ 21 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Submodule.finrank_le _).trans finrank_evenSubmodule.le

/-- Cardinality of `ker (commVecPairMap m c)` expressed via `commRank m c`. -/
theorem natCard_ker_commVecPairMap (m c : M22) :
    Nat.card (LinearMap.ker (commVecPairMap m c)) = 2 ^ 21 * 2 ^ (21 - commRank m c) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (commVecPairMap m c)
  rw [Module.finrank_prod, finrank_evenSubmodule] at hrk
  have hd : commRank m c ≤ 21 := commRank_le m c
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (commVecPairMap m c)) =
      21 + (21 - commRank m c) := by
    change commRank m c + Module.finrank (ZMod 2) (LinearMap.ker (commVecPairMap m c)) = 21 + 21
      at hrk
    omega
  rw [natCard_zmod2_module, hker, pow_add]

private def permActEquiv (g : M22) : evenSubmodule ≃ₗ[ZMod 2] evenSubmodule where
  toFun u := ⟨permActVec g u.1,
    (mem_evenSubmodule_iff _).mpr (isEvenVec_permActVec g ((mem_evenSubmodule_iff _).mp u.2))⟩
  invFun u := ⟨permActVec g⁻¹ u.1,
    (mem_evenSubmodule_iff _).mpr (isEvenVec_permActVec g⁻¹ ((mem_evenSubmodule_iff _).mp u.2))⟩
  left_inv u := Subtype.ext (by
    change permActVec g⁻¹ (permActVec g u.1) = u.1
    rw [← permActVec_mul, inv_mul_cancel, permActVec_one])
  right_inv u := Subtype.ext (by
    change permActVec g (permActVec g⁻¹ u.1) = u.1
    rw [← permActVec_mul, mul_inv_cancel, permActVec_one])
  map_add' u v := Subtype.ext (permActVec_add g u.1 v.1)
  map_smul' r u := Subtype.ext (permActVec_smul g r u.1)

private theorem permActVec_conj (g m : M22) (u : Vec22) :
    permActVec (g * m * g⁻¹) (permActVec g u) = permActVec g (permActVec m u) := by
  rw [← permActVec_mul, ← permActVec_mul]
  congr 1; group

/-- Conjugating both `m` and `c` by `g` preserves `commRank m c`. -/
theorem commRank_conj (g m c : M22) :
    commRank (g * m * g⁻¹) (g * c * g⁻¹) = commRank m c := by
  have hrange : LinearMap.range (commVecPairMap (g * m * g⁻¹) (g * c * g⁻¹)) =
      (LinearMap.range (commVecPairMap m c)).map (permActEquiv g).toLinearMap := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, Prod.exists]
    constructor
    · rintro ⟨u, v, rfl⟩
      refine ⟨commVecPairMap m c (permActEquiv g⁻¹ u, permActEquiv g⁻¹ v), ⟨_, _, rfl⟩, ?_⟩
      ext i
      simp only [permActEquiv, commVecPairMap, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, permActVec_add, ← permActVec_mul, mul_inv_cancel, permActVec_one,
        mul_assoc]
    · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
      refine ⟨permActEquiv g u, permActEquiv g v, ?_⟩
      ext i
      simp only [permActEquiv, commVecPairMap, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, permActVec_add, permActVec_conj]
  unfold commRank
  rw [hrange]
  exact LinearEquiv.finrank_map_eq (permActEquiv g) _

/-- `commRank m c` is symmetric in `m` and `c`. -/
theorem commRank_symm (m c : M22) : commRank m c = commRank c m := by
  let swap : (evenSubmodule × evenSubmodule) ≃ₗ[ZMod 2] (evenSubmodule × evenSubmodule) :=
    { toFun := fun p ↦ (p.2, p.1)
      invFun := fun p ↦ (p.2, p.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range (commVecPairMap m c) =
      LinearMap.range ((commVecPairMap c m).comp swap.toLinearMap) := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Prod.exists]
    constructor
    · rintro ⟨u, v, rfl⟩
      refine ⟨u, v, ?_⟩
      ext i
      simp only [commVecPairMap, swap, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
        Pi.add_apply]
      exact add_comm _ _
    · rintro ⟨u, v, rfl⟩
      refine ⟨u, v, ?_⟩
      ext i
      simp only [commVecPairMap, swap, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
        Pi.add_apply]
      exact add_comm _ _
  unfold commRank
  rw [hrange, LinearEquiv.range_comp]

/-- Orthogonal dual of `im(1 + m) + im(1 + c)` inside `Vec22`. -/
def dualSpace (m c : M22) : Submodule (ZMod 2) Vec22 where
  carrier := { w | (∀ i : Fin 22, w (m.1 i) + w i = w (m.1 0) + w 0) ∧
                   (∀ i : Fin 22, w (c.1 i) + w i = w (c.1 0) + w 0) }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hu.1 i; have h2 := hv.1 i; simp only [Pi.add_apply]
      calc u (m.1 i) + v (m.1 i) + (u i + v i) = (u (m.1 i) + u i) + (v (m.1 i) + v i) := by ring
        _ = (u (m.1 0) + u 0) + (v (m.1 0) + v 0) := by rw [h1, h2]
        _ = u (m.1 0) + v (m.1 0) + (u 0 + v 0) := by ring
    · have h1 := hu.2 i; have h2 := hv.2 i; simp only [Pi.add_apply]
      calc u (c.1 i) + v (c.1 i) + (u i + v i) = (u (c.1 i) + u i) + (v (c.1 i) + v i) := by ring
        _ = (u (c.1 0) + u 0) + (v (c.1 0) + v 0) := by rw [h1, h2]
        _ = u (c.1 0) + v (c.1 0) + (u 0 + v 0) := by ring
  smul_mem' r {w} hw :=
    ⟨fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hw.1 i],
     fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hw.2 i]⟩

/-- Membership characterization for `dualSpace m c`. -/
@[simp]
theorem mem_dualSpace_iff (m c : M22) (w : Vec22) :
    w ∈ dualSpace m c ↔
      (∀ i : Fin 22, w (m.1 i) + w i = w (m.1 0) + w 0) ∧
        (∀ i : Fin 22, w (c.1 i) + w i = w (c.1 0) + w 0) := by
  rfl

private theorem dot_add_permActVec (g : M22) (w u : Vec22) :
    ∑ j : Fin 22, w j * (u j + permActVec g u j) =
      ∑ j : Fin 22, (w (g.1 j) + w j) * u j := by
  simp only [mul_add, Finset.sum_add_distrib, add_mul]
  rw [add_comm]
  have hshift : ∑ j : Fin 22, w j * permActVec g u j = ∑ j : Fin 22, w (g.1 j) * u j := by
    refine Fintype.sum_equiv g.1.symm _ _ fun j ↦ ?_
    simp only [permActVec_apply, Subgroup.smul_def, Equiv.Perm.smul_def, Subgroup.coe_inv,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hshift]

private theorem mem_dualSpace_iff_dot_range (m c : M22) (w : Vec22) :
    (∀ x : LinearMap.range (commVecPairMap m c), ∑ j : Fin 22, w j * x.1.1 j = 0) ↔
      w ∈ dualSpace m c := by
  have hz : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
  have h0act (g : M22) : permActVec g 0 = 0 := by ext j; simp [permActVec_apply]
  constructor
  · intro hall
    rw [mem_dualSpace_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases eq_or_ne i 0 with rfl | hne
      · rfl
      · let k : Fin 21 := ⟨i.1 - 1, by omega⟩
        have hik : k.succ = i := Fin.ext (by simp [k]; omega)
        have h0 := hall ⟨commVecPairMap m c (evenBasis k, 0), ⟨_, rfl⟩⟩
        simp only [commVecPairMap_apply, evenBasis_apply_val, ZeroMemClass.coe_zero,
          h0act, Pi.add_apply, Pi.zero_apply, add_zero] at h0
        rw [dot_add_permActVec, sum_mul_evenBasisVec, hik] at h0
        exact hz _ _ h0
    · rcases eq_or_ne i 0 with rfl | hne
      · rfl
      · let k : Fin 21 := ⟨i.1 - 1, by omega⟩
        have hik : k.succ = i := Fin.ext (by simp [k]; omega)
        have h0 := hall ⟨commVecPairMap m c (0, evenBasis k), ⟨_, rfl⟩⟩
        simp only [commVecPairMap_apply, evenBasis_apply_val, ZeroMemClass.coe_zero,
          h0act, Pi.add_apply, Pi.zero_apply, zero_add] at h0
        rw [dot_add_permActVec, sum_mul_evenBasisVec, hik] at h0
        exact hz _ _ h0
  · rintro hw ⟨y, ⟨u, v⟩, rfl⟩
    rw [mem_dualSpace_iff] at hw
    simp only [commVecPairMap_apply, Pi.add_apply]
    have hsplit : ∑ j : Fin 22, w j *
        (u.1 j + permActVec m u.1 j + (v.1 j + permActVec c v.1 j)) =
        (∑ j : Fin 22, w j * (u.1 j + permActVec m u.1 j)) +
          ∑ j : Fin 22, w j * (v.1 j + permActVec c v.1 j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit, dot_add_permActVec, dot_add_permActVec]
    have hm : ∀ j : Fin 22, w (m.1 j) + w j = w (m.1 0) + w 0 := hw.1
    have hc : ∀ j : Fin 22, w (c.1 j) + w j = w (c.1 0) + w 0 := hw.2
    simp_rw [hm, hc, ← Finset.mul_sum]
    have hu : ∑ j : Fin 22, u.1 j = 0 := u.2
    have hv : ∑ j : Fin 22, v.1 j = 0 := v.2
    rw [hu, hv, mul_zero, mul_zero, add_zero]

/-- Cardinality duality relating `commRank m c` and `Nat.card (dualSpace m c)`. -/
theorem two_mul_pow_sub_commRank (m c : M22) :
    2 * 2 ^ (21 - commRank m c) = Nat.card (dualSpace m c) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := LinearMap.range (commVecPairMap m c)
  let b : Module.Basis (Fin (commRank m c)) (ZMod 2) R := Module.finBasis (ZMod 2) R
  let dotMap : Vec22 →ₗ[ZMod 2] (Fin (commRank m c) → ZMod 2) :=
    { toFun := fun w t ↦ ∑ j : Fin 22, w j * (b t).1.1 j
      map_add' := fun u v ↦ by
        ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker : LinearMap.ker dotMap = dualSpace m c := by
    ext w
    rw [LinearMap.mem_ker, ← mem_dualSpace_iff_dot_range]
    constructor
    · intro hw x
      have hx : x = ∑ t : Fin (commRank m c), b.repr x t • b t := (b.sum_repr x).symm
      have hval_sum : ∀ (S : Finset (Fin (commRank m c))) (g : Fin (commRank m c) → R)
          (j : Fin 22), (∑ t ∈ S, g t).1.1 j = ∑ t ∈ S, (g t).1.1 j := by
        intro S g j
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          rfl
      have hval : ∀ j : Fin 22, x.1.1 j = ∑ t : Fin (commRank m c), b.repr x t * (b t).1.1 j := by
        intro j
        conv_lhs => rw [hx]
        rw [hval_sum]
        rfl
      simp_rw [hval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht : ∑ j : Fin 22, w j * (b t).1.1 j = 0 := congrFun hw t
      calc ∑ j : Fin 22, w j * (b.repr x t * (b t).1.1 j)
          = b.repr x t * ∑ j : Fin 22, w j * (b t).1.1 j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [ht, mul_zero]
    · intro hall; ext t; exact hall (b t)
  have hsurj : Function.Surjective dotMap := by
    intro y
    let emb : R →ₗ[ZMod 2] Vec22 := evenSubmodule.subtype.comp R.subtype
    have hemb : Function.Injective emb := Subtype.val_injective.comp Subtype.val_injective
    let R' : Submodule (ZMod 2) Vec22 := LinearMap.range emb
    obtain ⟨S, hRS⟩ := Submodule.exists_isCompl R'
    let eR : R ≃ₗ[ZMod 2] R' := LinearEquiv.ofInjective emb hemb
    let φ : R →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) y
    let ψ : Vec22 →ₗ[ZMod 2] ZMod 2 :=
      φ.comp (eR.symm.toLinearMap.comp (Submodule.projectionOnto R' S hRS))
    refine ⟨fun j ↦ ψ (Pi.single j 1), ?_⟩
    ext t
    have hbasis_vec : (b t).1.1 = ∑ j : Fin 22, (b t).1.1 j • Pi.single j (1 : ZMod 2) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hdot : ∑ j : Fin 22, ψ (Pi.single j 1) * (b t).1.1 j = ψ (b t).1.1 := by
      conv_rhs => rw [hbasis_vec, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    change ∑ j : Fin 22, ψ (Pi.single j 1) * (b t).1.1 j = y t
    rw [hdot]
    have hproj : Submodule.projectionOnto R' S hRS (emb (b t)) = eR (b t) :=
      Submodule.projectionOnto_apply_left hRS (eR (b t))
    change φ (eR.symm (Submodule.projectionOnto R' S hRS (emb (b t)))) = y t
    rw [hproj, eR.symm_apply_apply]
    exact b.constr_basis (ZMod 2) y t
  have hrk := LinearMap.finrank_range_add_finrank_ker dotMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrk
  have hd : commRank m c ≤ 21 := commRank_le m c
  have hdim : Module.finrank (ZMod 2) (dualSpace m c) = 1 + (21 - commRank m c) := by omega
  rw [natCard_zmod2_module, hdim, pow_add, pow_one]

end Papers.arxiv_2509_17587
