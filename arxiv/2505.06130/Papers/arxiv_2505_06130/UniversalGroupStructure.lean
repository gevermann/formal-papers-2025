module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.FreeProductTwist
public import Papers.arxiv_2505_06130.FreeProductWords
public import Papers.arxiv_2505_06130.MultiplierSubgroups
public import Papers.arxiv_2505_06130.UniversalPresentations

import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06130.PSL2RHemiHonda

/-!
# Semidirect and Free-Product Structure of Universal Groups `B_{k,k,m}` and `H_{k,m}`

This module formalizes Section 4 (`\label{Section: universal groups}`, `main.tex` lines 516–607) of
Daan Heus, *"Powers of commutators in infinite groups"* (`arXiv:2505.06130v1`), constructing the
cyclic-relator group `G_{k,m}`, the automorphisms `σ` and `τ`, the semidirect-product
decompositions of `B_{k,k,m}` and `H_{k,m}`, the canonical embedding `B_{k,k,m} ↪ H_{k,m}`,
the reformulations of universal quasi-Burnside and quasi-Honda properties in `G_{k,m}`, and the
non-existence of hemi- and demi-Burnside solutions in `G_{k,m}` when `2 / k + 1 / m ≤ 1`.

## Main declarations

* `Papers.«arxiv-2505.06130».universalCyclicRelators`,
  `Papers.«arxiv-2505.06130».UniversalCyclicGroup`,
  `Papers.«arxiv-2505.06130».UniversalCyclicGroup.c`,
  `Papers.«arxiv-2505.06130».UniversalCyclicGroup.lift`: the presented group
  `G_{k,m} = ⟨c_i (i ∈ ℤ/kℤ) | c_i^m = 1, c_{k-1} ⋯ c_1 c_0 = 1⟩` and its universal property.
* `Papers.«arxiv-2505.06130».sigmaAut`, `Papers.«arxiv-2505.06130».sigmaAction`,
  `Papers.«arxiv-2505.06130».tauAut`, `Papers.«arxiv-2505.06130».cyclicPrefixProd`,
  `Papers.«arxiv-2505.06130».tauAction`: the order-`k` automorphisms `σ` of `G_{k,m}` and `τ` of
  `G_{k,m} * ⟨b⟩` and their `ℤ/kℤ`-actions.
* `Papers.«arxiv-2505.06130».universalBurnsideSemidirectEquiv`,
  `Papers.«arxiv-2505.06130».universalHondaSemidirectEquiv`,
  `Papers.«arxiv-2505.06130».universalBurnsideToHonda`,
  `Papers.«arxiv-2505.06130».universalBurnsideToHonda_injective`: the semidirect-product
  decompositions `G_{k,m} ⋊ ⟨a⟩ ≃* B_{k,k,m}`, `(G_{k,m} * ⟨b⟩) ⋊ ⟨a⟩ ≃* H_{k,m}`, and the
  embedding `B_{k,k,m} ↪ H_{k,m}`.
* `Papers.«arxiv-2505.06130».inl_cyclicPrefixProd_eq`: the identity
  `c_{r-1} ⋯ c_1 c_0 = a^r (a^{-1} c_0)^r` in `G_{k,m} ⋊ ⟨a⟩`.
* `Papers.«arxiv-2505.06130».forall_isParamsQuasiBurnside_diag_iff_cyclic`,
  `Papers.«arxiv-2505.06130».forall_isParamsQuasiBurnside_rStar_iff_cyclic`,
  `Papers.«arxiv-2505.06130».forall_isParamsQuasiHonda_iff_cyclic`: characterizations of universal
  `(k, k, m, r)`-quasi-Burnside, `(k, k, m, r^*)`-quasi-Burnside, and `(k, m, r)`-quasi-Honda
  properties in terms of `G_{k,m}` and `G_{k,m} * ⟨b⟩`.
* `Papers.«arxiv-2505.06130».not_exists_cyclic_hemi_or_demi`: impossibility of the hemi- and
  demi-Burnside conjugacy equations in `G_{k,m}` when `2 / k + 1 / m ≤ 1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* Section 4 definitions (`main.tex:521–525`, `546`): `universalCyclicRelators`,
  `UniversalCyclicGroup`, `sigmaAut`, `sigmaAction`, `tauAut`, `cyclicPrefixProd`, `tauAction`.
* `\label{Proposition: structure universal groups}` (`main.tex:527–544`):
  `universalBurnsideSemidirectEquiv`, `universalHondaSemidirectEquiv`,
  `universalBurnsideToHonda`, `universalBurnsideToHonda_injective`.
* `\label{Lemma: property of cr-1 cdots c1c0}` (`main.tex:549–559`): `inl_cyclicPrefixProd_eq`.
* `\label{Proposition: universal groups conclusion}` (`main.tex:564–590`):
  `forall_isParamsQuasiBurnside_diag_iff_cyclic`,
  `forall_isParamsQuasiBurnside_rStar_iff_cyclic`,
  `forall_isParamsQuasiHonda_iff_cyclic`.
* `\label{Lemma: conclusion hemi demi}` (`main.tex:592–607`): `not_exists_cyclic_hemi_or_demi`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

open Monoid.Coprod

open scoped MatrixGroups commutatorElement

/-! ### Cyclic-Relator Group `G_{k,m}` -/

/-- The defining relator set `{c_i ^ m | i ∈ ZMod k} ∪ {c_{k-1} ⋯ c_1 c_0}` in
`FreeGroup (ZMod k)` for the cyclic-relator group `G_{k,m}`. -/
@[expose] def universalCyclicRelators (k m : ℕ) : Set (FreeGroup (ZMod k)) :=
  Set.range (fun i : ZMod k ↦ FreeGroup.of i ^ m) ∪
    {((List.range k).reverse.map (fun j : ℕ ↦ FreeGroup.of ((j : ℕ) : ZMod k))).prod}

/-- The cyclic-relator group
`G_{k,m} = ⟨c_i (i ∈ ℤ/kℤ) | c_i^m = 1 (i ∈ ℤ/kℤ), c_{k-1} ⋯ c_1 c_0 = 1⟩`. -/
abbrev UniversalCyclicGroup (k m : ℕ) : Type :=
  PresentedGroup (universalCyclicRelators k m)

namespace UniversalCyclicGroup

variable (k m : ℕ)

/-- The `i`-th distinguished generator `c_i` (`i : ZMod k`) of `UniversalCyclicGroup k m`. -/
@[expose] def c (i : ZMod k) : UniversalCyclicGroup k m := PresentedGroup.of i

@[simp] theorem c_pow (i : ZMod k) : c k m i ^ m = 1 := by
  rw [c, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl ⟨i, rfl⟩)

/-- The product `c_{k-1} ⋯ c_1 c_0` of all generators in reverse index order is `1`. -/
theorem revProd_c_eq_one :
    ((List.range k).reverse.map (fun j : ℕ ↦ c k m (j : ZMod k))).prod = 1 := by
  have hmap :
      ((List.range k).reverse.map (fun j : ℕ ↦ c k m (j : ZMod k))) =
        ((List.range k).reverse.map (fun j : ℕ ↦ FreeGroup.of ((j : ℕ) : ZMod k))).map
          (PresentedGroup.mk (universalCyclicRelators k m)) := by
    rw [List.map_map]; rfl
  rw [hmap, ← map_list_prod]
  exact PresentedGroup.one_of_mem (Or.inr rfl)

@[simp] theorem closure_c : Subgroup.closure (Set.range (c k m)) = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ PresentedGroup.generated_by _ _ (fun i ↦ ?_) g
  exact Subgroup.subset_closure ⟨i, rfl⟩

variable {k m}

/-- A monoid homomorphism out of `UniversalCyclicGroup k m` is determined by its values on all
generators `c k m i`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : UniversalCyclicGroup k m →* M}
    (h : ∀ i : ZMod k, f (c k m i) = g (c k m i)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_c k m) <| by rintro _ ⟨i, rfl⟩; exact h i

/-- Universal property of `UniversalCyclicGroup k m`: elements `f i ∈ G` (`i : ZMod k`) with
`f i ^ m = 1` and `f (k - 1) ⋯ f 1 f 0 = 1` induce a homomorphism sending `c i ↦ f i`. -/
@[expose] def lift {G : Type*} [Group G] (f : ZMod k → G)
    (hf : ∀ i : ZMod k, f i ^ m = 1)
    (hprod : ((List.range k).reverse.map (fun j : ℕ ↦ f (j : ZMod k))).prod = 1) :
    UniversalCyclicGroup k m →* G :=
  PresentedGroup.toGroup (f := f) <| by
    rintro _ (⟨i, rfl⟩ | rfl)
    · simp [hf i]
    · rw [map_list_prod, List.map_map]
      simpa [Function.comp_def] using hprod

@[simp] theorem lift_c {G : Type*} [Group G] (f : ZMod k → G)
    (hf : ∀ i : ZMod k, f i ^ m = 1)
    (hprod : ((List.range k).reverse.map (fun j : ℕ ↦ f (j : ZMod k))).prod = 1)
    (i : ZMod k) :
    lift f hf hprod (c k m i) = f i :=
  PresentedGroup.toGroup.of _

end UniversalCyclicGroup

/-! ### Automorphisms `σ` and `τ` and Semidirect Actions -/

lemma revProd_c_add_one_eq_one (k m : ℕ) [NeZero k] :
    ((List.range k).reverse.map
      (fun j : ℕ ↦ UniversalCyclicGroup.c k m ((j : ZMod k) + 1))).prod = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let Q := ((List.range n).reverse.map
    (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m ((j + 1 : ℕ) : ZMod (n + 1)))).prod
  have hrev :
      ((List.range (n + 1)).reverse.map
        (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m (j : ZMod (n + 1)))).prod =
        Q * UniversalCyclicGroup.c (n + 1) m 0 := by
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append,
      List.map_reverse, List.map_map]
    simp [Q, Function.comp_def]
  have hQ : Q * UniversalCyclicGroup.c (n + 1) m 0 = 1 := by
    rw [← hrev, UniversalCyclicGroup.revProd_c_eq_one]
  have hshift :
      ((List.range (n + 1)).reverse.map
        (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m ((j : ZMod (n + 1)) + 1))).prod =
        UniversalCyclicGroup.c (n + 1) m 0 * Q := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons]
    have hlast : ((n : ZMod (n + 1)) + 1 : ZMod (n + 1)) = 0 := by
      rw [← Nat.cast_succ, ZMod.natCast_self]
    rw [hlast]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    rw [Nat.cast_succ]
  rw [hshift, eq_inv_of_mul_eq_one_left hQ, mul_inv_cancel]

lemma revProd_c_sub_one_eq_one (k m : ℕ) [NeZero k] :
    ((List.range k).reverse.map
      (fun j : ℕ ↦ UniversalCyclicGroup.c k m ((j : ZMod k) - 1))).prod = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let Q := ((List.range n).reverse.map
    (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m (j : ZMod (n + 1)))).prod
  have hrev :
      ((List.range (n + 1)).reverse.map
        (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m (j : ZMod (n + 1)))).prod =
        UniversalCyclicGroup.c (n + 1) m (n : ZMod (n + 1)) * Q := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons]
  have hQ : UniversalCyclicGroup.c (n + 1) m (n : ZMod (n + 1)) * Q = 1 := by
    rw [← hrev, UniversalCyclicGroup.revProd_c_eq_one]
  have hshift :
      ((List.range (n + 1)).reverse.map
        (fun j : ℕ ↦ UniversalCyclicGroup.c (n + 1) m ((j : ZMod (n + 1)) - 1))).prod =
        Q * UniversalCyclicGroup.c (n + 1) m (n : ZMod (n + 1)) := by
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append,
      List.map_reverse, List.map_map]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_zero, zero_sub]
    have hneg : (-1 : ZMod (n + 1)) = (n : ZMod (n + 1)) := by
      rw [neg_eq_iff_add_eq_zero, ← Nat.cast_one (R := ZMod (n + 1)), ← Nat.cast_add,
        Nat.add_comm 1 n, ZMod.natCast_self]
    rw [hneg, ← List.map_reverse]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    simp [Nat.cast_succ]
  rw [hshift, eq_inv_of_mul_eq_one_right hQ, inv_mul_cancel]

/-- The cyclic shift automorphism `σ : G_{k,m} ≃* G_{k,m}` sending `c_i ↦ c_{i+1}`. -/
@[expose] def sigmaAut (k m : ℕ) [NeZero k] :
    UniversalCyclicGroup k m ≃* UniversalCyclicGroup k m :=
  MonoidHom.toMulEquiv
    (UniversalCyclicGroup.lift (fun i : ZMod k ↦ UniversalCyclicGroup.c k m (i + 1))
      (fun i ↦ UniversalCyclicGroup.c_pow k m (i + 1)) (revProd_c_add_one_eq_one k m))
    (UniversalCyclicGroup.lift (fun i : ZMod k ↦ UniversalCyclicGroup.c k m (i - 1))
      (fun i ↦ UniversalCyclicGroup.c_pow k m (i - 1)) (revProd_c_sub_one_eq_one k m))
    (by ext i; simp) (by ext i; simp)

@[simp] theorem sigmaAut_c (k m : ℕ) [NeZero k] (i : ZMod k) :
    sigmaAut k m (UniversalCyclicGroup.c k m i) = UniversalCyclicGroup.c k m (i + 1) := rfl

@[simp] theorem sigmaAut_symm_c (k m : ℕ) [NeZero k] (i : ZMod k) :
    (sigmaAut k m).symm (UniversalCyclicGroup.c k m i) = UniversalCyclicGroup.c k m (i - 1) := rfl

@[simp] theorem sigmaAut_pow_apply (k m : ℕ) [NeZero k] (n : ℕ) (i : ZMod k) :
    (sigmaAut k m ^ n) (UniversalCyclicGroup.c k m i) =
      UniversalCyclicGroup.c k m (i + (n : ZMod k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change sigmaAut k m ((sigmaAut k m ^ n) (UniversalCyclicGroup.c k m i)) =
      UniversalCyclicGroup.c k m (i + ((n + 1 : ℕ) : ZMod k))
    rw [ih, sigmaAut_c, Nat.cast_succ, add_assoc]

@[simp] theorem sigmaAut_pow_k (k m : ℕ) [NeZero k] : sigmaAut k m ^ k = 1 := by
  ext x
  have hhom : (sigmaAut k m ^ k).toMonoidHom = MonoidHom.id (UniversalCyclicGroup k m) :=
    UniversalCyclicGroup.hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun hhom x

lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Group G] {g : G} {k : ℕ}
    (hk : g ^ k = 1) (n : ℕ) : g ^ (n % k) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, hk, one_pow, one_mul]

lemma pow_eq_pow_of_natCast_zmod_eq {G : Type*} [Group G] {g : G} {k : ℕ}
    (hk : g ^ k = 1) {a b : ℕ} (hab : (a : ZMod k) = (b : ZMod k)) : g ^ a = g ^ b := by
  calc g ^ a = g ^ (a % k) := (pow_mod_eq_of_pow_eq_one hk a).symm
    _ = g ^ ((a : ZMod k).val) := by rw [ZMod.val_natCast]
    _ = g ^ ((b : ZMod k).val) := by rw [hab]
    _ = g ^ (b % k) := by rw [ZMod.val_natCast]
    _ = g ^ b := pow_mod_eq_of_pow_eq_one hk b

/-- The group homomorphism `Multiplicative (ZMod k) →* MulAut (UniversalCyclicGroup k m)` sending
`ofAdd s ↦ σ ^ s.val`. -/
@[expose] def sigmaAction (k m : ℕ) [NeZero k] :
    Multiplicative (ZMod k) →* MulAut (UniversalCyclicGroup k m) where
  toFun s := sigmaAut k m ^ (Multiplicative.toAdd s).val
  map_one' := by simp
  map_mul' s t := by
    rw [toAdd_mul, ZMod.val_add, pow_mod_eq_of_pow_eq_one (sigmaAut_pow_k k m), ← pow_add]

@[simp] theorem sigmaAction_ofAdd (k m : ℕ) [NeZero k] (s : ZMod k) :
    sigmaAction k m (Multiplicative.ofAdd s) = sigmaAut k m ^ s.val := rfl

/-- The automorphism `τ : G_{k,m} * ⟨b⟩ ≃* G_{k,m} * ⟨b⟩` restricting to `σ` on `G_{k,m}` and
sending `b ↦ c_0 b`. -/
@[expose] def tauAut (k m : ℕ) [NeZero k] :
    (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ≃*
      (UniversalCyclicGroup k m ∗ Multiplicative ℤ) :=
  twistAut (sigmaAut k m) (UniversalCyclicGroup.c k m 0)

@[simp] theorem tauAut_apply_inl (k m : ℕ) [NeZero k] (x : UniversalCyclicGroup k m) :
    tauAut k m (inl x) = inl (sigmaAut k m x) := rfl

@[simp] theorem tauAut_apply_bElem (k m : ℕ) [NeZero k] :
    tauAut k m bElem = inl (UniversalCyclicGroup.c k m 0) * bElem :=
  twistAut_apply_bElem _ _

/-- The prefix product `c_{n-1} ⋯ c_1 c_0` in `UniversalCyclicGroup k m`. -/
@[expose] def cyclicPrefixProd (k m : ℕ) (n : ℕ) : UniversalCyclicGroup k m :=
  ((List.range n).reverse.map (fun j : ℕ ↦ UniversalCyclicGroup.c k m (j : ZMod k))).prod

@[simp] theorem cyclicPrefixProd_zero (k m : ℕ) :
    cyclicPrefixProd k m 0 = 1 := rfl

theorem cyclicPrefixProd_succ (k m : ℕ) (n : ℕ) :
    cyclicPrefixProd k m (n + 1) =
      UniversalCyclicGroup.c k m (n : ZMod k) * cyclicPrefixProd k m n := by
  simp [cyclicPrefixProd, List.range_succ]

@[simp] theorem cyclicPrefixProd_k (k m : ℕ) :
    cyclicPrefixProd k m k = 1 :=
  UniversalCyclicGroup.revProd_c_eq_one k m

theorem tauAut_pow_apply_bElem (k m : ℕ) [NeZero k] (n : ℕ) :
    (tauAut k m ^ n) bElem = inl (cyclicPrefixProd k m n) * bElem := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, tauAut_apply_inl, tauAut_apply_bElem,
      ← mul_assoc, ← map_mul]
    congr 2
    simp only [cyclicPrefixProd, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      List.prod_append, List.map_reverse, List.map_map, map_list_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_zero]
    refine congrArg (fun l ↦ l.reverse.prod * UniversalCyclicGroup.c k m 0)
      (List.map_congr_left fun j _ ↦ ?_)
    simp [Nat.cast_succ]

@[simp] theorem tauAut_pow_k (k m : ℕ) [NeZero k] : tauAut k m ^ k = 1 := by
  have hpow_inl : ∀ (n : ℕ) (x : UniversalCyclicGroup k m),
      (tauAut k m ^ n) (inl x) = inl ((sigmaAut k m ^ n) x) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, tauAut_apply_inl, pow_succ', MulAut.mul_apply]
  have hhom : (tauAut k m ^ k).toMonoidHom =
      MonoidHom.id (UniversalCyclicGroup k m ∗ Multiplicative ℤ) := by
    apply Monoid.Coprod.hom_ext
    · ext x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
      rw [hpow_inl, sigmaAut_pow_k]
      rfl
    · apply MonoidHom.ext_mint
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
      change (tauAut k m ^ k) bElem = bElem
      rw [tauAut_pow_apply_bElem, cyclicPrefixProd_k, map_one, one_mul]
  ext v
  exact DFunLike.congr_fun hhom v

/-- The group homomorphism
`Multiplicative (ZMod k) →* MulAut (UniversalCyclicGroup k m ∗ Multiplicative ℤ)` sending
`ofAdd s ↦ τ ^ s.val`. -/
@[expose] def tauAction (k m : ℕ) [NeZero k] :
    Multiplicative (ZMod k) →* MulAut (UniversalCyclicGroup k m ∗ Multiplicative ℤ) where
  toFun s := tauAut k m ^ (Multiplicative.toAdd s).val
  map_one' := by simp
  map_mul' s t := by
    rw [toAdd_mul, ZMod.val_add, pow_mod_eq_of_pow_eq_one (tauAut_pow_k k m), ← pow_add]

@[simp] theorem tauAction_ofAdd (k m : ℕ) [NeZero k] (s : ZMod k) :
    tauAction k m (Multiplicative.ofAdd s) = tauAut k m ^ s.val := rfl

/-- Evaluation of `tauAction k m` on the generator `ofAdd 1`. -/
theorem tauAction_ofAdd_one (k m : ℕ) [NeZero k] :
    tauAction k m (Multiplicative.ofAdd (1 : ZMod k)) = tauAut k m := by
  rw [tauAction_ofAdd, ← Nat.cast_one (R := ZMod k), ZMod.val_natCast,
    pow_mod_eq_of_pow_eq_one (tauAut_pow_k k m) 1, pow_one]

/-! ### Lemma `property of cr-1 cdots c1c0` -/

/-- In `G_{k,m} ⋊ ⟨a⟩`, the prefix product `c_{n-1} ⋯ c_1 c_0` equals `a^n (a^{-1} c_0)^n`
(`\label{Lemma: property of cr-1 cdots c1c0}`). -/
theorem inl_cyclicPrefixProd_eq (k m : ℕ) [NeZero k] (n : ℕ) :
    (SemidirectProduct.inl (cyclicPrefixProd k m n) :
      UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) =
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))) ^ n *
        ((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)))⁻¹ *
          SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)) ^ n := by
  let a : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))
  let c₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)
  have ha_pow : ∀ j : ℕ, a ^ j = SemidirectProduct.inr (Multiplicative.ofAdd (j : ZMod k)) := by
    intro j
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have hcn : (SemidirectProduct.inl (UniversalCyclicGroup.c k m (n : ZMod k)) :
        UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) =
        a ^ n * c₀ * (a ^ n)⁻¹ := by
      rw [ha_pow, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd, sigmaAut_pow_apply,
        ZMod.natCast_zmod_val, zero_add]
    rw [cyclicPrefixProd_succ, map_mul, hcn, ih]
    calc a ^ n * c₀ * (a ^ n)⁻¹ * (a ^ n * (a⁻¹ * c₀) ^ n)
        = (a ^ n * a) * (a⁻¹ * c₀) * (a⁻¹ * c₀) ^ n := by group
      _ = a ^ (n + 1) * (a⁻¹ * c₀) ^ (n + 1) := by
          rw [← pow_succ, mul_assoc, ← pow_succ']

/-! ### Proposition `structure universal groups` -/

lemma burnside_revProd_conj (k m : ℕ) (n : ℕ) :
    ((List.range n).reverse.map (fun j : ℕ ↦
      UniversalBurnsideGroup.a k k m ^ j * UniversalBurnsideGroup.c k k m *
        (UniversalBurnsideGroup.a k k m ^ j)⁻¹)).prod =
      UniversalBurnsideGroup.a k k m ^ n *
        ((UniversalBurnsideGroup.a k k m)⁻¹ * UniversalBurnsideGroup.c k k m) ^ n := by
  let a := UniversalBurnsideGroup.a k k m
  let c := UniversalBurnsideGroup.c k k m
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih]
    calc a ^ n * c * (a ^ n)⁻¹ * (a ^ n * (a⁻¹ * c) ^ n)
        = (a ^ n * a) * (a⁻¹ * c) * (a⁻¹ * c) ^ n := by group
      _ = a ^ (n + 1) * (a⁻¹ * c) ^ (n + 1) := by rw [← pow_succ, mul_assoc, ← pow_succ']

lemma burnside_revProd_conj_k (k m : ℕ) :
    ((List.range k).reverse.map (fun j : ℕ ↦
      UniversalBurnsideGroup.a k k m ^ ((j : ZMod k).val) * UniversalBurnsideGroup.c k k m *
        (UniversalBurnsideGroup.a k k m ^ ((j : ZMod k).val))⁻¹)).prod = 1 := by
  have hcongr :
      ((List.range k).reverse.map (fun j : ℕ ↦
        UniversalBurnsideGroup.a k k m ^ ((j : ZMod k).val) * UniversalBurnsideGroup.c k k m *
          (UniversalBurnsideGroup.a k k m ^ ((j : ZMod k).val))⁻¹)) =
      ((List.range k).reverse.map (fun j : ℕ ↦
        UniversalBurnsideGroup.a k k m ^ j * UniversalBurnsideGroup.c k k m *
          (UniversalBurnsideGroup.a k k m ^ j)⁻¹)) := by
    refine List.map_congr_left fun j hj ↦ ?_
    rw [ZMod.val_natCast_of_lt (List.mem_range.mp (List.mem_reverse.mp hj))]
  rw [hcongr, burnside_revProd_conj, UniversalBurnsideGroup.a_pow,
    UniversalBurnsideGroup.inv_a_mul_c_pow, mul_one]

/-- Part (a) of Proposition `structure universal groups`
(`\label{Proposition: structure universal q-Burnside group}`): canonical isomorphism
`G_{k,m} ⋊ ⟨a⟩ ≃* B_{k,k,m}` sending `a ↦ a` and `c_i ↦ a^i c a^{-i}`. -/
@[expose] def universalBurnsideSemidirectEquiv (k m : ℕ) [NeZero k] :
    (UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) ≃*
      UniversalBurnsideGroup k k m :=
  MonoidHom.toMulEquiv
    (SemidirectProduct.lift
      (UniversalCyclicGroup.lift
        (fun i : ZMod k ↦ UniversalBurnsideGroup.a k k m ^ i.val *
          UniversalBurnsideGroup.c k k m * (UniversalBurnsideGroup.a k k m ^ i.val)⁻¹)
        (fun i ↦ by rw [conj_pow, UniversalBurnsideGroup.c_pow, mul_one, mul_inv_cancel])
        (burnside_revProd_conj_k k m))
      { toFun := fun s ↦ UniversalBurnsideGroup.a k k m ^ (Multiplicative.toAdd s).val
        map_one' := by simp
        map_mul' := fun s t ↦ by
          rw [toAdd_mul, ZMod.val_add,
            pow_mod_eq_of_pow_eq_one (UniversalBurnsideGroup.a_pow k k m), ← pow_add] }
      (fun s ↦ by
        refine UniversalCyclicGroup.hom_ext fun i ↦ ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk,
          OneHom.coe_mk, MulAut.conj_apply]
        dsimp only [sigmaAction, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [sigmaAut_pow_apply, UniversalCyclicGroup.lift_c, UniversalCyclicGroup.lift_c,
          ZMod.val_add, pow_mod_eq_of_pow_eq_one (UniversalBurnsideGroup.a_pow k k m),
          ZMod.natCast_zmod_val, add_comm, pow_add, mul_inv_rev]
        simp only [mul_assoc]))
    (UniversalBurnsideGroup.lift
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)))
      (SemidirectProduct.inl (UniversalCyclicGroup.c k m 0))
      (by
        simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
        exact SemidirectProduct.ext rfl rfl)
      (by
        have hp : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :
            UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) ^ k = 1 := by
          simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
          exact SemidirectProduct.ext rfl rfl
        have h := inl_cyclicPrefixProd_eq k m k
        rw [cyclicPrefixProd_k, map_one, hp, one_mul] at h
        exact h.symm)
      (by rw [← map_pow, UniversalCyclicGroup.c_pow, map_one]))
    (by
      apply SemidirectProduct.hom_ext
      · refine UniversalCyclicGroup.hom_ext fun i ↦ ?_
        simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl, UniversalCyclicGroup.lift_c,
          map_mul, map_pow, map_inv, UniversalBurnsideGroup.lift_a,
          UniversalBurnsideGroup.lift_c, MonoidHom.id_apply]
        have hpi : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :
            UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) ^ i.val =
            SemidirectProduct.inr (Multiplicative.ofAdd i) := by
          simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [hpi, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd, sigmaAut_pow_apply,
          ZMod.natCast_zmod_val, zero_add]
      · refine MonoidHom.ext fun s ↦ ?_
        induction s using Multiplicative.rec with
        | ofAdd s =>
          simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inr, MonoidHom.coe_mk,
            OneHom.coe_mk, toAdd_ofAdd, MonoidHom.id_apply]
          rw [map_pow, UniversalBurnsideGroup.lift_a]
          simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    (by
      refine UniversalBurnsideGroup.hom_ext k k m (M := UniversalBurnsideGroup k k m) ?_ ?_
      · simp only [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_a,
          SemidirectProduct.lift_inr, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          MonoidHom.id_apply]
        rw [← Nat.cast_one (R := ZMod k), ZMod.val_natCast,
          pow_mod_eq_of_pow_eq_one (UniversalBurnsideGroup.a_pow k k m) 1, pow_one]
      · simp only [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_c,
          SemidirectProduct.lift_inl, UniversalCyclicGroup.lift_c, ZMod.val_zero, pow_zero,
          one_mul, inv_one, mul_one, MonoidHom.id_apply])

@[simp] theorem universalBurnsideSemidirectEquiv_inr (k m : ℕ) [NeZero k] (s : ZMod k) :
    universalBurnsideSemidirectEquiv k m (SemidirectProduct.inr (Multiplicative.ofAdd s)) =
      UniversalBurnsideGroup.a k k m ^ s.val := by
  dsimp only [universalBurnsideSemidirectEquiv]
  rw [MonoidHom.toMulEquiv_apply, SemidirectProduct.lift_inr]
  rfl

/-- Evaluation of `universalBurnsideSemidirectEquiv` on the generator `a`. -/
theorem universalBurnsideSemidirectEquiv_inr_one (k m : ℕ) [NeZero k] :
    universalBurnsideSemidirectEquiv k m
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))) =
      UniversalBurnsideGroup.a k k m := by
  rw [universalBurnsideSemidirectEquiv_inr, ← Nat.cast_one (R := ZMod k), ZMod.val_natCast,
    pow_mod_eq_of_pow_eq_one (UniversalBurnsideGroup.a_pow k k m) 1, pow_one]

@[simp] theorem universalBurnsideSemidirectEquiv_inl_c (k m : ℕ) [NeZero k] (i : ZMod k) :
    universalBurnsideSemidirectEquiv k m
      (SemidirectProduct.inl (UniversalCyclicGroup.c k m i)) =
      UniversalBurnsideGroup.a k k m ^ i.val * UniversalBurnsideGroup.c k k m *
        (UniversalBurnsideGroup.a k k m ^ i.val)⁻¹ := by
  dsimp only [universalBurnsideSemidirectEquiv]
  rw [MonoidHom.toMulEquiv_apply, SemidirectProduct.lift_inl, UniversalCyclicGroup.lift_c]

@[simp] theorem universalBurnsideSemidirectEquiv_symm_a (k m : ℕ) [NeZero k] :
    (universalBurnsideSemidirectEquiv k m).symm (UniversalBurnsideGroup.a k k m) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :=
  (universalBurnsideSemidirectEquiv k m).symm_apply_eq.2
    (universalBurnsideSemidirectEquiv_inr_one k m).symm

@[simp] theorem universalBurnsideSemidirectEquiv_symm_c (k m : ℕ) [NeZero k] :
    (universalBurnsideSemidirectEquiv k m).symm (UniversalBurnsideGroup.c k k m) =
      SemidirectProduct.inl (UniversalCyclicGroup.c k m 0) :=
  (universalBurnsideSemidirectEquiv k m).symm_apply_eq.2 (by simp)

lemma honda_revProd_conj (k m : ℕ) (n : ℕ) :
    ((List.range n).reverse.map (fun j : ℕ ↦
      UniversalHondaGroup.a k m ^ j * UniversalHondaGroup.c k m *
        (UniversalHondaGroup.a k m ^ j)⁻¹)).prod =
      UniversalHondaGroup.a k m ^ n * UniversalHondaGroup.b k m *
        (UniversalHondaGroup.a k m ^ n)⁻¹ * (UniversalHondaGroup.b k m)⁻¹ := by
  let a := UniversalHondaGroup.a k m
  let b := UniversalHondaGroup.b k m
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons]
    rw [ih, ← UniversalHondaGroup.commutator_a_b, commutatorElement_def]
    calc a ^ n * (a * b * a⁻¹ * b⁻¹) * (a ^ n)⁻¹ * (a ^ n * b * (a ^ n)⁻¹ * b⁻¹)
        = (a ^ n * a) * b * (a ^ n * a)⁻¹ * b⁻¹ := by group
      _ = a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ * b⁻¹ := by rw [← pow_succ]

lemma honda_revProd_conj_k (k m : ℕ) :
    ((List.range k).reverse.map (fun j : ℕ ↦
      UniversalHondaGroup.a k m ^ ((j : ZMod k).val) * UniversalHondaGroup.c k m *
        (UniversalHondaGroup.a k m ^ ((j : ZMod k).val))⁻¹)).prod = 1 := by
  have hcongr :
      ((List.range k).reverse.map (fun j : ℕ ↦
        UniversalHondaGroup.a k m ^ ((j : ZMod k).val) * UniversalHondaGroup.c k m *
          (UniversalHondaGroup.a k m ^ ((j : ZMod k).val))⁻¹)) =
      ((List.range k).reverse.map (fun j : ℕ ↦
        UniversalHondaGroup.a k m ^ j * UniversalHondaGroup.c k m *
          (UniversalHondaGroup.a k m ^ j)⁻¹)) := by
    refine List.map_congr_left fun j hj ↦ ?_
    rw [ZMod.val_natCast_of_lt (List.mem_range.mp (List.mem_reverse.mp hj))]
  rw [hcongr, honda_revProd_conj, UniversalHondaGroup.a_pow, one_mul, inv_one, mul_one,
    mul_inv_cancel]

/-- Part (b) of Proposition `structure universal groups`
(`\label{Proposition: structure universal q-Honda group}`): canonical isomorphism
`(G_{k,m} * ⟨b⟩) ⋊ ⟨a⟩ ≃* H_{k,m}` sending `a ↦ a`, `b ↦ b`, and `c_i ↦ a^i c a^{-i}`. -/
@[expose] def universalHondaSemidirectEquiv (k m : ℕ) [NeZero k] :
    ((UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m] Multiplicative (ZMod k)) ≃*
      UniversalHondaGroup k m :=
  MonoidHom.toMulEquiv
    (SemidirectProduct.lift
      (Monoid.Coprod.lift
        (UniversalCyclicGroup.lift
          (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
            (UniversalHondaGroup.a k m ^ i.val)⁻¹)
          (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
          (honda_revProd_conj_k k m))
        (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)))
      { toFun := fun s ↦ UniversalHondaGroup.a k m ^ (Multiplicative.toAdd s).val
        map_one' := by simp
        map_mul' := fun s t ↦ by
          rw [toAdd_mul, ZMod.val_add,
            pow_mod_eq_of_pow_eq_one (UniversalHondaGroup.a_pow k m), ← pow_add] }
      (fun s ↦ by
        apply Monoid.Coprod.hom_ext
        · refine UniversalCyclicGroup.hom_ext fun i ↦ ?_
          change (Monoid.Coprod.lift
              (UniversalCyclicGroup.lift
                (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
                  (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                (honda_revProd_conj_k k m))
              (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)))
              ((tauAut k m ^ (Multiplicative.toAdd s).val) (inl (UniversalCyclicGroup.c k m i))) =
            UniversalHondaGroup.a k m ^ (Multiplicative.toAdd s).val *
              (Monoid.Coprod.lift
                (UniversalCyclicGroup.lift
                  (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val *
                    UniversalHondaGroup.c k m * (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                  (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                  (honda_revProd_conj_k k m))
                (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)))
                (inl (UniversalCyclicGroup.c k m i)) *
              (UniversalHondaGroup.a k m ^ (Multiplicative.toAdd s).val)⁻¹
          have hpow_inl : (tauAut k m ^ (Multiplicative.toAdd s).val)
              (inl (UniversalCyclicGroup.c k m i)) =
              inl ((sigmaAut k m ^ (Multiplicative.toAdd s).val)
                (UniversalCyclicGroup.c k m i)) := by
            induction (Multiplicative.toAdd s).val with
            | zero => rw [pow_zero, MulAut.one_apply, pow_zero, MulAut.one_apply]
            | succ n ih =>
              rw [pow_succ', MulAut.mul_apply, ih, tauAut_apply_inl, pow_succ', MulAut.mul_apply]
          rw [hpow_inl, sigmaAut_pow_apply]
          simp only [Monoid.Coprod.lift_apply_inl, UniversalCyclicGroup.lift_c]
          rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one (UniversalHondaGroup.a_pow k m),
            ZMod.natCast_zmod_val, add_comm, pow_add, mul_inv_rev]
          simp only [mul_assoc]
        · apply MonoidHom.ext_mint
          change (Monoid.Coprod.lift
              (UniversalCyclicGroup.lift
                (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
                  (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                (honda_revProd_conj_k k m))
              (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)))
              ((tauAut k m ^ (Multiplicative.toAdd s).val) bElem) =
            UniversalHondaGroup.a k m ^ (Multiplicative.toAdd s).val *
              (Monoid.Coprod.lift
                (UniversalCyclicGroup.lift
                  (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val *
                    UniversalHondaGroup.c k m * (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                  (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                  (honda_revProd_conj_k k m))
                (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m))) bElem *
              (UniversalHondaGroup.a k m ^ (Multiplicative.toAdd s).val)⁻¹
          have hfb : Monoid.Coprod.lift
              (UniversalCyclicGroup.lift
                (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
                  (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                (honda_revProd_conj_k k m))
              (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)) bElem =
              UniversalHondaGroup.b k m := by
            rw [bElem_def, bGen_def, Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd,
              zpow_one]
          rw [tauAut_pow_apply_bElem, map_mul, hfb, Monoid.Coprod.lift_apply_inl]
          have hfnG_pref : ∀ n : ℕ,
              UniversalCyclicGroup.lift
                (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
                  (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                (honda_revProd_conj_k k m) (cyclicPrefixProd k m n) =
                UniversalHondaGroup.a k m ^ n * UniversalHondaGroup.b k m *
                  (UniversalHondaGroup.a k m ^ n)⁻¹ * (UniversalHondaGroup.b k m)⁻¹ := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [cyclicPrefixProd_succ, map_mul, ih, UniversalCyclicGroup.lift_c,
                ZMod.val_natCast, pow_mod_eq_of_pow_eq_one (UniversalHondaGroup.a_pow k m),
                ← UniversalHondaGroup.commutator_a_b, commutatorElement_def]
              let a := UniversalHondaGroup.a k m
              let b := UniversalHondaGroup.b k m
              calc a ^ n * (a * b * a⁻¹ * b⁻¹) * (a ^ n)⁻¹ * (a ^ n * b * (a ^ n)⁻¹ * b⁻¹)
                  = (a ^ n * a) * b * (a ^ n * a)⁻¹ * b⁻¹ := by group
                _ = a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ * b⁻¹ := by rw [← pow_succ]
          rw [hfnG_pref]
          group))
    (UniversalHondaGroup.lift
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)))
      (SemidirectProduct.inl bElem)
      (SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m 0)))
      (by
        rw [commutatorElement_def,
          show (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :
            (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
              Multiplicative (ZMod k))⁻¹ =
            SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ZMod k))⁻¹) from
            (map_inv _ _).symm,
          ← SemidirectProduct.inl_aut, tauAction_ofAdd_one, tauAut_apply_bElem, map_mul]
        group)
      (by
        simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
        exact SemidirectProduct.ext rfl rfl)
      (by rw [← map_pow, ← map_pow, UniversalCyclicGroup.c_pow, map_one, map_one]))
    (by
      apply SemidirectProduct.hom_ext
      · apply Monoid.Coprod.hom_ext
        · refine UniversalCyclicGroup.hom_ext fun i ↦ ?_
          simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl,
            Monoid.Coprod.lift_apply_inl, UniversalCyclicGroup.lift_c, map_mul, map_pow,
            map_inv, UniversalHondaGroup.lift_a, UniversalHondaGroup.lift_c,
            MonoidHom.id_apply]
          have hpi : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :
              (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
                Multiplicative (ZMod k)) ^ i.val =
              SemidirectProduct.inr (Multiplicative.ofAdd i) := by
            simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          rw [hpi, ← map_inv, ← SemidirectProduct.inl_aut, tauAction_ofAdd]
          have hpow_inl : ∀ n : ℕ,
              (tauAut k m ^ n) (inl (UniversalCyclicGroup.c k m 0)) =
                inl ((sigmaAut k m ^ n) (UniversalCyclicGroup.c k m 0)) := by
            intro n
            induction n with
            | zero => rw [pow_zero, MulAut.one_apply, pow_zero, MulAut.one_apply]
            | succ n ih =>
              rw [pow_succ', MulAut.mul_apply, ih, tauAut_apply_inl, pow_succ', MulAut.mul_apply]
          rw [hpow_inl, sigmaAut_pow_apply, ZMod.natCast_zmod_val, zero_add]
        · apply MonoidHom.ext_mint
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
          have h1 : Monoid.Coprod.lift
              (UniversalCyclicGroup.lift
                (fun i : ZMod k ↦ UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
                  (UniversalHondaGroup.a k m ^ i.val)⁻¹)
                (fun i ↦ by rw [conj_pow, UniversalHondaGroup.c_pow, mul_one, mul_inv_cancel])
                (honda_revProd_conj_k k m))
              (zpowersHom (UniversalHondaGroup k m) (UniversalHondaGroup.b k m)) bElem =
              UniversalHondaGroup.b k m := by
            rw [bElem_def, bGen_def, Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd,
              zpow_one]
          change UniversalHondaGroup.lift _ _ _ _ _ _
            (SemidirectProduct.lift _ _ _ (SemidirectProduct.inl bElem)) =
            SemidirectProduct.inl bElem
          rw [SemidirectProduct.lift_inl, h1, UniversalHondaGroup.lift_b]
      · refine MonoidHom.ext fun s ↦ ?_
        induction s using Multiplicative.rec with
        | ofAdd s =>
          simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inr, MonoidHom.coe_mk,
            OneHom.coe_mk, toAdd_ofAdd, MonoidHom.id_apply]
          rw [map_pow, UniversalHondaGroup.lift_a]
          simp only [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    (by
      refine UniversalHondaGroup.hom_ext k m (M := UniversalHondaGroup k m) ?_ ?_
      · simp only [MonoidHom.comp_apply, UniversalHondaGroup.lift_a,
          SemidirectProduct.lift_inr, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          MonoidHom.id_apply]
        rw [← Nat.cast_one (R := ZMod k), ZMod.val_natCast,
          pow_mod_eq_of_pow_eq_one (UniversalHondaGroup.a_pow k m) 1, pow_one]
      · simp only [MonoidHom.comp_apply, UniversalHondaGroup.lift_b,
          SemidirectProduct.lift_inl, MonoidHom.id_apply]
        rw [bElem_def, bGen_def, Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd,
          zpow_one])

@[simp] theorem universalHondaSemidirectEquiv_inr (k m : ℕ) [NeZero k] (s : ZMod k) :
    universalHondaSemidirectEquiv k m (SemidirectProduct.inr (Multiplicative.ofAdd s)) =
      UniversalHondaGroup.a k m ^ s.val := by
  dsimp only [universalHondaSemidirectEquiv]
  rw [MonoidHom.toMulEquiv_apply, SemidirectProduct.lift_inr]
  rfl

/-- Evaluation of `universalHondaSemidirectEquiv` on the generator `a`. -/
theorem universalHondaSemidirectEquiv_inr_one (k m : ℕ) [NeZero k] :
    universalHondaSemidirectEquiv k m
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))) =
      UniversalHondaGroup.a k m := by
  rw [universalHondaSemidirectEquiv_inr, ← Nat.cast_one (R := ZMod k), ZMod.val_natCast,
    pow_mod_eq_of_pow_eq_one (UniversalHondaGroup.a_pow k m) 1, pow_one]

@[simp] theorem universalHondaSemidirectEquiv_inl_bElem (k m : ℕ) [NeZero k] :
    universalHondaSemidirectEquiv k m (SemidirectProduct.inl bElem) =
      UniversalHondaGroup.b k m := by
  dsimp only [universalHondaSemidirectEquiv]
  rw [MonoidHom.toMulEquiv_apply, SemidirectProduct.lift_inl, bElem_def, bGen_def,
    Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one]

@[simp] theorem universalHondaSemidirectEquiv_inl_inl_c (k m : ℕ) [NeZero k] (i : ZMod k) :
    universalHondaSemidirectEquiv k m
      (SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m i))) =
      UniversalHondaGroup.a k m ^ i.val * UniversalHondaGroup.c k m *
        (UniversalHondaGroup.a k m ^ i.val)⁻¹ := by
  dsimp only [universalHondaSemidirectEquiv]
  rw [MonoidHom.toMulEquiv_apply, SemidirectProduct.lift_inl, Monoid.Coprod.lift_apply_inl,
    UniversalCyclicGroup.lift_c]

@[simp] theorem universalHondaSemidirectEquiv_symm_a (k m : ℕ) [NeZero k] :
    (universalHondaSemidirectEquiv k m).symm (UniversalHondaGroup.a k m) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) :=
  (universalHondaSemidirectEquiv k m).symm_apply_eq.2
    (universalHondaSemidirectEquiv_inr_one k m).symm

@[simp] theorem universalHondaSemidirectEquiv_symm_b (k m : ℕ) [NeZero k] :
    (universalHondaSemidirectEquiv k m).symm (UniversalHondaGroup.b k m) =
      SemidirectProduct.inl bElem :=
  (universalHondaSemidirectEquiv k m).symm_apply_eq.2
    (universalHondaSemidirectEquiv_inl_bElem k m).symm

@[simp] theorem universalHondaSemidirectEquiv_symm_c (k m : ℕ) [NeZero k] :
    (universalHondaSemidirectEquiv k m).symm (UniversalHondaGroup.c k m) =
      SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m 0)) :=
  (universalHondaSemidirectEquiv k m).symm_apply_eq.2 (by simp)

/-- Part (c) of Proposition `structure universal groups` (`\label{Proposition: embedding}`):
canonical homomorphism `B_{k,k,m} →* H_{k,m}` sending `a ↦ a` and `c ↦ c`. -/
@[expose] def universalBurnsideToHonda (k m : ℕ) :
    UniversalBurnsideGroup k k m →* UniversalHondaGroup k m :=
  UniversalBurnsideGroup.lift (UniversalHondaGroup.a k m) (UniversalHondaGroup.c k m)
    (UniversalHondaGroup.a_pow k m)
    (by
      have hconj : (UniversalHondaGroup.a k m)⁻¹ * UniversalHondaGroup.c k m =
          UniversalHondaGroup.b k m * (UniversalHondaGroup.a k m)⁻¹ *
            (UniversalHondaGroup.b k m)⁻¹ := by
        rw [← UniversalHondaGroup.commutator_a_b, commutatorElement_def]
        group
      rw [hconj, conj_pow, inv_pow, UniversalHondaGroup.a_pow, inv_one, mul_one, mul_inv_cancel])
    (UniversalHondaGroup.c_pow k m)

@[simp] theorem universalBurnsideToHonda_a (k m : ℕ) :
    universalBurnsideToHonda k m (UniversalBurnsideGroup.a k k m) =
      UniversalHondaGroup.a k m :=
  UniversalBurnsideGroup.lift_a _ _ _ _ _

@[simp] theorem universalBurnsideToHonda_c (k m : ℕ) :
    universalBurnsideToHonda k m (UniversalBurnsideGroup.c k k m) =
      UniversalHondaGroup.c k m :=
  UniversalBurnsideGroup.lift_c _ _ _ _ _

/-- Part (c) of Proposition `structure universal groups` (`\label{Proposition: embedding}`):
the canonical homomorphism `universalBurnsideToHonda k m : B_{k,k,m} →* H_{k,m}` is injective. -/
theorem universalBurnsideToHonda_injective (k m : ℕ) [NeZero k] :
    Function.Injective (universalBurnsideToHonda k m) := by
  let incl : (UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) →*
      ((UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m] Multiplicative (ZMod k)) :=
    SemidirectProduct.map Monoid.Coprod.inl (MonoidHom.id _) fun s ↦ by
      refine MonoidHom.ext fun x ↦ ?_
      change inl ((sigmaAut k m ^ (Multiplicative.toAdd s).val) x) =
        (tauAut k m ^ (Multiplicative.toAdd s).val) (inl x)
      induction (Multiplicative.toAdd s).val with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' (tauAut k m), MulAut.mul_apply, ← ih, tauAut_apply_inl, pow_succ',
          MulAut.mul_apply]
  have hincl : Function.Injective incl := by
    intro u v huv
    have hleft : u.left = v.left :=
      Monoid.Coprod.inl_injective (congrArg SemidirectProduct.left huv)
    have hright : (incl u).right = (incl v).right := congrArg SemidirectProduct.right huv
    exact SemidirectProduct.ext hleft hright
  have hcomp :
      (universalHondaSemidirectEquiv k m).toMonoidHom.comp
        (incl.comp (universalBurnsideSemidirectEquiv k m).symm.toMonoidHom) =
        universalBurnsideToHonda k m := by
    refine UniversalBurnsideGroup.hom_ext k k m (M := UniversalHondaGroup k m) ?_ ?_
    · change (universalHondaSemidirectEquiv k m)
        (incl ((universalBurnsideSemidirectEquiv k m).symm (UniversalBurnsideGroup.a k k m))) =
        universalBurnsideToHonda k m (UniversalBurnsideGroup.a k k m)
      rw [universalBurnsideSemidirectEquiv_symm_a]
      dsimp only [incl]
      rw [SemidirectProduct.map_inr, MonoidHom.id_apply, universalHondaSemidirectEquiv_inr_one,
        universalBurnsideToHonda_a]
    · change (universalHondaSemidirectEquiv k m)
        (incl ((universalBurnsideSemidirectEquiv k m).symm (UniversalBurnsideGroup.c k k m))) =
        universalBurnsideToHonda k m (UniversalBurnsideGroup.c k k m)
      rw [universalBurnsideSemidirectEquiv_symm_c]
      dsimp only [incl]
      rw [SemidirectProduct.map_inl, universalHondaSemidirectEquiv_inl_inl_c, ZMod.val_zero,
        pow_zero, one_mul, inv_one, mul_one, universalBurnsideToHonda_c]
  rw [← hcomp]
  exact (universalHondaSemidirectEquiv k m).injective.comp
    (hincl.comp (universalBurnsideSemidirectEquiv k m).symm.injective)

/-! ### Proposition `universal groups conclusion` -/

private lemma semidirect_burnside_eq_iff_cyclic (k m : ℕ) [NeZero k] (R : ℕ) :
    (∃ g h : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k),
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))) ^ R *
        (g * ((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)))⁻¹ *
          SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)) ^ R * g⁻¹) =
        h * (SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)) ^ R * h⁻¹) ↔
      ∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
        (sigmaAut k m ^ R) x * cyclicPrefixProd k m R * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ R * y⁻¹ := by
  let a₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))
  let c₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)
  have ha₀_pow : ∀ j : ZMod k,
      a₀ ^ j.val = SemidirectProduct.inr (Multiplicative.ofAdd j) := by
    intro j
    simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hci : ∀ i : ZMod k,
      a₀ ^ i.val * c₀ ^ R * (a₀ ^ i.val)⁻¹ =
        SemidirectProduct.inl (UniversalCyclicGroup.c k m i ^ R) := by
    intro i
    rw [← conj_pow, ha₀_pow, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd,
      sigmaAut_pow_apply, ZMod.natCast_zmod_val, zero_add, map_pow]
  have hlhs : ∀ x : UniversalCyclicGroup k m,
      a₀ ^ R * (SemidirectProduct.inl x * (a₀⁻¹ * c₀) ^ R * (SemidirectProduct.inl x)⁻¹) =
        SemidirectProduct.inl ((sigmaAut k m ^ R) x * cyclicPrefixProd k m R * x⁻¹) := by
    intro x
    have hpref : (SemidirectProduct.inl (cyclicPrefixProd k m R) :
        UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k)) =
        a₀ ^ R * (a₀⁻¹ * c₀) ^ R :=
      inl_cyclicPrefixProd_eq k m R
    have hprod : (a₀⁻¹ * c₀) ^ R = (a₀ ^ R)⁻¹ * SemidirectProduct.inl (cyclicPrefixProd k m R) :=
      eq_inv_mul_of_mul_eq hpref.symm
    have haR : a₀ ^ R = SemidirectProduct.inr (Multiplicative.ofAdd (R : ZMod k)) := by
      simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    have hconjx : a₀ ^ R * SemidirectProduct.inl x * (a₀ ^ R)⁻¹ =
        SemidirectProduct.inl ((sigmaAut k m ^ R) x) := by
      rw [haR, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd, ZMod.val_natCast,
        pow_mod_eq_of_pow_eq_one (sigmaAut_pow_k k m)]
    rw [hprod]
    calc a₀ ^ R * (SemidirectProduct.inl x * ((a₀ ^ R)⁻¹ *
            SemidirectProduct.inl (cyclicPrefixProd k m R)) * (SemidirectProduct.inl x)⁻¹)
        = (a₀ ^ R * SemidirectProduct.inl x * (a₀ ^ R)⁻¹) *
            SemidirectProduct.inl (cyclicPrefixProd k m R) * (SemidirectProduct.inl x)⁻¹ := by
          group
      _ = SemidirectProduct.inl ((sigmaAut k m ^ R) x) *
            SemidirectProduct.inl (cyclicPrefixProd k m R) * (SemidirectProduct.inl x)⁻¹ := by
          rw [hconjx]
      _ = SemidirectProduct.inl ((sigmaAut k m ^ R) x * cyclicPrefixProd k m R * x⁻¹) := by
          rw [← map_inv (SemidirectProduct.inl (φ := sigmaAction k m)),
            ← map_mul (SemidirectProduct.inl (φ := sigmaAction k m)),
            ← map_mul (SemidirectProduct.inl (φ := sigmaAction k m))]
  constructor
  · rintro ⟨g, h, hEq⟩
    let j : ZMod k := Multiplicative.toAdd g.right
    let x : UniversalCyclicGroup k m := (sigmaAction k m g.right)⁻¹ g.left
    have hg : g = a₀ ^ j.val * SemidirectProduct.inl x := by
      rw [ha₀_pow, ofAdd_toAdd, ← SemidirectProduct.inl_left_mul_inr_right g]
      ext <;> simp [x]
    let h' : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
      (a₀ ^ j.val)⁻¹ * h
    let y : UniversalCyclicGroup k m := h'.left
    let i : ZMod k := Multiplicative.toAdd h'.right
    have hh : a₀ ^ j.val * (SemidirectProduct.inl y * a₀ ^ i.val) = h := by
      have hh' : SemidirectProduct.inl y * a₀ ^ i.val = h' := by
        rw [ha₀_pow, ofAdd_toAdd]
        exact SemidirectProduct.inl_left_mul_inr_right h'
      rw [hh', mul_inv_cancel_left]
    have hcomm : (a₀ ^ j.val)⁻¹ * a₀ ^ R = a₀ ^ R * (a₀ ^ j.val)⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
    have hconj := congrArg (fun u ↦ (a₀ ^ j.val)⁻¹ * u * a₀ ^ j.val) hEq
    have hlhs' : (a₀ ^ j.val)⁻¹ * (a₀ ^ R * (g * (a₀⁻¹ * c₀) ^ R * g⁻¹)) * a₀ ^ j.val =
        a₀ ^ R * (SemidirectProduct.inl x * (a₀⁻¹ * c₀) ^ R * (SemidirectProduct.inl x)⁻¹) := by
      rw [hg]
      calc (a₀ ^ j.val)⁻¹ * (a₀ ^ R * (a₀ ^ j.val * SemidirectProduct.inl x * (a₀⁻¹ * c₀) ^ R *
              (a₀ ^ j.val * SemidirectProduct.inl x)⁻¹)) * a₀ ^ j.val
          = ((a₀ ^ j.val)⁻¹ * a₀ ^ R) * (a₀ ^ j.val * SemidirectProduct.inl x *
              (a₀⁻¹ * c₀) ^ R * (SemidirectProduct.inl x)⁻¹) := by group
        _ = a₀ ^ R * (SemidirectProduct.inl x * (a₀⁻¹ * c₀) ^ R *
              (SemidirectProduct.inl x)⁻¹) := by rw [hcomm]; group
    have hrhs' : (a₀ ^ j.val)⁻¹ * (h * c₀ ^ R * h⁻¹) * a₀ ^ j.val =
        SemidirectProduct.inl y * (a₀ ^ i.val * c₀ ^ R * (a₀ ^ i.val)⁻¹) *
          (SemidirectProduct.inl y)⁻¹ := by
      rw [← hh]
      group
    change (a₀ ^ j.val)⁻¹ * (a₀ ^ R * (g * (a₀⁻¹ * c₀) ^ R * g⁻¹)) * a₀ ^ j.val =
      (a₀ ^ j.val)⁻¹ * (h * c₀ ^ R * h⁻¹) * a₀ ^ j.val at hconj
    rw [hlhs', hrhs', hlhs, hci,
      ← map_inv (SemidirectProduct.inl (φ := sigmaAction k m)),
      ← map_mul (SemidirectProduct.inl (φ := sigmaAction k m)),
      ← map_mul (SemidirectProduct.inl (φ := sigmaAction k m))] at hconj
    exact ⟨x, y, i, SemidirectProduct.inl_injective hconj⟩
  · rintro ⟨x, y, i, hEq⟩
    refine ⟨SemidirectProduct.inl x, SemidirectProduct.inl y * a₀ ^ i.val, ?_⟩
    have hinl := congrArg (SemidirectProduct.inl (φ := sigmaAction k m)) hEq
    rw [← hlhs, map_mul, map_mul, map_inv, ← hci] at hinl
    simpa [a₀, c₀, mul_assoc] using hinl

private lemma unitsMap_val_eq_of_eq {N₁ N₂ : ℕ} (h : N₁ = N₂) (r : (ZMod N₁)ˣ) :
    (ZMod.unitsMap (dvd_of_eq h.symm) r : ZMod N₂).val = (r : ZMod N₁).val := by
  subst h; simp

/-- Part (a) of Proposition `universal groups conclusion`
(`\label{Proposition: universal groups conclusion qBurnside}`). -/
theorem forall_isParamsQuasiBurnside_diag_iff_cyclic {k m : ℕ} (hk : 2 ≤ k) (_hm : 2 ≤ m)
    (r : (ZMod (Nat.lcm k m))ˣ) :
    (∀ (G : Type u) [Group G],
      IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r)) ↔
      have : NeZero k := ⟨by omega⟩
      ∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
        (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
            cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  rw [forall_isParamsQuasiBurnside_iff,
    unitsMap_val_eq_of_eq (by rw [Nat.lcm_self] : Nat.lcm k m = Nat.lcm (Nat.lcm k k) m) r,
    ← semidirect_burnside_eq_iff_cyclic]
  let e := universalBurnsideSemidirectEquiv k m
  constructor
  · rintro ⟨g, h, hEq⟩
    refine ⟨e.symm g, e.symm h, ?_⟩
    have hmap := congrArg e.symm hEq
    simpa only [e, map_mul, map_inv, map_pow, universalBurnsideSemidirectEquiv_symm_a,
      universalBurnsideSemidirectEquiv_symm_c] using hmap
  · rintro ⟨g, h, hEq⟩
    refine ⟨e g, e h, ?_⟩
    have hmap := congrArg e hEq
    simpa only [e, map_mul, map_inv, map_pow, universalBurnsideSemidirectEquiv_inr_one,
      universalBurnsideSemidirectEquiv_inl_c, ZMod.val_zero, pow_zero, one_mul, inv_one,
      mul_one] using hmap

/-- Part (b) of Proposition `universal groups conclusion`
(`\label{Proposition: quasi semi Burnside conclusion}`). -/
theorem forall_isParamsQuasiBurnside_rStar_iff_cyclic {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hgcd : Nat.gcd k m ≤ 2) (r : (ZMod (Nat.lcm k m))ˣ) :
    (∀ (G : Type u) [Group G],
      IsParamsQuasiBurnside G k k m
        (ZMod.unitsMap (by rw [Nat.lcm_self]) (rStar (by omega) (by omega) hgcd r))) ↔
      have : NeZero k := ⟨by omega⟩
      ∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
        (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
            (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  rw [forall_isParamsQuasiBurnside_diag_iff_cyclic hk hm]
  let N := Nat.lcm k m
  have hN : N ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have : NeZero N := ⟨hN⟩
  let r' := rStar (by omega : 1 ≤ k) (by omega : 1 ≤ m) hgcd r
  let R := (r : ZMod N).val
  let R' := (r' : ZMod N).val
  have hRk : (R' : ZMod k) = (R : ZMod k) := by
    have h1 := congrArg (fun u : (ZMod k)ˣ ↦ (u : ZMod k))
      (unitsMap_dvd_lcm_left_rStar (by omega : 1 ≤ k) (by omega : 1 ≤ m) hgcd r)
    rw [ZMod.unitsMap_val, ZMod.unitsMap_val] at h1
    change ZMod.castHom (Nat.dvd_lcm_left k m) (ZMod k) (r' : ZMod N) =
      ZMod.castHom (Nat.dvd_lcm_left k m) (ZMod k) (r : ZMod N) at h1
    simpa [R, R'] using h1
  have hsig : sigmaAut k m ^ R' = sigmaAut k m ^ R :=
    pow_eq_pow_of_natCast_zmod_eq (sigmaAut_pow_k k m) hRk
  have hpref : cyclicPrefixProd k m R' = cyclicPrefixProd k m R := by
    apply SemidirectProduct.inl_injective (φ := sigmaAction k m)
    rw [inl_cyclicPrefixProd_eq, inl_cyclicPrefixProd_eq]
    let a₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))
    let c₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
      SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)
    have ha₀_k : a₀ ^ k = 1 := by
      simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      exact SemidirectProduct.ext rfl rfl
    have hac_k : (a₀⁻¹ * c₀) ^ k = 1 := by
      have h := inl_cyclicPrefixProd_eq k m k
      rw [cyclicPrefixProd_k, map_one, ha₀_k, one_mul] at h
      exact h.symm
    exact congrArg₂ (· * ·)
      (pow_eq_pow_of_natCast_zmod_eq ha₀_k hRk)
      (pow_eq_pow_of_natCast_zmod_eq hac_k hRk)
  have hcpow : ∀ i : ZMod k,
      UniversalCyclicGroup.c k m i ^ R' = (UniversalCyclicGroup.c k m i ^ R)⁻¹ := by
    intro i
    rw [← zpow_natCast _ R', ← zpow_natCast _ R, ← zpow_neg]
    refine pow_zmod_val_eq_of_unitsMap_eq (Nat.dvd_lcm_right k m) hN
      (UniversalCyclicGroup.c_pow k m i) ?_
    rw [unitsMap_dvd_lcm_right_rStar, Units.val_neg, ZMod.unitsMap_val,
      ← ZMod.natCast_zmod_val (r : ZMod N), ZMod.cast_natCast (Nat.dvd_lcm_right k m)]
    push_cast
    rfl
  change (∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
    (sigmaAut k m ^ R') x * cyclicPrefixProd k m R' * x⁻¹ =
      y * UniversalCyclicGroup.c k m i ^ R' * y⁻¹) ↔
    ∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
      (cyclicPrefixProd k m R)⁻¹ * (sigmaAut k m ^ R) x * x⁻¹ =
        y * UniversalCyclicGroup.c k m i ^ R * y⁻¹
  constructor
  · rintro ⟨x, y, i, hEq⟩
    simp only [hsig, hpref, hcpow] at hEq
    refine ⟨x⁻¹, x⁻¹ * y, i, ?_⟩
    have hinv := congrArg Inv.inv hEq
    simp only [mul_inv_rev, inv_inv] at hinv
    have hconj := congrArg (fun u ↦ x⁻¹ * u * x) hinv
    rw [← map_inv] at hconj
    have hlhs : x⁻¹ * (x * ((cyclicPrefixProd k m R)⁻¹ * (sigmaAut k m ^ R) x⁻¹)) * x =
        (cyclicPrefixProd k m R)⁻¹ * (sigmaAut k m ^ R) x⁻¹ * (x⁻¹)⁻¹ := by
      rw [inv_inv]; group
    have hrhs : x⁻¹ * (y * (UniversalCyclicGroup.c k m i ^ R * y⁻¹)) * x =
        (x⁻¹ * y) * UniversalCyclicGroup.c k m i ^ R * (x⁻¹ * y)⁻¹ := by group
    rwa [hlhs, hrhs] at hconj
  · rintro ⟨x, y, i, hEq⟩
    simp only [hsig, hpref, hcpow]
    refine ⟨x⁻¹, x⁻¹ * y, i, ?_⟩
    have hinv := congrArg Inv.inv hEq
    simp only [mul_inv_rev, inv_inv] at hinv
    have hconj := congrArg (fun u ↦ x⁻¹ * u * x) hinv
    rw [← map_inv] at hconj
    have hlhs : x⁻¹ * (x * ((sigmaAut k m ^ R) x⁻¹ * cyclicPrefixProd k m R)) * x =
        (sigmaAut k m ^ R) x⁻¹ * cyclicPrefixProd k m R * (x⁻¹)⁻¹ := by
      rw [inv_inv]; group
    have hrhs : x⁻¹ * (y * ((UniversalCyclicGroup.c k m i ^ R)⁻¹ * y⁻¹)) * x =
        (x⁻¹ * y) * (UniversalCyclicGroup.c k m i ^ R)⁻¹ * (x⁻¹ * y)⁻¹ := by group
    rwa [hlhs, hrhs] at hconj

/-- Part (c) of Proposition `universal groups conclusion`
(`\label{Proposition: universal groups conclusion qHonda}`). -/
theorem forall_isParamsQuasiHonda_iff_cyclic {k m : ℕ} (hk : 2 ≤ k) (_hm : 2 ≤ m)
    (r : (ZMod (Nat.lcm k m))ˣ) :
    (∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r) ↔
      have : NeZero k := ⟨by omega⟩
      ∃ (v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ) (i : ZMod k),
        (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
          w * inl (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  rw [forall_isParamsQuasiHonda_iff]
  let R := (r : ZMod (Nat.lcm k m)).val
  let e := universalHondaSemidirectEquiv k m
  let a₀ : (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
      Multiplicative (ZMod k) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))
  let c₀ : (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
      Multiplicative (ZMod k) :=
    SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m 0))
  have ha₀_pow : ∀ j : ZMod k,
      a₀ ^ j.val = SemidirectProduct.inr (Multiplicative.ofAdd j) := by
    intro j
    simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hpow_inl : ∀ (n : ℕ) (x : UniversalCyclicGroup k m),
      (tauAut k m ^ n) (inl x) = inl ((sigmaAut k m ^ n) x) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, tauAut_apply_inl, pow_succ', MulAut.mul_apply]
  have hci : ∀ i : ZMod k,
      a₀ ^ i.val * c₀ ^ R * (a₀ ^ i.val)⁻¹ =
        SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m i ^ R)) := by
    intro i
    rw [← conj_pow, ha₀_pow, ← map_inv, ← SemidirectProduct.inl_aut, tauAction_ofAdd, hpow_inl,
      sigmaAut_pow_apply, ZMod.natCast_zmod_val, zero_add, map_pow, map_pow]
  have hcomm_lhs : ∀ v : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
      ⁅a₀ ^ R, SemidirectProduct.inl v⁆ =
        (SemidirectProduct.inl ((tauAut k m ^ R) v * v⁻¹) :
          (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
            Multiplicative (ZMod k)) := by
    intro v
    have haR : a₀ ^ R = SemidirectProduct.inr (Multiplicative.ofAdd (R : ZMod k)) := by
      simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    rw [commutatorElement_def, haR, ← map_inv, ← SemidirectProduct.inl_aut,
      tauAction_ofAdd, ZMod.val_natCast, pow_mod_eq_of_pow_eq_one (tauAut_pow_k k m),
      ← map_inv, ← map_mul]
  have hsemi : (∃ d e' : (UniversalCyclicGroup k m ∗ Multiplicative ℤ) ⋊[tauAction k m]
      Multiplicative (ZMod k), ⁅a₀ ^ R, d⁆ = e' * c₀ ^ R * e'⁻¹) ↔
      ∃ (v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ) (i : ZMod k),
        (tauAut k m ^ R) v * v⁻¹ = w * inl (UniversalCyclicGroup.c k m i ^ R) * w⁻¹ := by
    constructor
    · rintro ⟨d, e', hEq⟩
      let v : UniversalCyclicGroup k m ∗ Multiplicative ℤ := d.left
      let j : ZMod k := Multiplicative.toAdd d.right
      have hd : d = SemidirectProduct.inl v * a₀ ^ j.val := by
        rw [ha₀_pow, ofAdd_toAdd]
        exact (SemidirectProduct.inl_left_mul_inr_right d).symm
      let w : UniversalCyclicGroup k m ∗ Multiplicative ℤ := e'.left
      let i : ZMod k := Multiplicative.toAdd e'.right
      have he' : e' = SemidirectProduct.inl w * a₀ ^ i.val := by
        rw [ha₀_pow, ofAdd_toAdd]
        exact (SemidirectProduct.inl_left_mul_inr_right e').symm
      have hcomm_j : a₀ ^ j.val * (a₀ ^ R)⁻¹ * (a₀ ^ j.val)⁻¹ = (a₀ ^ R)⁻¹ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
        congr 1
        ring
      have hlhs : ⁅a₀ ^ R, d⁆ = ⁅a₀ ^ R, SemidirectProduct.inl v⁆ := by
        rw [hd, commutatorElement_def, commutatorElement_def]
        calc a₀ ^ R * (SemidirectProduct.inl v * a₀ ^ j.val) * (a₀ ^ R)⁻¹ *
              (SemidirectProduct.inl v * a₀ ^ j.val)⁻¹
            = a₀ ^ R * SemidirectProduct.inl v * (a₀ ^ j.val * (a₀ ^ R)⁻¹ * (a₀ ^ j.val)⁻¹) *
                (SemidirectProduct.inl v)⁻¹ := by group
          _ = a₀ ^ R * SemidirectProduct.inl v * (a₀ ^ R)⁻¹ * (SemidirectProduct.inl v)⁻¹ := by
              rw [hcomm_j]
      have hrhs : e' * c₀ ^ R * e'⁻¹ =
          SemidirectProduct.inl (w * inl (UniversalCyclicGroup.c k m i ^ R) * w⁻¹) := by
        rw [he']
        calc (SemidirectProduct.inl w * a₀ ^ i.val) * c₀ ^ R *
              (SemidirectProduct.inl w * a₀ ^ i.val)⁻¹
            = SemidirectProduct.inl w * (a₀ ^ i.val * c₀ ^ R * (a₀ ^ i.val)⁻¹) *
                (SemidirectProduct.inl w)⁻¹ := by group
          _ = SemidirectProduct.inl w *
                SemidirectProduct.inl (inl (UniversalCyclicGroup.c k m i ^ R)) *
                (SemidirectProduct.inl w)⁻¹ := by rw [hci]
          _ = SemidirectProduct.inl (w * inl (UniversalCyclicGroup.c k m i ^ R) * w⁻¹) := by
                rw [← map_inv, ← map_mul, ← map_mul]
      rw [hlhs, hrhs, hcomm_lhs v] at hEq
      exact ⟨v, w, i, SemidirectProduct.inl_inj.mp hEq⟩
    · rintro ⟨v, w, i, hEq⟩
      refine ⟨SemidirectProduct.inl v, SemidirectProduct.inl w * a₀ ^ i.val, ?_⟩
      rw [hcomm_lhs v, hEq, map_mul, map_mul, map_inv, ← hci]
      group
  rw [← hsemi]
  constructor
  · rintro ⟨d, e', hEq⟩
    refine ⟨e.symm d, e.symm e', ?_⟩
    have hmap := congrArg e.symm hEq
    simpa only [e, map_commutatorElement, map_mul, map_inv, map_pow,
      universalHondaSemidirectEquiv_symm_a, universalHondaSemidirectEquiv_symm_c] using hmap
  · rintro ⟨d, e', hEq⟩
    refine ⟨e d, e e', ?_⟩
    have hmap := congrArg e hEq
    dsimp only [a₀, c₀] at hmap
    simpa only [e, map_commutatorElement, map_mul, map_inv, map_pow,
      universalHondaSemidirectEquiv_inr_one, universalHondaSemidirectEquiv_inl_inl_c,
      ZMod.val_zero, pow_zero, one_mul, inv_one, mul_one] using hmap

/-! ### Lemma `conclusion hemi demi` -/

private lemma conj_inv_pow {G : Type*} [Group G] (a c : G) (n : ℕ) :
    (a⁻¹ * c * a) ^ n = a⁻¹ * c ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    group

private def universalBurnsideFlipAut (k m : ℕ) :
    UniversalBurnsideGroup k k m ≃* UniversalBurnsideGroup k k m :=
  let a := UniversalBurnsideGroup.a k k m
  let c := UniversalBurnsideGroup.c k k m
  let α : UniversalBurnsideGroup k k m →* UniversalBurnsideGroup k k m :=
    UniversalBurnsideGroup.lift (a⁻¹ * c) (a⁻¹ * c * a)
      (UniversalBurnsideGroup.inv_a_mul_c_pow k k m)
      (by
        have h : (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) = a := by group
        rw [h, UniversalBurnsideGroup.a_pow])
      (by rw [conj_inv_pow, UniversalBurnsideGroup.c_pow, mul_one, inv_mul_cancel])
  MonoidHom.toMulEquiv α α
    (by
      refine UniversalBurnsideGroup.hom_ext k k m ?_ ?_
      · dsimp only [α]
        rw [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_a, map_mul, map_inv,
          UniversalBurnsideGroup.lift_a, UniversalBurnsideGroup.lift_c, MonoidHom.id_apply]
        calc (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) = a := by group
          _ = UniversalBurnsideGroup.a k k m := rfl
      · dsimp only [α]
        rw [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_c, map_mul, map_mul, map_inv,
          UniversalBurnsideGroup.lift_a, UniversalBurnsideGroup.lift_c, MonoidHom.id_apply]
        calc (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) * (a⁻¹ * c) = c := by group
          _ = UniversalBurnsideGroup.c k k m := rfl)
    (by
      refine UniversalBurnsideGroup.hom_ext k k m ?_ ?_
      · dsimp only [α]
        rw [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_a, map_mul, map_inv,
          UniversalBurnsideGroup.lift_a, UniversalBurnsideGroup.lift_c, MonoidHom.id_apply]
        calc (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) = a := by group
          _ = UniversalBurnsideGroup.a k k m := rfl
      · dsimp only [α]
        rw [MonoidHom.comp_apply, UniversalBurnsideGroup.lift_c, map_mul, map_mul, map_inv,
          UniversalBurnsideGroup.lift_a, UniversalBurnsideGroup.lift_c, MonoidHom.id_apply]
        calc (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) * (a⁻¹ * c) = c := by group
          _ = UniversalBurnsideGroup.c k k m := rfl)

private lemma universalBurnsideFlipAut_a (k m : ℕ) :
    universalBurnsideFlipAut k m (UniversalBurnsideGroup.a k k m) =
      (UniversalBurnsideGroup.a k k m)⁻¹ * UniversalBurnsideGroup.c k k m := by
  simp only [universalBurnsideFlipAut, MonoidHom.toMulEquiv_apply, UniversalBurnsideGroup.lift_a]

private lemma universalBurnsideFlipAut_c (k m : ℕ) :
    universalBurnsideFlipAut k m (UniversalBurnsideGroup.c k k m) =
      (UniversalBurnsideGroup.a k k m)⁻¹ * UniversalBurnsideGroup.c k k m *
        UniversalBurnsideGroup.a k k m := by
  simp only [universalBurnsideFlipAut, MonoidHom.toMulEquiv_apply, UniversalBurnsideGroup.lift_c]

private lemma not_exists_burnside_hemi {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1) (r : (ZMod (Nat.lcm k m))ˣ) :
    ¬ ∃ g h : UniversalBurnsideGroup k k m,
      (UniversalBurnsideGroup.a k k m ^ (r : ZMod (Nat.lcm k m)).val)⁻¹ *
        (g * UniversalBurnsideGroup.a k k m ^ (r : ZMod (Nat.lcm k m)).val * g⁻¹) =
        h * UniversalBurnsideGroup.c k k m ^ (r : ZMod (Nat.lcm k m)).val * h⁻¹ := by
  rintro ⟨g, h, hEq⟩
  obtain ⟨x, y, z, hxyz, hxk, hyk, hzm, hnot⟩ :=
    exists_mul_eq_not_hemiBurnside_psl2r hk hm hsum r
  let f : UniversalBurnsideGroup k k m →* PSL(2, ℝ) :=
    UniversalBurnsideGroup.lift x z hxk (by rw [← hxyz, inv_mul_cancel_left, hyk]) hzm
  have hf := congrArg f hEq
  simp only [map_mul, map_inv, map_pow, f, UniversalBurnsideGroup.lift_a,
    UniversalBurnsideGroup.lift_c] at hf
  exact hnot ⟨(x ^ (r : ZMod (Nat.lcm k m)).val)⁻¹,
    f g * x ^ (r : ZMod (Nat.lcm k m)).val * (f g)⁻¹,
    f h * z ^ (r : ZMod (Nat.lcm k m)).val * (f h)⁻¹, hf,
    IsConj.refl _, isConj_iff.mpr ⟨(f g)⁻¹, by simp [mul_assoc]⟩,
    isConj_iff.mpr ⟨(f h)⁻¹, by simp [mul_assoc]⟩⟩

/-- Lemma `conclusion hemi demi` (`\label{Lemma: conclusion hemi demi}`): when
`2 / k + 1 / m ≤ 1`, neither the hemi-Burnside nor the demi-Burnside conjugacy equation admits a
solution in `G_{k,m}`. -/
theorem not_exists_cyclic_hemi_or_demi {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1) (r : (ZMod (Nat.lcm k m))ˣ) :
    have : NeZero k := ⟨by omega⟩
    ¬ ∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
      (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
        y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ ∨
      (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
          (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
          cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
        y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ := by
  intro _
  let R := (r : ZMod (Nat.lcm k m)).val
  let e := universalBurnsideSemidirectEquiv k m
  let a₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k))
  let c₀ : UniversalCyclicGroup k m ⋊[sigmaAction k m] Multiplicative (ZMod k) :=
    SemidirectProduct.inl (UniversalCyclicGroup.c k m 0)
  have ha₀_pow : ∀ j : ZMod k,
      a₀ ^ j.val = SemidirectProduct.inr (Multiplicative.ofAdd j) := by
    intro j
    simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have haR : a₀ ^ R = SemidirectProduct.inr (Multiplicative.ofAdd (R : ZMod k)) := by
    simp only [a₀, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hconjx : ∀ x : UniversalCyclicGroup k m,
      SemidirectProduct.inl ((sigmaAut k m ^ R) x) =
        a₀ ^ R * SemidirectProduct.inl x * (a₀ ^ R)⁻¹ := by
    intro x
    rw [haR, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd, ZMod.val_natCast,
      pow_mod_eq_of_pow_eq_one (sigmaAut_pow_k k m)]
  have hci : ∀ i : ZMod k,
      SemidirectProduct.inl (UniversalCyclicGroup.c k m i ^ R) =
        (a₀ ^ i.val) * c₀ ^ R * (a₀ ^ i.val)⁻¹ := by
    intro i
    rw [← conj_pow, ha₀_pow, ← map_inv, ← SemidirectProduct.inl_aut, sigmaAction_ofAdd,
      sigmaAut_pow_apply, ZMod.natCast_zmod_val, zero_add, map_pow]
  rintro ⟨x, y, i, hhemi | hdemi⟩
  · have hinl := congrArg (SemidirectProduct.inl (φ := sigmaAction k m)) hhemi
    change SemidirectProduct.inl ((sigmaAut k m ^ R) x * x⁻¹) =
      SemidirectProduct.inl (y * UniversalCyclicGroup.c k m i ^ R * y⁻¹) at hinl
    simp only [map_mul, map_inv, hconjx, hci] at hinl
    have hconj := congrArg (fun u ↦ (SemidirectProduct.inl x)⁻¹ * (a₀ ^ R)⁻¹ * u *
      (a₀ ^ R * SemidirectProduct.inl x)) hinl
    have hlhs : (SemidirectProduct.inl x)⁻¹ * (a₀ ^ R)⁻¹ *
        (a₀ ^ R * SemidirectProduct.inl x * (a₀ ^ R)⁻¹ * (SemidirectProduct.inl x)⁻¹) *
        (a₀ ^ R * SemidirectProduct.inl x) =
        (a₀ ^ R)⁻¹ * ((SemidirectProduct.inl x)⁻¹ * a₀ ^ R * SemidirectProduct.inl x) := by group
    have hrhs : (SemidirectProduct.inl x)⁻¹ * (a₀ ^ R)⁻¹ *
        (SemidirectProduct.inl y * (a₀ ^ i.val * c₀ ^ R * (a₀ ^ i.val)⁻¹) *
          (SemidirectProduct.inl y)⁻¹) * (a₀ ^ R * SemidirectProduct.inl x) =
        ((SemidirectProduct.inl x)⁻¹ * (a₀ ^ R)⁻¹ * SemidirectProduct.inl y * a₀ ^ i.val) *
          c₀ ^ R *
          ((SemidirectProduct.inl x)⁻¹ * (a₀ ^ R)⁻¹ * SemidirectProduct.inl y * a₀ ^ i.val)⁻¹ := by
      group
    rw [hlhs, hrhs] at hconj
    have hmap := congrArg e hconj
    dsimp only [a₀, c₀] at hmap
    simp only [e, map_mul, map_inv, map_pow, universalBurnsideSemidirectEquiv_inr_one,
      universalBurnsideSemidirectEquiv_inl_c, ZMod.val_zero, pow_zero, one_mul, inv_one,
      mul_one] at hmap
    conv at hmap =>
      lhs
      arg 2
      arg 2
      rw [← inv_inv ((universalBurnsideSemidirectEquiv k m) (SemidirectProduct.inl x))]
    dsimp only [R] at hmap
    exact not_exists_burnside_hemi hk hm hsum r ⟨_, _, hmap⟩
  · have hinl := congrArg (SemidirectProduct.inl (φ := sigmaAction k m)) hdemi
    change SemidirectProduct.inl ((cyclicPrefixProd k m R)⁻¹ * (sigmaAut k m ^ R) x *
        cyclicPrefixProd k m R * x⁻¹) =
      SemidirectProduct.inl (y * UniversalCyclicGroup.c k m i ^ R * y⁻¹) at hinl
    simp only [map_mul, map_inv, hconjx, hci, inl_cyclicPrefixProd_eq] at hinl
    have hlhs : (a₀ ^ R * (a₀⁻¹ * c₀) ^ R)⁻¹ * (a₀ ^ R * SemidirectProduct.inl x * (a₀ ^ R)⁻¹) *
        (a₀ ^ R * (a₀⁻¹ * c₀) ^ R) * (SemidirectProduct.inl x)⁻¹ =
        ((a₀⁻¹ * c₀) ^ R)⁻¹ *
          (SemidirectProduct.inl x * (a₀⁻¹ * c₀) ^ R * (SemidirectProduct.inl x)⁻¹) := by
      group
    rw [hlhs] at hinl
    have hmap := congrArg e hinl
    dsimp only [a₀, c₀] at hmap
    simp only [e, map_mul, map_inv, map_pow, universalBurnsideSemidirectEquiv_inr_one,
      universalBurnsideSemidirectEquiv_inl_c, ZMod.val_zero, pow_zero, one_mul, inv_one,
      mul_one] at hmap
    let α := universalBurnsideFlipAut k m
    have hα := congrArg α hmap
    simp only [α, map_mul, map_inv, map_pow, universalBurnsideFlipAut_a,
      universalBurnsideFlipAut_c] at hα
    let a := UniversalBurnsideGroup.a k k m
    let c := UniversalBurnsideGroup.c k k m
    have hflip : (a⁻¹ * c)⁻¹ * (a⁻¹ * c * a) = a := by group
    change ((((a⁻¹ * c)⁻¹ * (a⁻¹ * c * a)) ^ R)⁻¹) *
        (α (e (SemidirectProduct.inl x)) * ((a⁻¹ * c)⁻¹ * (a⁻¹ * c * a)) ^ R *
          (α (e (SemidirectProduct.inl x)))⁻¹) =
      α (e (SemidirectProduct.inl y)) * ((a⁻¹ * c) ^ i.val * (a⁻¹ * c * a) ^ R *
        ((a⁻¹ * c) ^ i.val)⁻¹) * (α (e (SemidirectProduct.inl y)))⁻¹ at hα
    rw [hflip, conj_inv_pow] at hα
    have hrhs_α : α (e (SemidirectProduct.inl y)) * ((a⁻¹ * c) ^ i.val * (a⁻¹ * c ^ R * a) *
        ((a⁻¹ * c) ^ i.val)⁻¹) * (α (e (SemidirectProduct.inl y)))⁻¹ =
        (α (e (SemidirectProduct.inl y)) * (a⁻¹ * c) ^ i.val * a⁻¹) * c ^ R *
          (α (e (SemidirectProduct.inl y)) * (a⁻¹ * c) ^ i.val * a⁻¹)⁻¹ := by
      group
    rw [hrhs_α] at hα
    dsimp only [R] at hα
    exact not_exists_burnside_hemi hk hm hsum r ⟨_, _, hα⟩

end Papers.arxiv_2505_06130
