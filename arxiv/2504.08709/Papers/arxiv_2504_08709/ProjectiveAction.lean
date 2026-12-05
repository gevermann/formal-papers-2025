module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.ConicReduction
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Splitting Isomorphism and Projective Line Action of Metacommutation

This module establishes the explicit ring isomorphism
`ℍ[ZMod p] ≃+* Matrix (Fin 2) (Fin 2) (ZMod p)` for an odd prime `p`, constructs the canonical
bijection between `HurwitzPrimeClass p` and `Projectivization (ZMod p) (Fin 2 → ZMod p)`
intertwining `metacommutationPerm` with the projective action `proj2Perm` of the transpose of the
matrix image of `ξ`, and proves the finite cyclic-group permutation lemmas needed for Cohn–Kumar's
theorem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.cycleType_permCongr`,
  `Papers.arxiv_2504_08709.card_fixedPoints_permCongr`,
  `Papers.arxiv_2504_08709.cycleType_mulLeft`,
  `Papers.arxiv_2504_08709.sign_mulLeft_eq_one_iff_isSquare`: conjugation invariance of
  `cycleType` and fixed-point count, plus uniform cycle type and sign of left translation on finite
  cyclic groups of even order.
* `Papers.arxiv_2504_08709.exists_sq_add_sq_eq_neg_one`,
  `Papers.arxiv_2504_08709.quatToMat2`,
  `Papers.arxiv_2504_08709.det_quatToMat2`,
  `Papers.arxiv_2504_08709.trace_quatToMat2`: explicit splitting isomorphism
  `ℍ[ZMod p] ≃+* Matrix (Fin 2) (Fin 2) (ZMod p)` preserving norm as determinant and trace as
  matrix trace.
* `Papers.arxiv_2504_08709.proj2Perm`,
  `Papers.arxiv_2504_08709.hurwitzPrimeClassEquivProj1`,
  `Papers.arxiv_2504_08709.hurwitzPrimeClassEquivProj1_metacommutationPerm`: projective linear
  action of `GL₂(ZMod p)` on `ℙ¹(ZMod p)` and equivariant identification with `metacommutationPerm`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 153–267): algebraic bridge supporting
  Theorem 1 and the uniform cycle-length theorem for `τ_{ξ,p}`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2504_08709

/-! ### Part 1: Permutation conjugation and cyclic-group translation lemmas -/

/-- Conjugating a permutation by a bijection `e : α ≃ β` preserves `cycleType`. -/
theorem cycleType_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  let f : α ≃ {y : β // y ∈ (Set.univ : Set β)} := e.trans (Equiv.Set.univ β).symm
  have heq : e.permCongr σ = σ.extendDomain f := by
    ext x
    have hx : (f (e.symm x) : β) = x := by simp [f]
    have h := Equiv.Perm.extendDomain_apply_image σ f (e.symm x)
    rw [hx] at h
    simpa [Equiv.permCongr_apply, f] using h.symm
  rw [heq, Equiv.Perm.cycleType_extendDomain]

/-- Conjugating a permutation by a bijection `e : α ≃ β` preserves the number of fixed points. -/
theorem card_fixedPoints_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (Finset.univ.filter fun y : β ↦ e.permCongr σ y = y).card =
      (Finset.univ.filter fun x : α ↦ σ x = x).card := by
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact e.injective (by simpa [Equiv.permCongr_apply] using hy)
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.permCongr_apply, hx]⟩,
      e.symm_apply_apply x⟩

/-- For a nontrivial element `r ≠ 1` of a finite group `G`, left multiplication `Equiv.mulLeft r`
splits into `Fintype.card G / orderOf r` disjoint cycles, each of length `orderOf r`. -/
theorem cycleType_mulLeft {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {r : G} (hr : r ≠ 1) :
    (Equiv.mulLeft r).cycleType =
      Multiset.replicate (Fintype.card G / orderOf r) (orderOf r) := by
  set σ : Equiv.Perm G := Equiv.mulLeft r
  have hpow : ∀ (n : ℕ) (x : G), (σ ^ n) x = r ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_assoc]
      rfl
  have hmem : ∀ n ∈ σ.cycleType, n = orderOf r := by
    intro n hn
    simp only [Equiv.Perm.cycleType_def, ← Finset.mem_def, Function.comp_apply,
      Multiset.mem_map, Equiv.Perm.mem_cycleFactorsFinset_iff] at hn
    obtain ⟨c, ⟨hc, hcf⟩, rfl⟩ := hn
    obtain ⟨x, hx⟩ := hc.nonempty_support
    have hpow_supp : ∀ m : ℕ, (c ^ m) x ∈ c.support := by
      intro m
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact Equiv.Perm.apply_mem_support.mpr ih
    have hstep : ∀ m : ℕ, (c ^ m) x = (σ ^ m) x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
          hcf _ (hpow_supp m), ih]
    rw [← hc.orderOf]
    have hord_dvd : orderOf c ∣ orderOf r := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext y
      by_cases hy : y ∈ c.support
      · have hsame : c.SameCycle x y :=
          hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
        obtain ⟨k, rfl⟩ := hsame
        have hcomm : (c ^ orderOf r) ((c ^ k) x) = (c ^ k) ((c ^ orderOf r) x) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast c, ← zpow_add,
            add_comm, zpow_add, zpow_natCast]
        rw [hcomm, hstep, hpow, pow_orderOf_eq_one, one_mul]
        rfl
      · have hfix : c y = y := Equiv.Perm.notMem_support.mp hy
        have hfix_pow : ∀ m : ℕ, (c ^ m) y = y := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        exact hfix_pow (orderOf r)
    have hr_dvd : orderOf r ∣ orderOf c := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have h1 : (c ^ orderOf c) x = x := by rw [pow_orderOf_eq_one]; rfl
      rw [hstep, hpow] at h1
      exact mul_right_cancel (b := x) (by simpa using h1)
    exact Nat.dvd_antisymm hord_dvd hr_dvd
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) (orderOf r) :=
    Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, ne_eq]
    intro h
    exact hr (mul_right_cancel (b := x) (by simpa [σ] using h))
  have hsum : Multiset.card σ.cycleType * orderOf r = Fintype.card G := by
    have h1 := σ.sum_cycleType
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, hsupp, Finset.card_univ] at h1
    exact h1
  have hpos : 0 < orderOf r := orderOf_pos r
  have hcard : Multiset.card σ.cycleType = Fintype.card G / orderOf r := by
    rw [← hsum, Nat.mul_div_cancel _ hpos]
  rw [hrep, hcard]

/-- On a finite cyclic group `G` of even order, left multiplication `Equiv.mulLeft r` is an even
permutation (`sign = 1`) if and only if `r` is a square in `G`. -/
theorem sign_mulLeft_eq_one_iff_isSquare {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (heven : Even (Fintype.card G)) (r : G) :
    Equiv.Perm.sign (Equiv.mulLeft r) = 1 ↔ IsSquare r := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hcard_ge2 : 2 ≤ Fintype.card G := by
    obtain ⟨m, hm⟩ := heven
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hg_ne1 : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord_g
    omega
  have hsign_g : Equiv.Perm.sign (Equiv.mulLeft g) = -1 := by
    have hct := cycleType_mulLeft hg_ne1
    rw [hord_g, Nat.div_self (by omega)] at hct
    rw [Equiv.Perm.sign_of_cycleType, hct]
    simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, one_mul]
    obtain ⟨m, hm⟩ := heven
    rw [hm]
    have hexp : m + m + 1 = 2 * m + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    simp
  have hr_mem : r ∈ Subgroup.zpowers g := hg r
  rw [Subgroup.mem_zpowers_iff] at hr_mem
  obtain ⟨k, rfl⟩ := hr_mem
  have hmulLeft_hom : ∀ n : ℤ, Equiv.mulLeft (g ^ n) = (Equiv.mulLeft g) ^ n := by
    intro n
    let φ : G →* Equiv.Perm G := {
      toFun := Equiv.mulLeft
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp
    }
    exact φ.map_zpow g n
  rw [hmulLeft_hom, map_zpow, hsign_g]
  have hsq_iff : IsSquare (g ^ k) ↔ Even k := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      rw [← zpow_add] at hy
      rw [zpow_eq_zpow_iff_modEq] at hy
      have hdiv : (orderOf g : ℤ) ∣ (m + m) - k := Int.ModEq.dvd hy
      rw [hord_g] at hdiv
      obtain ⟨c, hc⟩ := heven
      have h2div : (2 : ℤ) ∣ (m + m) - k :=
        dvd_trans ⟨(c : ℤ), by omega⟩ hdiv
      obtain ⟨t, ht⟩ := h2div
      exact ⟨m - t, by omega⟩
    · rintro ⟨m, rfl⟩
      exact ⟨g ^ m, by rw [← zpow_add]⟩
  rw [hsq_iff]
  constructor
  · intro h1
    by_contra hk
    rw [Int.not_even_iff_odd] at hk
    obtain ⟨m, rfl⟩ := hk
    rw [zpow_add, zpow_mul] at h1
    simp at h1
  · rintro ⟨m, rfl⟩
    rw [show m + m = 2 * m by ring, zpow_mul]
    simp

/-- Integer value of `Equiv.Perm.sign (Equiv.mulLeft r)` on a finite cyclic group of even order. -/
theorem sign_mulLeft_of_isCyclic_even {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (heven : Even (Fintype.card G)) (r : G) :
    ((Equiv.Perm.sign (Equiv.mulLeft r) : ℤ) = 1 ↔ IsSquare r) ∧
      ((Equiv.Perm.sign (Equiv.mulLeft r) : ℤ) = -1 ↔ ¬ IsSquare r) := by
  have h1 : (Equiv.Perm.sign (Equiv.mulLeft r) : ℤ) = 1 ↔ IsSquare r := by
    rw [← sign_mulLeft_eq_one_iff_isSquare heven r]
    exact ⟨fun h ↦ Units.ext h, fun h ↦ by simp [h]⟩
  refine ⟨h1, ?_⟩
  rw [← h1]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.mulLeft r)) with h | h <;> simp [h]

/-! ### Part 2: Explicit splitting isomorphism `ℍ[ZMod p] ≃+* M₂(ZMod p)` -/

/-- Over any prime field `ZMod p`, `-1` is a sum of two squares. -/
theorem exists_sq_add_sq_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ∃ u v : ZMod p, u ^ 2 + v ^ 2 = -1 := by
  let S : Finset (ZMod p) := Finset.univ.image fun x : ZMod p ↦ x ^ 2
  let T : Finset (ZMod p) := Finset.univ.image fun y : ZMod p ↦ -1 - y ^ 2
  have hS_le : p + 1 ≤ 2 * S.card := by
    have hfib : ∀ s ∈ S, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = s).card ≤
        if s = 0 then 1 else 2 := by
      intro s hs
      split_ifs with hs0
      · subst hs0
        have hsub : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = 0) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at hx
          simp [hx]
        exact (Finset.card_le_card hsub).trans (by simp)
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
        have hsub : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = s) ⊆ {a, -a} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hsq : x ^ 2 = a ^ 2 := hx.trans ha.symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
    have hcard_univ : p = ∑ s ∈ S, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = s).card := by
      calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
        _ = (Finset.univ : Finset (ZMod p)).card := (Finset.card_univ).symm
        _ = ∑ s ∈ S, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = s).card :=
              Finset.card_eq_sum_card_fiberwise fun x _ ↦
                Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    have hsum_le : ∑ s ∈ S, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = s).card ≤
        ∑ s ∈ S, (if s = 0 then 1 else 2) := Finset.sum_le_sum hfib
    have hsum_ite : ∑ s ∈ S, (if s = 0 then 1 else 2) = 2 * S.card - 1 := by
      rw [← Finset.add_sum_erase _ _ h0S]
      have h0ite : (if (0 : ZMod p) = 0 then 1 else 2) = 1 := ite_eq_left_iff.mpr (by simp)
      rw [h0ite]
      have herase : ∑ s ∈ S.erase 0, (if s = 0 then 1 else 2) = 2 * (S.erase 0).card := by
        calc ∑ s ∈ S.erase 0, (if s = 0 then 1 else 2)
            = ∑ _s ∈ S.erase 0, 2 := Finset.sum_congr rfl fun s hs ↦ by
                have hne := (Finset.mem_erase.mp hs).1
                exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
          _ = 2 * (S.erase 0).card := by simp [mul_comm]
      rw [herase, Finset.card_erase_of_mem h0S]
      have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      omega
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    omega
  have hT_card : T.card = S.card := by
    let f : ZMod p → ZMod p := fun z ↦ -1 - z
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have : -a = -b := by simpa [f] using h
      exact neg_injective this
    have hTeq : T = S.image f := by
      ext z
      simp only [T, S, Finset.mem_image, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y ^ 2, ⟨y, rfl⟩, hy⟩,
        fun ⟨w, ⟨y, hy⟩, hw⟩ ↦ ⟨y, by simpa [hy] using hw⟩⟩
    rw [hTeq, Finset.card_image_of_injective _ hf_inj]
  have hinter : (S ∩ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hunion : (S ∪ T).card = S.card + T.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
    have hle : (S ∪ T).card ≤ p :=
      (Finset.card_le_univ (S ∪ T)).trans_eq (ZMod.card p)
    omega
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hzS, hzT⟩ := Finset.mem_inter.mp hz
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hzS
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hzT
  refine ⟨u, v, ?_⟩
  have hEq : u ^ 2 = -1 - v ^ 2 := hu.trans hv.symm
  linear_combination hEq

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- Explicit ring isomorphism `ℍ[ZMod p] ≃+* Matrix (Fin 2) (Fin 2) (ZMod p)` for an odd prime `p`,
determined by `u, v : ZMod p` with `u ^ 2 + v ^ 2 = -1`. -/
def quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u v : ZMod p}
    (huv : u ^ 2 + v ^ 2 = -1) : ℍ[ZMod p] ≃+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun q := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => q.re + q.imI * u - q.imK * v
    | 0, 1 => q.imI * v + q.imJ + q.imK * u
    | 1, 0 => q.imI * v - q.imJ + q.imK * u
    | 1, 1 => q.re - q.imI * u + q.imK * v
  invFun M :=
    let s := M 0 0 - M 1 1
    let t := M 0 1 + M 1 0
    ⟨(M 0 0 + M 1 1) / 2, -(u * s + v * t) / 2, (M 0 1 - M 1 0) / 2, (v * s - u * t) / 2⟩
  left_inv q := by
    have h2 := two_ne_zero_zmod hp2
    ext <;> dsimp only [Matrix.of_apply] <;> field_simp
    · ring
    · linear_combination -2 * q.imI * huv
    · ring
    · linear_combination -2 * q.imK * huv
  right_inv M := by
    have h2 := two_ne_zero_zmod hp2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one] <;> field_simp
    · linear_combination -(M 0 0 - M 1 1) * huv
    · linear_combination -(M 0 1 + M 1 0) * huv
    · linear_combination -(M 0 1 + M 1 0) * huv
    · linear_combination (M 0 0 - M 1 1) * huv
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    · linear_combination -(x.imI * y.imI + x.imK * y.imK) * huv
    · linear_combination -(x.imI * y.imK - x.imK * y.imI) * huv
    · linear_combination (x.imI * y.imK - x.imK * y.imI) * huv
    · linear_combination -(x.imI * y.imI + x.imK * y.imK) * huv
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entry evaluation of `quatToMat2`. -/
@[simp, grind =] theorem quatToMat2_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (q : ℍ[ZMod p]) (i j : Fin 2) :
    quatToMat2 hp2 huv q i j =
      match i, j with
      | 0, 0 => q.re + q.imI * u - q.imK * v
      | 0, 1 => q.imI * v + q.imJ + q.imK * u
      | 1, 0 => q.imI * v - q.imJ + q.imK * u
      | 1, 1 => q.re - q.imI * u + q.imK * v := by
  rfl

/-- The determinant of `quatToMat2 hp2 huv q` equals the reduced norm `q.normSq`. -/
@[simp, grind =] theorem det_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (q : ℍ[ZMod p]) :
    (quatToMat2 hp2 huv q).det = q.normSq := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  simp only [quatToMat2_apply]
  linear_combination -(q.imI ^ 2 + q.imK ^ 2) * huv

/-- The trace of `quatToMat2 hp2 huv q` equals twice the real part `2 * q.re`. -/
@[simp, grind =] theorem trace_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (q : ℍ[ZMod p]) :
    (quatToMat2 hp2 huv q).trace = 2 * q.re := by
  rw [Matrix.trace_fin_two]
  simp only [quatToMat2_apply]
  ring

/-- `quatToMat2 hp2 huv q` is a scalar matrix if and only if all imaginary coordinates of `q`
vanish. -/
theorem quatToMat2_isScalar_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (q : ℍ[ZMod p]) :
    (∃ c : ZMod p, quatToMat2 hp2 huv q = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ↔
      q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hq : q = (c : ℍ[ZMod p]) := by
      apply (quatToMat2 hp2 huv).injective
      rw [hc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hq]
    simp
  · rintro ⟨hi, hj, hk⟩
    refine ⟨q.re, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hi, hj, hk]

/-! ### Part 3: Projective line action `proj2Perm` and equivariance with `metacommutationPerm` -/

/-- Left multiplication by an invertible `2 × 2` matrix over `ZMod p` is injective. -/
theorem mulVecLin_injective_of_det_ne_zero {p : ℕ} [Fact p.Prime]
    {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hdet : N.det ≠ 0) :
    Function.Injective N.mulVecLin := by
  have hu : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  intro x y h
  have hinv : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hu
  calc x = (N⁻¹ * N) *ᵥ x := by rw [hinv, Matrix.one_mulVec]
    _ = N⁻¹ *ᵥ (N *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = N⁻¹ *ᵥ (N *ᵥ y) := by simpa only [Matrix.mulVecLin_apply] using congrArg (N⁻¹ *ᵥ ·) h
    _ = y := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Projective linear permutation of `Projectivization (ZMod p) (Fin 2 → ZMod p)` induced by an
invertible `2 × 2` matrix `N` over `ZMod p`. -/
noncomputable def proj2Perm {p : ℕ} [Fact p.Prime] (N : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hdet : N.det ≠ 0) : Equiv.Perm (Projectivization (ZMod p) (Fin 2 → ZMod p)) where
  toFun := Projectivization.map N.mulVecLin (mulVecLin_injective_of_det_ne_zero hdet)
  invFun := Projectivization.map N⁻¹.mulVecLin
    (mulVecLin_injective_of_det_ne_zero (by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hdet))
  left_inv c := by
    induction c using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      have hinv : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hdet)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  right_inv c := by
    induction c using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      have hinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hdet)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Evaluation of `proj2Perm` on `Projectivization.mk (ZMod p) v hv`. -/
@[simp, grind =] theorem proj2Perm_mk {p : ℕ} [Fact p.Prime]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hdet : N.det ≠ 0)
    {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    proj2Perm N hdet (Projectivization.mk (ZMod p) v hv) =
      Projectivization.mk (ZMod p) (N *ᵥ v)
        (fun h0 ↦ hv (mulVecLin_injective_of_det_ne_zero hdet (by simpa using h0))) := by
  exact Projectivization.map_mk N.mulVecLin (mulVecLin_injective_of_det_ne_zero hdet) v hv

private def rankOneMat {p : ℕ} (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j ↦ if i = 0 then w j else 0

private lemma rankOneMat_mul {p : ℕ} (w : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    rankOneMat w * M = rankOneMat (Mᵀ *ᵥ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma det_rankOneMat {p : ℕ} (w : Fin 2 → ZMod p) : (rankOneMat w).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [rankOneMat]

private lemma rankOneMat_ne_zero {p : ℕ} {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    rankOneMat w ≠ 0 := by
  intro h0
  apply hw
  ext j
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 j) h0
  simpa [rankOneMat] using this

private lemma mem_span_rankOneMat_iff {p : ℕ} [Fact p.Prime] {w : Fin 2 → ZMod p}
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    A ∈ Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat w} ↔
      ∃ c₀ c₁ : ZMod p, (∀ j, A 0 j = c₀ * w j) ∧ (∀ j, A 1 j = c₁ * w j) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B 0 0, B 1 0, fun j ↦ ?_, fun j ↦ ?_⟩
    · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 j) hB
      simpa [rankOneMat, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
    · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 j) hB
      simpa [rankOneMat, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  · rintro ⟨c₀, c₁, h0, h1⟩
    refine ⟨Matrix.of fun i j ↦ if j = 0 then (if i = 0 then c₀ else c₁) else 0, ?_⟩
    ext i j
    fin_cases i
    · simpa [rankOneMat, Matrix.mul_apply, Fin.sum_univ_two] using (h0 j).symm
    · simpa [rankOneMat, Matrix.mul_apply, Fin.sum_univ_two] using (h1 j).symm

private lemma span_rankOneMat_eq_of_smul {p : ℕ} [Fact p.Prime]
    (a b : {w : Fin 2 → ZMod p // w ≠ 0}) (r : ZMod p) (hr : r • b.1 = a.1) :
    Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat a.1} =
      Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat b.1} := by
  have hr0 : r ≠ 0 := fun h0 ↦ a.2 (by simp [← hr, h0])
  ext A
  simp only [mem_span_rankOneMat_iff]
  constructor
  · rintro ⟨c₀, c₁, h0, h1⟩
    refine ⟨c₀ * r, c₁ * r, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := congrFun hr j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [h0 j, ← hj]; ring
    · have hj := congrFun hr j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [h1 j, ← hj]; ring
  · rintro ⟨c₀, c₁, h0, h1⟩
    refine ⟨c₀ * r⁻¹, c₁ * r⁻¹, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := congrFun hr j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [h0 j, ← hj]; field_simp
    · have hj := congrFun hr j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [h1 j, ← hj]; field_simp

private lemma proj1_to_leftIdeal_nontrivial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w)} ≠ ⊥ ∧
      Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w)} ≠ ⊤ := by
  set ψ := quatToMat2 hp2 huv
  have hne : ψ.symm (rankOneMat w) ≠ 0 := by
    intro h0
    have h1 := congrArg ψ h0
    simp only [RingEquiv.apply_symm_apply, map_zero] at h1
    exact rankOneMat_ne_zero hw h1
  refine ⟨fun hbot ↦ hne ((Submodule.mem_bot ℍ[ZMod p]).mp
    (hbot ▸ Submodule.mem_span_singleton_self _)), fun htop ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
    (1 : ℍ[ZMod p]) ∈ _)
  have hdet1 := congrArg (fun x ↦ (ψ x).det) hr
  simp only [smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, map_one, Matrix.det_mul,
    det_rankOneMat, mul_zero, Matrix.det_one] at hdet1
  exact zero_ne_one hdet1

private lemma mem_span_quat_iff_mem_span_mat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (x g : ℍ[ZMod p]) :
    x ∈ Submodule.span ℍ[ZMod p] {g} ↔
      quatToMat2 hp2 huv x ∈
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {quatToMat2 hp2 huv g} := by
  set ψ := quatToMat2 hp2 huv
  simp only [Submodule.mem_span_singleton, smul_eq_mul]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨ψ r, (map_mul ψ r g).symm⟩
  · rintro ⟨B, hB⟩
    refine ⟨ψ.symm B, ψ.injective ?_⟩
    simpa [map_mul] using hB

private lemma exists_rankOneMat_of_det_zero {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A ≠ 0) (hdet : A.det = 0) :
    ∃ (w : Fin 2 → ZMod p) (_hw : w ≠ 0),
      Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {A} =
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat w} := by
  rw [Matrix.det_fin_two] at hdet
  by_cases hrow0 : (fun j ↦ A 0 j) ≠ 0
  · refine ⟨fun j ↦ A 0 j, hrow0, ?_⟩
    have hA_in : A ∈ Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p))
        {rankOneMat (fun j ↦ A 0 j)} := by
      rw [mem_span_rankOneMat_iff]
      by_cases h00 : A 0 0 ≠ 0
      · refine ⟨1, A 1 0 / A 0 0, fun j ↦ by simp, fun j ↦ ?_⟩
        fin_cases j
        · field_simp; rfl
        · simp only [Fin.mk_one]; field_simp; linear_combination hdet
      · push Not at h00
        have h01 : A 0 1 ≠ 0 := by
          intro h01; apply hrow0; ext j; fin_cases j <;> assumption
        have h10 : A 1 0 = 0 := by
          rw [h00, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
          exact hdet.resolve_left h01
        refine ⟨1, A 1 1 / A 0 1, fun j ↦ by simp, fun j ↦ ?_⟩
        fin_cases j
        · simp [h00, h10]
        · field_simp; rfl
    have hR_in : rankOneMat (fun j ↦ A 0 j) ∈
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {A} := by
      rw [Submodule.mem_span_singleton]
      refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rankOneMat, Matrix.mul_apply]
    exact le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr hA_in)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hR_in)
  · push Not at hrow0
    have hrow1 : (fun j ↦ A 1 j) ≠ 0 := by
      intro h1; apply hA; ext i j
      fin_cases i
      · exact congrFun hrow0 j
      · exact congrFun h1 j
    refine ⟨fun j ↦ A 1 j, hrow1, ?_⟩
    have hA_in : A ∈ Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p))
        {rankOneMat (fun j ↦ A 1 j)} := by
      rw [mem_span_rankOneMat_iff]
      refine ⟨0, 1, fun j ↦ by simpa using congrFun hrow0 j, fun j ↦ by simp⟩
    have hR_in : rankOneMat (fun j ↦ A 1 j) ∈
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {A} := by
      rw [Submodule.mem_span_singleton]
      refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rankOneMat, Matrix.mul_apply]
    exact le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr hA_in)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hR_in)

/-- Canonical bijection `Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ NontrivialLeftIdeal p`
induced by the splitting isomorphism `quatToMat2 hp2 huv`. -/
noncomputable def proj1EquivNontrivialLeftIdeal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) :
    Projectivization (ZMod p) (Fin 2 → ZMod p) ≃ NontrivialLeftIdeal p := by
  let toFun : Projectivization (ZMod p) (Fin 2 → ZMod p) → NontrivialLeftIdeal p := fun c ↦
    ⟨Projectivization.lift
      (fun w : {w : Fin 2 → ZMod p // w ≠ 0} ↦
        Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w.1)})
      (fun a b r hr ↦ by
        ext x
        rw [mem_span_quat_iff_mem_span_mat hp2 huv, mem_span_quat_iff_mem_span_mat hp2 huv]
        simp only [RingEquiv.apply_symm_apply]
        rw [span_rankOneMat_eq_of_smul a b r hr.symm]) c, by
      induction c using Projectivization.ind with
      | h w hw =>
        simp only [Projectivization.lift_mk]
        exact proj1_to_leftIdeal_nontrivial hp2 huv hw⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro c₁ c₂ h
    induction c₁ using Projectivization.ind with
    | h w₁ hw₁ =>
      induction c₂ using Projectivization.ind with
      | h w₂ hw₂ =>
        have hspan : Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w₁)} =
            Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w₂)} := by
          simpa [toFun] using congrArg Subtype.val h
        have hmem : (quatToMat2 hp2 huv).symm (rankOneMat w₁) ∈
            Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w₂)} := by
          rw [← hspan]; exact Submodule.mem_span_singleton_self _
        rw [mem_span_quat_iff_mem_span_mat hp2 huv, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply, mem_span_rankOneMat_iff] at hmem
        obtain ⟨c₀, _, h0, _⟩ := hmem
        have hc₀ : c₀ ≠ 0 := by
          intro hzero
          apply hw₁
          ext j
          have := h0 j
          simpa [rankOneMat, hzero] using this
        refine Quotient.sound ⟨Units.mk0 c₀ hc₀, ?_⟩
        ext j
        simpa [rankOneMat] using (h0 j).symm
  · intro I
    obtain ⟨t, _, ht_ne, _, ht_norm, hI_eq⟩ := exists_pure_generator hp2 I
    set A := quatToMat2 hp2 huv t
    have hA_ne : A ≠ 0 := fun h0 ↦ ht_ne ((quatToMat2 hp2 huv).injective (by simpa [A] using h0))
    have hA_det : A.det = 0 := by rw [det_quatToMat2, ht_norm]
    obtain ⟨w, hw, hspan⟩ := exists_rankOneMat_of_det_zero hA_ne hA_det
    refine ⟨Projectivization.mk (ZMod p) w hw, NontrivialLeftIdeal.ext ?_⟩
    change Submodule.span ℍ[ZMod p] {(quatToMat2 hp2 huv).symm (rankOneMat w)} =
      (I : Submodule ℍ[ZMod p] ℍ[ZMod p])
    rw [hI_eq]
    ext x
    rw [mem_span_quat_iff_mem_span_mat hp2 huv, mem_span_quat_iff_mem_span_mat hp2 huv,
      RingEquiv.apply_symm_apply, hspan]

/-- Canonical bijection `HurwitzPrimeClass p ≃ Projectivization (ZMod p) (Fin 2 → ZMod p)` for an
odd prime `p`. -/
noncomputable def hurwitzPrimeClassEquivProj1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) :
    HurwitzPrimeClass p ≃ Projectivization (ZMod p) (Fin 2 → ZMod p) :=
  (hurwitzPrimeClassEquivLeftIdeal hp2).trans (proj1EquivNontrivialLeftIdeal hp2 huv).symm

/-- Equivariance intertwining `metacommutationPerm` on `HurwitzPrimeClass p` with `proj2Perm` of
`(quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ` on `ℙ¹(ZMod p)`. -/
theorem hurwitzPrimeClassEquivProj1_metacommutationPerm {p q : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q) {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hdet : (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ.det ≠ 0)
    (c : HurwitzPrimeClass p) :
    hurwitzPrimeClassEquivProj1 hp2 huv (metacommutationPerm Fact.out hq hpq ξ hξ c) =
      proj2Perm (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ hdet
        (hurwitzPrimeClassEquivProj1 hp2 huv c) := by
  refine Quotient.inductionOn c fun π ↦ ?_
  have hp : p.Prime := Fact.out
  obtain ⟨ξ', π', hξ'_norm, hfact, _⟩ := exists_metacommutation_factorization hp hq hpq π hξ
  have hmeta : metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ :=
    (metacommutationPerm_mk_eq_mk_iff' hp hq hpq ξ hξ π π').mpr ⟨ξ', hfact⟩
  rw [hmeta]
  set e := hurwitzPrimeClassEquivProj1 hp2 huv
  set ψ := quatToMat2 hp2 huv
  set M := ψ (modPRingHom p hp2 ξ)
  set M' := ψ (modPRingHom p hp2 ξ')
  rcases hpt : e ⟦π⟧ with c₀
  induction c₀ using Projectivization.ind with
  | h w hw =>
    have hI : ((hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π⟧ : NontrivialLeftIdeal p) :
        Submodule ℍ[ZMod p] ℍ[ZMod p]) =
        Submodule.span ℍ[ZMod p] {ψ.symm (rankOneMat w)} := by
      have h1 : hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π⟧ =
          proj1EquivNontrivialLeftIdeal hp2 huv (Projectivization.mk (ZMod p) w hw) := by
        rw [← hpt]; exact (Equiv.apply_symm_apply _ _).symm
      exact congrArg Subtype.val h1
    rw [coe_hurwitzPrimeClassEquivLeftIdeal_mk] at hI
    have hspan_pi : Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p))
          {ψ (modPRingHom p hp2 π)} =
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat w} := by
      ext A
      have hx := SetLike.ext_iff.mp hI (ψ.symm A)
      rw [mem_span_quat_iff_mem_span_mat hp2 huv, mem_span_quat_iff_mem_span_mat hp2 huv,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hx
      exact hx
    have hq0 : (q : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
      exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp.ne_one)
    have hM'_det : IsUnit M'.det := by
      rw [det_quatToMat2, normSq_modPRingHom, hξ'_norm, Int.cast_natCast]
      exact isUnit_iff_ne_zero.mpr hq0
    have hM_det : IsUnit M.det := by
      rw [det_quatToMat2, normSq_modPRingHom, hξ, Int.cast_natCast]
      exact isUnit_iff_ne_zero.mpr hq0
    have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
    have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
    have hM'_inv_mul : M'⁻¹ * M' = 1 := Matrix.nonsing_inv_mul M' hM'_det
    have hfact_mat : ψ (modPRingHom p hp2 π) * M = M' * ψ (modPRingHom p hp2 π') := by
      have h1 := congrArg (fun x ↦ ψ (modPRingHom p hp2 x)) hfact
      simpa only [map_mul] using h1
    have hspan_pi' : Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p))
          {ψ (modPRingHom p hp2 π')} =
        Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod p)) {rankOneMat (Mᵀ *ᵥ w)} := by
      rw [← rankOneMat_mul]
      ext A
      simp only [Submodule.mem_span_singleton, smul_eq_mul]
      have h1 : (∃ B, B * ψ (modPRingHom p hp2 π') = A) ↔
          ∃ B, B * (ψ (modPRingHom p hp2 π) * M) = A := by
        rw [hfact_mat]
        constructor
        · rintro ⟨B, rfl⟩
          exact ⟨B * M'⁻¹, by rw [mul_assoc, ← mul_assoc M'⁻¹, hM'_inv_mul, one_mul]⟩
        · rintro ⟨B, rfl⟩
          exact ⟨B * M', by rw [mul_assoc]⟩
      have h2 : (∃ B, B * (ψ (modPRingHom p hp2 π) * M) = A) ↔
          ∃ B, B * ψ (modPRingHom p hp2 π) = A * M⁻¹ := by
        constructor
        · rintro ⟨B, rfl⟩
          exact ⟨B, by rw [mul_assoc B, mul_assoc (ψ _), hM_mul_inv, mul_one]⟩
        · rintro ⟨B, hB⟩
          exact ⟨B, by rw [← mul_assoc, hB, mul_assoc, hM_inv_mul, mul_one]⟩
      have h3 : (∃ B, B * ψ (modPRingHom p hp2 π) = A * M⁻¹) ↔
          ∃ B, B * rankOneMat w = A * M⁻¹ := by
        have hx := SetLike.ext_iff.mp hspan_pi (A * M⁻¹)
        simpa only [Submodule.mem_span_singleton, smul_eq_mul] using hx
      have h4 : (∃ B, B * rankOneMat w = A * M⁻¹) ↔
          ∃ B, B * (rankOneMat w * M) = A := by
        constructor
        · rintro ⟨B, hB⟩
          exact ⟨B, by rw [← mul_assoc, hB, mul_assoc, hM_inv_mul, mul_one]⟩
        · rintro ⟨B, rfl⟩
          exact ⟨B, by rw [mul_assoc B, mul_assoc (rankOneMat w), hM_mul_inv, mul_one]⟩
      exact h1.trans (h2.trans (h3.trans h4))
    have hI' : ((hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π'⟧ : NontrivialLeftIdeal p) :
        Submodule ℍ[ZMod p] ℍ[ZMod p]) =
        Submodule.span ℍ[ZMod p] {ψ.symm (rankOneMat (Mᵀ *ᵥ w))} := by
      rw [coe_hurwitzPrimeClassEquivLeftIdeal_mk]
      ext x
      rw [mem_span_quat_iff_mem_span_mat hp2 huv, mem_span_quat_iff_mem_span_mat hp2 huv,
        RingEquiv.apply_symm_apply, hspan_pi']
    rw [proj2Perm_mk]
    apply (proj1EquivNontrivialLeftIdeal hp2 huv).injective
    apply NontrivialLeftIdeal.ext
    change ((proj1EquivNontrivialLeftIdeal hp2 huv
        ((proj1EquivNontrivialLeftIdeal hp2 huv).symm
          (hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π'⟧)) : NontrivialLeftIdeal p) :
        Submodule ℍ[ZMod p] ℍ[ZMod p]) = _
    rw [Equiv.apply_symm_apply, hI']
    rfl

end Papers.arxiv_2504_08709
