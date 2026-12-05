module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Trace

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Li–Wan Subset-Sum Counting Formulas over Finite Fields

This module formalizes Lemma 2.3 from Section 2 of Zhonghao Liang and
Qunying Liao, *"Two classes of NMDS codes from Roth-Lempel codes"* (`arXiv:2506.19346v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19346.subsetSumCount`: number `#N(k, b, D)` of `k`-element subsets of
  `D` summing to `b`.
* `Papers.arxiv_2506_19346.liWanWeight`: Li–Wan indicator weight `v(b)` equal to `q - 1` if
  `b = 0` and `-1` if `b ≠ 0`.
* `Papers.arxiv_2506_19346.subsetSumCount_field_eq`,
  `Papers.arxiv_2506_19346.subsetSumCount_units_eq`: Li–Wan explicit closed-form formulas for
  `#N(k, b, 𝔽_q)` and `#N(k, b, 𝔽_q^*)`.
-/

public section

namespace Papers.arxiv_2506_19346

open scoped Polynomial

/-- The number of `k`-element subsets of `D` whose elements sum to `b`. -/
def subsetSumCount {F : Type*} [AddCommMonoid F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter fun S ↦ ∑ x ∈ S, x = b).card

theorem subsetSumCount_def {F : Type*} [AddCommMonoid F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (b : F) :
    subsetSumCount D k b = ((D.powersetCard k).filter fun S ↦ ∑ x ∈ S, x = b).card := by
  unfold subsetSumCount
  rfl

/-- The Li–Wan weight `v(b)`: `q - 1` if `b = 0`, and `-1` if `b ≠ 0`. -/
def liWanWeight {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) : ℤ :=
  if b = 0 then (Fintype.card F : ℤ) - 1 else -1

theorem liWanWeight_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) :
    liWanWeight b = if b = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  unfold liWanWeight
  rfl

@[simp]
theorem liWanWeight_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    liWanWeight (0 : F) = (Fintype.card F : ℤ) - 1 := by
  simp [liWanWeight_def]

@[simp]
theorem liWanWeight_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : F} (hb : b ≠ 0) :
    liWanWeight b = -1 := by
  simp [liWanWeight_def, hb]

private lemma coeff_prod_one_add_C_mul_X {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (k : ℕ) :
    (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ x ∈ t, f x := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have hemp : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [hemp, Finset.sum_empty]
      simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases k with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · have h1 : ((1 + Polynomial.C (f a) * Polynomial.X) *
            ∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff (k + 1) =
            (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff (k + 1) +
              f a * (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff k := by
          rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [h1, ih (k + 1), ih k, Finset.sum_image]
        · congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.prod_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp ht).1 h))]
        · intro t₁ ht₁ t₂ ht₂ h
          have hat₁ : a ∉ t₁ := fun h' ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h')
          have hat₂ : a ∉ t₂ := fun h' ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h')
          have he := congrArg (fun u : Finset ι ↦ u.erase a) h
          simpa [Finset.erase_insert hat₁, Finset.erase_insert hat₂] using he
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

private lemma prod_X_sub_C_pow_eq_X_pow_sub_one {K : Type*} [Field K] {p : ℕ}
    (hp : 0 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ j)) = Polynomial.X ^ p - 1 := by
  let P : K[X] := ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ j))
  have hdvd : P ∣ Polynomial.X ^ p - 1 := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr fun h ↦ hij ?_).isUnit)
      exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    · intro j _
      rw [Polynomial.dvd_iff_isRoot]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm j p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hdeg : (Polynomial.X ^ p - (1 : K[X])).natDegree ≤ P.natDegree := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range,
      show (Polynomial.X ^ p - (1 : K[X])) = Polynomial.X ^ p - Polynomial.C (1 : K) by simp,
      Polynomial.natDegree_X_pow_sub_C]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_prod_X_sub_C _ _)
    (Polynomial.monic_X_pow_sub_one hp.ne') hdvd hdeg).symm

private lemma coeff_prod_X_sub_C_card_sub {K : Type*} [CommRing K] [Nontrivial K] (s : Finset ℕ)
    (f : ℕ → K) {m : ℕ} (hm : m ≤ s.card) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - m) =
      (-1 : K) ^ m * ∑ t ∈ s.powersetCard m, ∏ j ∈ t, f j := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := by simp only [Finset.card_empty, Nat.le_zero] at hm; exact hm
    subst hm0
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    cases m with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, Finset.powersetCard_zero,
        Finset.sum_singleton, Finset.prod_empty, mul_one]
      have hmon : (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).Monic :=
        Polynomial.monic_prod_X_sub_C _ _
      have hdeg : (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).natDegree = s.card :=
        Polynomial.natDegree_finsetProd_X_sub_C_eq_card _ _
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        ← hdeg, hmon.coeff_natDegree, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ (by omega : s.card < s.card + 1)),
        mul_zero, sub_zero]
    | succ m =>
      rw [Nat.succ_sub_succ, Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · have hstep : ((Polynomial.X - Polynomial.C (f a)) *
            ∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - m) =
            (if s.card - m = 0 then 0
             else (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - m - 1)) -
            f a * (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).coeff (s.card - m) := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          congr 1
          cases hsm : s.card - m with
          | zero => simp
          | succ d => simp [Polynomial.coeff_X_mul]
        rw [hstep, Finset.sum_image]
        · by_cases hms : m + 1 = s.card + 1
          · have hms' : m = s.card := by omega
            subst hms'
            simp only [Nat.sub_self, ↓reduceIte, zero_sub]
            have hih0 := ih (le_refl s.card)
            rw [Nat.sub_self] at hih0
            have hemp : s.powersetCard (s.card + 1) = ∅ :=
              Finset.powersetCard_eq_empty.mpr (by omega)
            rw [hih0, hemp, Finset.sum_empty, zero_add]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.prod_insert (fun h' ↦ ha ((Finset.mem_powersetCard.mp ht).1 h')),
              pow_succ]
            ring
          · have hm_lt : m < s.card := by rw [Finset.card_insert_of_notMem ha] at hm; omega
            have hne0 : s.card - m ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, show s.card - m - 1 = s.card - (m + 1) by omega]
            rw [ih (by omega), ih (by omega), pow_succ', mul_add,
              mul_assoc, Finset.mul_sum, sub_eq_add_neg]
            have hneg_prod :
                -(f a * ((-1 : K) ^ m * ∑ t ∈ s.powersetCard m, ∏ j ∈ t, f j)) =
                (-1 : K) * (-1 : K) ^ m * ∑ t ∈ s.powersetCard m, ∏ j ∈ insert a t, f j := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.prod_insert (fun h' ↦ ha ((Finset.mem_powersetCard.mp ht).1 h'))]
              ring
            have hpos_prod :
                (-1 : K) * ∑ i ∈ s.powersetCard (m + 1), (-1 : K) ^ m * ∏ j ∈ i, f j =
                (-1 : K) * (-1 : K) ^ m * ∑ i ∈ s.powersetCard (m + 1), ∏ j ∈ i, f j := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hpos_prod, hneg_prod, ← mul_add]
        · intro t₁ ht₁ t₂ ht₂ h
          have hat₁ : a ∉ t₁ := fun h' ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h')
          have hat₂ : a ∉ t₂ := fun h' ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h')
          have he := congrArg (fun u : Finset ℕ ↦ u.erase a) h
          simpa [Finset.erase_insert hat₁, Finset.erase_insert hat₂] using he
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

private lemma coeff_prod_one_add_root_mul_X {K : Type*} [Field K] {p : ℕ}
    (hp : 0 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    (∏ j ∈ Finset.range p, (1 + Polynomial.C (ζ ^ j) * Polynomial.X)).coeff k =
      if k = 0 then 1 else if k = p then (-1 : K) ^ (p - 1) else 0 := by
  rw [coeff_prod_one_add_C_mul_X]
  by_cases hgt : p < k
  · rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty,
      ite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_right (fun h ↦ absurd h (by omega))]
  have hle : k ≤ p := by omega
  have hcoeff := coeff_prod_X_sub_C_card_sub (Finset.range p) (fun j ↦ ζ ^ j) (by simpa using hle)
  rw [Finset.card_range, prod_X_sub_C_pow_eq_X_pow_sub_one hp hζ] at hcoeff
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, pow_zero, one_mul, ↓reduceIte] at hcoeff ⊢
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_one, ite_eq_right (fun h ↦ absurd h hp.ne'), sub_zero] at hcoeff
    exact hcoeff.symm
  · by_cases hkp : k = p
    · subst hkp
      simp only [Nat.sub_self, hk0, ↓reduceIte] at hcoeff ⊢
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ absurd h.symm hp.ne'),
        AddMonoidAlgebra.coeff_one_zero, zero_sub] at hcoeff
      have hodd : Odd (k + (k - 1)) := ⟨k - 1, by omega⟩
      have hsign : (-1 : K) ^ k * (-1 : K) ^ (k - 1) = -1 := by
        rw [← pow_add]
        exact hodd.neg_one_pow
      have hmul := congrArg (fun z : K ↦ (-1 : K) ^ (k - 1) * z) hcoeff
      have hmul2 : (-1 : K) ^ (k - 1) * -1 =
          ((-1 : K) ^ (k - 1) * (-1 : K) ^ k) *
            ∑ t ∈ Finset.powersetCard k (Finset.range k), ∏ j ∈ t, ζ ^ j := by
        rw [mul_assoc]
        exact hmul
      rw [mul_comm ((-1 : K) ^ (k - 1)) ((-1 : K) ^ k), hsign, neg_one_mul] at hmul2
      have hneg := congrArg Neg.neg hmul2
      simp only [neg_neg] at hneg
      simpa [mul_neg_one] using hneg.symm
    · simp only [hk0, hkp, ↓reduceIte] at hcoeff ⊢
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by omega),
        Polynomial.coeff_one, ite_eq_right (by omega), sub_zero] at hcoeff
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left
        (pow_ne_zero k (by norm_num : (-1 : K) ≠ 0))

private lemma trace_fiber_card_aux {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) F]
    (a : F) (ha : a ≠ 0) (c : ZMod p) :
    (Finset.univ.filter fun x : F ↦ Algebra.trace (ZMod p) F (a * x) = c).card =
      Fintype.card F / p := by
  classical
  let τ : F →ₗ[ZMod p] ZMod p :=
    (Algebra.trace (ZMod p) F).comp (LinearMap.mulLeft (ZMod p) a)
  have hsurj : Function.Surjective τ := by
    refine (Algebra.trace_surjective (ZMod p) F).comp ?_
    intro y
    exact ⟨a⁻¹ * y, by simp [LinearMap.mulLeft_apply, ← mul_assoc, mul_inv_cancel₀ ha]⟩
  have hfiber : ∀ d : ZMod p,
      (Finset.univ.filter fun x : F ↦ τ x = d).card =
        (Finset.univ.filter fun x : F ↦ τ x = 0).card := by
    intro d
    obtain ⟨x₀, rfl⟩ := hsurj d
    refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, sub_eq_zero] at hx ⊢
      exact hx
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨y + x₀, by rw [map_add, hy, zero_add], add_sub_cancel_right y x₀⟩
  have hsum : ∑ d : ZMod p, (Finset.univ.filter fun x : F ↦ τ x = d).card = Fintype.card F := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  simp_rw [hfiber] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  have hc : (Finset.univ.filter fun x : F ↦ Algebra.trace (ZMod p) F (a * x) = c).card =
      (Finset.univ.filter fun x : F ↦ τ x = 0).card := by
    have hτc : ∀ x : F, τ x = Algebra.trace (ZMod p) F (a * x) := fun _ ↦ rfl
    simp_rw [← hτc]
    exact hfiber c
  rw [hc, ← hsum, Nat.mul_div_cancel_left _ hp.out.pos]

private lemma ringChar_dvd_card_aux {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] : p ∣ Fintype.card F := by
  classical
  have hsum : ∑ c : ZMod p,
      (Finset.univ.filter fun x : F ↦ Algebra.trace (ZMod p) F (1 * x) = c).card =
      Fintype.card F := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hfib := trace_fiber_card_aux p (1 : F) one_ne_zero
  simp_rw [hfib] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact ⟨Fintype.card F / p, hsum.symm⟩

lemma ringChar_dvd_card {F : Type*} [Field F] [Fintype F] :
    ringChar F ∣ Fintype.card F := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hchar : CharP F (ringChar F) := ringChar.charP F
  exact @ringChar_dvd_card_aux F _ _ (ringChar F) hp (ZMod.algebra F (ringChar F))

private lemma subsetSumCount_field_eq_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [hp_fact : Fact p.Prime] [Algebra (ZMod p) F]
    {k : ℕ} (hk : k ≤ Fintype.card F) (b : F) :
    (Fintype.card F : ℤ) * (subsetSumCount (Finset.univ : Finset F) k b : ℤ) =
      if ¬ (p ∣ k) then
        ((Fintype.card F).choose k : ℤ)
      else
        ((Fintype.card F).choose k : ℤ) +
          (-1 : ℤ) ^ (k + k / p) * liWanWeight b *
            ((Fintype.card F / p).choose (k / p) : ℤ) := by
  let q := Fintype.card F
  have hp : p.Prime := hp_fact.out
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let χ : ZMod p → ℂ := fun c ↦ ζ ^ c.val
  have hχ_add : ∀ c d : ZMod p, χ (c + d) = χ c * χ d := by
    intro c d
    dsimp [χ]
    rw [ZMod.val_add, ← pow_add, ← Nat.div_add_mod (c.val + d.val) p, pow_add, pow_mul,
      hζ.pow_eq_one, one_pow, one_mul]
    congr 1
    exact Nat.mul_add_mod_self_left p ((c.val + d.val) / p) ((c.val + d.val) % p) |>.trans
      (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos))
  have hχ_zero : χ 0 = 1 := by simp [χ]
  have hχ_sum : ∑ c : ZMod p, χ c = 0 := by
    have hbij : ∑ c : ZMod p, χ c = ∑ j ∈ Finset.range p, ζ ^ j := by
      refine Finset.sum_bij (fun c _ ↦ c.val) ?_ ?_ ?_ ?_
      · intro c _
        exact Finset.mem_range.mpr (ZMod.val_lt c)
      · intro c₁ _ c₂ _ h
        exact ZMod.val_injective p h
      · intro j hj
        refine ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
      · intro c _
        rfl
    rw [hbij]
    exact hζ.geom_sum_eq_zero hp.one_lt
  let ψ : F → F → ℂ := fun a x ↦ χ (Algebra.trace (ZMod p) F (a * x))
  have hψ_add : ∀ a x y : F, ψ a (x + y) = ψ a x * ψ a y := by
    intro a x y
    dsimp [ψ]
    rw [mul_add, map_add, hχ_add]
  have hψ_zero : ∀ a : F, ψ a 0 = 1 := fun a ↦ by
    dsimp [ψ]
    rw [mul_zero, map_zero, hχ_zero]
  have hψ_sum : ∀ u : F, ∑ a : F, ψ a u = if u = 0 then (q : ℂ) else 0 := by
    intro u
    split_ifs with hu
    · subst hu
      simp [hψ_zero, q]
    · have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun a : F ↦ Algebra.trace (ZMod p) F (u * a))
        (f := fun a : F ↦ χ (Algebra.trace (ZMod p) F (u * a))) (fun _ _ ↦ Finset.mem_univ _)
      have hfib : ∀ c : ZMod p,
          (∑ a ∈ Finset.univ.filter (fun a : F ↦ Algebra.trace (ZMod p) F (u * a) = c),
            χ (Algebra.trace (ZMod p) F (u * a))) = (q / p : ℕ) * χ c := by
        intro c
        rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
          Finset.sum_const, trace_fiber_card_aux p u hu c, nsmul_eq_mul]
      have hswap_mul : (∑ a : F, ψ a u) =
          ∑ a : F, χ (Algebra.trace (ZMod p) F (u * a)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [ψ]
        rw [mul_comm]
      rw [hswap_mul, ← hfib_sum]
      simp_rw [hfib, ← Finset.mul_sum, hχ_sum, mul_zero]
  have hprod_ψ : ∀ (a : F) (S : Finset F), ∏ x ∈ S, ψ a x = ψ a (∑ x ∈ S, x) := by
    intro a S
    induction S using Finset.induction_on with
    | empty => simp [hψ_zero]
    | @insert x S hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, hψ_add, ih]
  have horth : ∀ S : Finset F,
      ∑ a : F, (∏ x ∈ S, ψ a x) * ψ a (-b) = if ∑ x ∈ S, x = b then (q : ℂ) else 0 := by
    intro S
    simp_rw [hprod_ψ, ← hψ_add, ← sub_eq_add_neg, hψ_sum, sub_eq_zero]
  have hchar_count : (q : ℂ) * (subsetSumCount (Finset.univ : Finset F) k b : ℂ) =
      ∑ a : F, ψ a (-b) * ∑ S ∈ (Finset.univ : Finset F).powersetCard k, ∏ x ∈ S, ψ a x := by
    have h1 : ∑ S ∈ (Finset.univ : Finset F).powersetCard k,
        ∑ a : F, (∏ x ∈ S, ψ a x) * ψ a (-b) =
        (q : ℂ) * (subsetSumCount (Finset.univ : Finset F) k b : ℂ) := by
      simp_rw [horth]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, subsetSumCount]
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  have hpoly_zero : ∑ S ∈ (Finset.univ : Finset F).powersetCard k, ∏ x ∈ S, ψ 0 x =
      (q.choose k : ℂ) := by
    have hψ0 : ∀ x : F, ψ 0 x = 1 := fun x ↦ by
      dsimp [ψ]
      rw [zero_mul, map_zero, hχ_zero]
    simp [hψ0, q]
  have hp_dvd_q : p ∣ q := ringChar_dvd_card_aux p
  have hpoly_nonzero : ∀ a : F, a ≠ 0 →
      ∑ S ∈ (Finset.univ : Finset F).powersetCard k, ∏ x ∈ S, ψ a x =
        if p ∣ k then
          (-1 : ℂ) ^ (k + k / p) * ((q / p).choose (k / p) : ℂ)
        else 0 := by
    intro a ha
    rw [← coeff_prod_one_add_C_mul_X]
    have hprod_fib : ∏ x : F, (1 + Polynomial.C (ψ a x) * Polynomial.X) =
        (∏ j ∈ Finset.range p, (1 + Polynomial.C (ζ ^ j) * Polynomial.X)) ^ (q / p) := by
      have hfw := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun x : F ↦ Algebra.trace (ZMod p) F (a * x))
        (f := fun x : F ↦ 1 + Polynomial.C (ψ a x) * Polynomial.X) (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfw]
      have hfib : ∀ c : ZMod p,
          (∏ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod p) F (a * x) = c),
            (1 + Polynomial.C (ψ a x) * Polynomial.X)) =
            (1 + Polynomial.C (χ c) * Polynomial.X) ^ (q / p) := by
        intro c
        have hcongr : (∏ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod p) F (a * x) = c),
            (1 + Polynomial.C (ψ a x) * Polynomial.X)) =
            ∏ _x ∈ Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod p) F (a * x) = c),
              (1 + Polynomial.C (χ c) * Polynomial.X) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          dsimp [ψ]
          rw [(Finset.mem_filter.mp hx).2]
        rw [hcongr, Finset.prod_const, trace_fiber_card_aux p a ha c]
      simp_rw [hfib, ← Finset.prod_pow]
      have hbij_prod : ∏ c : ZMod p, (1 + Polynomial.C (χ c) * Polynomial.X) =
          ∏ j ∈ Finset.range p, (1 + Polynomial.C (ζ ^ j) * Polynomial.X) := by
        refine Finset.prod_bij (fun (c : ZMod p) _ ↦ c.val) ?_ ?_ ?_ ?_
        · intro c _
          exact Finset.mem_range.mpr (ZMod.val_lt c)
        · intro c₁ _ c₂ _ h
          exact ZMod.val_injective p h
        · intro j hj
          refine ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
        · intro c _
          rfl
      have hres := congrArg (· ^ (q / p)) hbij_prod
      simpa only [Finset.prod_pow] using hres
    have hQ : ∏ j ∈ Finset.range p, (1 + Polynomial.C (ζ ^ j) * Polynomial.X) =
        1 + Polynomial.C ((-1 : ℂ) ^ (p - 1)) * Polynomial.X ^ p := by
      ext m
      rw [coeff_prod_one_add_root_mul_X hp.pos hζ m, Polynomial.coeff_add,
        Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm0 : m = 0
      · simp [hm0, hp.ne_zero.symm]
      · by_cases hmp : m = p
        · simp [hmp, hp.ne_zero]
        · simp [hm0, hmp]
    rw [hprod_fib, hQ, add_comm (1 : ℂ[X]), add_pow]
    simp only [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, Polynomial.finsetSum_coeff]
    have hcoeff_term : ∀ i : ℕ,
        (Polynomial.C ((-1 : ℂ) ^ ((p - 1) * i)) * Polynomial.X ^ (p * i) *
          ((q / p).choose i : ℂ[X])).coeff k =
          if p * i = k then ((-1 : ℂ) ^ ((p - 1) * i)) * ((q / p).choose i : ℂ) else 0 := by
      intro i
      rw [mul_assoc, mul_comm (Polynomial.X ^ (p * i)), ← mul_assoc, ← map_natCast Polynomial.C,
        ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases heq1 : k = p * i
      · simp only [heq1, ↓reduceIte, mul_one]
      · have heq2 : p * i ≠ k := fun h ↦ heq1 h.symm
        simp only [heq1, heq2, ↓reduceIte, mul_zero]
    simp_rw [hcoeff_term]
    by_cases hpk : p ∣ k
    · simp only [hpk, ↓reduceIte]
      rcases hpk with ⟨m, rfl⟩
      have hm_le : m ≤ q / p := by
        rcases hp_dvd_q with ⟨Q, hQ_eq⟩
        have h2 : m ≤ Q :=
          Nat.le_of_mul_le_mul_left (by simpa [q, hQ_eq] using hk : p * m ≤ p * Q) hp.pos
        simpa [q, hQ_eq, Nat.mul_div_cancel_left _ hp.pos] using h2
      have hcond : ∀ i, (p * i = p * m) ↔ i = m := fun i ↦ Nat.mul_right_inj hp.ne_zero
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' (Finset.range (q / p + 1)) m
        (fun i ↦ (-1 : ℂ) ^ ((p - 1) * i) * ((q / p).choose i : ℂ))]
      simp only [Finset.mem_range_succ_iff.mpr hm_le, ↓reduceIte, Nat.mul_div_cancel_left _ hp.pos]
      congr 1
      have hpar : (p - 1) * m + (p * m + m) = 2 * (p * m) := by
        rcases p with _ | p'
        · exact absurd rfl hp.ne_zero
        · simp only [Nat.add_sub_cancel]
          ring
      have h1 : (-1 : ℂ) ^ ((p - 1) * m + (p * m + m)) = 1 := by rw [hpar, pow_mul]; norm_num
      calc (-1 : ℂ) ^ ((p - 1) * m)
          = (-1 : ℂ) ^ ((p - 1) * m) *
              ((-1 : ℂ) ^ (p * m + m) * (-1 : ℂ) ^ (p * m + m)) := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
        _ = ((-1 : ℂ) ^ ((p - 1) * m + (p * m + m))) * (-1 : ℂ) ^ (p * m + m) := by
          rw [pow_add]; ring
        _ = (-1 : ℂ) ^ (p * m + m) := by rw [h1, one_mul]
    · rw [ite_eq_right (fun h ↦ absurd h hpk)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : p * i ≠ k := fun h ↦ hpk ⟨i, h.symm⟩
      exact ite_eq_right (fun h ↦ absurd h hne)
  have hsum_nz : ∑ a ∈ Finset.univ.filter (· ≠ (0 : F)), ψ a (-b) = (liWanWeight b : ℂ) := by
    have hsplit : ∑ a : F, ψ a (-b) =
        ψ 0 (-b) + ∑ a ∈ Finset.univ.filter (· ≠ (0 : F)), ψ a (-b) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp
    have h0b : ψ 0 (-b) = 1 := by
      dsimp [ψ]
      rw [zero_mul, map_zero, hχ_zero]
    simp_rw [hψ_sum, neg_eq_zero, h0b] at hsplit
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte] at hsplit
      rw [liWanWeight_zero]
      push_cast
      linear_combination -hsplit
    · rw [ite_eq_right (fun h ↦ absurd h hb)] at hsplit
      rw [liWanWeight_of_ne_zero hb]
      push_cast
      linear_combination -hsplit
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))] at hchar_count
  have hrest : ∑ a ∈ Finset.univ.erase (0 : F),
      ψ a (-b) * ∑ S ∈ (Finset.univ : Finset F).powersetCard k, ∏ x ∈ S, ψ a x =
      (∑ a ∈ Finset.univ.filter (· ≠ (0 : F)), ψ a (-b)) *
        (if p ∣ k then (-1 : ℂ) ^ (k + k / p) * ((q / p).choose (k / p) : ℂ) else 0) := by
    have herase : Finset.univ.erase (0 : F) = Finset.univ.filter (· ≠ (0 : F)) := by ext a; simp
    rw [herase, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hpoly_nonzero a (Finset.mem_filter.mp ha).2]
  have h0_term : ψ 0 (-b) *
      ∑ S ∈ (Finset.univ : Finset F).powersetCard k, ∏ x ∈ S, ψ 0 x = (q.choose k : ℂ) := by
    rw [hpoly_zero]
    dsimp [ψ]
    rw [zero_mul, map_zero, hχ_zero, one_mul]
  rw [h0_term, hrest, hsum_nz] at hchar_count
  apply Int.cast_injective (α := ℂ)
  push_cast
  dsimp [q] at hchar_count
  by_cases hpk : p ∣ k
  · simp only [hpk, ↓reduceIte, not_true_eq_false] at hchar_count ⊢
    linear_combination hchar_count
  · simp only [hpk, ↓reduceIte, not_false_eq_true, mul_zero, add_zero] at hchar_count ⊢
    exact hchar_count

/-- **Lemma 2.3 (`\label{subsetsum}`, second formula)**: Over a finite field `F` of size `q` and
characteristic `p`, for `k ≤ q`, `q · #N(k, b, F)` equals `binom(q, k)` when `p ∤ k`, and
`binom(q, k) + (-1)^(k + k/p) · v(b) · binom(q/p, k/p)` when `p ∣ k`. -/
theorem subsetSumCount_field_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : k ≤ Fintype.card F) (b : F) :
    (Fintype.card F : ℤ) * (subsetSumCount (Finset.univ : Finset F) k b : ℤ) =
      if ¬ (ringChar F ∣ k) then
        ((Fintype.card F).choose k : ℤ)
      else
        ((Fintype.card F).choose k : ℤ) +
          (-1 : ℤ) ^ (k + k / ringChar F) * liWanWeight b *
            ((Fintype.card F / ringChar F).choose (k / ringChar F) : ℤ) := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hchar : CharP F (ringChar F) := ringChar.charP F
  exact @subsetSumCount_field_eq_aux F _ _ _ (ringChar F) hp (ZMod.algebra F (ringChar F))
    k hk b

private lemma subsetSumCount_insert_of_notMem {F : Type*} [AddCommGroup F] [DecidableEq F]
    {a : F} {D : Finset F} (ha : a ∉ D) {k : ℕ} (hk : 1 ≤ k) (b : F) :
    subsetSumCount (insert a D) k b =
      subsetSumCount D k b + subsetSumCount D (k - 1) (b - a) := by
  rcases k with _ | m
  · omega
  rw [Nat.add_sub_cancel]
  dsimp [subsetSumCount]
  rw [Finset.powersetCard_succ_insert ha, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS_img, hS_sum⟩ := Finset.mem_filter.mp hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS_img
      have haT : a ∉ T := fun h ↦ ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.erase_insert haT]
      refine Finset.mem_filter.mpr ⟨hT, ?_⟩
      rw [Finset.sum_insert haT] at hS_sum
      exact eq_sub_of_add_eq' hS_sum
    · intro S₁ hS₁ S₂ hS₂ h_eq
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1
      have ha₁ : a ∉ T₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have ha₂ : a ∉ T₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      rw [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at h_eq
      rw [h_eq]
    · intro T hT
      obtain ⟨hT_pc, hT_sum⟩ := Finset.mem_filter.mp hT
      have haT : a ∉ T := fun h ↦ ha ((Finset.mem_powersetCard.mp hT_pc).1 h)
      refine ⟨insert a T, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hT_pc, ?_⟩, Finset.erase_insert haT⟩
      rw [Finset.sum_insert haT, hT_sum, add_sub_cancel]
  · rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1
    exact ha ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
      (Finset.mem_insert_self a T))

/-- **Lemma 2.3 (`\label{subsetsum}`, first formula)**: Over the multiplicative group `𝔽_q^*`,
for `k ≤ q - 1`,
`q · #N(k, b, 𝔽_q^*) = binom(q - 1, k) + (-1)^(k + ⌊k/p⌋) · v(b) · binom(q/p - 1, ⌊k/p⌋)`. -/
theorem subsetSumCount_units_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : k ≤ Fintype.card F - 1) (b : F) :
    (Fintype.card F : ℤ) *
        (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b : ℤ) =
      ((Fintype.card F - 1).choose k : ℤ) +
        (-1 : ℤ) ^ (k + k / ringChar F) * liWanWeight b *
          ((Fintype.card F / ringChar F - 1).choose (k / ringChar F) : ℤ) := by
  let D : Finset F := Finset.univ.filter (· ≠ (0 : F))
  let p := ringChar F
  let q := Fintype.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have hp_dvd : p ∣ q := ringChar_dvd_card
  have hq_pos : 0 < q := Fintype.card_pos
  have h0D : (0 : F) ∉ D := by simp [D]
  have huniv : insert (0 : F) D = Finset.univ := by
    ext x; simp only [D, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  induction k generalizing b with
  | zero =>
    have h0 : subsetSumCount D 0 b = if b = 0 then 1 else 0 := by
      dsimp [subsetSumCount]
      rw [Finset.powersetCard_zero, Finset.filter_singleton]
      by_cases hb : b = 0
      · subst hb
        simp
      · rw [ite_eq_right (fun h ↦ absurd h hb)]
        rw [ite_eq_right (fun h ↦ absurd h (fun h' ↦ hb (by simpa using h'.symm)))]
        simp
    have hq_div_pos : 1 ≤ q / p := Nat.div_pos (Nat.le_of_dvd hq_pos hp_dvd) hp.pos
    rw [h0]
    by_cases hb : b = 0
    · rw [hb, liWanWeight_zero]
      simp
    · rw [liWanWeight_of_ne_zero hb, ite_eq_right (fun h ↦ absurd h hb)]
      simp
  | succ k ih =>
    have hrec := subsetSumCount_insert_of_notMem h0D (Nat.succ_pos k) b
    rw [huniv, sub_zero] at hrec
    change subsetSumCount Finset.univ (k + 1) b =
      subsetSumCount D (k + 1) b + subsetSumCount D k b at hrec
    have hf := subsetSumCount_field_eq (by omega : k + 1 ≤ q) b
    change (q : ℤ) * (subsetSumCount (Finset.univ : Finset F) (k + 1) b : ℤ) =
      if ¬ (p ∣ k + 1) then (q.choose (k + 1) : ℤ) else (q.choose (k + 1) : ℤ) +
        (-1 : ℤ) ^ (k + 1 + (k + 1) / p) * liWanWeight b *
          ((q / p).choose ((k + 1) / p) : ℤ) at hf
    have hih := ih (by omega : k ≤ q - 1) b
    change (q : ℤ) * (subsetSumCount D k b : ℤ) =
      ((q - 1).choose k : ℤ) +
        (-1 : ℤ) ^ (k + k / p) * liWanWeight b *
          ((q / p - 1).choose (k / p) : ℤ) at hih
    have hq_rec : (q : ℤ) * (subsetSumCount D (k + 1) b : ℤ) =
        (q : ℤ) * (subsetSumCount (Finset.univ : Finset F) (k + 1) b : ℤ) -
        (q : ℤ) * (subsetSumCount D k b : ℤ) := by
      have hcast := congrArg (fun x : ℕ ↦ (x : ℤ)) hrec
      push_cast at hcast
      have hmul := congrArg (fun z : ℤ ↦ (q : ℤ) * z) hcast
      linarith
    rw [hq_rec, hf, hih]
    have hchoose_q : (q.choose (k + 1) : ℤ) - ((q - 1).choose k : ℤ) =
        ((q - 1).choose (k + 1) : ℤ) := by
      have hnat := Nat.choose_succ_succ (q - 1) k
      have hq1 : (q - 1).succ = q := by omega
      rw [hq1] at hnat
      have hint := congrArg (fun x : ℕ ↦ (x : ℤ)) hnat
      push_cast at hint
      linear_combination hint
    by_cases hpk : p ∣ k + 1
    · simp only [hpk, not_true_eq_false, ↓reduceIte]
      rcases hpk with ⟨m, hm⟩
      rcases m with _ | m'
      · simp at hm
      have hp_pos : 0 < p := hp.pos
      have hdiv1 : (k + 1) / p = m' + 1 := by rw [hm, Nat.mul_div_cancel_left _ hp_pos]
      have hdiv2 : k / p = m' := by
        have hk_eq : k = p * m' + (p - 1) := by
          have hm' : k + 1 = p * m' + p := by rw [hm]; ring
          omega
        rw [hk_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
      have hsign : (-1 : ℤ) ^ ((k + 1) + (k + 1) / p) = (-1 : ℤ) ^ (k + k / p) := by
        rw [hdiv1, hdiv2, show (k + 1) + (m' + 1) = (k + m') + 2 by omega, pow_add]; norm_num
      have hq_div_pos : 1 ≤ q / p := Nat.div_pos (Nat.le_of_dvd hq_pos hp_dvd) hp_pos
      have hchoose_Q : ((q / p).choose (m' + 1) : ℤ) - ((q / p - 1).choose m' : ℤ) =
          ((q / p - 1).choose (m' + 1) : ℤ) := by
        have hnat := Nat.choose_succ_succ (q / p - 1) m'
        have hqp1 : (q / p - 1).succ = q / p := Nat.succ_pred_eq_of_pos hq_div_pos
        rw [hqp1] at hnat
        have hint := congrArg (fun x : ℕ ↦ (x : ℤ)) hnat
        push_cast at hint
        linear_combination hint
      rw [hdiv1, hdiv2] at hsign ⊢
      rw [← hsign]
      calc (q.choose (k + 1) : ℤ) +
              (-1 : ℤ) ^ (k + 1 + (m' + 1)) * liWanWeight b * ((q / p).choose (m' + 1) : ℤ) -
            (((q - 1).choose k : ℤ) +
              (-1 : ℤ) ^ (k + 1 + (m' + 1)) * liWanWeight b * ((q / p - 1).choose m' : ℤ))
          = ((q.choose (k + 1) : ℤ) - ((q - 1).choose k : ℤ)) +
              (-1 : ℤ) ^ (k + 1 + (m' + 1)) * liWanWeight b *
                (((q / p).choose (m' + 1) : ℤ) - ((q / p - 1).choose m' : ℤ)) := by ring
        _ = ((q - 1).choose (k + 1) : ℤ) +
              (-1 : ℤ) ^ (k + 1 + (m' + 1)) * liWanWeight b *
                ((q / p - 1).choose (m' + 1) : ℤ) := by
            rw [hchoose_q, hchoose_Q]
    · simp only [hpk, not_false_eq_true, ↓reduceIte]
      have hdiv : (k + 1) / p = k / p :=
        Nat.succ_div_of_mod_ne_zero fun h ↦ hpk (Nat.dvd_of_mod_eq_zero h)
      have hsign : (-1 : ℤ) ^ (k + k / p) = -((-1 : ℤ) ^ ((k + 1) + k / p)) := by
        rw [show (k + 1) + k / p = (k + k / p) + 1 by omega, pow_succ]; ring
      rw [hdiv, hsign]
      calc (q.choose (k + 1) : ℤ) -
            (((q - 1).choose k : ℤ) +
              -((-1 : ℤ) ^ (k + 1 + k / p)) * liWanWeight b *
                ((q / p - 1).choose (k / p) : ℤ))
          = ((q.choose (k + 1) : ℤ) - ((q - 1).choose k : ℤ)) +
              (-1 : ℤ) ^ (k + 1 + k / p) * liWanWeight b *
                ((q / p - 1).choose (k / p) : ℤ) := by ring
        _ = ((q - 1).choose (k + 1) : ℤ) +
              (-1 : ℤ) ^ (k + 1 + k / p) * liWanWeight b *
                ((q / p - 1).choose (k / p) : ℤ) := by rw [hchoose_q]

end Papers.arxiv_2506_19346
