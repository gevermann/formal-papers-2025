module

public import Papers.arxiv_2510_22259.CodingTools
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# BCH Root-Choice Equivalence, Bit-Polynomial Roots, and Weight-Enumerator Helpers

This module provides shared helper lemmas used across the Type 1–3 and arbitrary-distance sections:
- Reading off `hammingMinDist` from an exact `weightDistribution`
  (`hammingMinDist_eq_of_weightDistribution`).
- Permutation equivalence between `Coding.bchCode F n β₁ δ b` and `Coding.bchCode F n β₂ δ b` for
  primitive `n`-th roots of unity `β₁ : E₁`, `β₂ : E₂` over `F`
  (`exists_reindex_bchCode_eq_of_isPrimitiveRoot`, `hammingMinDist_bchCode_eq_of_isPrimitiveRoot`).
- Bit-encoded polynomial degree/monicity, `X ^ k` composition (`binPolyExpand`, `binExpandFuel`),
  primitive-root existence (`exists_isPrimitiveRoot_of_fromBinPoly_dvd`), and
  `minpoly_eq_fromBinPoly`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2510_22259

/-! ### 1. Minimum distance from exact weight distribution -/

section WeightDistributionHelpers

/-- If `C` has `weightDistribution w = 0` for all `0 < w < d` and `0 < weightDistribution d`,
then `(C : Set (ι → F)).hammingMinDist = d`. -/
theorem hammingMinDist_eq_of_weightDistribution {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    [DecidableEq F] {C : LinearCode F ι} {d : ℕ} (hd : 0 < d)
    (hzero : ∀ w : ℕ, 0 < w → w < d → (C : Set (ι → F)).weightDistribution w = 0)
    (hpos : 0 < (C : Set (ι → F)).weightDistribution d) :
    (C : Set (ι → F)).hammingMinDist = d := by
  have hfin : (C : Set (ι → F)).Finite := Set.toFinite _
  have hne_d : (C : Set (ι → F)).weightDistribution d ≠ 0 := hpos.ne'
  obtain ⟨x, hx, hxwt⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp hne_d
  change x ∈ C at hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hxwt
    omega
  have hCne : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hmem : x ∈ (⊥ : AddSubgroup (ι → F)) := hbot ▸ hx
    exact hx0 (AddSubgroup.mem_bot.mp hmem)
  refine le_antisymm ?_ ?_
  · simpa [hxwt] using Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  · refine (Set.le_hammingMinDist_iff_hammingNorm hCne).mpr fun y hy hy0 ↦ ?_
    by_contra hlt
    push Not at hlt
    have hypos : 0 < hammingNorm y := (hammingNorm_pos_iff (x := y)).mpr hy0
    have hne : (C : Set (ι → F)).weightDistribution (hammingNorm y) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨y, hy, rfl⟩
    exact hne (hzero (hammingNorm y) hypos hlt)

end WeightDistributionHelpers

/-! ### 2. Permutation equivalence between primitive-root choices for BCH codes -/

section PrimitiveRootEquiv

/-- Any two primitive `n`-th roots of unity `β₁ : E₁`, `β₂ : E₂` over `F` yield
permutation-equivalent BCH codes `Coding.bchCode F n β₁ δ b` and `Coding.bchCode F n β₂ δ b`. -/
theorem exists_reindex_bchCode_eq_of_isPrimitiveRoot {F E₁ E₂ : Type*} [Field F] [Fintype F]
    [Field E₁] [Algebra F E₁] [Field E₂] [Algebra F E₂] {n : ℕ} [NeZero n]
    {β₁ : E₁} (hβ₁ : IsPrimitiveRoot β₁ n) {β₂ : E₂} (hβ₂ : IsPrimitiveRoot β₂ n)
    (δ : ℕ) (b : ℤ) :
    ∃ e : Fin n ≃ Fin n,
      reindex (Coding.bchCode F n β₁ δ b) e = Coding.bchCode F n β₂ δ b := by
  obtain ⟨π, hπ⟩ := (TauCeti.isPermutationEquivalent_iff).mp
    (Coding.isPermutationEquivalent_bchCode F hβ₁ hβ₂ δ b)
  refine ⟨π.symm, ?_⟩
  rw [reindex_def]
  exact hπ

/-- Minimum Hamming distance of `Coding.bchCode F n β δ b` is independent of the choice of
primitive `n`-th root of unity `β`. -/
theorem hammingMinDist_bchCode_eq_of_isPrimitiveRoot {F E₁ E₂ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E₁] [Algebra F E₁] [Field E₂] [Algebra F E₂] {n : ℕ} [NeZero n]
    {β₁ : E₁} (hβ₁ : IsPrimitiveRoot β₁ n) {β₂ : E₂} (hβ₂ : IsPrimitiveRoot β₂ n)
    (δ : ℕ) (b : ℤ) :
    (Coding.bchCode F n β₁ δ b : Set (Fin n → F)).hammingMinDist =
      (Coding.bchCode F n β₂ δ b : Set (Fin n → F)).hammingMinDist :=
  (Coding.isPermutationEquivalent_bchCode F hβ₁ hβ₂ δ b).hammingMinDist_eq

end PrimitiveRootEquiv

/-! ### 3. Bit-encoded polynomial helpers for explicit finite examples -/

section BitPolyRoots

/-- Expand bit `i` of `m` to bit `k * i`, representing `p(X ^ k)` in bit-encoded form. -/
def binPolyExpand (k m : ℕ) : ℕ :=
  if m = 0 then 0 else
    (if m % 2 = 1 then 1 else 0) ^^^ (2 ^ k * binPolyExpand k (m / 2))
  termination_by m

/-- Bit-encoded `X ^ k` shift: `fromBinPoly (2 ^ k * m) = X ^ k * fromBinPoly m`. -/
theorem fromBinPoly_two_pow_mul (k m : ℕ) :
    fromBinPoly (2 ^ k * m) = Polynomial.X ^ k * fromBinPoly m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, fromBinPoly_two_mul, ih, pow_succ', mul_assoc]

/-- `fromBinPoly (binPolyExpand k m)` equals `(fromBinPoly m).comp (X ^ k)`. -/
theorem fromBinPoly_expand (k m : ℕ) :
    fromBinPoly (binPolyExpand k m) = (fromBinPoly m).comp (Polynomial.X ^ k) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      have h0 : binPolyExpand k 0 = 0 := by unfold binPolyExpand; simp
      rw [h0, fromBinPoly_zero_eq, Polynomial.zero_comp]
    · have hrec : binPolyExpand k m =
          (if m % 2 = 1 then 1 else 0) ^^^ (2 ^ k * binPolyExpand k (m / 2)) := by
        conv_lhs => unfold binPolyExpand
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [hrec, fromBinPoly_rec_eq m, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
        Polynomial.X_comp, fromBinPoly_xor, fromBinPoly_two_pow_mul,
        ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) Nat.one_lt_two)]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp [h0]
      · simp [h1]

/-- Base value `binPolyExpand k 0 = 0`. -/
@[simp]
theorem binPolyExpand_zero (k : ℕ) : binPolyExpand k 0 = 0 := by
  apply fromBinPoly_injective
  rw [fromBinPoly_expand, fromBinPoly_zero_eq, Polynomial.zero_comp]

/-- Unconditional recurrence identity for `binPolyExpand`. -/
theorem binPolyExpand_rec (k m : ℕ) :
    binPolyExpand k m =
      (if m % 2 = 1 then 1 else 0) ^^^ (2 ^ k * binPolyExpand k (m / 2)) := by
  apply fromBinPoly_injective
  rw [fromBinPoly_expand, fromBinPoly_xor, fromBinPoly_two_pow_mul, fromBinPoly_expand]
  conv_lhs => rw [fromBinPoly_rec_eq m]
  rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Fuel-bounded structurally recursive evaluator for `binPolyExpand` for kernel `decide`. -/
@[expose] def binExpandFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, m =>
    if m = 0 then 0 else
      (if m % 2 = 1 then 1 else 0) ^^^ (2 ^ k * binExpandFuel fuel k (m / 2))

/-- Soundness of `binExpandFuel`: agrees with `binPolyExpand` whenever `m < 2 ^ fuel`. -/
theorem binExpandFuel_eq :
    ∀ (fuel k m : ℕ), m < 2 ^ fuel → binExpandFuel fuel k m = binPolyExpand k m
  | 0, k, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    exact (binPolyExpand_zero k).symm
  | fuel + 1, k, m, hm => by
    dsimp [binExpandFuel]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (binPolyExpand_zero k).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
      have hm2 : m / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hm
        omega
      rw [binExpandFuel_eq fuel k (m / 2) hm2, ← binPolyExpand_rec]

/-- Monicity and exact `natDegree` of `fromBinPoly m` when `2 ^ d ≤ m < 2 ^ (d + 1)`. -/
theorem fromBinPoly_monic_and_natDegree {m d : ℕ} (hlo : 2 ^ d ≤ m) (hhi : m < 2 ^ (d + 1)) :
    (fromBinPoly m).Monic ∧ (fromBinPoly m).natDegree = d := by
  have hbit_d : m.testBit d = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hq1 : m / 2 ^ d = 1 := by
      have hpos : 0 < 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hge1 : 1 ≤ m / 2 ^ d := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
      have hlt2 : m / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
        rw [pow_succ'] at hhi; exact hhi)
      omega
    rw [hq1]; decide
  have hcoeff_d : (fromBinPoly m).coeff d = 1 := by rw [coeff_fromBinPoly, hbit_d]; rfl
  have hdeg_lt : (fromBinPoly m).degree < ((d + 1 : ℕ) : WithBot ℕ) := degree_fromBinPoly_lt hhi
  have hne : fromBinPoly m ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff d) h0
    rw [hcoeff_d, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hnd_le : (fromBinPoly m).natDegree ≤ d := by
    have hlt : (fromBinPoly m).natDegree < d + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg_lt
    omega
  have hnd_ge : d ≤ (fromBinPoly m).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  have hnd : (fromBinPoly m).natDegree = d := le_antisymm hnd_le hnd_ge
  refine ⟨?_, hnd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcoeff_d]

/-- Identification of `minpoly (ZMod 2) γ` with a bit-encoded polynomial of matching degree. -/
theorem minpoly_eq_fromBinPoly {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {γ : K} {m d : ℕ} (hint : IsIntegral (ZMod 2) γ)
    (hlo : 2 ^ d ≤ m) (hhi : m < 2 ^ (d + 1))
    (haeval : Polynomial.aeval γ (fromBinPoly m) = 0)
    (hdeg : (minpoly (ZMod 2) γ).natDegree = d) :
    minpoly (ZMod 2) γ = fromBinPoly m := by
  obtain ⟨hmon, hnd⟩ := fromBinPoly_monic_and_natDegree hlo hhi
  have hdvd : minpoly (ZMod 2) γ ∣ fromBinPoly m := minpoly.dvd (ZMod 2) γ haeval
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hq, h0, mul_zero])
  have hmin_mon : (minpoly (ZMod 2) γ).Monic := minpoly.monic hint
  have hdeg_mul : (fromBinPoly m).natDegree = (minpoly (ZMod 2) γ).natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hmin_mon.ne_zero hq0]
  have hq_deg : q.natDegree = 0 := by omega
  have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hlc := congrArg Polynomial.leadingCoeff hq
  rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul,
    hq_eq_C, Polynomial.leadingCoeff_C] at hlc
  rw [hq, hq_eq_C, ← hlc, map_one, mul_one]

/-- Existence of a primitive `n`-th root of unity `β₀ : K` annihilating `fromBinPoly p` given
bit-encoded divisibility `p ∣ X ^ n - 1` and Bézout witnesses against `X ^ (n / r) - 1` for every
prime factor `r ∣ n`. -/
theorem exists_isPrimitiveRoot_of_fromBinPoly_dvd {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {β : K} (hβ : IsPrimitiveRoot β n)
    {p q : ℕ} (hp2 : 2 ≤ p) (hdvd : binPolyMul p q = 2 ^ n + 1)
    (hbez : ∀ r : ℕ, r.Prime → r ∣ n →
      ∃ u v : ℕ, binPolyMul u p ^^^ binPolyMul v (2 ^ (n / r) + 1) = 1) :
    ∃ β₀ : K, IsPrimitiveRoot β₀ n ∧ Polynomial.aeval β₀ (fromBinPoly p) = 0 := by
  classical
  have hn1 : 1 ≤ n := NeZero.pos n
  have hpdvd : fromBinPoly p ∣ (Polynomial.X ^ n - 1 : (ZMod 2)[X]) := by
    rw [← fromBinPoly_two_pow_add_one hn1]
    exact fromBinPoly_dvd_of_mul_eq hdvd
  have hXn_splits : ((Polynomial.X ^ n - 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)).Splits := by
    have hmap : ((Polynomial.X ^ n - 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) =
        Polynomial.X ^ n - 1 := by simp
    rw [hmap]
    let S : Finset K := (Finset.range n).image (fun i : ℕ ↦ β ^ i)
    have hinj : Set.InjOn (fun i : ℕ ↦ β ^ i) (Finset.range n : Set ℕ) := by
      intro i hi j hj hij
      exact hβ.injOn_pow hi hj hij
    have hS_card : S.card = n := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hmon_p : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hmon_x : (Polynomial.X ^ n - 1 : K[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : K) (NeZero.ne n)
    have hdvd_p : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ∣ (Polynomial.X ^ n - 1 : K[X]) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
          pow_mul, hβ.pow_eq_one, one_pow, sub_self]
    have hdeg_p : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).natDegree = n := by
      rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
      simp [hS_card]
    have hdeg_x : (Polynomial.X ^ n - 1 : K[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : K))
    have hprod : (Polynomial.X ^ n - 1 : K[X]) = ∏ x ∈ S, (Polynomial.X - Polynomial.C x) := by
      obtain ⟨r, hr⟩ := hdvd_p
      have hr0 : r ≠ 0 := fun h0 ↦ hmon_x.ne_zero (by rw [hr, h0, mul_zero])
      have hr_deg : r.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hr
        rw [hdeg_x, Polynomial.natDegree_mul hmon_p.ne_zero hr0, hdeg_p] at this
        omega
      have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hmon_x.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_p.leadingCoeff, one_mul,
        hrC, Polynomial.leadingCoeff_C] at hlc
      rw [hr, hrC, ← hlc, map_one, mul_one]
    rw [hprod]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hp_splits : ((fromBinPoly p).map (algebraMap (ZMod 2) K)).Splits :=
    hXn_splits.of_dvd (by
      have : ((Polynomial.X ^ n - 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) =
          Polynomial.X ^ n - 1 := by simp
      rw [this]
      exact (Polynomial.monic_X_pow_sub_C (1 : K) (NeZero.ne n)).ne_zero)
      (Polynomial.map_dvd (algebraMap (ZMod 2) K) hpdvd)
  have hp_deg_pos : 0 < (fromBinPoly p).natDegree := by
    have hlog : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hp2
    have hlo : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hhi : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
    rw [(fromBinPoly_monic_and_natDegree hlo hhi).2]
    exact hlog
  have hmap_nd : ((fromBinPoly p).map (algebraMap (ZMod 2) K)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) K).injective]
    omega
  have hmap_deg : ((fromBinPoly p).map (algebraMap (ZMod 2) K)).degree ≠ 0 := fun h0 ↦
    hmap_nd (by rw [Polynomial.natDegree, h0]; rfl)
  obtain ⟨β₀, hβ₀_root⟩ := hp_splits.exists_eval_eq_zero hmap_deg
  have hβ₀_aeval : Polynomial.aeval β₀ (fromBinPoly p) = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  refine ⟨β₀, ?_, hβ₀_aeval⟩
  have hβ₀_pow : β₀ ^ n = 1 := by
    obtain ⟨r, hr⟩ := hpdvd
    have hev := congrArg (Polynomial.aeval β₀) hr
    rw [map_sub, map_pow, aeval_X, map_one, map_mul, hβ₀_aeval, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hord_dvd : orderOf β₀ ∣ n := orderOf_dvd_of_pow_eq_one hβ₀_pow
  have hord_eq : orderOf β₀ = n := by
    by_contra hne
    have hlt : orderOf β₀ < n := lt_of_le_of_ne (Nat.le_of_dvd hn1 hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm1 : m ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hm.symm)
    obtain ⟨r, hr_prime, hr_dvd_m⟩ := Nat.exists_prime_and_dvd hm1
    have hr_dvd_n : r ∣ n := hm ▸ dvd_mul_of_dvd_right hr_dvd_m _
    have hord_dvd_div : orderOf β₀ ∣ n / r := by
      obtain ⟨t, ht⟩ := hr_dvd_m
      refine ⟨t, ?_⟩
      have hnr : n / r = orderOf β₀ * t := by
        rw [hm, ht, ← mul_assoc, mul_comm (orderOf β₀) r, mul_assoc,
          Nat.mul_div_cancel_left _ hr_prime.pos]
      exact hnr
    have hpow_r : β₀ ^ (n / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    obtain ⟨u, v, huv⟩ := hbez r hr_prime hr_dvd_n
    have hnr1 : 1 ≤ n / r := by
      obtain ⟨k, hk⟩ := hr_dvd_n
      have hk0 : k ≠ 0 := fun h0 ↦ NeZero.ne n (by rw [hk, h0, mul_zero])
      rw [hk, Nat.mul_div_cancel_left k hr_prime.pos]
      omega
    have hpoly : fromBinPoly u * fromBinPoly p +
        fromBinPoly v * (Polynomial.X ^ (n / r) - 1) = 1 := by
      rw [← fromBinPoly_two_pow_add_one hnr1, ← fromBinPoly_mul, ← fromBinPoly_mul,
        ← fromBinPoly_xor, huv, fromBinPoly_one_eq]
    have hev := congrArg (Polynomial.aeval β₀) hpoly
    rw [map_add, map_mul, map_mul, map_sub, map_pow, aeval_X, map_one, hβ₀_aeval, hpow_r,
      sub_self, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨hβ₀_pow, fun l hl ↦ hord_eq ▸ orderOf_dvd_of_pow_eq_one hl⟩

end BitPolyRoots

end Papers.arxiv_2510_22259
