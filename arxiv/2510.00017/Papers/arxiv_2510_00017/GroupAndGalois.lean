module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Exponential
   Congruence Symbol", arXiv:2510.00017 (v1), https://arxiv.org/abs/2510.00017. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2510_00017.ResidueSymbols

/-!
# Group-Theoretic, Cyclotomic, and Galois Interpretations

This module formalizes Section 5 of Es-said En-naoui, *The Exponential Congruence Symbol*
(`arXiv:2510.00017v1`).

## Main declarations

- `Papers.«arxiv-2510.00017».expCongSym_primitiveRoot`: evaluation of `(a / p)_k` when
  `a ≡ g ^ r [ZMOD p]` for a primitive root `g` modulo an odd prime `p`.
- `Papers.«arxiv-2510.00017».resPosSubgroup`: the subgroup `H = {u ∈ (ZMod n)ˣ | u ^ k = 1}`.
- `Papers.«arxiv-2510.00017».resPos_coe_eq_subgroup`: equality between
  `(resPos n k : Set (ZMod n)ˣ)` and `(resPosSubgroup n k : Set (ZMod n)ˣ)`.
- `Papers.«arxiv-2510.00017».resNeg_coe_eq_leftCoset`,
  `resNeg_coe_eq_leftCoset_prime`, and `unitExpCongSym_membership_criterion`:
  coset characterization of `unitExpCongSym a k = -1` and subgroup membership criterion.
- `Papers.«arxiv-2510.00017».ker_kSignHom_eq_resPosSubgroup`,
  `relindex_resPosSubgroup_kSignSubgroup_eq_two`, and
  `index_resPosSubgroup_eq_two`: kernel identification for `kSignHom` and index-two subgroup
  theorems when `∃ g : (ZMod n)ˣ, g ^ k = -1` (`3 ≤ n`).
- `Papers.«arxiv-2510.00017».expCongSym_eq_one_iff_orderOf_unit_dvd`,
  `expCongSym_eq_one_iff_isRoot_X_pow_sub_one`, and
  `expCongSym_eq_one_iff_isRoot_splittingField`: characterizations of `(a / p)_k = 1` via
  unit orders and roots of `X ^ k - 1` over `ZMod p` and in its splitting field.
- `Papers.«arxiv-2510.00017».frobenius_primitiveRoot_apply`,
  `expCongSym_galois_fixed_iff`, and `exists_primitiveRoot_splittingField`: primitive `k`-th
  root generation of the splitting field of `X ^ k - 1` over `ZMod p` and action of the
  Frobenius automorphism `x ↦ x ^ p`.

## Source correspondence

- Proposition 2.10 (`Subgroup of "k-sign" elements`, `New_symbol.tex`, lines 235–248)
- Theorem 5.1 (`Symbol via Primitive Roots`, `New_symbol.tex`, lines 512–534) and Corollary 5.1
  (`Distribution in Cyclic Groups`, lines 536–539)
- Theorem 5.2 (`Membership Criterion`, lines 544–561) and Corollary 5.2 (`Index-Two Subgroup`,
  lines 563–569)
- Theorem 5.3 (`Symbol and Splitting Fields`, lines 574–584)
- Theorem 5.4 (`Galois Interpretation`, lines 586–599)
-/

public section

namespace Papers.arxiv_2510_00017

open scoped Pointwise Polynomial

private lemma zmod_one_ne_neg_one'' {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h11 : ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
    rw [h11]
    conv_lhs => arg 1; rw [h]
    exact neg_add_cancel 1
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-! ### Cyclic Groups and Primitive Roots -/

/-- For an odd prime `p`, a primitive root `g : (ZMod p)ˣ` (`IsPrimitiveRoot g (p - 1)`), and
`a ≡ (g : ℤ) ^ r [ZMOD p]`, `(a / p)_k` is determined by `k * r mod (p - 1)`. -/
theorem expCongSym_primitiveRoot (p : ℕ) [Fact p.Prime] (hp : Odd p) {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) {a : ℤ} {r k : ℕ}
    (ha : a ≡ ((g : ZMod p).val : ℤ) ^ r [ZMOD p]) :
    expCongSym a p k =
      if p - 1 ∣ k * r then 1
      else if k * r ≡ (p - 1) / 2 [MOD p - 1] then -1
      else 0 := by
  have hp_prime : p.Prime := @Fact.out p.Prime _
  have hp3 : 3 ≤ p := by
    obtain ⟨m, rfl⟩ := hp
    have hp2 : 2 ≤ 2 * m + 1 := hp_prime.two_le
    omega
  have haz : (a : ZMod p) = (g : ZMod p) ^ r := by
    have h1 : (a : ZMod p) = (((g : ZMod p).val : ℤ) : ZMod p) ^ r := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ p).mpr ha
    simpa [ZMod.natCast_zmod_val] using h1
  have hsym : expCongSym a p k = unitExpCongSym (g ^ r) k := by
    apply expCongSym_eq_unitExpCongSym a (g ^ r)
    rw [Units.val_pow_eq_pow_val, haz]
  rw [hsym, unitExpCongSym_def]
  have hord : orderOf g = p - 1 := hg.eq_orderOf.symm
  have h1_iff : (g ^ r) ^ k = 1 ↔ p - 1 ∣ k * r := by
    rw [← pow_mul, mul_comm r k, pow_eq_one_iff_modEq, hord, Nat.modEq_zero_iff_dvd]
  have hhalf_neg : g ^ ((p - 1) / 2) = -1 := by
    have hhalf_sq : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hp.tsub_odd odd_one)),
        ← hord, pow_orderOf_eq_one]
    have hhalf_ne : g ^ ((p - 1) / 2) ≠ 1 := by
      rw [ne_eq, pow_eq_one_iff_modEq, hord, Nat.modEq_zero_iff_dvd]
      intro h
      have hle := Nat.le_of_dvd (by omega : 0 < (p - 1) / 2) h
      omega
    have hsq : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hhalf_sq, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exact False.elim (hhalf_ne (Units.ext h1))
    · exact Units.ext hneg
  have hneg_iff : (g ^ r) ^ k = -1 ↔ k * r ≡ (p - 1) / 2 [MOD p - 1] := by
    rw [← pow_mul, mul_comm r k, ← hhalf_neg, pow_eq_pow_iff_modEq, hord]
  simp only [h1_iff, hneg_iff]

/-- The subgroup `H = {u ∈ (ZMod n)ˣ | u ^ k = 1}` of `k`-th roots of unity in `(ZMod n)ˣ`. -/
def resPosSubgroup (n k : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {u | u ^ k = 1}
  one_mem' := one_pow k
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, inv_pow, ha, inv_one]

@[simp]
theorem mem_resPosSubgroup_iff {n k : ℕ} {u : (ZMod n)ˣ} :
    u ∈ resPosSubgroup n k ↔ u ^ k = 1 := Iff.rfl

/-- Whenever `g : (ZMod n)ˣ` satisfies `g ^ k = -1` (`3 ≤ n`), the set
`{u : (ZMod n)ˣ | unitExpCongSym u k = -1}` equals `g • (resPosSubgroup n k : Set (ZMod n)ˣ)`. -/
theorem resNeg_coe_eq_leftCoset {n k : ℕ} (hn : 3 ≤ n) [NeZero n] {g : (ZMod n)ˣ}
    (hg : g ^ k = -1) :
    (resNeg n k : Set (ZMod n)ˣ) = g • (resPosSubgroup n k : Set (ZMod n)ˣ) := by
  ext u
  simp only [mem_resNeg_iff, unitExpCongSym_eq_neg_one_iff hn,
    Set.mem_smul_set, SetLike.mem_coe, mem_resPosSubgroup_iff, smul_eq_mul]
  constructor
  · intro hu
    refine ⟨g⁻¹ * u, ?_, mul_inv_cancel_left g u⟩
    rw [mul_pow, inv_pow, hg, hu, inv_neg, inv_one, neg_mul_neg, one_mul]
  · rintro ⟨h, hh, rfl⟩
    rw [mul_pow, hg, hh, neg_mul, one_mul]

/-- The subset `R_1 = {u ∈ (ZMod n)ˣ | unitExpCongSym u k = 1}` coincides as a set with the
subgroup `resPosSubgroup n k`. -/
theorem resPos_coe_eq_subgroup (n k : ℕ) [NeZero n] :
    (resPos n k : Set (ZMod n)ˣ) = (resPosSubgroup n k : Set (ZMod n)ˣ) := by
  ext u
  simp only [mem_resPos_iff, unitExpCongSym_eq_one_iff, SetLike.mem_coe, mem_resPosSubgroup_iff]

/-- Corollary 5.1 (`Distribution in Cyclic Groups`, prime-modulus coset form): for an odd prime
`p` and `k : ℕ` with `Nat.gcd k (p - 1) ∣ (p - 1) / 2`, `resNeg p k` is nonempty and equals a
left coset `g • (resPosSubgroup p k : Set (ZMod p)ˣ)`. -/
theorem resNeg_coe_eq_leftCoset_prime (p : ℕ) [Fact p.Prime] (hp : Odd p) (k : ℕ)
    (hdvd : Nat.gcd k (p - 1) ∣ (p - 1) / 2) :
    ∃ g : (ZMod p)ˣ,
      (resNeg p k : Set (ZMod p)ˣ) = g • (resPosSubgroup p k : Set (ZMod p)ˣ) := by
  have hp_prime : p.Prime := @Fact.out p.Prime _
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  have hres : resNeg p k = Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = -1 := by
    ext u
    simp only [mem_resNeg_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (resNeg p k).card = Nat.gcd k (p - 1) := by
    rw [hres, card_units_expCongSym_eq_neg_one p hp k]
    split_ifs
    rfl
  have hpos : 0 < (resNeg p k).card := by
    rw [hcard]
    exact Nat.gcd_pos_of_pos_right k (by omega)
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  have hg_pow : g ^ k = -1 := (unitExpCongSym_eq_neg_one_iff hp3 g k).mp (mem_resNeg_iff.mp hg)
  exact ⟨g, resNeg_coe_eq_leftCoset hp3 hg_pow⟩

/-! ### Subgroup Membership Criterion and Index-Two Theorem -/

/-- Subgroup membership criterion: for `3 ≤ n` and `u : (ZMod n)ˣ`, `unitExpCongSym u k` equals
`1` iff `u ∈ H`, `-1` iff `u ∈ g • H` for some `g` with `g ^ k = -1`, and `0` otherwise. -/
theorem unitExpCongSym_membership_criterion {n k : ℕ} (hn : 3 ≤ n) (u : (ZMod n)ˣ) :
    (unitExpCongSym u k = 1 ↔ u ∈ resPosSubgroup n k) ∧
      (unitExpCongSym u k = -1 ↔
        ∃ g : (ZMod n)ˣ, g ^ k = -1 ∧ u ∈ g • (resPosSubgroup n k : Set (ZMod n)ˣ)) ∧
      (unitExpCongSym u k = 0 ↔
        u ∉ resPosSubgroup n k ∧
          ¬ ∃ g : (ZMod n)ˣ, g ^ k = -1 ∧ u ∈ g • (resPosSubgroup n k : Set (ZMod n)ˣ)) := by
  have h1 : unitExpCongSym u k = 1 ↔ u ∈ resPosSubgroup n k :=
    unitExpCongSym_eq_one_iff u k
  have hneg : unitExpCongSym u k = -1 ↔
      ∃ g : (ZMod n)ˣ, g ^ k = -1 ∧ u ∈ g • (resPosSubgroup n k : Set (ZMod n)ˣ) := by
    rw [unitExpCongSym_eq_neg_one_iff hn]
    constructor
    · intro hu
      refine ⟨u, hu, ?_⟩
      exact ⟨1, one_pow k, mul_one u⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      dsimp only
      rw [smul_eq_mul, mul_pow, hg, mem_resPosSubgroup_iff.mp hh, neg_mul, one_mul]
  refine ⟨h1, hneg, ?_⟩
  rw [unitExpCongSym_eq_zero_iff, mem_resPosSubgroup_iff,
    ← (unitExpCongSym_eq_neg_one_iff hn u k).symm.trans hneg]

/-- Proposition 2.10 (`Subgroup of "k-sign" elements`, kernel identification): for `3 ≤ n`, the
kernel of `kSignHom hn k : kSignSubgroup n k →* ℤˣ` equals `resPosSubgroup n k` pulled back to
`kSignSubgroup n k`. -/
theorem ker_kSignHom_eq_resPosSubgroup {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (kSignHom hn k).ker = (resPosSubgroup n k).subgroupOf (kSignSubgroup n k) := by
  ext u
  rw [mem_ker_kSignHom_iff hn k u, Subgroup.mem_subgroupOf, mem_resPosSubgroup_iff]

/-- Relative index-two subgroup result inside `A_{n,k}`: if `3 ≤ n` and there exists
`g : (ZMod n)ˣ` with `g ^ k = -1`, then `H = resPosSubgroup n k` has relative index `2` inside
`kSignSubgroup n k` (`[A_{n,k} : H] = 2`). -/
theorem relindex_resPosSubgroup_kSignSubgroup_eq_two {n k : ℕ} (hn : 3 ≤ n)
    {g : (ZMod n)ˣ} (hg : g ^ k = -1) :
    (resPosSubgroup n k).relIndex (kSignSubgroup n k) = 2 := by
  have hg_mem : g ∈ kSignSubgroup n k := mem_kSignSubgroup_iff.mpr (Or.inr hg)
  let g' : kSignSubgroup n k := ⟨g, hg_mem⟩
  let H' : Subgroup (kSignSubgroup n k) := (resPosSubgroup n k).subgroupOf (kSignSubgroup n k)
  change H'.index = 2
  have h1 : (1 : (ZMod n)ˣ) ≠ -1 := fun h ↦ zmod_one_ne_neg_one'' hn (congr_arg Units.val h)
  have hne : (1 : kSignSubgroup n k ⧸ H') ≠ (g' : kSignSubgroup n k ⧸ H') := by
    intro heq
    have hmem : g' ∈ H' := (QuotientGroup.eq_one_iff g').mp heq.symm
    change g ^ k = 1 at hmem
    exact h1 (hmem.symm.trans hg)
  let e : Bool ≃ (kSignSubgroup n k ⧸ H') :=
    { toFun := fun b ↦ if b then (g' : kSignSubgroup n k ⧸ H') else 1
      invFun := fun q ↦ by
        classical
        exact if q = 1 then false else true
      left_inv := fun b ↦ by
        cases b
        · simp
        · simp [hne.symm]
      right_inv := fun q ↦ by
        classical
        induction q using QuotientGroup.induction_on with
        | H x =>
          rcases mem_kSignSubgroup_iff.mp x.2 with hx1 | hxneg
          · have hq1 : (x : kSignSubgroup n k ⧸ H') = 1 := (QuotientGroup.eq_one_iff x).mpr hx1
            simp [hq1]
          · have hqg : (x : kSignSubgroup n k ⧸ H') = (g' : kSignSubgroup n k ⧸ H') := by
              rw [QuotientGroup.eq]
              change (x⁻¹ * g').1 ^ k = 1
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_pow, inv_pow, g', hg, hxneg,
                inv_neg, inv_one, neg_mul_neg, one_mul]
            simp [hqg, hne.symm] }
  rw [Subgroup.index_eq_card, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Index-two subgroup result in `G = (ZMod n)ˣ`: if `3 ≤ n`, `∃ g : (ZMod n)ˣ, g ^ k = -1`,
and every unit lies in `kSignSubgroup n k` (`kSignSubgroup n k = ⊤`), then `resPosSubgroup n k`
has index `2` in `(ZMod n)ˣ`. -/
theorem index_resPosSubgroup_eq_two {n k : ℕ} (hn : 3 ≤ n)
    {g : (ZMod n)ˣ} (hg : g ^ k = -1) (hall : kSignSubgroup n k = ⊤) :
    (resPosSubgroup n k).index = 2 := by
  have hrel := relindex_resPosSubgroup_kSignSubgroup_eq_two hn hg
  rwa [hall, Subgroup.relIndex_top_right] at hrel

/-! ### Splitting Fields and Galois Connections -/

/-- Theorem 5.3 (`Symbol and Splitting Fields`, unit-order form): for a prime `p` and `1 ≤ k`,
`(a / p)_k = 1` iff `(a : ZMod p)` lifts to a unit `u : (ZMod p)ˣ` with `orderOf u ∣ k`. -/
theorem expCongSym_eq_one_iff_orderOf_unit_dvd (p : ℕ) [Fact p.Prime] (a : ℤ) {k : ℕ}
    (hk : 1 ≤ k) :
    expCongSym a p k = 1 ↔
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) ∧ orderOf u ∣ k := by
  constructor
  · intro h
    have hu : IsUnit (a : ZMod p) := isUnit_of_expCongSym_ne_zero hk (by simp [h])
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨u, hu_eq, ?_⟩
    rw [orderOf_dvd_iff_pow_eq_one, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one,
      hu_eq]
    exact (expCongSym_eq_one_iff a p k).mp h
  · rintro ⟨u, hu, hord⟩
    rw [expCongSym_eq_one_iff, ← hu, ← Units.val_pow_eq_pow_val,
      orderOf_dvd_iff_pow_eq_one.mp hord, Units.val_one]

/-- Splitting-field root characterization: for a prime `p`, `(a / p)_k = 1` iff `(a : ZMod p)` is
a unit and a root of `X ^ k - 1` over `ZMod p`. -/
theorem expCongSym_eq_one_iff_isRoot_X_pow_sub_one (p : ℕ) [Fact p.Prime] (a : ℤ) {k : ℕ}
    (hk : 1 ≤ k) :
    expCongSym a p k = 1 ↔
      IsUnit (a : ZMod p) ∧
        Polynomial.IsRoot (Polynomial.X ^ k - 1 : Polynomial (ZMod p)) (a : ZMod p) := by
  constructor
  · intro h
    refine ⟨isUnit_of_expCongSym_ne_zero hk (by omega), ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    exact (expCongSym_eq_one_iff a p k).mp h
  · rintro ⟨_, hroot⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero] at hroot
    exact (expCongSym_eq_one_iff a p k).mpr hroot

/-- Theorem 5.3 (`Symbol and Splitting Fields`, splitting-field root form): for a prime `p` and
`1 ≤ k`, `(a / p)_k = 1` iff `(a : ZMod p) ≠ 0` and the image of `(a : ZMod p)` in the splitting
field of `X ^ k - 1` over `ZMod p` is a root of `X ^ k - 1`. -/
theorem expCongSym_eq_one_iff_isRoot_splittingField (p : ℕ) [Fact p.Prime] (a : ℤ) {k : ℕ}
    (hk : 1 ≤ k) :
    expCongSym a p k = 1 ↔
      (a : ZMod p) ≠ 0 ∧
        Polynomial.IsRoot
          (Polynomial.map
            (algebraMap (ZMod p)
              (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField)
            (Polynomial.X ^ k - 1))
          (algebraMap (ZMod p)
            (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField (a : ZMod p)) := by
  rw [expCongSym_eq_one_iff_isRoot_X_pow_sub_one p a hk, isUnit_iff_ne_zero,
    Polynomial.isRoot_map_iff (RingHom.injective _)]

/-- Frobenius action on a primitive `k`-th root of unity `ζ`: in any algebraic field extension
`L` of `ZMod p` (`p` prime), `σ = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L` acts by
`σ ζ = ζ ^ p`, and fixes `ζ` iff `p ≡ 1 [MOD k]`. -/
theorem frobenius_primitiveRoot_apply (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] [Algebra.IsAlgebraic (ZMod p) L] {k : ℕ} (hk : 1 ≤ k)
    {ζ : L} (hζ : IsPrimitiveRoot ζ k) :
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ζ = ζ ^ p ∧
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ζ = ζ ↔ p ≡ 1 [MOD k]) := by
  have hact : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ζ = ζ ^ p :=
    (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod p) L) ζ).trans
      (by rw [ZMod.card])
  refine ⟨hact, ?_⟩
  rw [hact]
  let u : Lˣ := Units.mk0 ζ (hζ.ne_zero (by omega))
  have hord : orderOf u = k := by
    have hu : IsPrimitiveRoot u k := by
      rw [IsPrimitiveRoot.iff_def] at hζ ⊢
      refine ⟨Units.ext hζ.1, fun l hl ↦ hζ.2 l (congr_arg Units.val hl)⟩
    exact hu.eq_orderOf.symm
  constructor
  · intro hfix
    have h1 : u ^ p = u ^ 1 := Units.ext (by simpa [u] using hfix)
    rw [pow_eq_pow_iff_modEq, hord] at h1
    exact h1
  · intro hmod
    rw [← hord] at hmod
    have h1 : (u ^ p : Lˣ) = u ^ 1 := pow_eq_pow_iff_modEq.mpr hmod
    simpa [u] using congr_arg Units.val h1

/-- Galois-fixed root characterization: in a field extension `L` of `ZMod p` (`p` prime),
`(a / p)_k = 1` iff `a ≠ 0 (mod p)` and `algebraMap (ZMod p) L (a : ZMod p)` is a `k`-th root of
unity in `L`. -/
theorem expCongSym_galois_fixed_iff (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L] (a : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    expCongSym a p k = 1 ↔
      (a : ZMod p) ≠ 0 ∧
        (algebraMap (ZMod p) L (a : ZMod p)) ^ k = 1 := by
  constructor
  · intro h
    have hu : IsUnit (a : ZMod p) := isUnit_of_expCongSym_ne_zero hk (by omega)
    have hpow : (a : ZMod p) ^ k = 1 := (expCongSym_eq_one_iff a p k).mp h
    refine ⟨hu.ne_zero, ?_⟩
    rw [← map_pow, hpow, map_one]
  · rintro ⟨_, hpowL⟩
    rw [expCongSym_eq_one_iff]
    apply (algebraMap (ZMod p) L).injective
    rw [map_pow, map_one]
    exact hpowL

private lemma mem_rootSet_X_pow_sub_one_iff (K L : Type*) [Field K] [Field L]
    [Algebra K L] {k : ℕ} (hk : 1 ≤ k) {x : L} :
    x ∈ (Polynomial.X ^ k - 1 : Polynomial K).rootSet L ↔ x ^ k = 1 := by
  rw [Polynomial.mem_rootSet]
  have hf_eq : (Polynomial.X ^ k - 1 : Polynomial K) = Polynomial.X ^ k - Polynomial.C 1 := by
    simp only [map_one]
  have hf_ne : (Polynomial.X ^ k - 1 : Polynomial K) ≠ 0 := by
    rw [hf_eq]
    exact Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < k) (1 : K)
  simp only [hf_ne, ne_eq, not_false_eq_true, map_sub, map_pow, Polynomial.aeval_X, map_one,
    sub_eq_zero, true_and]

private noncomputable def rootSetEquivRootsOfUnity (K L : Type*) [Field K] [Field L]
    [Algebra K L] {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X ^ k - 1 : Polynomial K).rootSet L ≃ rootsOfUnity k L where
  toFun x :=
    ⟨Units.mk0 (x : L) (fun hx0 ↦ by
      have hpow : (x : L) ^ k = 1 := (mem_rootSet_X_pow_sub_one_iff K L hk).mp x.2
      rw [hx0, zero_pow (by omega)] at hpow
      exact zero_ne_one hpow),
      (mem_rootsOfUnity k _).mpr (Units.ext ((mem_rootSet_X_pow_sub_one_iff K L hk).mp x.2))⟩
  invFun z :=
    ⟨((z : Lˣ) : L), (mem_rootSet_X_pow_sub_one_iff K L hk).mpr (by
      have hz1 : (z : Lˣ) ^ k = 1 := (mem_rootsOfUnity k _).mp z.2
      rw [← Units.val_pow_eq_pow_val, hz1, Units.val_one])⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

private lemma exists_nat_pow_eq_of_mem_zpowers {G : Type*} [Group G] {u x : G} {k : ℕ}
    (hk : 1 ≤ k) (hu : u ^ k = 1) (hx : x ∈ Subgroup.zpowers u) :
    ∃ r : ℕ, x = u ^ r := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
  let r : ℕ := (m % (k : ℤ)).toNat
  have hr_cast : (r : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hk_pos.ne')
  have hm_eq : m = (k : ℤ) * (m / (k : ℤ)) + (r : ℤ) := by
    rw [hr_cast, add_comm]
    exact (Int.emod_add_mul_ediv m (k : ℤ)).symm
  refine ⟨r, ?_⟩
  rw [hm_eq, zpow_add, zpow_mul, zpow_natCast, hu, one_zpow, one_mul, zpow_natCast]

private lemma exists_primitiveRoot_of_card_rootSet (K L : Type*) [Field K] [Field L]
    [Algebra K L] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card ((Polynomial.X ^ k - 1 : Polynomial K).rootSet L) = k)
    (hadj : Algebra.adjoin K ((Polynomial.X ^ k - 1 : Polynomial K).rootSet L) = ⊤) :
    ∃ ζ : L, IsPrimitiveRoot ζ k ∧ Algebra.adjoin K ({ζ} : Set L) = ⊤ := by
  let e := rootSetEquivRootsOfUnity K L hk
  let _ : Finite (rootsOfUnity k L) := Finite.of_equiv _ e
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := rootsOfUnity k L)
  let ζ : L := ((u : Lˣ) : L)
  have hcard_roots : Nat.card (rootsOfUnity k L) = k := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, hcard]
  have hord_u : orderOf u = k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcard_roots]
  have hord_ζ : orderOf ζ = k := by
    change orderOf ((u : Lˣ) : L) = k
    rw [orderOf_units, Subgroup.orderOf_coe, hord_u]
  have hζ : IsPrimitiveRoot ζ k := by
    rw [← hord_ζ]
    exact IsPrimitiveRoot.orderOf ζ
  refine ⟨ζ, hζ, eq_top_iff.mpr ?_⟩
  rw [← hadj, Algebra.adjoin_le_iff]
  intro y hy
  have hu_pow : u ^ k = 1 := Subtype.ext ((mem_rootsOfUnity k _).mp u.2)
  obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_mem_zpowers hk hu_pow (hu (e ⟨y, hy⟩))
  have hy_eq : y = ζ ^ r := by
    have h1 : ((e ⟨y, hy⟩ : Lˣ) : L) = ((u ^ r : Lˣ) : L) :=
      congr_arg (fun z : rootsOfUnity k L ↦ ((z : Lˣ) : L)) hr
    have h2 : ((u ^ r : Lˣ) : L) = ζ ^ r := Units.val_pow_eq_pow_val (u : Lˣ) r
    exact h1.trans h2
  rw [hy_eq]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) r

/-- Theorem 5.4 (`Galois Interpretation`, primitive root and Frobenius action in the splitting
field): for a prime `p` and `1 ≤ k` with `Nat.Coprime p k`, the splitting field `L` of `X ^ k - 1`
over `ZMod p` contains a primitive `k`-th root of unity `ζ` such that `ZMod p` adjoined with `ζ`
is all of `L` and `FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L ζ = ζ ^ p`. -/
theorem exists_primitiveRoot_splittingField (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime p k) :
    ∃ ζ : (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField,
      IsPrimitiveRoot ζ k ∧
        Algebra.adjoin (ZMod p) ({ζ} :
          Set (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField) = ⊤ ∧
        FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p)
          (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField ζ = ζ ^ p := by
  have hf_eq :
      (Polynomial.X ^ k - 1 : Polynomial (ZMod p)) = Polynomial.X ^ k - Polynomial.C 1 := by
    simp only [map_one]
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro hk0
    have hp_dvd_k : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hk0
    have hp_dvd_1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd dvd_rfl hp_dvd_k
    exact (@Fact.out p.Prime _).ne_one (Nat.dvd_one.mp hp_dvd_1)
  have hf_sep : (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).Separable := by
    rw [hf_eq]
    exact Polynomial.separable_X_pow_sub_C 1 hk_ne one_ne_zero
  have hf_splits :
      (Polynomial.map
        (algebraMap (ZMod p) (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField)
        (Polynomial.X ^ k - 1)).Splits :=
    Polynomial.SplittingField.splits _
  have hcard :
      Fintype.card
        ((Polynomial.X ^ k - 1 : Polynomial (ZMod p)).rootSet
          (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField) = k := by
    rw [Polynomial.card_rootSet_eq_natDegree hf_sep hf_splits, hf_eq,
      Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ, hadj⟩ :=
    exists_primitiveRoot_of_card_rootSet (ZMod p)
      (Polynomial.X ^ k - 1 : Polynomial (ZMod p)).SplittingField hk hcard
      (Polynomial.SplittingField.adjoin_rootSet _)
  exact ⟨ζ, hζ, hadj, (frobenius_primitiveRoot_apply p hk hζ).1⟩

end Papers.arxiv_2510_00017
