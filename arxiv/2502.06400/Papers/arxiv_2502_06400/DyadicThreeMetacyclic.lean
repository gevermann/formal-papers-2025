module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2502_06400.Defs

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup

/-!
# The Non-Nilpotent $2$-$3$ Split Metacyclic Family $C_3 \rtimes C_{2^m}$

This module constructs and analyzes the non-nilpotent split metacyclic family
$C_3 \rtimes C_{2^m} = \langle a, b \mid a^{2^m} = b^3 = 1, a^{-1} b a = b^{-1} \rangle$ ($m \ge 1$)
appearing in part (2) of Theorem 1 in Shi and Liu (`main.tex`,
`arXiv:2502.06400`).

## Main declarations

* `Papers.arxiv_2502_06400.negOneUnitThree`,
  `Papers.arxiv_2502_06400.negOneUnitThree_def`,
  `Papers.arxiv_2502_06400.val_negOneUnitThree`,
  `Papers.arxiv_2502_06400.negOneUnitThree_pow`.
* `Papers.arxiv_2502_06400.dyadicThreeMetacyclic`,
  `Papers.arxiv_2502_06400.natCard_dyadicThreeMetacyclic`,
  `Papers.arxiv_2502_06400.not_isNilpotent_dyadicThreeMetacyclic`,
  `Papers.arxiv_2502_06400.exponent_dyadicThreeMetacyclic`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_dyadicThreeMetacyclic`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic`.
* `Papers.arxiv_2502_06400.dyadicThreeMetacyclic_exists_generators_relations`,
  `Papers.arxiv_2502_06400.dyadicThreeMetacyclic_nonempty_mulEquiv`,
  `Papers.arxiv_2502_06400.dyadicThreeMetacyclic_prod_zmod_props`.

## Source correspondence

Citing `main.tex` (`arXiv:2502.06400`):

* `\label{th1}` (part (2)) and `\label{s3}` (Case 2(ii) / Part II):
  `dyadicThreeMetacyclic`, `dyadicThreeMetacyclic_exists_generators_relations`,
  `dyadicThreeMetacyclic_nonempty_mulEquiv`,
  `primePowerFrobeniusSpectrum_dyadicThreeMetacyclic`,
  `maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic`,
  `dyadicThreeMetacyclic_prod_zmod_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06400

private lemma sSup_pair_one_eq {q : ℕ} (hq : 1 ≤ q) : sSup ({1, q} : Set ℕ) = q := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.insert_nonempty 1 {q}) ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact hq
    · exact le_rfl
  · refine le_csSup (Set.Finite.bddAbove (by simp)) ?_
    simp

/-- The inversion unit $-1 \in (\mathbb{Z}/3\mathbb{Z})^\times$. -/
def negOneUnitThree : (ZMod 3)ˣ := -1

/-- Definitional expansion of `negOneUnitThree`. -/
theorem negOneUnitThree_def : negOneUnitThree = (-1 : (ZMod 3)ˣ) := by rfl

/-- Underlying ring value of `negOneUnitThree` in `ZMod 3`. -/
@[simp, grind =]
theorem val_negOneUnitThree : ((negOneUnitThree : (ZMod 3)ˣ) : ZMod 3) = -1 := by rfl

/-- For every $m \ge 1$, `negOneUnitThree ^ (2 ^ m) = 1` in $(\mathbb{Z}/3\mathbb{Z})^\times$. -/
theorem negOneUnitThree_pow {m : ℕ} (hm : 1 ≤ m) : negOneUnitThree ^ (2 ^ m) = 1 := by
  have hsq : negOneUnitThree ^ 2 = 1 := by rw [negOneUnitThree_def]; decide
  rw [← Nat.sub_add_cancel hm, pow_succ', pow_mul, hsq, one_pow]

/-- Non-nilpotent split metacyclic group $C_3 \rtimes C_{2^m}$ ($m \ge 1$) with inversion action of
$C_{2^m}$ on $C_3$. -/
abbrev dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) : Type :=
  SplitMetacyclicGroup 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)

/-- Cardinality of `dyadicThreeMetacyclic m hm`: $|C_3 \rtimes C_{2^m}| = 3 \cdot 2^m$. -/
theorem natCard_dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (dyadicThreeMetacyclic m hm) = 3 * 2 ^ m :=
  SplitMetacyclicGroup.nat_card 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)

/-- For every $m \ge 1$, `dyadicThreeMetacyclic m hm` is not nilpotent. -/
theorem not_isNilpotent_dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) :
    ¬ Group.IsNilpotent (dyadicThreeMetacyclic m hm) := by
  intro hnil
  obtain ⟨r, hr⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have h1 : (SplitMetacyclicGroup.a 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm) :
      dyadicThreeMetacyclic m hm) ≠ 1 := by
    intro h0
    have hl := congrArg (fun z : dyadicThreeMetacyclic m hm ↦ Multiplicative.toAdd z.left) h0
    simp only [SplitMetacyclicGroup.left_a, SemidirectProduct.one_left, toAdd_ofAdd,
      toAdd_one] at hl
    exact absurd hl (by decide)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [Subgroup.lowerCentralSeries_zero] at hr
    exact h1 (Subgroup.mem_bot.mp (hr ▸ Subgroup.mem_top _))
  · rw [SplitMetacyclicGroup.lowerCentralSeries_top_eq_zpowers _ _ _ _ hr_pos,
      Subgroup.zpowers_eq_bot] at hr
    have hsub : ((negOneUnitThree : ZMod 3) - 1) = 1 := by
      rw [val_negOneUnitThree]; decide
    rw [hsub, one_pow] at hr
    exact h1 hr

/-- For every $m \ge 1$, `dyadicThreeMetacyclic m hm` has exponent $3 \cdot 2^m$. -/
theorem exponent_dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) :
    Monoid.exponent (dyadicThreeMetacyclic m hm) = 3 * 2 ^ m := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← natCard_dyadicThreeMetacyclic m hm]
    exact Group.exponent_dvd_nat_card
  · let a : dyadicThreeMetacyclic m hm :=
      SplitMetacyclicGroup.a 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)
    let s : dyadicThreeMetacyclic m hm :=
      SplitMetacyclicGroup.s 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)
    have ha_ord : orderOf a = 3 := by
      dsimp only [a]
      rw [SplitMetacyclicGroup.a_def, orderOf_injective _ SemidirectProduct.inl_injective,
        orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hs_ord : orderOf s = 2 ^ m := by
      dsimp only [s]
      rw [SplitMetacyclicGroup.s_def, orderOf_injective _ SemidirectProduct.inr_injective,
        orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
    exact hcop.mul_dvd_of_dvd_of_dvd
      (dvd_trans (by rw [ha_ord]) (Monoid.order_dvd_exponent a))
      (dvd_trans (by rw [hs_ord]) (Monoid.order_dvd_exponent s))

private lemma eq_one_or_ofAdd_one_zmod_two (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 := by
    generalize Multiplicative.toAdd u = a
    fin_cases a <;> first | left; rfl | right; rfl
  rcases h with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private def dyadicSignChar (m : ℕ) (hm : 1 ≤ m) :
    Multiplicative (ZMod (2 ^ m)) →* Multiplicative (ZMod 2) where
  toFun y := Multiplicative.ofAdd
    (ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2) (Multiplicative.toAdd y))
  map_one' := by simp
  map_mul' y₁ y₂ := by
    rw [← ofAdd_add, toAdd_mul, map_add]

private lemma dyadicSignChar_eq_one_iff (m : ℕ) (hm : 1 ≤ m) (y : Multiplicative (ZMod (2 ^ m))) :
    dyadicSignChar m hm y = 1 ↔ 2 ∣ (Multiplicative.toAdd y).val := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  change Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2)
    (Multiplicative.toAdd y)) = 1 ↔ _
  rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd y), map_natCast]
  exact ZMod.natCast_eq_zero_iff _ _

private lemma action_dyadicThreeMetacyclic_eq (m : ℕ) (hm : 1 ≤ m) :
    SplitMetacyclicGroup.action 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm) =
      SemidirectProduct.signInvAction (dyadicSignChar m hm) := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  refine MonoidHom.ext fun y ↦ MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
  rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val]
  by_cases hy : dyadicSignChar m hm y = 1
  · obtain ⟨t, ht⟩ := (dyadicSignChar_eq_one_iff m hm y).mp hy
    have hsq : negOneUnitThree ^ (2 : ℤ) = 1 := by rw [negOneUnitThree_def]; decide
    have hu1 : negOneUnitThree ^ ((Multiplicative.toAdd y).val : ℤ) = 1 := by
      rw [ht, Nat.cast_mul, Nat.cast_ofNat, zpow_mul, hsq, one_zpow]
    rw [hu1, Units.val_one, one_mul,
      SemidirectProduct.signInvAction_apply_of_eq_one (dyadicSignChar m hm) hy, MulAut.one_apply]
  · have hodd : Odd (Multiplicative.toAdd y).val :=
      Nat.not_even_iff_odd.mp fun hev ↦
        hy ((dyadicSignChar_eq_one_iff m hm y).mpr (even_iff_two_dvd.mp hev))
    obtain ⟨t, ht⟩ := hodd
    have hsq : negOneUnitThree ^ (2 : ℤ) = 1 := by rw [negOneUnitThree_def]; decide
    have hu_neg : negOneUnitThree ^ ((Multiplicative.toAdd y).val : ℤ) = negOneUnitThree := by
      rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zpow_add, zpow_mul,
        hsq, one_zpow, one_mul, zpow_one]
    rw [hu_neg, val_negOneUnitThree, neg_one_mul,
      SemidirectProduct.signInvAction_apply_of_ne_one (dyadicSignChar m hm) hy]
    rfl

private lemma action_dyadicThreeMetacyclic_apply (m : ℕ) (hm : 1 ≤ m)
    (y : Multiplicative (ZMod (2 ^ m))) (x : Multiplicative (ZMod 3)) :
    SplitMetacyclicGroup.action 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm) y x =
      SemidirectProduct.signInvAction (dyadicSignChar m hm) y x := by
  rw [action_dyadicThreeMetacyclic_eq]

private def dyadicThreeSignInvEquiv (m : ℕ) (hm : 1 ≤ m) :
    dyadicThreeMetacyclic m hm ≃*
      Multiplicative (ZMod 3) ⋊[SemidirectProduct.signInvAction (dyadicSignChar m hm)]
        Multiplicative (ZMod (2 ^ m)) where
  toFun g := ⟨g.left, g.right⟩
  invFun g := ⟨g.left, g.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    refine SemidirectProduct.ext ?_ rfl
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, action_dyadicThreeMetacyclic_apply]

private lemma card_dyadicSignChar_eq_one_eq_ne_one (m : ℕ) (hm : 1 ≤ m) :
    Nat.card {h : Multiplicative (ZMod (2 ^ m)) // dyadicSignChar m hm h = 1} =
      Nat.card {h : Multiplicative (ZMod (2 ^ m)) // dyadicSignChar m hm h ≠ 1} := by
  let g₀ : Multiplicative (ZMod (2 ^ m)) := Multiplicative.ofAdd 1
  have hg₀ : dyadicSignChar m hm g₀ = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2) 1) = _
    rw [map_one]
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine Nat.card_congr
    { toFun := fun h ↦ ⟨h.1 * g₀, by rw [map_mul, h.2, one_mul, hg₀]; exact hne⟩
      invFun := fun h ↦ ⟨h.1 * g₀⁻¹, by
        rw [map_mul, map_inv, hg₀]
        have hch : dyadicSignChar m hm h.1 = Multiplicative.ofAdd 1 :=
          (eq_one_or_ofAdd_one_zmod_two _).resolve_left h.2
        rw [hch]
        have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 :=
          inv_eq_of_mul_eq_one_right h11
        rw [hinv, h11]⟩
      left_inv := fun h ↦ Subtype.ext (mul_inv_cancel_right h.1 g₀)
      right_inv := fun h ↦ Subtype.ext (inv_mul_cancel_right h.1 g₀) }

private lemma card_dyadicSignChar_eq_one (m : ℕ) (hm : 1 ≤ m) :
    Nat.card {h : Multiplicative (ZMod (2 ^ m)) // dyadicSignChar m hm h = 1} = 2 ^ (m - 1) := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  let H := Multiplicative (ZMod (2 ^ m))
  let e : {h : H // dyadicSignChar m hm h = 1} ⊕ {h : H // dyadicSignChar m hm h ≠ 1} ≃ H :=
    Equiv.sumCompl (fun h : H ↦ dyadicSignChar m hm h = 1)
  have hsum := Nat.card_congr e
  dsimp only [H] at hsum
  have hcardH : Nat.card (Multiplicative (ZMod (2 ^ m))) = 2 ^ m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [Nat.card_sum, ← card_dyadicSignChar_eq_one_eq_ne_one m hm, hcardH] at hsum
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hm]
  omega

/-- For every $m \ge 1$, `dyadicThreeMetacyclic m hm` has prime-power Frobenius spectrum
$\{1, 2\}$. -/
theorem primePowerFrobeniusSpectrum_dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) :
    primePowerFrobeniusSpectrum (dyadicThreeMetacyclic m hm) = {1, 2} := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  let H := Multiplicative (ZMod (2 ^ m))
  let χ := dyadicSignChar m hm
  have hexp_eq := exponent_dyadicThreeMetacyclic m hm
  have hfq_two_pow : ∀ {s : ℕ}, 1 ≤ s → s ≤ m →
      frobeniusQuotient (dyadicThreeMetacyclic m hm) (2 ^ s) = if s = m then 2 else 1 := by
    intro s hs1 hs2
    have hN : Monoid.exponentType (Multiplicative (ZMod 3)) (2 ^ s) = 1 := by
      rw [Monoid.exponentType_multiplicative_zmod]
      exact ((by decide : Nat.Coprime 2 3).pow_left s).gcd_eq_one
    have hcardN : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [frobeniusQuotient_def, (dyadicThreeSignInvEquiv m hm).exponentType_eq,
      SemidirectProduct.exponentType_signInvAction, hN, hcardN]
    by_cases hsm : s = m
    · subst hsm
      rw [ite_eq_left rfl]
      have huniv : Monoid.powSolSet (2 ^ s) H = Set.univ := by
        ext h
        simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
        have hcardH : Nat.card H = 2 ^ s := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        simpa only [hcardH] using pow_card_eq_one' (x := h)
      have h1 : Nat.card {h : H // h ∈ Monoid.powSolSet (2 ^ s) H ∧ χ h = 1} = 2 ^ (s - 1) := by
        rw [← card_dyadicSignChar_eq_one s hm]
        exact Nat.card_congr
          { toFun := fun x ↦ ⟨x.1, x.2.2⟩
            invFun := fun x ↦ ⟨x.1, huniv ▸ Set.mem_univ _, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have h2 : Nat.card {h : H // h ∈ Monoid.powSolSet (2 ^ s) H ∧ χ h ≠ 1} = 2 ^ (s - 1) := by
        rw [← card_dyadicSignChar_eq_one s hm, card_dyadicSignChar_eq_one_eq_ne_one s hm]
        exact Nat.card_congr
          { toFun := fun x ↦ ⟨x.1, x.2.2⟩
            invFun := fun x ↦ ⟨x.1, huniv ▸ Set.mem_univ _, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, h2, one_mul, show 2 ^ (s - 1) + 3 * 2 ^ (s - 1) = 2 * (2 * 2 ^ (s - 1)) by ring,
        ← pow_succ', Nat.sub_add_cancel hm, mul_comm 2 (2 ^ s),
        Nat.mul_div_cancel_left _ (pow_pos two_pos s)]
    · rw [ite_eq_right hsm]
      have hall : ∀ h : H, h ∈ Monoid.powSolSet (2 ^ s) H → χ h = 1 := fun h hh ↦ by
        rw [Monoid.mem_powSolSet_iff] at hh
        have h0 : ((2 ^ s : ℕ) : ZMod (2 ^ m)) * Multiplicative.toAdd h = 0 := by
          have hpow := congrArg Multiplicative.toAdd hh
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at hpow
          exact hpow
        have hdvd : 2 ^ m ∣ 2 ^ s * (Multiplicative.toAdd h).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          exact h0
        have hs1_le : s + 1 ≤ m := by omega
        have h2s1 : 2 ^ (s + 1) ∣ 2 ^ s * (Multiplicative.toAdd h).val :=
          (Nat.pow_dvd_pow 2 hs1_le).trans hdvd
        rw [pow_succ] at h2s1
        have h2val : 2 ∣ (Multiplicative.toAdd h).val :=
          (Nat.mul_dvd_mul_iff_left (pow_pos two_pos s)).mp h2s1
        exact (dyadicSignChar_eq_one_iff m hm h).mpr h2val
      have hemp : IsEmpty {h : H // h ∈ Monoid.powSolSet (2 ^ s) H ∧ χ h ≠ 1} :=
        ⟨fun x ↦ x.2.2 (hall x.1 x.2.1)⟩
      have hcard1 :
          Nat.card {h : H // h ∈ Monoid.powSolSet (2 ^ s) H ∧ χ h = 1} = 2 ^ s := by
        have heq : Nat.card {h : H // h ∈ Monoid.powSolSet (2 ^ s) H ∧ χ h = 1} =
            Monoid.exponentType H (2 ^ s) := by
          rw [Monoid.exponentType_def]
          exact Nat.card_congr
            { toFun := fun x ↦ ⟨x.1, x.2.1⟩
              invFun := fun x ↦ ⟨x.1, x.2, hall x.1 x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [heq, Monoid.exponentType_multiplicative_zmod, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hs2)]
      rw [@Nat.card_of_isEmpty _ hemp, mul_zero, add_zero, hcard1, one_mul,
        Nat.div_self (pow_pos two_pos s)]
  have hfq_three : frobeniusQuotient (dyadicThreeMetacyclic m hm) 3 = 1 := by
    have hN : Monoid.exponentType (Multiplicative (ZMod 3)) 3 = 3 := by
      rw [Monoid.exponentType_multiplicative_zmod, Nat.gcd_self]
    have hcardN : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hpow3 : ∀ h : H, h ∈ Monoid.powSolSet 3 H → h = 1 := fun h hh ↦ by
      rw [Monoid.mem_powSolSet_iff] at hh
      have h3 : orderOf h ∣ 3 := orderOf_dvd_of_pow_eq_one hh
      have h2m : orderOf h ∣ 2 ^ m := by
        have := orderOf_dvd_natCard h
        rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
      have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3 h2m))
    have h1_unit : {h : H // h ∈ Monoid.powSolSet 3 H ∧ χ h = 1} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by simp, map_one χ⟩
        left_inv := fun x ↦ Subtype.ext (hpow3 x.1 x.2.1).symm
        right_inv := fun _ ↦ rfl }
    have hemp : IsEmpty {h : H // h ∈ Monoid.powSolSet 3 H ∧ χ h ≠ 1} :=
      ⟨fun x ↦ x.2.2 (by rw [hpow3 x.1 x.2.1, map_one])⟩
    rw [frobeniusQuotient_def, (dyadicThreeSignInvEquiv m hm).exponentType_eq,
      SemidirectProduct.exponentType_signInvAction, hN, hcardN, Nat.card_congr h1_unit,
      Nat.card_unique, @Nat.card_of_isEmpty _ hemp, mul_one, mul_zero, add_zero,
      Nat.div_self (by decide)]
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hdvd, rfl⟩
    rw [hexp_eq] at hdvd
    rcases hn with rfl | hn
    · left; exact frobeniusQuotient_one _
    · obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hp_dvd : p ∣ 3 * 2 ^ m := (dvd_pow_self p hk_pos.ne').trans hdvd
      rcases hp.dvd_mul.mp hp_dvd with hp3 | hp2m
      · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
        subst hp_eq
        have hcop : Nat.Coprime (3 ^ k) (2 ^ m) := (by decide : Nat.Coprime 3 2).pow k m
        have hk3 : 3 ^ k ∣ 3 ^ 1 := by
          simpa only [pow_one] using hcop.dvd_of_dvd_mul_right hdvd
        have hk1 : k = 1 := by
          have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hk3
          omega
        subst hk1
        left; simpa only [pow_one] using hfq_three
      · have hp_eq : p = 2 :=
          (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2m)
        subst hp_eq
        have hcop : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
        have hk2m : 2 ^ k ∣ 2 ^ m := hcop.dvd_of_dvd_mul_left hdvd
        have hkm : k ≤ m := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hk2m
        rw [hfq_two_pow hk_pos hkm]
        split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one _⟩
    · refine ⟨2 ^ m, Or.inr (Nat.prime_two.isPrimePow.pow (by omega)), ?_, ?_⟩
      · rw [hexp_eq]; exact dvd_mul_left (2 ^ m) 3
      · rw [hfq_two_pow hm le_rfl, ite_eq_left rfl]

/-- For every $m \ge 1$, `dyadicThreeMetacyclic m hm` has maximum prime-power Frobenius
quotient $2$. -/
theorem maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic (m : ℕ) (hm : 1 ≤ m) :
    maxPrimePowerFrobeniusQuotient (dyadicThreeMetacyclic m hm) = 2 := by
  rw [maxPrimePowerFrobeniusQuotient_def, primePowerFrobeniusSpectrum_dyadicThreeMetacyclic m hm,
    sSup_pair_one_eq (by decide)]

/-- For every $m \ge 1$, `dyadicThreeMetacyclic m hm` is generated by elements $a, b$
satisfying $a^{2^m} = b^3 = 1$, $\mathrm{ord}(a) = 2^m$, $\mathrm{ord}(b) = 3$, and
$a^{-1} b a = b^{-1}$. -/
theorem dyadicThreeMetacyclic_exists_generators_relations (m : ℕ) (hm : 1 ≤ m) :
    ∃ a b : dyadicThreeMetacyclic m hm,
      orderOf a = 2 ^ m ∧ orderOf b = 3 ∧
      a ^ (2 ^ m) = 1 ∧ b ^ 3 = 1 ∧
      a⁻¹ * b * a = b⁻¹ ∧
      Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) = ⊤ := by
  have hz : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  let a : dyadicThreeMetacyclic m hm :=
    SplitMetacyclicGroup.s 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)
  let b : dyadicThreeMetacyclic m hm :=
    SplitMetacyclicGroup.a 3 (2 ^ m) negOneUnitThree (negOneUnitThree_pow hm)
  have ha_ord : orderOf a = 2 ^ m := by
    dsimp only [a]
    rw [SplitMetacyclicGroup.s_def, orderOf_injective _ SemidirectProduct.inr_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hb_ord : orderOf b = 3 := by
    dsimp only [b]
    rw [SplitMetacyclicGroup.a_def, orderOf_injective _ SemidirectProduct.inl_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hconj_s : a * b * a⁻¹ = b⁻¹ := by
    have h1 := SplitMetacyclicGroup.conj_s_inl 3 (2 ^ m) negOneUnitThree
      (negOneUnitThree_pow hm) 1
    rw [← SplitMetacyclicGroup.a_def, mul_one, val_negOneUnitThree] at h1
    change a * b * a⁻¹ = _ at h1
    rw [h1]
    have hb_eq : b = SemidirectProduct.inl (φ := SplitMetacyclicGroup.action 3 (2 ^ m)
        negOneUnitThree (negOneUnitThree_pow hm)) (Multiplicative.ofAdd (1 : ZMod 3)) :=
      SplitMetacyclicGroup.a_def _ _ _ _
    rw [hb_eq, ← map_inv]
    rfl
  have ha2_comm : a ^ 2 * b = b * a ^ 2 := by
    calc a ^ 2 * b = a * (a * b * a⁻¹) * a := by rw [sq]; group
      _ = a * b⁻¹ * a := by rw [hconj_s]
      _ = (a * b * a⁻¹)⁻¹ * a ^ 2 := by rw [sq]; group
      _ = (b⁻¹)⁻¹ * a ^ 2 := by rw [hconj_s]
      _ = b * a ^ 2 := by rw [inv_inv]
  have hconj : a⁻¹ * b * a = b⁻¹ := by
    have hcomm : (a ^ 2)⁻¹ * b = b * (a ^ 2)⁻¹ := by
      calc (a ^ 2)⁻¹ * b = (a ^ 2)⁻¹ * (b * a ^ 2) * (a ^ 2)⁻¹ := by group
        _ = (a ^ 2)⁻¹ * (a ^ 2 * b) * (a ^ 2)⁻¹ := by rw [ha2_comm]
        _ = b * (a ^ 2)⁻¹ := by group
    have hleft : a⁻¹ * b * a = (a * ((a ^ 2)⁻¹ * b) * a) := by
      rw [sq]
      group
    rw [hleft, hcomm]
    calc a * (b * (a ^ 2)⁻¹) * a = a * b * (a⁻¹ * a⁻¹) * a := by rw [sq]; group
      _ = a * b * a⁻¹ := by group
      _ = b⁻¹ := hconj_s
  have hgen : Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have ha_mem : a ∈ Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) :=
      Subgroup.subset_closure (by simp)
    have hb_mem : b ∈ Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) :=
      Subgroup.subset_closure (by simp)
    have hsplit : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
      refine SemidirectProduct.ext ?_ ?_ <;> simp
    rw [hsplit]
    have hleft : SemidirectProduct.inl g.left ∈
        Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) := by
      have hz_mem : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action 3 (2 ^ m)
          negOneUnitThree (negOneUnitThree_pow hm)) g.left ∈ Subgroup.zpowers b := by
        have hb_eq : b = SemidirectProduct.inl (φ := SplitMetacyclicGroup.action 3 (2 ^ m)
            negOneUnitThree (negOneUnitThree_pow hm)) (Multiplicative.ofAdd (1 : ZMod 3)) :=
          SplitMetacyclicGroup.a_def _ _ _ _
        rw [hb_eq, Subgroup.mem_zpowers_iff]
        refine ⟨ZMod.cast (Multiplicative.toAdd g.left), ?_⟩
        rw [← SemidirectProduct.inl.map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul]
      exact Subgroup.zpowers_le.mpr hb_mem hz_mem
    have hright : SemidirectProduct.inr g.right ∈
        Subgroup.closure ({a, b} : Set (dyadicThreeMetacyclic m hm)) := by
      have hz_mem : SemidirectProduct.inr (φ := SplitMetacyclicGroup.action 3 (2 ^ m)
          negOneUnitThree (negOneUnitThree_pow hm)) g.right ∈ Subgroup.zpowers a := by
        have ha_eq : a = SemidirectProduct.inr (φ := SplitMetacyclicGroup.action 3 (2 ^ m)
            negOneUnitThree (negOneUnitThree_pow hm))
            (Multiplicative.ofAdd (1 : ZMod (2 ^ m))) :=
          SplitMetacyclicGroup.s_def _ _ _ _
        rw [ha_eq, Subgroup.mem_zpowers_iff]
        refine ⟨ZMod.cast (Multiplicative.toAdd g.right), ?_⟩
        rw [← SemidirectProduct.inr.map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul]
      exact Subgroup.zpowers_le.mpr ha_mem hz_mem
    exact mul_mem hleft hright
  exact ⟨a, b, ha_ord, hb_ord, orderOf_dvd_iff_pow_eq_one.mp (by rw [ha_ord]),
    orderOf_dvd_iff_pow_eq_one.mp (by rw [hb_ord]), hconj, hgen⟩

/-- Universal recognition isomorphism for `dyadicThreeMetacyclic m hm`: any finite group
$G$ of order $3 \cdot 2^m$ ($m \ge 1$) containing elements $a, b$ with $\mathrm{ord}(a) = 2^m$,
$\mathrm{ord}(b) = 3$, and $a^{-1} b a = b^{-1}$ is isomorphic to
`dyadicThreeMetacyclic m hm`. -/
theorem dyadicThreeMetacyclic_nonempty_mulEquiv {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hm : 1 ≤ m) {a b : G} (ha : orderOf a = 2 ^ m) (hb : orderOf b = 3)
    (hconj : a⁻¹ * b * a = b⁻¹) (hcard : Nat.card G = 3 * 2 ^ m) :
    Nonempty (G ≃* dyadicThreeMetacyclic m hm) := by
  have ha'_ord : orderOf a⁻¹ = 2 ^ m := (orderOf_inv a).trans ha
  have hconj' : a⁻¹ * b * (a⁻¹)⁻¹ =
      b ^ (ZMod.cast ((negOneUnitThree : (ZMod 3)ˣ) : ZMod 3) : ℤ) := by
    rw [inv_inv, hconj, val_negOneUnitThree]
    have hcast : (ZMod.cast (-1 : ZMod 3) : ℤ) = 2 := by decide
    rw [hcast, zpow_ofNat]
    have hb3 : b ^ 3 = 1 := by rw [← hb, pow_orderOf_eq_one]
    calc b⁻¹ = b⁻¹ * b ^ 3 := by rw [hb3, mul_one]
      _ = b ^ 2 := by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; group
  have hdisj : Subgroup.zpowers b ⊓ Subgroup.zpowers a⁻¹ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have hxb : orderOf x ∣ 3 := by
      have hdvd := orderOf_dvd_natCard (⟨x, hx.1⟩ : Subgroup.zpowers b)
      rw [Subgroup.orderOf_mk, Nat.card_zpowers, hb] at hdvd
      exact hdvd
    have hxa : orderOf x ∣ 2 ^ m := by
      have hdvd := orderOf_dvd_natCard (⟨x, hx.2⟩ : Subgroup.zpowers a⁻¹)
      rw [Subgroup.orderOf_mk, Nat.card_zpowers, ha'_ord] at hdvd
      exact hdvd
    have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
    have hx1 : orderOf x = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hxb hxa)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hx1)
  exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder (by decide : 3 ≠ 0) (pow_ne_zero m two_ne_zero)
    (negOneUnitThree_pow hm) hb ha'_ord hconj' hdisj hcard).symm⟩

/-- Frobenius spectrum and least-prime properties of a finite group isomorphic to
`(C_3 ⋊ C_{2^m}) × C_t` with $\gcd(t, 6) = 1$. -/
theorem dyadicThreeMetacyclic_prod_zmod_props {G : Type*} [Group G]
    {q m t : ℕ} (hq : q.Prime) (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → q ≤ p)
    (hm : 1 ≤ m) (ht : 1 ≤ t) (ht_cop6 : Nat.Coprime t 6)
    (e : G ≃* dyadicThreeMetacyclic m hm × Multiplicative (ZMod t)) :
    q = 2 ∧ primePowerFrobeniusSpectrum G = {1, 2} ∧
      maxPrimePowerFrobeniusQuotient G = 2 := by
  have : NeZero t := ⟨by omega⟩
  have hcard_G : Nat.card G = (3 * 2 ^ m) * t := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, natCard_dyadicThreeMetacyclic m hm,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h2_dvd : 2 ∣ Nat.card G := by
    rw [hcard_G]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : m ≠ 0)) 3) t
  have hq2 : q = 2 := le_antisymm (hq_min 2 Nat.prime_two h2_dvd) hq.two_le
  have hcop : Nat.Coprime (Nat.card (dyadicThreeMetacyclic m hm))
      (Nat.card (Multiplicative (ZMod t))) := by
    rw [natCard_dyadicThreeMetacyclic m hm, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have h3 : Nat.Coprime 3 t := (ht_cop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    have h2 : Nat.Coprime 2 t := (ht_cop6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    exact h3.mul_left (h2.pow_left m)
  refine ⟨hq2, ?_, ?_⟩
  · rw [mulEquiv_primePowerFrobeniusSpectrum_eq e,
      primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic hcop,
      primePowerFrobeniusSpectrum_dyadicThreeMetacyclic m hm]
  · rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
      maxPrimePowerFrobeniusQuotient_prod_of_coprime_isCyclic hcop,
      maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic m hm]

end Papers.arxiv_2502_06400

end
