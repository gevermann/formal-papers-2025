module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14169.Defs
public import Papers.arxiv_2508_14169.GroupStructure
public import Papers.arxiv_2508_14169.ModelEquiv
public import Papers.arxiv_2508_14169.RationalWedderburn

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Maximal Abelian Centralizers, Structural Isomorphisms, and Normal Cyclic Subgroups

This module formalizes the structure of $C_\Gamma(\Gamma')$, $Z(\Gamma)$, and
$\Omega_2(\Gamma : \Gamma')$ for $\Gamma \in \{G(n, m, \ell), H(n, m, \ell)\}$ with
$2 \le \ell < m < n$ from Section 4 of Margolis and Sakurai (`arXiv:2508.14169v1`) under standard
Lean axioms:

1. **Abelian maximal subgroups and derived indices**: coordinate-parity characterizations of
   $C_G(G')$ and $C_H(H')$, commutativity, index $2$, and $[G : G'] = [H : H'] = 2^{n + m}$.
2. **Explicit `AbProd` and cross-group isomorphisms**:
   $C_G(G') \simeq C_{2^n} \times C_{2^{m - 1}} \times C_{2^\ell}$,
   $C_H(H') \simeq C_{2^{n - 1}} \times C_{2^m} \times C_{2^\ell}$,
   $Z(G) \simeq Z(H) \simeq C_{2^{n - 1}} \times C_{2^{m - 1}} \times C_2$,
   $\Omega_2(G : G') \simeq \Omega_2(H : H') \simeq C_2 \times C_2 \times C_{2^\ell}$, and
   $\Omega_2(G : G') \cap Z(G) \simeq \Omega_2(H : H') \cap Z(H) \simeq
   C_2 \times C_2 \times C_2$.
3. **Normal cyclic subgroups inside $C_\Gamma(\Gamma')$**: for cyclic $K \le C_\Gamma(\Gamma')$,
   $K \trianglelefteq \Gamma \iff K \le Z(\Gamma) \lor K \le \Omega_2(\Gamma : \Gamma')$.

## Main declarations

* `Papers.arxiv_2508_14169.centralizerCommutatorGroupGEquiv`,
  `Papers.arxiv_2508_14169.centralizerCommutatorGroupHEquiv`,
  `Papers.arxiv_2508_14169.centerGroupGEquivCenterGroupH`,
  `Papers.arxiv_2508_14169.omegaRelCommutatorGroupGEquivGroupH`,
  `Papers.arxiv_2508_14169.omegaRelInfCenterGroupGEquivGroupH`
* `Papers.arxiv_2508_14169.normal_iff_le_center_or_le_omegaRel_groupG`,
  `Papers.arxiv_2508_14169.normal_iff_le_center_or_le_omegaRel_groupH`

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`; `\label{lem:normalGH}`,
  lines 1138–1203; subgroup identifications in `\label{lem:diff}`, lines 1228–1232, 1295–1298,
  1330–1336).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2508_14169

/-! ### 1. Arithmetic and `ZMod` Helpers -/

section Helpers

private lemma not_even_zmod_one_val {k : ℕ} (hk : 1 ≤ k) : ¬ Even (1 : ZMod (2 ^ k)).val := by
  have : Fact (1 < 2 ^ k) := ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩
  simp [ZMod.val_one]

private lemma zmod_two_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (2 : ZMod (2 ^ ℓ)) ≠ 0 := by
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  have hlt : 2 < 2 ^ ℓ := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1 < ℓ)
  intro h; have hv := congrArg ZMod.val h
  rw [show (2 : ZMod (2 ^ ℓ)) = ((2 : ℕ) : ZMod (2 ^ ℓ)) from rfl,
    ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
  omega

private lemma zmodParitySign_mul_eq_one_iff {a b ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (x : ZMod (2 ^ a)) (y : ZMod (2 ^ b)) :
    zmodParitySign a ℓ x * zmodParitySign b ℓ y = 1 ↔ (Even x.val ↔ Even y.val) := by
  have hneg : (-1 : ZMod (2 ^ ℓ)) ≠ 1 := fun heq ↦ zmod_two_ne_zero hℓ
    (by calc (2 : ZMod (2 ^ ℓ)) = 1 - (-1) := by ring
          _ = 0 := by rw [heq, sub_self])
  simp only [zmodParitySign_def]
  by_cases hx : Even x.val <;> by_cases hy : Even y.val <;> simp [hx, hy, hneg]

private lemma zmod_even_of_two_mul_eq_zero {k : ℕ} (hk : 2 ≤ k) {x : ZMod (2 ^ k)}
    (hx : 2 * x = 0) : Even x.val := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hv := congrArg ZMod.val hx
  rw [show (2 : ZMod (2 ^ k)) * x = ((2 * x.val : ℕ) : ZMod (2 ^ k)) by simp,
    ZMod.val_natCast, ZMod.val_zero] at hv
  have hdvd4 : 4 ∣ 2 ^ k := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    rw [pow_add]; exact dvd_mul_left 4 _
  rcases dvd_trans hdvd4 (Nat.dvd_of_mod_eq_zero hv) with ⟨q, hq⟩
  exact ⟨q, by omega⟩

private lemma zmod_val_eq_zero_or_half_of_two_mul_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {x : ZMod (2 ^ k)} (hx : 2 * x = 0) :
    x.val = 0 ∨ x.val = 2 ^ (k - 1) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hlt : x.val < 2 ^ k := ZMod.val_lt x
  have h2pow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hv := congrArg ZMod.val hx
  rw [show (2 : ZMod (2 ^ k)) * x = ((2 * x.val : ℕ) : ZMod (2 ^ k)) by simp,
    ZMod.val_natCast, ZMod.val_zero] at hv
  rcases Nat.dvd_of_mod_eq_zero hv with ⟨c, hc⟩
  have hc_lt : c < 2 := by nlinarith
  interval_cases c
  · left; omega
  · right; nlinarith

private lemma zmod_two_mul_inj {k : ℕ} (hk : 1 ≤ k) {a b : ZMod (2 ^ (k - 1))}
    (h : ((2 * a.val : ℕ) : ZMod (2 ^ k)) = ((2 * b.val : ℕ) : ZMod (2 ^ k))) : a = b := by
  have : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero (k - 1) (by decide)⟩
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have h2pow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have ha : 2 * a.val < 2 ^ k := by have := ZMod.val_lt a; omega
  have hb : 2 * b.val < 2 ^ k := by have := ZMod.val_lt b; omega
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact ZMod.val_injective _ (by omega)

private lemma card_abProd_two (a b c : ℕ) :
    Fintype.card (AbProd 2 a b c) = 2 ^ (a + b + c) := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  change Fintype.card (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b)) ×
    Multiplicative (ZMod (2 ^ c))) = 2 ^ (a + b + c)
  simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]
  rw [← pow_add, ← pow_add, add_assoc]

private noncomputable def abProdTwoMulEquivOfInj {A : Type*} [CommGroup A] [Fintype A]
    {a b c : ℕ} (hcard : Fintype.card A = 2 ^ (a + b + c))
    (g₁ g₂ g₃ : A) (hg₁ : g₁ ^ (2 ^ a) = 1) (hg₂ : g₂ ^ (2 ^ b) = 1) (hg₃ : g₃ ^ (2 ^ c) = 1)
    (hinj : Function.Injective (fun u : AbProd 2 a b c ↦
      g₁ ^ u.1.toAdd.val * g₂ ^ u.2.1.toAdd.val * g₃ ^ u.2.2.toAdd.val)) :
    AbProd 2 a b c ≃* A := by
  have hpow : ∀ {k : ℕ} (g : A), g ^ (2 ^ k) = 1 → ∀ x y : ZMod (2 ^ k),
      g ^ (x + y).val = g ^ x.val * g ^ y.val := fun {k} g hg x y ↦ by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    rw [ZMod.val_add]
    conv_rhs => rw [← pow_add, ← Nat.mod_add_div (x.val + y.val) (2 ^ k), pow_add, pow_mul,
      hg, one_pow, mul_one]
  let φ : AbProd 2 a b c →* A :=
    { toFun := fun u ↦ g₁ ^ u.1.toAdd.val * g₂ ^ u.2.1.toAdd.val * g₃ ^ u.2.2.toAdd.val
      map_one' := by
        change g₁ ^ (0 : ZMod (2 ^ a)).val * g₂ ^ (0 : ZMod (2 ^ b)).val *
          g₃ ^ (0 : ZMod (2 ^ c)).val = 1; simp
      map_mul' := fun u v ↦ by
        change g₁ ^ (u.1.toAdd + v.1.toAdd).val * g₂ ^ (u.2.1.toAdd + v.2.1.toAdd).val *
          g₃ ^ (u.2.2.toAdd + v.2.2.toAdd).val = _
        rw [hpow g₁ hg₁, hpow g₂ hg₂, hpow g₃ hg₃]; ac_rfl }
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, (card_abProd_two a b c).trans hcard.symm⟩)

private lemma exists_nat_pow_of_mem_zpowers {Γ : Type*} [Group Γ] [Finite Γ] {z g : Γ}
    (hg : g ∈ Subgroup.zpowers z) : ∃ t : ℕ, z ^ t = g := by
  rcases hg with ⟨k, rfl⟩
  have hpos : 0 < orderOf z := orderOf_pos z
  refine ⟨(k % (orderOf z : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos.ne')),
    zpow_mod_orderOf]

end Helpers

/-! ### 2. Subgroup Identifications and `AbProd` Isomorphisms for `GroupG` and `GroupH` -/

section SubgroupIdentifications

private def abProdSwap12 (p a b c : ℕ) : AbProd p a b c ≃* AbProd p b a c where
  toFun u := (u.2.1, u.1, u.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma mem_centralizer_zpowers_iff {Γ : Type*} [Group Γ] (z g : Γ) :
    g ∈ Subgroup.centralizer (Subgroup.zpowers z : Set Γ) ↔ z * g = g * z := by
  simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
  exact ⟨fun hg ↦ hg z ⟨1, zpow_one z⟩,
    fun hc x ⟨k, hk⟩ ↦ hk ▸ ((show Commute z g from hc).zpow_left k).eq⟩

/-- The centralizer $C_G(G')$ is a normal subgroup of $G(n, m, \ell)$. -/
theorem normal_centralizer_commutator_groupG (n m ℓ : ℕ) :
    (Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))).Normal :=
  inferInstance

/-- The centralizer $C_H(H')$ is a normal subgroup of $H(n, m, \ell)$. -/
theorem normal_centralizer_commutator_groupH (n m ℓ : ℕ) :
    (Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))).Normal :=
  inferInstance

/-- Derived-quotient index $[G : G'] = 2^{n + m}$ when $2 \le \ell < m < n$. -/
theorem index_commutator_groupG {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (_root_.commutator (GroupG n m ℓ)).index = 2 ^ (n + m) := by
  have hmul := Subgroup.index_mul_card (_root_.commutator (GroupG n m ℓ))
  rw [natCard_groupG (by omega) (by omega), pow_add, commutator_groupG_eq_zpowers,
    Nat.card_zpowers, orderOf_genZ (by omega) (by omega) (by omega)] at hmul
  rw [commutator_groupG_eq_zpowers]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) ℓ) hmul

/-- Derived-quotient index $[H : H'] = 2^{n + m}$ when $2 \le \ell < m < n$. -/
theorem index_commutator_groupH {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (_root_.commutator (GroupH n m ℓ)).index = 2 ^ (n + m) := by
  have hmul := Subgroup.index_mul_card (_root_.commutator (GroupH n m ℓ))
  rw [natCard_groupH (by omega) (by omega), pow_add, commutator_groupH_eq_zpowers,
    Nat.card_zpowers, orderOf_genC (by omega) (by omega) (by omega)] at hmul
  rw [commutator_groupH_eq_zpowers]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) ℓ) hmul

/-- An element $g \in G(n, m, \ell)$ lies in $C_G(G')$ if and only if its $x$- and $y$-exponents
in `ModelG` have the same parity, when $2 \le \ell$ and $1 \le n, m$. -/
theorem mem_centralizer_commutator_groupG_iff {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (g : GroupG n m ℓ) :
    g ∈ Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) ↔
      (Even (equivModelG hn hm g).xExp.val ↔ Even (equivModelG hn hm g).yExp.val) := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [commutator_groupG_eq_zpowers, mem_centralizer_zpowers_iff]
  refine ⟨fun hcomm ↦ ?_, fun hpar ↦ ?_⟩
  · have h := congrArg (equivModelG hn hm) hcomm
    rw [map_mul, map_mul, mul_modelG_apply hn hm, mul_modelG_apply hn hm, equivModelG_genZ] at h
    have hz := congrArg ModelG.zExp h
    simp only [modelGMul_zExp, parityBit_zero, zmodParitySign_zero, mul_zero, zero_mul,
      zero_add, mul_one, one_mul] at hz
    exact (zmodParitySign_mul_eq_one_iff hℓ _ _).mp (add_right_cancel (hz.trans (add_comm _ _)))
  · apply (equivModelG hn hm).injective
    rw [map_mul, map_mul, mul_modelG_apply hn hm, mul_modelG_apply hn hm, equivModelG_genZ]
    have hs := (zmodParitySign_mul_eq_one_iff hℓ _ _).mpr hpar
    ext <;> simp [modelGMul_xExp, modelGMul_yExp, modelGMul_zExp, hs, add_comm]

/-- An element $g \in H(n, m, \ell)$ lies in $C_H(H')$ if and only if its $a$- and $b$-exponents
in `ModelH` have the same parity, when $2 \le \ell$ and $1 \le n, m$. -/
theorem mem_centralizer_commutator_groupH_iff {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (g : GroupH n m ℓ) :
    g ∈ Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) ↔
      (Even (equivModelH hn hm g).aExp.val ↔ Even (equivModelH hn hm g).bExp.val) := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [commutator_groupH_eq_zpowers, mem_centralizer_zpowers_iff]
  refine ⟨fun hcomm ↦ ?_, fun hpar ↦ ?_⟩
  · have h := congrArg (equivModelH hn hm) hcomm
    rw [map_mul, map_mul, mul_modelH_apply hn hm, mul_modelH_apply hn hm, equivModelH_genC] at h
    have hc := congrArg ModelH.cExp h
    simp only [modelHMul_cExp, parityBit_zero, zmodParitySign_zero, mul_zero, zero_mul,
      zero_add, mul_one, one_mul] at hc
    exact (zmodParitySign_mul_eq_one_iff hℓ _ _).mp (add_right_cancel (hc.trans (add_comm _ _)))
  · apply (equivModelH hn hm).injective
    rw [map_mul, map_mul, mul_modelH_apply hn hm, mul_modelH_apply hn hm, equivModelH_genC]
    have hs := (zmodParitySign_mul_eq_one_iff hℓ _ _).mpr hpar
    ext <;> simp [modelHMul_aExp, modelHMul_bExp, modelHMul_cExp, hs, add_comm]

/-- The centralizer $C_G(G')$ is abelian when $2 \le \ell < m < n$. -/
theorem isMulCommutative_centralizer_commutator_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsMulCommutative
      (Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))) := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  refine ⟨⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext ?_⟩⟩
  have h1 := (mem_centralizer_commutator_groupG_iff hℓ hn hm g₁).mp hg₁
  have h2 := (mem_centralizer_commutator_groupG_iff hℓ hn hm g₂).mp hg₂
  set e := equivModelG (n := n) (m := m) (ℓ := ℓ) hn hm
  apply e.injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_modelG_apply hn hm,
    mul_modelG_apply hn hm]
  ext
  · simp [modelGMul_xExp, add_comm]
  · simp [modelGMul_yExp, add_comm]
  · simp only [modelGMul_zExp, zmodParitySign_def, parityBit_def, ← h1, ← h2]
    by_cases hu : Even (e g₁).xExp.val <;> by_cases hv : Even (e g₂).xExp.val <;>
      simp [hu, hv] <;> ring

/-- The centralizer $C_H(H')$ is abelian when $2 \le \ell < m < n$. -/
theorem isMulCommutative_centralizer_commutator_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsMulCommutative
      (Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))) := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  refine ⟨⟨fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ Subtype.ext ?_⟩⟩
  have h1 := (mem_centralizer_commutator_groupH_iff hℓ hn hm g₁).mp hg₁
  have h2 := (mem_centralizer_commutator_groupH_iff hℓ hn hm g₂).mp hg₂
  set e := equivModelH (n := n) (m := m) (ℓ := ℓ) hn hm
  apply e.injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_modelH_apply hn hm,
    mul_modelH_apply hn hm]
  ext
  · simp only [modelHMul_aExp, modelHCarry_def, add_comm (e g₁).bExp.val (e g₂).bExp.val]; ring
  · simp [modelHMul_bExp, add_comm]
  · simp only [modelHMul_cExp, zmodParitySign_def, parityBit_def, ← h1, ← h2]
    by_cases hu : Even (e g₁).aExp.val <;> by_cases hv : Even (e g₂).aExp.val <;>
      simp [hu, hv] <;> ring

private lemma zmod_castHom_two_eq_zero_iff_even {k : ℕ} (hk : 1 ≤ k) (x : ZMod (2 ^ k)) :
    ZMod.castHom (dvd_pow_self 2 (by omega : k ≠ 0)) (ZMod 2) x = 0 ↔ Even x.val := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff_even]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  interval_cases h : x.val
  · left; exact ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
  · right; exact ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm)

private lemma index_eq_two_of_hom_zmod2 {Γ : Type*} [Group Γ] {C : Subgroup Γ}
    (φ : Γ →* Multiplicative (ZMod 2)) (hker : φ.ker = C) (g₁ : Γ)
    (hg₁ : φ g₁ = Multiplicative.ofAdd 1) : C.index = 2 := by
  have hsurj : Function.Surjective φ := fun y ↦ by
    rcases zmod_two_eq_zero_or_one y.toAdd with hy0 | hy1
    · exact ⟨1, by rw [map_one, ← ofAdd_toAdd y, hy0, ofAdd_zero]⟩
    · exact ⟨g₁, by rw [hg₁, ← ofAdd_toAdd y, hy1]⟩
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective φ hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ (a = 0 ↔ b = 0) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

/-- The centralizer $C_G(G')$ has index $2$ in $G(n, m, \ell)$ when $2 \le \ell < m < n$. -/
theorem index_centralizer_commutator_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))).index = 2 := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let πN := ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2)
  let πM := ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2)
  let φ : GroupG n m ℓ →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (πN (equivModelG hn hm g).xExp + πM (equivModelG hn hm g).yExp)
      map_one' := by rw [map_one]; change Multiplicative.ofAdd (πN 0 + πM 0) = 1; simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [map_mul, mul_modelG_apply hn hm]
        simp only [modelGMul_xExp, modelGMul_yExp, map_add, ← ofAdd_add]; congr 1; ring }
  refine index_eq_two_of_hom_zmod2 φ (by
    ext g; rw [MonoidHom.mem_ker, mem_centralizer_commutator_groupG_iff hℓ hn hm]
    change Multiplicative.ofAdd (πN _ + πM _) = 1 ↔ _
    rw [ofAdd_eq_one, zmod_two_add_eq_zero_iff,
      zmod_castHom_two_eq_zero_iff_even hn, zmod_castHom_two_eq_zero_iff_even hm])
    (genX n m ℓ) (by
      change Multiplicative.ofAdd (πN (equivModelG hn hm (genX n m ℓ)).xExp + _) = _
      rw [equivModelG_genX, map_one, map_zero, add_zero])

/-- The centralizer $C_H(H')$ has index $2$ in $H(n, m, \ell)$ when $2 \le \ell < m < n$. -/
theorem index_centralizer_commutator_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))).index = 2 := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  let πN := ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2)
  let πM := ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2)
  have hcarry0 : ∀ j j' : ZMod (2 ^ m), πN (modelHCarry n m j j') = 0 := fun j j' ↦
    (zmod_castHom_two_eq_zero_iff_even hn _).mpr (even_val_modelHCarry hn hm j j')
  let φ : GroupH n m ℓ →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (πN (equivModelH hn hm g).aExp + πM (equivModelH hn hm g).bExp)
      map_one' := by rw [map_one]; change Multiplicative.ofAdd (πN 0 + πM 0) = 1; simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [map_mul, mul_modelH_apply hn hm]
        simp only [modelHMul_aExp, modelHMul_bExp, map_add, hcarry0, add_zero, ← ofAdd_add]
        congr 1; ring }
  refine index_eq_two_of_hom_zmod2 φ (by
    ext g; rw [MonoidHom.mem_ker, mem_centralizer_commutator_groupH_iff hℓ hn hm]
    change Multiplicative.ofAdd (πN _ + πM _) = 1 ↔ _
    rw [ofAdd_eq_one, zmod_two_add_eq_zero_iff,
      zmod_castHom_two_eq_zero_iff_even hn, zmod_castHom_two_eq_zero_iff_even hm])
    (genA n m ℓ) (by
      change Multiplicative.ofAdd (πN (equivModelH hn hm (genA n m ℓ)).aExp + _) = _
      rw [equivModelH_genA, map_one, map_zero, add_zero])

private lemma inv_mul_sq_and_conj_of_paper_rels {Γ : Type*} [Group Γ] (α β γ : Γ)
    (hβα : paperComm β α = γ) (hγα : paperComm γ α = (γ ^ 2)⁻¹)
    (hγβ : paperComm γ β = (γ ^ 2)⁻¹) :
    (α⁻¹ * β) ^ 2 = (α ^ 2)⁻¹ * β ^ 2 * γ⁻¹ ∧
      paperConj (α⁻¹ * β) α = (α⁻¹ * β) * γ ∧ paperConj γ α = γ⁻¹ := by
  have hcα : paperConj γ α = γ⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hγα
  have hcβ : paperConj γ β = γ⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hγβ
  have hβα_eq : β * α = α * β * γ := by rw [← hβα, paperComm_def]; group
  have hγα_eq : γ * α = α * γ⁻¹ := by rw [← hcα, paperConj_def]; group
  have hγβ_eq : γ * β = β * γ⁻¹ := by rw [← hcβ, paperConj_def]; group
  have hba_inv : β * α⁻¹ = α⁻¹ * β * γ := mul_right_cancel (b := α) (by
    calc β * α⁻¹ * α = α⁻¹ * (α * β * γ) * γ⁻¹ := by group
      _ = α⁻¹ * (β * α) * γ⁻¹ := by rw [hβα_eq]
      _ = α⁻¹ * β * (α * γ⁻¹) := by group
      _ = (α⁻¹ * β * γ) * α := by rw [← hγα_eq]; group)
  refine ⟨?_, ?_, hcα⟩
  · calc (α⁻¹ * β) ^ 2 = α⁻¹ * (β * α⁻¹) * β := by rw [sq]; group
      _ = α⁻¹ * α⁻¹ * β * (γ * β) := by rw [hba_inv]; group
      _ = (α ^ 2)⁻¹ * β ^ 2 * γ⁻¹ := by rw [hγβ_eq]; simp only [sq]; group
  · rw [paperConj_def]
    calc α⁻¹ * (α⁻¹ * β) * α = α⁻¹ * (α⁻¹ * (β * α)) := by group
      _ = (α⁻¹ * β) * γ := by rw [hβα_eq]; group

private lemma inv_mul_mem_centralizer_of_paper_rels {Γ : Type*} [Group Γ] {α β γ : Γ}
    (hcomm : _root_.commutator Γ = Subgroup.zpowers γ)
    (hγα : paperComm γ α = (γ ^ 2)⁻¹) (hγβ : paperComm γ β = (γ ^ 2)⁻¹) :
    α⁻¹ * β ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ) := by
  rw [hcomm, mem_centralizer_zpowers_iff]
  have hcα := paperConj_eq_inv_of_paperComm_eq_inv_sq hγα
  have hcβ := paperConj_eq_inv_of_paperComm_eq_inv_sq hγβ
  have hcα_left : α * γ * α⁻¹ = γ⁻¹ := by
    simpa [paperConj_def] using paperConj_inv_eq_inv_of_paperConj_eq_inv hcα
  have hγβ_inv : γ⁻¹ * β = β * γ := by
    calc γ⁻¹ * β = β * (paperConj γ β)⁻¹ := by rw [paperConj_def]; group
      _ = β * γ := by rw [hcβ, inv_inv]
  calc γ * (α⁻¹ * β) = α⁻¹ * (α * γ * α⁻¹) * β := by group
    _ = α⁻¹ * (γ⁻¹ * β) := by rw [hcα_left]; group
    _ = (α⁻¹ * β) * γ := by rw [hγβ_inv]; group

private lemma inv_mul_pow_two_pow_eq_one {Γ : Type*} [Group Γ] {α β γ : Γ} {r : ℕ} (hr : 1 ≤ r)
    (hβα : paperComm β α = γ) (hγα : paperComm γ α = (γ ^ 2)⁻¹) (hγβ : paperComm γ β = (γ ^ 2)⁻¹)
    (hαZ : α ^ 2 ∈ Subgroup.center Γ) (hβZ : β ^ 2 ∈ Subgroup.center Γ)
    (hab_pow : α ^ (2 ^ r) = β ^ (2 ^ r)) (hγ_pow : γ ^ (2 ^ (r - 1)) = 1) :
    (α⁻¹ * β) ^ (2 ^ r) = 1 := by
  obtain ⟨hsq, -, -⟩ := inv_mul_sq_and_conj_of_paper_rels α β γ hβα hγα hγβ
  have hexp : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hc1 : Commute ((α ^ 2)⁻¹) (β ^ 2) :=
    (Commute.symm (Subgroup.mem_center_iff.mp hαZ _)).inv_left
  have hc2 : Commute ((α ^ 2)⁻¹ * β ^ 2) (γ⁻¹) :=
    ((Commute.symm (Subgroup.mem_center_iff.mp hαZ _)).inv_left.mul_left
      (Commute.symm (Subgroup.mem_center_iff.mp hβZ _))).inv_right
  rw [hexp, pow_mul, hsq, hc2.mul_pow, hc1.mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← hexp,
    hab_pow, inv_mul_cancel, one_mul, inv_pow, hγ_pow, inv_one]

private lemma inv_genX_mul_genY_mem_centralizer (n m ℓ : ℕ) :
    (genX n m ℓ)⁻¹ * genY n m ℓ ∈
      Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) :=
  inv_mul_mem_centralizer_of_paper_rels (commutator_groupG_eq_zpowers n m ℓ)
    (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)

private lemma inv_genA_mul_genB_mem_centralizer (n m ℓ : ℕ) :
    (genA n m ℓ)⁻¹ * genB n m ℓ ∈
      Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) :=
  inv_mul_mem_centralizer_of_paper_rels (commutator_groupH_eq_zpowers n m ℓ)
    (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)

private lemma y_sq_mem_centralizer_commutator (n m ℓ : ℕ) :
    genY n m ℓ ^ 2 ∈
      Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) :=
  Subgroup.center_le_centralizer _ (y_sq_mem_center n m ℓ)

private lemma a_sq_mem_centralizer_commutator (n m ℓ : ℕ) :
    genA n m ℓ ^ 2 ∈
      Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) :=
  Subgroup.center_le_centralizer _ (a_sq_mem_center n m ℓ)

private lemma genZ_mem_centralizer_commutator {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    genZ n m ℓ ∈
      Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) := by
  rw [mem_centralizer_commutator_groupG_iff hℓ hn hm, equivModelG_genZ]; simp

private lemma genC_mem_centralizer_commutator {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    genC n m ℓ ∈
      Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) := by
  rw [mem_centralizer_commutator_groupH_iff hℓ hn hm, equivModelH_genC]; simp

private noncomputable def abProdCentralizerGroupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    AbProd 2 n (m - 1) ℓ ≃*
      Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) :=
  let C := Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
  let _ : IsMulCommutative C := isMulCommutative_centralizer_commutator_groupG hℓ hℓm hmn
  let _ : CommGroup C := { (inferInstance : Group C) with mul_comm := fun a b ↦ mul_comm' a b }
  let _ : Fintype C := Fintype.ofFinite C
  abProdTwoMulEquivOfInj
    (by
      rw [← Nat.card_eq_fintype_card]
      have hidx := Subgroup.index_mul_card C; dsimp only [C] at hidx
      rw [index_centralizer_commutator_groupG hℓ hℓm hmn,
        natCard_groupG (by omega) (by omega), show 2 ^ (n + m + ℓ) = 2 * 2 ^ (n + (m - 1) + ℓ) by
          rw [← pow_succ']; congr 1; omega] at hidx
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hidx)
    ⟨(genX n m ℓ)⁻¹ * genY n m ℓ, inv_genX_mul_genY_mem_centralizer n m ℓ⟩
    ⟨genY n m ℓ ^ 2, y_sq_mem_centralizer_commutator n m ℓ⟩
    ⟨genZ n m ℓ, genZ_mem_centralizer_commutator hℓ (by omega) (by omega)⟩
    (Subtype.ext <| by
      push_cast
      refine inv_mul_pow_two_pow_eq_one (by omega) (paperComm_genY_genX n m ℓ)
        (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ) (x_sq_mem_center n m ℓ)
        (y_sq_mem_center n m ℓ) ?_ ?_
      · rw [genX_pow, show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add]; congr 1; omega,
          pow_mul, genY_pow, one_pow]
      · rw [show 2 ^ (n - 1) = 2 ^ ℓ * 2 ^ (n - 1 - ℓ) by rw [← pow_add]; congr 1; omega,
          pow_mul, genZ_pow, one_pow])
    (Subtype.ext <| by
      push_cast; rw [← pow_mul, show 2 * 2 ^ (m - 1) = 2 ^ m by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ'], genY_pow])
    (Subtype.ext (genZ_pow n m ℓ))
    (fun u v huv ↦ by
      have hn : 1 ≤ n := by omega
      have hm : 1 ≤ m := by omega
      let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
      have hval : ((genX n m ℓ)⁻¹ * genY n m ℓ) ^ u.1.toAdd.val *
          (genY n m ℓ ^ 2) ^ u.2.1.toAdd.val * genZ n m ℓ ^ u.2.2.toAdd.val =
          ((genX n m ℓ)⁻¹ * genY n m ℓ) ^ v.1.toAdd.val *
          (genY n m ℓ ^ 2) ^ v.2.1.toAdd.val * genZ n m ℓ ^ v.2.2.toAdd.val :=
        congrArg Subtype.val huv
      let projX : ModelG n m ℓ →* Multiplicative (ZMod (2 ^ n)) :=
        { toFun := fun w ↦ Multiplicative.ofAdd w.xExp, map_one' := rfl
          map_mul' := fun _ _ ↦ by rw [mul_modelG_apply hn hm, modelGMul_xExp, ofAdd_add] }
      have hx := congrArg (projX.comp (equivModelG hn hm).toMonoidHom) hval
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_pow, map_inv,
        equivModelG_genX, equivModelG_genY, equivModelG_genZ, projX, MonoidHom.coe_mk,
        OneHom.coe_mk, ofAdd_zero, one_pow, mul_one, inv_pow] at hx
      have hu1_eq : u.1 = v.1 := by
        have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
        simpa [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using inv_injective hx
      have hrem : (genY n m ℓ ^ 2) ^ u.2.1.toAdd.val * genZ n m ℓ ^ u.2.2.toAdd.val =
          (genY n m ℓ ^ 2) ^ v.2.1.toAdd.val * genZ n m ℓ ^ v.2.2.toAdd.val := by
        rw [hu1_eq] at hval; exact mul_left_cancel (by simpa only [mul_assoc] using hval)
      have hm_rem := congrArg (equivModelG hn hm) hrem
      simp only [map_mul, map_pow, equivModelG_genY, equivModelG_genZ, ← pow_mul,
        pow_modelGY hn hm, pow_modelGZ hn hm, mul_modelG_apply hn hm] at hm_rem
      have hy_eq := congrArg ModelG.yExp hm_rem; simp only [modelGMul_yExp, add_zero] at hy_eq
      have hz_eq := congrArg ModelG.zExp hm_rem
      simp only [modelGMul_zExp, parityBit_zero, mul_zero, zero_add] at hz_eq
      have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz_eq
      exact Prod.ext hu1_eq (Prod.ext (Multiplicative.toAdd.injective (zmod_two_mul_inj hm hy_eq))
        (Multiplicative.toAdd.injective hz_eq)))

private lemma abProdCentralizerGroupG_coe_apply {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) (w : AbProd 2 n (m - 1) ℓ) :
    (abProdCentralizerGroupG hℓ hℓm hmn w : GroupG n m ℓ) =
      ((genX n m ℓ)⁻¹ * genY n m ℓ) ^ w.1.toAdd.val *
        (genY n m ℓ ^ 2) ^ w.2.1.toAdd.val * genZ n m ℓ ^ w.2.2.toAdd.val := rfl

private noncomputable def abProdCentralizerGroupHSwap {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    AbProd 2 m (n - 1) ℓ ≃*
      Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) :=
  let C := Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
  let _ : IsMulCommutative C := isMulCommutative_centralizer_commutator_groupH hℓ hℓm hmn
  let _ : CommGroup C := { (inferInstance : Group C) with mul_comm := fun a b ↦ mul_comm' a b }
  let _ : Fintype C := Fintype.ofFinite C
  abProdTwoMulEquivOfInj
    (by
      rw [← Nat.card_eq_fintype_card]
      have hidx := Subgroup.index_mul_card C; dsimp only [C] at hidx
      rw [index_centralizer_commutator_groupH hℓ hℓm hmn,
        natCard_groupH (by omega) (by omega), show 2 ^ (n + m + ℓ) = 2 * 2 ^ (m + (n - 1) + ℓ) by
          rw [← pow_succ']; congr 1; omega] at hidx
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hidx)
    ⟨(genA n m ℓ)⁻¹ * genB n m ℓ, inv_genA_mul_genB_mem_centralizer n m ℓ⟩
    ⟨genA n m ℓ ^ 2, a_sq_mem_centralizer_commutator n m ℓ⟩
    ⟨genC n m ℓ, genC_mem_centralizer_commutator hℓ (by omega) (by omega)⟩
    (Subtype.ext <| by
      push_cast
      refine inv_mul_pow_two_pow_eq_one (by omega) (paperComm_genB_genA n m ℓ)
        (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ) (a_sq_mem_center n m ℓ)
        (b_sq_mem_center n m ℓ) (genB_pow n m ℓ).symm ?_
      rw [show 2 ^ (m - 1) = 2 ^ ℓ * 2 ^ (m - 1 - ℓ) by rw [← pow_add]; congr 1; omega,
        pow_mul, genC_pow, one_pow])
    (Subtype.ext <| by
      push_cast; rw [← pow_mul, show 2 * 2 ^ (n - 1) = 2 ^ n by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ'], genA_pow])
    (Subtype.ext (genC_pow n m ℓ))
    (fun u v huv ↦ by
      have hn : 1 ≤ n := by omega
      have hm : 1 ≤ m := by omega
      let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
      have hval : ((genA n m ℓ)⁻¹ * genB n m ℓ) ^ u.1.toAdd.val *
          (genA n m ℓ ^ 2) ^ u.2.1.toAdd.val * genC n m ℓ ^ u.2.2.toAdd.val =
          ((genA n m ℓ)⁻¹ * genB n m ℓ) ^ v.1.toAdd.val *
          (genA n m ℓ ^ 2) ^ v.2.1.toAdd.val * genC n m ℓ ^ v.2.2.toAdd.val :=
        congrArg Subtype.val huv
      let projB : ModelH n m ℓ →* Multiplicative (ZMod (2 ^ m)) :=
        { toFun := fun w ↦ Multiplicative.ofAdd w.bExp, map_one' := rfl
          map_mul' := fun _ _ ↦ by rw [mul_modelH_apply hn hm, modelHMul_bExp, ofAdd_add] }
      have hb := congrArg (projB.comp (equivModelH hn hm).toMonoidHom) hval
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_pow, map_inv,
        equivModelH_genA, equivModelH_genB, equivModelH_genC, projB, MonoidHom.coe_mk,
        OneHom.coe_mk, ofAdd_zero, inv_one, one_mul, one_pow, mul_one] at hb
      have hu1_eq : u.1 = v.1 := by
        have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
        simpa [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using hb
      have hrem : (genA n m ℓ ^ 2) ^ u.2.1.toAdd.val * genC n m ℓ ^ u.2.2.toAdd.val =
          (genA n m ℓ ^ 2) ^ v.2.1.toAdd.val * genC n m ℓ ^ v.2.2.toAdd.val := by
        rw [hu1_eq] at hval; exact mul_left_cancel (by simpa only [mul_assoc] using hval)
      have hm_rem := congrArg (equivModelH hn hm) hrem
      simp only [map_mul, map_pow, equivModelH_genA, equivModelH_genC, ← pow_mul,
        pow_modelHA hn hm, pow_modelHC hn hm, mul_modelH_apply hn hm] at hm_rem
      have ha_eq := congrArg ModelH.aExp hm_rem
      simp only [modelHMul_aExp, modelHCarry_zero_left, add_zero] at ha_eq
      have hc_eq := congrArg ModelH.cExp hm_rem
      simp only [modelHMul_cExp, parityBit_zero, mul_zero, zero_add] at hc_eq
      have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc_eq
      exact Prod.ext hu1_eq (Prod.ext (Multiplicative.toAdd.injective (zmod_two_mul_inj hn ha_eq))
        (Multiplicative.toAdd.injective hc_eq)))

private lemma abProdCentralizerGroupHSwap_coe_apply {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) (w : AbProd 2 m (n - 1) ℓ) :
    (abProdCentralizerGroupHSwap hℓ hℓm hmn w : GroupH n m ℓ) =
      ((genA n m ℓ)⁻¹ * genB n m ℓ) ^ w.1.toAdd.val *
        (genA n m ℓ ^ 2) ^ w.2.1.toAdd.val * genC n m ℓ ^ w.2.2.toAdd.val := rfl

/-- Explicit group isomorphism $C_G(G') \simeq C_{2^n} \times C_{2^{m - 1}} \times C_{2^\ell}$
when $2 \le \ell < m < n$. -/
noncomputable def centralizerCommutatorGroupGEquiv {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) ≃*
      AbProd 2 n (m - 1) ℓ :=
  (abProdCentralizerGroupG hℓ hℓm hmn).symm

/-- Explicit group isomorphism $C_H(H') \simeq C_{2^{n - 1}} \times C_{2^m} \times C_{2^\ell}$
when $2 \le \ell < m < n$. -/
noncomputable def centralizerCommutatorGroupHEquiv {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) ≃*
      AbProd 2 (n - 1) m ℓ :=
  (abProdCentralizerGroupHSwap hℓ hℓm hmn).symm.trans (abProdSwap12 2 m (n - 1) ℓ)

end SubgroupIdentifications

/-! ### 3. Unified Centralizer Theory, Center / $\Omega_2$, and Normal Cyclic Subgroups -/

section UnifiedCentralizerAndNormalCyclic

private lemma exists_two_pow_mul_odd (n : ℕ) :
    n ≠ 0 → ∃ v m : ℕ, Odd m ∧ n = 2 ^ v * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rcases Nat.even_or_odd n with ⟨q, hq⟩ | hodd
    · obtain ⟨v, m, hm, rfl⟩ := ih q (by omega) (by omega)
      exact ⟨v + 1, m, hm, by rw [hq, ← two_mul, pow_succ', mul_assoc]⟩
    · exact ⟨0, n, hodd, by simp⟩

private lemma exists_odd_mul_two_of_dvd_rels {r ℓ i k t : ℕ} (hℓr : ℓ < r)
    (hit : 2 ^ r ∣ i * t) (hkt_not : ¬ (2 ^ ℓ ∣ k * t))
    (hrel : (2 ^ ℓ : ℤ) ∣ (k * t : ℤ) - (i : ℤ) + 2 * (k : ℤ)) :
    ∃ m : ℕ, Odd m ∧ t = 2 * m := by
  have hkt_ne : k * t ≠ 0 := fun h0 ↦ hkt_not (h0 ▸ dvd_zero _)
  obtain ⟨vk, ko, hko, rfl⟩ := exists_two_pow_mul_odd k (left_ne_zero_of_mul hkt_ne)
  obtain ⟨vt, to_, hto, rfl⟩ := exists_two_pow_mul_odd t (right_ne_zero_of_mul hkt_ne)
  have hv_lt : vk + vt < ℓ := by
    by_contra hge; push Not at hge; apply hkt_not
    rw [show 2 ^ vk * ko * (2 ^ vt * to_) = 2 ^ (vk + vt) * (ko * to_) by rw [pow_add]; ring]
    exact dvd_trans (Nat.pow_dvd_pow 2 hge) (dvd_mul_right _ _)
  have hi_dvd : 2 ^ (vk + 2) ∣ i := by
    have hd1 : 2 ^ (vk + 2) * 2 ^ vt ∣ (i * to_) * 2 ^ vt := by
      rw [← pow_add, show i * to_ * 2 ^ vt = i * (2 ^ vt * to_) by ring]
      exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : vk + 2 + vt ≤ r)) hit
    exact (Nat.Coprime.pow_left (vk + 2) hto.coprime_two_right.symm).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_right (pow_pos (by decide : 0 < 2) vt) hd1)
  rcases hi_dvd with ⟨q, rfl⟩
  have hvt_ne0 : vt ≠ 0 := fun h0 ↦ by
    subst h0
    have hd := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : vk + 1 ≤ ℓ)) hrel
    rw [show ((2 ^ vk * ko : ℕ) : ℤ) * ((2 ^ 0 * to_ : ℕ) : ℤ) -
        ((2 ^ (vk + 2) * q : ℕ) : ℤ) + 2 * ((2 ^ vk * ko : ℕ) : ℤ) =
        (2 ^ vk : ℤ) * ((ko * to_ : ℕ) : ℤ) + (2 ^ (vk + 1) : ℤ) * ((ko : ℤ) - 2 * (q : ℤ)) by
      push_cast [pow_add, pow_succ]; ring] at hd
    have hd_nat : 2 ^ vk * 2 ∣ 2 ^ vk * (ko * to_) := by
      rw [← pow_succ]
      exact Int.ofNat_dvd.mp
        (by simpa [Nat.cast_mul, Nat.cast_pow] using (dvd_add_left (dvd_mul_right _ _)).mp hd)
    exact Nat.not_even_iff_odd.mpr (hko.mul hto)
      (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) vk) hd_nat))
  have hvt_lt2 : vt < 2 := by
    by_contra hge2; push Not at hge2
    have hd := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : vk + 2 ≤ ℓ)) hrel
    obtain ⟨d, rfl⟩ : ∃ d, vt = d + 2 := ⟨vt - 2, by omega⟩
    rw [show ((2 ^ vk * ko : ℕ) : ℤ) * ((2 ^ (d + 2) * to_ : ℕ) : ℤ) -
        ((2 ^ (vk + 2) * q : ℕ) : ℤ) + 2 * ((2 ^ vk * ko : ℕ) : ℤ) =
        (2 ^ (vk + 2) : ℤ) * ((2 ^ d * ko * to_ : ℕ) - (q : ℤ)) + (2 ^ (vk + 1) : ℤ) * (ko : ℤ) by
      push_cast [pow_add, pow_succ]; ring] at hd
    have hd_nat : 2 ^ (vk + 1) * 2 ∣ 2 ^ (vk + 1) * ko := by
      rw [← pow_succ]
      exact Int.ofNat_dvd.mp
        (by simpa [Nat.cast_mul, Nat.cast_pow] using (dvd_add_right (dvd_mul_right _ _)).mp hd)
    exact Nat.not_even_iff_odd.mpr hko (even_iff_two_dvd.mpr
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) (vk + 1)) hd_nat))
  exact ⟨to_, hto, by rw [show vt = 1 by omega, pow_one]⟩

private structure CentralizerSetup (Γ : Type*) [Group Γ] (r s ℓ : ℕ) where
  α : Γ
  u₁ : Γ
  u₂ : Γ
  γ : Γ
  hℓ : 2 ≤ ℓ
  hℓr : ℓ < r
  hs : 1 ≤ s
  hC_comm : IsMulCommutative (Subgroup.centralizer (_root_.commutator Γ : Set Γ))
  hC_idx : (Subgroup.centralizer (_root_.commutator Γ : Set Γ)).index = 2
  hα_not : α ∉ Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  hcomm_eq : _root_.commutator Γ = Subgroup.zpowers γ
  hsq_mem_C : ∀ g : Γ, g ^ 2 ∈ _root_.commutator Γ →
    g ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  hu₁C : u₁ ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  hu₂C : u₂ ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  hγC : γ ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  hγ_pow : γ ^ (2 ^ ℓ) = 1
  hconj₁ : paperConj u₁ α = u₁ * γ
  hconj₂ : paperConj u₂ α = u₂
  hconj₃ : paperConj γ α = γ⁻¹
  equiv : AbProd 2 r s ℓ ≃* Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  equiv_apply : ∀ w : AbProd 2 r s ℓ,
    (equiv w : Γ) = u₁ ^ w.1.toAdd.val * u₂ ^ w.2.1.toAdd.val * γ ^ w.2.2.toAdd.val

private lemma CentralizerSetup.closure_insert_eq_top {Γ : Type*} [Group Γ] [Finite Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) :
    Subgroup.closure
      (insert S.α (Subgroup.centralizer (_root_.commutator Γ : Set Γ) : Set Γ)) = ⊤ := by
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  let L := Subgroup.closure (insert S.α (C : Set Γ))
  have hCL : C ≤ L := fun c hc ↦ Subgroup.subset_closure (Set.mem_insert_of_mem S.α hc)
  have hαL : S.α ∈ L := Subgroup.subset_closure (Set.mem_insert S.α _)
  have hmul := Subgroup.relIndex_mul_index hCL; rw [S.hC_idx] at hmul
  have hne0 : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hle2 : L.index ≤ 2 := Nat.le_of_dvd (by decide) ⟨C.relIndex L, by linarith⟩
  have hne2 : L.index ≠ 2 := fun h2 ↦ by
    rw [h2] at hmul
    exact S.hα_not (Subgroup.relIndex_eq_one.mp (by omega : C.relIndex L = 1) hαL)
  exact Subgroup.index_eq_one.mp (by omega : L.index = 1)

private lemma CentralizerSetup.mem_center_iff_paperComm_eq_one {Γ : Type*} [Group Γ] [Finite Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ)
    {g : Γ} (hg : g ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)) :
    g ∈ Subgroup.center Γ ↔ paperComm g S.α = 1 := by
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ); let _ := S.hC_comm
  refine ⟨fun hz ↦
      (paperComm_eq_one_iff_commute _ _).mpr (Subgroup.mem_center_iff.mp hz S.α).symm,
    fun hc ↦ ?_⟩
  rw [paperComm_eq_one_iff_commute] at hc
  have hcl : Subgroup.closure (insert S.α (C : Set Γ)) ≤ Subgroup.centralizer {g} := by
    rw [Subgroup.closure_le]; rintro x (rfl | hxC)
    · exact Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ hc.eq
    · exact Subgroup.mem_centralizer_iff.mpr fun _ h ↦
        h ▸ congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : C) ⟨x, hxC⟩)
  rw [S.closure_insert_eq_top] at hcl
  exact Subgroup.mem_center_iff.mpr fun x ↦
    (Subgroup.mem_centralizer_iff.mp (hcl (Subgroup.mem_top x)) g rfl).symm

private lemma CentralizerSetup.paperComm_equiv_eq {Γ : Type*} [Group Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) (w : AbProd 2 r s ℓ) :
    paperComm (S.equiv w : Γ) S.α =
      (S.equiv (1, 1,
        Multiplicative.ofAdd ((w.1.toAdd.val : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd)) : Γ) := by
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ); let _ := S.hC_comm
  have hc13 : Commute S.u₁ S.γ :=
    congrArg Subtype.val (mul_comm' (⟨S.u₁, S.hu₁C⟩ : C) ⟨S.γ, S.hγC⟩)
  have hc23 : Commute S.u₂ S.γ :=
    congrArg Subtype.val (mul_comm' (⟨S.u₂, S.hu₂C⟩ : C) ⟨S.γ, S.hγC⟩)
  set i := w.1.toAdd.val; set j := w.2.1.toAdd.val; set k := w.2.2.toAdd.val
  have hconj : paperConj (S.equiv w : Γ) S.α =
      (S.equiv w : Γ) * (S.γ ^ i * (S.γ ^ (2 * k))⁻¹) := by
    rw [S.equiv_apply w, paperConj_mul, paperConj_mul, paperConj_pow, paperConj_pow,
      paperConj_pow, S.hconj₁, S.hconj₂, S.hconj₃, hc13.mul_pow, inv_pow,
      mul_assoc (S.u₁ ^ i), ((hc23.symm.pow_left i).pow_right j).eq]
    calc S.u₁ ^ i * (S.u₂ ^ j * S.γ ^ i) * (S.γ ^ k)⁻¹
        = (S.u₁ ^ i * S.u₂ ^ j * S.γ ^ k) * ((S.γ ^ k)⁻¹ * S.γ ^ i * (S.γ ^ k)⁻¹) := by group
      _ = (S.u₁ ^ i * S.u₂ ^ j * S.γ ^ k) * (S.γ ^ i * (S.γ ^ (2 * k))⁻¹) := by
          congr 1
          rw [(((Commute.refl S.γ).pow_left k).pow_right i |>.inv_left).eq, mul_assoc,
            ← mul_inv_rev, ← pow_add, two_mul]
  rw [paperConj_eq_mul_paperComm] at hconj
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  let ψ : Multiplicative (ZMod (2 ^ ℓ)) →* Γ :=
    { toFun := fun z ↦ S.γ ^ z.toAdd.val
      map_one' := by change S.γ ^ (0 : ZMod (2 ^ ℓ)).val = 1; simp
      map_mul' := fun a b ↦ by
        change S.γ ^ (a.toAdd + b.toAdd).val = S.γ ^ a.toAdd.val * S.γ ^ b.toAdd.val
        rw [ZMod.val_add]; conv_rhs => rw [← pow_add,
          ← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) (2 ^ ℓ), pow_add, pow_mul,
          S.hγ_pow, one_pow, mul_one] }
  have hψ_nat : ∀ t : ℕ, ψ (Multiplicative.ofAdd (t : ZMod (2 ^ ℓ))) = S.γ ^ t := fun t ↦ by
    change S.γ ^ ((t : ZMod (2 ^ ℓ)).val) = S.γ ^ t; rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div t (2 ^ ℓ), pow_add, pow_mul, S.hγ_pow, one_pow, mul_one]
  have h0r : (1 : Multiplicative (ZMod (2 ^ r))).toAdd.val = 0 := ZMod.val_zero
  have h0s : (1 : Multiplicative (ZMod (2 ^ s))).toAdd.val = 0 := ZMod.val_zero
  rw [mul_left_cancel hconj, S.equiv_apply, h0r, h0s, pow_zero, pow_zero, one_mul, one_mul]
  change S.γ ^ i * (S.γ ^ (2 * k))⁻¹ =
    ψ (Multiplicative.ofAdd ((i : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd))
  rw [show Multiplicative.ofAdd ((i : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd) =
      Multiplicative.ofAdd (i : ZMod (2 ^ ℓ)) *
        (Multiplicative.ofAdd ((2 * k : ℕ) : ZMod (2 ^ ℓ)))⁻¹ by
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]; congr 2; simp [k],
    map_mul, map_inv, hψ_nat i, hψ_nat (2 * k)]

private lemma CentralizerSetup.mem_center_iff_coords {Γ : Type*} [Group Γ] [Finite Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) (g : Γ) :
    g ∈ Subgroup.center Γ ↔
      ∃ hg : g ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ),
        ((S.equiv.symm ⟨g, hg⟩).1.toAdd.val : ZMod (2 ^ ℓ)) =
          2 * (S.equiv.symm ⟨g, hg⟩).2.2.toAdd := by
  refine ⟨fun hz ↦ ?_, fun ⟨hg, hcoord⟩ ↦ ?_⟩
  · have hg := Subgroup.center_le_centralizer (_root_.commutator Γ : Set Γ) hz
    refine ⟨hg, ?_⟩
    set w := S.equiv.symm ⟨g, hg⟩
    have hgw : (S.equiv w : Γ) = g := congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hg⟩)
    have hc1 : paperComm (S.equiv w : Γ) S.α = 1 :=
      hgw.symm ▸ (S.mem_center_iff_paperComm_eq_one hg).mp hz
    rw [S.paperComm_equiv_eq] at hc1
    have hprod := S.equiv.injective ((Subtype.ext hc1).trans S.equiv.map_one.symm)
    exact sub_eq_zero.mp (ofAdd_eq_one.mp (congrArg (fun u ↦ u.2.2) hprod))
  · set w := S.equiv.symm ⟨g, hg⟩
    have hgw : (S.equiv w : Γ) = g := congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hg⟩)
    rw [S.mem_center_iff_paperComm_eq_one hg, ← hgw, S.paperComm_equiv_eq,
      sub_eq_zero.mpr hcoord, ofAdd_zero]
    exact congrArg Subtype.val S.equiv.map_one

private def twoTorsionSubgroup (k : ℕ) : Subgroup (Multiplicative (ZMod (2 ^ k))) where
  carrier := {x | 2 * x.toAdd = 0}
  mul_mem' {a b} ha hb := by change 2 * (a.toAdd + b.toAdd) = 0; rw [mul_add, ha, hb, add_zero]
  one_mem' := by change 2 * (0 : ZMod (2 ^ k)) = 0; simp
  inv_mem' {a} ha := by change 2 * (-a.toAdd) = 0; rw [mul_neg, ha, neg_zero]

private lemma CentralizerSetup.mem_omegaRel_iff_coords {Γ : Type*} [Group Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) (g : Γ) :
    g ∈ omegaRel 2 Γ (_root_.commutator Γ) ↔
      ∃ hg : g ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ),
        2 * (S.equiv.symm ⟨g, hg⟩).1.toAdd = 0 ∧ 2 * (S.equiv.symm ⟨g, hg⟩).2.1.toAdd = 0 := by
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  let K₀ : Subgroup (AbProd 2 r s ℓ) :=
    (twoTorsionSubgroup r).prod ((twoTorsionSubgroup s).prod ⊤)
  let L : Subgroup Γ := K₀.map (C.subtype.comp S.equiv.toMonoidHom)
  have hmemL : ∀ x : Γ, x ∈ L ↔ ∃ hx : x ∈ C,
      2 * (S.equiv.symm ⟨x, hx⟩).1.toAdd = 0 ∧ 2 * (S.equiv.symm ⟨x, hx⟩).2.1.toAdd = 0 :=
    fun x ↦ by
      simp only [L, K₀, Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        C.coe_subtype, Subgroup.mem_prod, Subgroup.mem_top, and_true]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ (S.equiv w).2, by
          subst hwx; rw [S.equiv.symm_apply_apply]; exact hw⟩,
        fun ⟨hx, h1, h2⟩ ↦ ⟨S.equiv.symm ⟨x, hx⟩, ⟨h1, h2⟩,
          congrArg Subtype.val (S.equiv.apply_symm_apply _)⟩⟩
  suffices heq : omegaRel 2 Γ (_root_.commutator Γ) = L by rw [heq, hmemL]
  refine le_antisymm ?_ ?_
  · rw [omegaRel_le_iff]; intro x hx2
    have hxC : x ∈ C := S.hsq_mem_C x hx2; rw [hmemL]; refine ⟨hxC, ?_⟩
    rw [S.hcomm_eq] at hx2; rcases hx2 with ⟨m, hm⟩
    let ψ : Multiplicative (ZMod (2 ^ ℓ)) →* C :=
      { toFun := fun z ↦ S.equiv (1, 1, z), map_one' := S.equiv.map_one
        map_mul' := fun a b ↦ by rw [← map_mul]; congr 1; ext <;> simp }
    have hψ1 : (ψ (Multiplicative.ofAdd 1) : Γ) = S.γ := by
      change (S.equiv (1, 1, Multiplicative.ofAdd 1) : Γ) = S.γ; rw [S.equiv_apply]
      have hℓ1 : 1 ≤ ℓ := by have := S.hℓ; omega
      have : Fact (1 < 2 ^ ℓ) :=
        ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hℓ1)⟩
      have h0r : (1 : Multiplicative (ZMod (2 ^ r))).toAdd.val = 0 := ZMod.val_zero
      have h0s : (1 : Multiplicative (ZMod (2 ^ s))).toAdd.val = 0 := ZMod.val_zero
      rw [h0r, h0s, toAdd_ofAdd, ZMod.val_one, pow_zero, pow_zero, pow_one, one_mul, one_mul]
    have hsymm_sq := congrArg S.equiv.symm
      (Subtype.ext (by rw [Subgroup.coe_pow, ← hm, map_zpow, Subgroup.coe_zpow, hψ1]) :
        (⟨x, hxC⟩ : C) ^ 2 = ψ (Multiplicative.ofAdd 1 ^ m))
    rw [map_pow, sq] at hsymm_sq
    change S.equiv.symm ⟨x, hxC⟩ * S.equiv.symm ⟨x, hxC⟩ =
      S.equiv.symm (S.equiv (1, 1, Multiplicative.ofAdd 1 ^ m)) at hsymm_sq
    rw [S.equiv.symm_apply_apply] at hsymm_sq
    have h1 := congrArg (fun u ↦ u.1.toAdd) hsymm_sq
    have h2 := congrArg (fun u ↦ u.2.1.toAdd) hsymm_sq
    dsimp only [Prod.fst_mul, Prod.snd_mul] at h1 h2
    rw [toAdd_mul, toAdd_one, ← two_mul] at h1 h2; exact ⟨h1, h2⟩
  · intro x hx; obtain ⟨hxC, h1, h2⟩ := (hmemL x).mp hx
    refine mem_omegaRel_two_of_sq_mem ?_
    set w := S.equiv.symm ⟨x, hxC⟩
    have hw_sq : w ^ 2 = (1, 1, w.2.2 ^ 2) := by
      rw [sq, sq]; ext
      · change (w.1 * w.1).toAdd = 0; rw [toAdd_mul, ← two_mul, h1]
      · change (w.2.1 * w.2.1).toAdd = 0; rw [toAdd_mul, ← two_mul, h2]
      · rfl
    have hx_sq : x ^ 2 = (S.equiv (w ^ 2) : Γ) := by
      rw [map_pow, Subgroup.coe_pow]
      congr 1; exact (congrArg Subtype.val (S.equiv.apply_symm_apply ⟨x, hxC⟩)).symm
    have h0r : (1 : Multiplicative (ZMod (2 ^ r))).toAdd.val = 0 := ZMod.val_zero
    have h0s : (1 : Multiplicative (ZMod (2 ^ s))).toAdd.val = 0 := ZMod.val_zero
    rw [hx_sq, hw_sq, S.equiv_apply, h0r, h0s, pow_zero, pow_zero, one_mul, one_mul, S.hcomm_eq]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers S.γ) _

private lemma CentralizerSetup.val_cast_zmod_ell_eq_zero_of_two_mul_eq_zero
    {Γ : Type*} [Group Γ] {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ)
    {x : ZMod (2 ^ r)} (hx : 2 * x = 0) : (x.val : ZMod (2 ^ ℓ)) = 0 := by
  have := S.hℓ; have := S.hℓr
  rcases zmod_val_eq_zero_or_half_of_two_mul_eq_zero (by omega : 1 ≤ r) hx with h0 | hhalf
  · rw [h0, Nat.cast_zero]
  · rw [hhalf, show 2 ^ (r - 1) = 2 ^ ℓ * 2 ^ (r - 1 - ℓ) by rw [← pow_add]; congr 1; omega,
      Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma zmod_pow_one_cases (x : ZMod (2 ^ 1)) : x = 0 ∨ x = 1 := by
  have : Fact (1 < 2 ^ 1) := ⟨by decide⟩
  have hlt : x.val < 2 := ZMod.val_lt x
  interval_cases h : x.val
  · left; exact ZMod.val_injective (2 ^ 1) (h.trans ZMod.val_zero.symm)
  · right; exact ZMod.val_injective (2 ^ 1) (h.trans (ZMod.val_one (2 ^ 1)).symm)

private def twoTorsionMap (k : ℕ) (b : ZMod (2 ^ 1)) : ZMod (2 ^ k) :=
  if b = 0 then 0 else ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))

private lemma twoTorsionMap_zero (k : ℕ) : twoTorsionMap k 0 = 0 := rfl

private lemma twoTorsionMap_one (k : ℕ) :
    twoTorsionMap k 1 = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

private noncomputable def twoTorsionZModEquiv {k : ℕ} (hk : 1 ≤ k) :
    Multiplicative (ZMod (2 ^ 1)) ≃* twoTorsionSubgroup k := by
  have h2pow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hhalf_mul2 : 2 * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0 := by
    rw [show 2 * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) by
      push_cast; rfl, ← h2pow, ZMod.natCast_self]
  have hhalf_ne : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) ≠ 0 := by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)),
      ZMod.val_zero] at hv
    exact (pow_ne_zero (k - 1) (by decide)) hv
  have hmem : ∀ b : ZMod (2 ^ 1),
      Multiplicative.ofAdd (twoTorsionMap k b) ∈ twoTorsionSubgroup k := fun b ↦ by
    change 2 * twoTorsionMap k b = 0; rcases zmod_pow_one_cases b with rfl | rfl
    · rw [twoTorsionMap_zero, mul_zero]
    · rw [twoTorsionMap_one]; exact hhalf_mul2
  let φ : Multiplicative (ZMod (2 ^ 1)) →* twoTorsionSubgroup k :=
    { toFun := fun b ↦ ⟨Multiplicative.ofAdd (twoTorsionMap k b.toAdd), hmem b.toAdd⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun a b ↦ Subtype.ext <| by
        change Multiplicative.ofAdd (twoTorsionMap k (a.toAdd + b.toAdd)) =
          Multiplicative.ofAdd (twoTorsionMap k a.toAdd) *
            Multiplicative.ofAdd (twoTorsionMap k b.toAdd)
        rw [← ofAdd_add]; congr 1
        rcases zmod_pow_one_cases a.toAdd with ha | ha <;>
          rcases zmod_pow_one_cases b.toAdd with hb | hb
        · rw [ha, hb, add_zero, twoTorsionMap_zero, add_zero]
        · rw [ha, hb, zero_add, twoTorsionMap_zero, zero_add]
        · rw [ha, hb, add_zero, twoTorsionMap_zero, add_zero]
        · rw [ha, hb, (by decide : (1 : ZMod (2 ^ 1)) + 1 = 0), twoTorsionMap_zero,
            twoTorsionMap_one, ← two_mul, hhalf_mul2] }
  refine MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hv : twoTorsionMap k a.toAdd = twoTorsionMap k b.toAdd :=
      congrArg (fun u : twoTorsionSubgroup k ↦ u.1.toAdd) hab
    apply Multiplicative.toAdd.injective
    rcases zmod_pow_one_cases a.toAdd with ha | ha <;>
      rcases zmod_pow_one_cases b.toAdd with hb | hb
    · exact ha.trans hb.symm
    · rw [ha, hb, twoTorsionMap_zero, twoTorsionMap_one] at hv
      exact False.elim (hhalf_ne hv.symm)
    · rw [ha, hb, twoTorsionMap_one, twoTorsionMap_zero] at hv
      exact False.elim (hhalf_ne hv)
    · exact ha.trans hb.symm
  · have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    rcases zmod_val_eq_zero_or_half_of_two_mul_eq_zero hk hx with h0 | hhalf
    · have hx1 : x = 1 := by
        rw [← ofAdd_toAdd x, ZMod.val_injective (2 ^ k) (h0.trans ZMod.val_zero.symm), ofAdd_zero]
      subst hx1; exact ⟨1, map_one φ⟩
    · refine ⟨Multiplicative.ofAdd 1, Subtype.ext ?_⟩
      change Multiplicative.ofAdd (twoTorsionMap k 1) = x
      rw [twoTorsionMap_one, ← hhalf, ZMod.natCast_zmod_val, ofAdd_toAdd]

private noncomputable def CentralizerSetup.omegaRelEquivAbProd {Γ : Type*} [Group Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) :
    omegaRel 2 Γ (_root_.commutator Γ) ≃* AbProd 2 1 1 ℓ := by
  have hr : 1 ≤ r := by have := S.hℓ; have := S.hℓr; omega
  let e1 := twoTorsionZModEquiv hr; let e2 := twoTorsionZModEquiv S.hs
  let φ : AbProd 2 1 1 ℓ →* omegaRel 2 Γ (_root_.commutator Γ) :=
    { toFun := fun u ↦ ⟨(S.equiv ((e1 u.1).1, (e2 u.2.1).1, u.2.2) : Γ), by
        rw [S.mem_omegaRel_iff_coords]; refine ⟨(S.equiv _).2, ?_⟩
        rw [S.equiv.symm_apply_apply]; exact ⟨(e1 u.1).2, (e2 u.2.1).2⟩⟩
      map_one' := Subtype.ext <| by
        change (S.equiv ((e1 1).1, (e2 1).1, 1) : Γ) = 1
        rw [map_one, map_one, Subgroup.coe_one, Subgroup.coe_one]
        exact congrArg Subtype.val S.equiv.map_one
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (S.equiv ((e1 (a.1 * b.1)).1, (e2 (a.2.1 * b.2.1)).1, a.2.2 * b.2.2) : Γ) = _
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul]
        exact congrArg Subtype.val
          (S.equiv.map_mul ((e1 a.1).1, (e2 a.2.1).1, a.2.2)
            ((e1 b.1).1, (e2 b.2.1).1, b.2.2)) }
  refine (MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩).symm
  · have heq := S.equiv.injective (Subtype.ext
      (congrArg (fun u : omegaRel 2 Γ (_root_.commutator Γ) ↦ (u : Γ)) hab))
    exact Prod.ext (e1.injective (Subtype.ext (congrArg Prod.fst heq)))
      (Prod.ext (e2.injective (Subtype.ext (congrArg (fun u ↦ u.2.1) heq)))
        (congrArg (fun u ↦ u.2.2) heq))
  · obtain ⟨hgC, h1, h2⟩ := (S.mem_omegaRel_iff_coords g).mp hg; set w := S.equiv.symm ⟨g, hgC⟩
    refine ⟨(e1.symm ⟨w.1, h1⟩, e2.symm ⟨w.2.1, h2⟩, w.2.2), Subtype.ext ?_⟩
    change (S.equiv ((e1 (e1.symm ⟨w.1, h1⟩)).1, (e2 (e2.symm ⟨w.2.1, h2⟩)).1, w.2.2) : Γ) = g
    rw [e1.apply_symm_apply, e2.apply_symm_apply]
    exact congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hgC⟩)

private noncomputable def CentralizerSetup.omegaRelInfCenterEquivAbProd {Γ : Type*} [Group Γ]
    [Finite Γ] {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) :
    (omegaRel 2 Γ (_root_.commutator Γ) ⊓ Subgroup.center Γ : Subgroup Γ) ≃*
      AbProd 2 1 1 1 := by
  have hr : 1 ≤ r := by have := S.hℓ; have := S.hℓr; omega
  have hℓ1 : 1 ≤ ℓ := by have := S.hℓ; omega
  let e1 := twoTorsionZModEquiv hr; let e2 := twoTorsionZModEquiv S.hs
  let e3 := twoTorsionZModEquiv hℓ1
  let φ : AbProd 2 1 1 1 →*
      (omegaRel 2 Γ (_root_.commutator Γ) ⊓ Subgroup.center Γ : Subgroup Γ) :=
    { toFun := fun u ↦ ⟨(S.equiv ((e1 u.1).1, (e2 u.2.1).1, (e3 u.2.2).1) : Γ), by
        rw [Subgroup.mem_inf, S.mem_omegaRel_iff_coords, S.mem_center_iff_coords]
        refine ⟨⟨(S.equiv _).2, ?_⟩, ⟨(S.equiv _).2, ?_⟩⟩
        · rw [S.equiv.symm_apply_apply]; exact ⟨(e1 u.1).2, (e2 u.2.1).2⟩
        · rw [S.equiv.symm_apply_apply,
            S.val_cast_zmod_ell_eq_zero_of_two_mul_eq_zero (e1 u.1).2, (e3 u.2.2).2]⟩
      map_one' := Subtype.ext <| by
        change (S.equiv ((e1 1).1, (e2 1).1, (e3 1).1) : Γ) = 1
        rw [map_one, map_one, map_one, Subgroup.coe_one, Subgroup.coe_one, Subgroup.coe_one]
        exact congrArg Subtype.val S.equiv.map_one
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (S.equiv ((e1 (a.1 * b.1)).1, (e2 (a.2.1 * b.2.1)).1,
          (e3 (a.2.2 * b.2.2)).1) : Γ) = _
        rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
        exact congrArg Subtype.val
          (S.equiv.map_mul ((e1 a.1).1, (e2 a.2.1).1, (e3 a.2.2).1)
            ((e1 b.1).1, (e2 b.2.1).1, (e3 b.2.2).1)) }
  refine (MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩).symm
  · have heq := S.equiv.injective (Subtype.ext (congrArg
      (fun u : (omegaRel 2 Γ (_root_.commutator Γ) ⊓ Subgroup.center Γ : Subgroup Γ) ↦ (u : Γ))
      hab))
    exact Prod.ext (e1.injective (Subtype.ext (congrArg Prod.fst heq)))
      (Prod.ext (e2.injective (Subtype.ext (congrArg (fun u ↦ u.2.1) heq)))
        (e3.injective (Subtype.ext (congrArg (fun u ↦ u.2.2) heq))))
  · rw [Subgroup.mem_inf] at hg
    obtain ⟨hgC, h1, h2⟩ := (S.mem_omegaRel_iff_coords g).mp hg.1
    obtain ⟨_, hz⟩ := (S.mem_center_iff_coords g).mp hg.2
    set w := S.equiv.symm ⟨g, hgC⟩
    have h3 : 2 * w.2.2.toAdd = 0 :=
      hz.symm.trans (S.val_cast_zmod_ell_eq_zero_of_two_mul_eq_zero h1)
    refine ⟨(e1.symm ⟨w.1, h1⟩, e2.symm ⟨w.2.1, h2⟩, e3.symm ⟨w.2.2, h3⟩), Subtype.ext ?_⟩
    change (S.equiv ((e1 (e1.symm ⟨w.1, h1⟩)).1, (e2 (e2.symm ⟨w.2.1, h2⟩)).1,
      (e3 (e3.symm ⟨w.2.2, h3⟩)).1) : Γ) = g
    rw [e1.apply_symm_apply, e2.apply_symm_apply, e3.apply_symm_apply]
    exact congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hgC⟩)

private noncomputable def CentralizerSetup.centerEquivAbProd {Γ : Type*} [Group Γ] [Finite Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) :
    Subgroup.center Γ ≃* AbProd 2 (r - 1) s 1 := by
  have hr : 1 ≤ r := by have := S.hℓ; have := S.hℓr; omega
  have hℓ1 : 1 ≤ ℓ := by have := S.hℓ; omega
  let π := ZMod.castHom (Nat.pow_dvd_pow 2 (by have := S.hℓr; omega : ℓ ≤ r - 1)) (ZMod (2 ^ ℓ))
  let e3 := twoTorsionZModEquiv hℓ1
  have : NeZero (2 ^ (r - 1)) := ⟨pow_ne_zero (r - 1) (by decide)⟩
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  have hr_pow : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have h2mul_hom : ∀ a b : ZMod (2 ^ (r - 1)), ((2 * (a + b).val : ℕ) : ZMod (2 ^ r)) =
      ((2 * a.val : ℕ) : ZMod (2 ^ r)) + ((2 * b.val : ℕ) : ZMod (2 ^ r)) := fun a b ↦ by
    rw [ZMod.val_add]
    have hdiv := Nat.mod_add_div (a.val + b.val) (2 ^ (r - 1))
    have rhs_eq : ((2 * a.val : ℕ) : ZMod (2 ^ r)) + ((2 * b.val : ℕ) : ZMod (2 ^ r)) =
        ((2 * ((a.val + b.val) % 2 ^ (r - 1) +
          2 ^ (r - 1) * ((a.val + b.val) / 2 ^ (r - 1))) : ℕ) : ZMod (2 ^ r)) := by
      rw [hdiv]; push_cast; ring
    have hkill : ((2 * ((a.val + b.val) % 2 ^ (r - 1) +
          2 ^ (r - 1) * ((a.val + b.val) / 2 ^ (r - 1))) : ℕ) : ZMod (2 ^ r)) =
        ((2 * ((a.val + b.val) % 2 ^ (r - 1)) : ℕ) : ZMod (2 ^ r)) +
          (((a.val + b.val) / 2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) *
            ((2 * 2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by push_cast; ring
    rw [rhs_eq, hkill, ← hr_pow, ZMod.natCast_self, mul_zero, add_zero]
  let φ : AbProd 2 (r - 1) s 1 →* Subgroup.center Γ :=
    { toFun := fun u ↦ ⟨(S.equiv
          (Multiplicative.ofAdd ((2 * u.1.toAdd.val : ℕ) : ZMod (2 ^ r)), u.2.1,
           Multiplicative.ofAdd (π u.1.toAdd + (e3 u.2.2).1.toAdd)) : Γ), by
        rw [S.mem_center_iff_coords]; refine ⟨(S.equiv _).2, ?_⟩
        rw [S.equiv.symm_apply_apply]; dsimp only [toAdd_ofAdd]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt u.1.toAdd; omega),
          mul_add, (e3 u.2.2).2, add_zero, ZMod.castHom_apply, ZMod.cast_eq_val]
        push_cast; rfl⟩
      map_one' := Subtype.ext <| by
        have h0 : (1 : Multiplicative (ZMod (2 ^ (r - 1)))).toAdd.val = 0 := ZMod.val_zero
        have h0' : (1 : Multiplicative (ZMod (2 ^ (r - 1)))).toAdd = 0 := rfl
        change (S.equiv (Multiplicative.ofAdd
            ((2 * (1 : Multiplicative (ZMod (2 ^ (r - 1)))).toAdd.val : ℕ) : ZMod (2 ^ r)), 1,
          Multiplicative.ofAdd (π (1 : Multiplicative (ZMod (2 ^ (r - 1)))).toAdd +
            (e3 1).1.toAdd)) : Γ) = 1
        rw [h0, h0', mul_zero, Nat.cast_zero, ofAdd_zero, map_zero, map_one, Subgroup.coe_one,
          toAdd_one, add_zero, ofAdd_zero]
        exact congrArg Subtype.val S.equiv.map_one
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (S.equiv
          (Multiplicative.ofAdd ((2 * (a.1.toAdd + b.1.toAdd).val : ℕ) : ZMod (2 ^ r)),
           a.2.1 * b.2.1,
           Multiplicative.ofAdd (π (a.1.toAdd + b.1.toAdd) +
             (e3 (a.2.2 * b.2.2)).1.toAdd)) : Γ) = _
        rw [h2mul_hom, ofAdd_add, show π (a.1.toAdd + b.1.toAdd) + (e3 (a.2.2 * b.2.2)).1.toAdd =
            (π a.1.toAdd + (e3 a.2.2).1.toAdd) + (π b.1.toAdd + (e3 b.2.2).1.toAdd) by
          rw [π.map_add, e3.map_mul, Subgroup.coe_mul, toAdd_mul]; ring, ofAdd_add]
        exact congrArg Subtype.val (S.equiv.map_mul
          (Multiplicative.ofAdd ((2 * a.1.toAdd.val : ℕ) : ZMod (2 ^ r)),
           a.2.1, Multiplicative.ofAdd (π a.1.toAdd + (e3 a.2.2).1.toAdd))
          (Multiplicative.ofAdd ((2 * b.1.toAdd.val : ℕ) : ZMod (2 ^ r)),
           b.2.1, Multiplicative.ofAdd (π b.1.toAdd + (e3 b.2.2).1.toAdd))) }
  refine (MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩).symm
  · have heq :=
      S.equiv.injective (Subtype.ext (congrArg (fun u : Subgroup.center Γ ↦ (u : Γ)) hab))
    have h1 : a.1 = b.1 := Multiplicative.toAdd.injective
      (zmod_two_mul_inj hr (congrArg (fun u ↦ u.1.toAdd) heq))
    have h3_raw := congrArg (fun u ↦ u.2.2.toAdd) heq; dsimp only [toAdd_ofAdd] at h3_raw
    rw [h1] at h3_raw
    exact Prod.ext h1 (Prod.ext (congrArg (fun u ↦ u.2.1) heq)
      (e3.injective (Subtype.ext (Multiplicative.toAdd.injective (add_left_cancel h3_raw)))))
  · obtain ⟨hgC, hz⟩ := (S.mem_center_iff_coords g).mp hg; set w := S.equiv.symm ⟨g, hgC⟩
    have heven : Even w.1.toAdd.val := by
      have hmod2 : ZMod.castHom (dvd_pow_self 2 (by omega : ℓ ≠ 0)) (ZMod 2)
          ((w.1.toAdd.val : ZMod (2 ^ ℓ))) = 0 := by
        rw [hz, map_mul, map_ofNat, (by decide : (2 : ZMod 2) = 0), zero_mul]
      rwa [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self 2 (by omega : ℓ ≠ 0)),
        ZMod.natCast_eq_zero_iff_even] at hmod2
    rcases heven with ⟨q, hq⟩
    let a0 : ZMod (2 ^ (r - 1)) := (q : ZMod (2 ^ (r - 1)))
    have ha0_val : a0.val = q := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt w.1.toAdd; omega)]
    have hw1 : Multiplicative.ofAdd ((2 * a0.val : ℕ) : ZMod (2 ^ r)) = w.1 := by
      rw [show 2 * a0.val = w.1.toAdd.val by omega, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hdiff2 : 2 * (w.2.2.toAdd - π a0) = 0 := by
      rw [mul_sub, ← hz, ZMod.castHom_apply, ZMod.cast_eq_val, ha0_val, hq]; push_cast; ring
    let c0 := e3.symm ⟨Multiplicative.ofAdd (w.2.2.toAdd - π a0), hdiff2⟩
    refine ⟨(Multiplicative.ofAdd a0, w.2.1, c0), Subtype.ext ?_⟩
    change (S.equiv (Multiplicative.ofAdd ((2 * a0.val : ℕ) : ZMod (2 ^ r)), w.2.1,
      Multiplicative.ofAdd (π a0 + (e3 c0).1.toAdd)) : Γ) = g
    have hc0 : (e3 c0).1.toAdd = w.2.2.toAdd - π a0 := by
      change (e3 (e3.symm ⟨Multiplicative.ofAdd (w.2.2.toAdd - π a0), hdiff2⟩)).1.toAdd = _
      rw [e3.apply_symm_apply, toAdd_ofAdd]
    rw [hw1, hc0, add_sub_cancel, ofAdd_toAdd]
    exact congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hgC⟩)

private lemma CentralizerSetup.paperConj_eq_inv_of_mem_omegaRel {Γ : Type*} [Group Γ]
    {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) {g : Γ}
    (hg : g ∈ omegaRel 2 Γ (_root_.commutator Γ)) : paperConj g S.α = g⁻¹ := by
  obtain ⟨hgC, h1, h2⟩ := (S.mem_omegaRel_iff_coords g).mp hg; set w := S.equiv.symm ⟨g, hgC⟩
  have hgw : (S.equiv w : Γ) = g := congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hgC⟩)
  rw [← hgw, paperConj_eq_mul_paperComm, S.paperComm_equiv_eq,
    S.val_cast_zmod_ell_eq_zero_of_two_mul_eq_zero h1, zero_sub,
    ← Subgroup.coe_mul, ← map_mul, ← Subgroup.coe_inv, ← map_inv]
  congr 2; ext
  · change (w.1 * 1).toAdd = (w.1⁻¹).toAdd
    rw [mul_one, toAdd_inv]; exact eq_neg_iff_add_eq_zero.mpr (by rwa [← two_mul])
  · change (w.2.1 * 1).toAdd = (w.2.1⁻¹).toAdd
    rw [mul_one, toAdd_inv]; exact eq_neg_iff_add_eq_zero.mpr (by rwa [← two_mul])
  · change (w.2.2 * Multiplicative.ofAdd (-(2 * w.2.2.toAdd))).toAdd = (w.2.2⁻¹).toAdd
    rw [toAdd_mul, toAdd_ofAdd, toAdd_inv]; ring

private lemma CentralizerSetup.normal_iff_le_center_or_le_omegaRel {Γ : Type*}
    [Group Γ] [Finite Γ] {r s ℓ : ℕ} (S : CentralizerSetup Γ r s ℓ) (K : Subgroup Γ) [IsCyclic K]
    (hK : K ≤ Subgroup.centralizer (_root_.commutator Γ : Set Γ)) :
    K.Normal ↔ K ≤ Subgroup.center Γ ∨ K ≤ omegaRel 2 Γ (_root_.commutator Γ) := by
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ); let _ := S.hC_comm
  refine ⟨fun hNorm ↦ ?_, ?_⟩
  · rw [or_iff_not_imp_left]; intro hnotZ
    obtain ⟨⟨g, hgK⟩, hgen⟩ := (inferInstance : IsCyclic K).exists_generator
    have hK_eq : Subgroup.zpowers g = K :=
      le_antisymm (Subgroup.zpowers_le.mpr hgK) fun y hy ↦ by
        obtain ⟨m, hm⟩ := hgen ⟨y, hy⟩; exact ⟨m, by simpa [Subtype.ext_iff] using hm⟩
    have hgC : g ∈ C := hK hgK
    have hcomm_ne : paperComm g S.α ≠ 1 :=
      mt (S.mem_center_iff_paperComm_eq_one hgC).mpr fun hz ↦
        hnotZ (hK_eq ▸ Subgroup.zpowers_le.mpr hz)
    have hcomm_mem : paperComm g S.α ∈ Subgroup.zpowers g := by
      rw [hK_eq, paperComm_def, show g⁻¹ * S.α⁻¹ * g * S.α = g⁻¹ * (S.α⁻¹ * g * S.α) by group]
      exact K.mul_mem (K.inv_mem hgK) (by simpa using hNorm.conj_mem g hgK S.α⁻¹)
    obtain ⟨t, ht⟩ := exists_nat_pow_of_mem_zpowers hcomm_mem
    set w := S.equiv.symm ⟨g, hgC⟩
    have hgw : (S.equiv w : Γ) = g := congrArg Subtype.val (S.equiv.apply_symm_apply ⟨g, hgC⟩)
    have hwt_eq : w ^ t =
        (1, 1, Multiplicative.ofAdd ((w.1.toAdd.val : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd)) :=
      S.equiv.injective (Subtype.ext (by
        rw [map_pow, Subgroup.coe_pow, hgw, ht, ← hgw, S.paperComm_equiv_eq]))
    have h1 : t • w.1.toAdd = 0 := by simpa [toAdd_pow] using congrArg (fun u ↦ u.1.toAdd) hwt_eq
    have h3 : t • w.2.2.toAdd = (w.1.toAdd.val : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd := by
      simpa [toAdd_pow] using congrArg (fun u ↦ u.2.2.toAdd) hwt_eq
    have h3_ne : t • w.2.2.toAdd ≠ 0 := fun h0 ↦ hcomm_ne (by
      rw [← hgw, S.paperComm_equiv_eq, ← h3, h0, ofAdd_zero]
      exact congrArg Subtype.val S.equiv.map_one)
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
    have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
    set i := w.1.toAdd.val; set k := w.2.2.toAdd.val
    have hit : 2 ^ r ∣ i * t := by
      rw [nsmul_eq_mul, mul_comm] at h1; have hv := congrArg ZMod.val h1
      rw [show w.1.toAdd * (t : ZMod (2 ^ r)) = ((i * t : ℕ) : ZMod (2 ^ r)) by simp [i],
        ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    have hkt_not : ¬ (2 ^ ℓ ∣ k * t) := fun hdvd ↦ h3_ne (by
      rw [nsmul_eq_mul, mul_comm, show w.2.2.toAdd * (t : ZMod (2 ^ ℓ)) =
        ((k * t : ℕ) : ZMod (2 ^ ℓ)) by simp [k]]
      exact (ZMod.natCast_eq_zero_iff (k * t) (2 ^ ℓ)).mpr hdvd)
    have hrel : (2 ^ ℓ : ℤ) ∣ (k * t : ℤ) - (i : ℤ) + 2 * (k : ℤ) := by
      rw [show (2 ^ ℓ : ℤ) = ((2 ^ ℓ : ℕ) : ℤ) by push_cast; rfl,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [show (k : ZMod (2 ^ ℓ)) = w.2.2.toAdd from ZMod.natCast_zmod_val _,
        show w.2.2.toAdd * (t : ZMod (2 ^ ℓ)) = (i : ZMod (2 ^ ℓ)) - 2 * w.2.2.toAdd by
          simpa [nsmul_eq_mul, mul_comm, i] using h3]; ring
    obtain ⟨m, hm_odd, ht_eq⟩ := exists_odd_mul_two_of_dvd_rels S.hℓr hit hkt_not hrel
    let _ : Fintype C := Fintype.ofFinite C
    have hg_powM : g ^ (2 ^ (r + s + ℓ)) = 1 := by
      have hc_pow : (⟨g, hgC⟩ : C) ^ Fintype.card C = 1 := pow_card_eq_one
      rw [← Fintype.card_congr S.equiv.toEquiv, card_abProd_two] at hc_pow
      exact congrArg Subtype.val hc_pow
    obtain ⟨a, b, hab⟩ := (hm_odd.coprime_two_right.pow_right (r + s + ℓ)).isCoprime
    have hg2_eq : g ^ 2 = (paperComm g S.α) ^ a := by
      have hab' : a * (m : ℤ) + b * (2 ^ (r + s + ℓ) : ℤ) = 1 := by push_cast at hab; exact hab
      calc g ^ 2 = (g ^ (2 : ℕ)) ^ (a * (m : ℤ) + b * (2 ^ (r + s + ℓ) : ℤ)) := by
              rw [hab', zpow_one]
        _ = ((g ^ (2 * m)) ^ a) * ((g ^ (2 ^ (r + s + ℓ))) ^ (2 * b)) := by
              rw [zpow_add]; congr 1 <;>
                · rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
                  congr 1; push_cast; ring
        _ = (paperComm g S.α) ^ a := by rw [← ht_eq, ht, hg_powM, one_zpow, mul_one]
    have hcomm_in : paperComm g S.α ∈ _root_.commutator Γ := by
      rw [paperComm_def, _root_.commutator_def,
        show g⁻¹ * S.α⁻¹ * g * S.α = g⁻¹ * S.α⁻¹ * (g⁻¹)⁻¹ * (S.α⁻¹)⁻¹ by group]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [← hK_eq, Subgroup.zpowers_le]
    exact mem_omegaRel_two_of_sq_mem (hg2_eq ▸ Subgroup.zpow_mem _ hcomm_in a)
  · rintro (hZ | hΩ)
    · exact ⟨fun k hk x ↦ by
        rw [Subgroup.mem_center_iff.mp (hZ hk) x, mul_inv_cancel_right]; exact hk⟩
    · have hcl : Subgroup.closure (insert S.α (C : Set Γ)) ≤ Subgroup.normalizer (K : Set Γ) := by
        rw [Subgroup.closure_le]; rintro x (rfl | hxC)
        · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]; intro k; constructor <;> intro hk
          · have hinv := S.paperConj_eq_inv_of_mem_omegaRel (hΩ (K.inv_mem hk))
            rw [paperConj_def, inv_inv] at hinv
            rw [show S.α * k * S.α⁻¹ = S.α * (S.α⁻¹ * k⁻¹ * S.α) * S.α⁻¹ by rw [hinv]]
            simpa [mul_assoc] using K.inv_mem hk
          · have h1 := S.paperConj_eq_inv_of_mem_omegaRel (hΩ hk); rw [paperConj_def] at h1
            rw [show k = (S.α * k * S.α⁻¹)⁻¹ by
              calc k = S.α⁻¹ * (S.α * k * S.α⁻¹) * S.α := by group
                _ = (S.α * k * S.α⁻¹)⁻¹ := h1]
            exact K.inv_mem hk
        · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]; intro k; constructor <;> intro hk
          · have hcomm : x * k = k * x :=
              congrArg Subtype.val (mul_comm' (⟨x, hxC⟩ : C) ⟨k, hK hk⟩)
            rw [hcomm, mul_inv_cancel_right]; exact hk
          · have hcomm : x⁻¹ * (x * k * x⁻¹) = (x * k * x⁻¹) * x⁻¹ :=
              congrArg Subtype.val (mul_comm' (⟨x⁻¹, C.inv_mem hxC⟩ : C) ⟨x * k * x⁻¹, hK hk⟩)
            rw [show k = x⁻¹ * (x * k * x⁻¹) * x by group, hcomm]
            simpa [mul_assoc] using hk
      rw [S.closure_insert_eq_top] at hcl
      exact ⟨fun k hk x ↦ (Subgroup.mem_normalizer_iff.mp (hcl (Subgroup.mem_top x)) k).mp hk⟩

private noncomputable def centralizerSetupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    CentralizerSetup (GroupG n m ℓ) n (m - 1) ℓ := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  obtain ⟨-, hc1, hc3⟩ := inv_mul_sq_and_conj_of_paper_rels (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
  refine
    { α := genX n m ℓ, u₁ := (genX n m ℓ)⁻¹ * genY n m ℓ, u₂ := genY n m ℓ ^ 2, γ := genZ n m ℓ
      hℓ := hℓ, hℓr := by omega, hs := by omega
      hC_comm := isMulCommutative_centralizer_commutator_groupG hℓ hℓm hmn
      hC_idx := index_centralizer_commutator_groupG hℓ hℓm hmn
      hα_not := by
        rw [mem_centralizer_commutator_groupG_iff hℓ hn hm, equivModelG_genX]
        simp [not_even_zmod_one_val hn]
      hcomm_eq := commutator_groupG_eq_zpowers n m ℓ
      hsq_mem_C := fun g hg2 ↦ by
        rw [mem_centralizer_commutator_groupG_iff hℓ hn hm]
        rw [commutator_groupG_eq_zpowers] at hg2
        obtain ⟨t, ht⟩ := exists_nat_pow_of_mem_zpowers hg2
        have hm_eq := congrArg (equivModelG hn hm) ht.symm
        rw [map_pow, sq, mul_modelG_apply hn hm, map_pow, equivModelG_genZ,
          pow_modelGZ hn hm] at hm_eq
        have hx2 : 2 * (equivModelG hn hm g).xExp = 0 := by
          simpa [modelGMul_xExp, ← two_mul] using congrArg ModelG.xExp hm_eq
        have hy2 : 2 * (equivModelG hn hm g).yExp = 0 := by
          simpa [modelGMul_yExp, ← two_mul] using congrArg ModelG.yExp hm_eq
        exact iff_of_true (zmod_even_of_two_mul_eq_zero (by omega) hx2)
          (zmod_even_of_two_mul_eq_zero (by omega) hy2)
      hu₁C := inv_genX_mul_genY_mem_centralizer n m ℓ
      hu₂C := y_sq_mem_centralizer_commutator n m ℓ
      hγC := genZ_mem_centralizer_commutator hℓ hn hm
      hγ_pow := genZ_pow n m ℓ
      hconj₁ := hc1
      hconj₂ := by
        rw [paperConj_def, Subgroup.mem_center_iff.mp (y_sq_mem_center n m ℓ) (genX n m ℓ)⁻¹,
          mul_assoc, inv_mul_cancel, mul_one]
      hconj₃ := hc3
      equiv := abProdCentralizerGroupG hℓ hℓm hmn
      equiv_apply := abProdCentralizerGroupG_coe_apply hℓ hℓm hmn }

private noncomputable def centralizerSetupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    CentralizerSetup (GroupH n m ℓ) m (n - 1) ℓ := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  obtain ⟨-, hc1, hc3⟩ := inv_mul_sq_and_conj_of_paper_rels (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
  refine
    { α := genA n m ℓ, u₁ := (genA n m ℓ)⁻¹ * genB n m ℓ, u₂ := genA n m ℓ ^ 2, γ := genC n m ℓ
      hℓ := hℓ, hℓr := hℓm, hs := by omega
      hC_comm := isMulCommutative_centralizer_commutator_groupH hℓ hℓm hmn
      hC_idx := index_centralizer_commutator_groupH hℓ hℓm hmn
      hα_not := by
        rw [mem_centralizer_commutator_groupH_iff hℓ hn hm, equivModelH_genA]
        simp [not_even_zmod_one_val hn]
      hcomm_eq := commutator_groupH_eq_zpowers n m ℓ
      hsq_mem_C := fun g hg2 ↦ by
        rw [mem_centralizer_commutator_groupH_iff hℓ hn hm]
        rw [commutator_groupH_eq_zpowers] at hg2
        obtain ⟨t, ht⟩ := exists_nat_pow_of_mem_zpowers hg2
        have hm_eq := congrArg (equivModelH hn hm) ht.symm
        rw [map_pow, sq, mul_modelH_apply hn hm, map_pow, equivModelH_genC,
          pow_modelHC hn hm] at hm_eq
        have hb2 : 2 * (equivModelH hn hm g).bExp = 0 := by
          simpa [modelHMul_bExp, ← two_mul] using congrArg ModelH.bExp hm_eq
        have ha_raw : 2 * (equivModelH hn hm g).aExp +
            modelHCarry n m (equivModelH hn hm g).bExp (equivModelH hn hm g).bExp = 0 := by
          simpa [modelHMul_aExp, ← two_mul] using congrArg ModelH.aExp hm_eq
        have ha_even : Even (equivModelH hn hm g).aExp.val := by
          have hdvd4 : 4 ∣ 2 ^ n := by
            obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
            rw [pow_add]; exact dvd_mul_left 4 _
          let π4 := ZMod.castHom hdvd4 (ZMod 4)
          have hcarry4 : π4 (modelHCarry n m (equivModelH hn hm g).bExp
              (equivModelH hn hm g).bExp) = 0 := by
            simp only [modelHCarry_def]; split_ifs
            · obtain ⟨d, hm_eq2⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
              rw [hm_eq2, pow_add, map_mul,
                show π4 (2 ^ 2) = 0 by rw [map_pow, map_ofNat]; decide, mul_zero]
            · simp
          have h4 := congrArg π4 ha_raw
          rw [map_add, hcarry4, add_zero, map_zero, map_mul, map_ofNat,
            ZMod.castHom_apply, ZMod.cast_eq_val] at h4
          have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
          have hv := congrArg ZMod.val h4
          rw [show (2 : ZMod 4) * ((equivModelH hn hm g).aExp.val : ZMod 4) =
            ((2 * (equivModelH hn hm g).aExp.val : ℕ) : ZMod 4) by push_cast; rfl,
            ZMod.val_natCast, ZMod.val_zero] at hv
          rcases Nat.dvd_of_mod_eq_zero hv with ⟨q, hq⟩; exact ⟨q, by omega⟩
        exact iff_of_true ha_even (zmod_even_of_two_mul_eq_zero (by omega) hb2)
      hu₁C := inv_genA_mul_genB_mem_centralizer n m ℓ
      hu₂C := a_sq_mem_centralizer_commutator n m ℓ
      hγC := genC_mem_centralizer_commutator hℓ hn hm
      hγ_pow := genC_pow n m ℓ
      hconj₁ := hc1
      hconj₂ := by
        rw [paperConj_def, Subgroup.mem_center_iff.mp (a_sq_mem_center n m ℓ) (genA n m ℓ)⁻¹,
          mul_assoc, inv_mul_cancel, mul_one]
      hconj₃ := hc3
      equiv := abProdCentralizerGroupHSwap hℓ hℓm hmn
      equiv_apply := abProdCentralizerGroupHSwap_coe_apply hℓ hℓm hmn }

/-- Relative torsion subgroup $\Omega_2(G : G')$ is contained in $C_G(G')$ when
$2 \le \ell < m < n$. -/
theorem omegaRel_commutator_le_centralizer_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) ≤
      Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)) :=
  fun g hg ↦ (((centralizerSetupG hℓ hℓm hmn).mem_omegaRel_iff_coords g).mp hg).1

/-- Relative torsion subgroup $\Omega_2(H : H')$ is contained in $C_H(H')$ when
$2 \le \ell < m < n$. -/
theorem omegaRel_commutator_le_centralizer_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) ≤
      Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) :=
  fun g hg ↦ (((centralizerSetupH hℓ hℓm hmn).mem_omegaRel_iff_coords g).mp hg).1

/-- Explicit group isomorphism $Z(G) \simeq C_{2^{n - 1}} \times C_{2^{m - 1}} \times C_2$
when $2 \le \ell < m < n$. -/
noncomputable def centerGroupGEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Subgroup.center (GroupG n m ℓ) ≃* AbProd 2 (n - 1) (m - 1) 1 :=
  (centralizerSetupG hℓ hℓm hmn).centerEquivAbProd

/-- Explicit group isomorphism $Z(H) \simeq C_{2^{n - 1}} \times C_{2^{m - 1}} \times C_2$
when $2 \le \ell < m < n$. -/
noncomputable def centerGroupHEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Subgroup.center (GroupH n m ℓ) ≃* AbProd 2 (n - 1) (m - 1) 1 :=
  (centralizerSetupH hℓ hℓm hmn).centerEquivAbProd.trans (abProdSwap12 2 (m - 1) (n - 1) 1)

/-- Explicit group isomorphism $Z(G) \simeq Z(H)$ when $2 \le \ell < m < n$. -/
noncomputable def centerGroupGEquivCenterGroupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Subgroup.center (GroupG n m ℓ) ≃* Subgroup.center (GroupH n m ℓ) :=
  (centerGroupGEquivAbProd hℓ hℓm hmn).trans (centerGroupHEquivAbProd hℓ hℓm hmn).symm

/-- Explicit group isomorphism $\Omega_2(G : G') \simeq C_2 \times C_2 \times C_{2^\ell}$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelCommutatorGroupGEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) ≃* AbProd 2 1 1 ℓ :=
  (centralizerSetupG hℓ hℓm hmn).omegaRelEquivAbProd

/-- Explicit group isomorphism $\Omega_2(H : H') \simeq C_2 \times C_2 \times C_{2^\ell}$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelCommutatorGroupHEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) ≃* AbProd 2 1 1 ℓ :=
  (centralizerSetupH hℓ hℓm hmn).omegaRelEquivAbProd

/-- Explicit group isomorphism $\Omega_2(G : G') \simeq \Omega_2(H : H')$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelCommutatorGroupGEquivGroupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) ≃*
      omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) :=
  (omegaRelCommutatorGroupGEquivAbProd hℓ hℓm hmn).trans
    (omegaRelCommutatorGroupHEquivAbProd hℓ hℓm hmn).symm

/-- Explicit group isomorphism $\Omega_2(G : G') \cap Z(G) \simeq C_2 \times C_2 \times C_2$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelInfCenterGroupGEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) ⊓
      Subgroup.center (GroupG n m ℓ) : Subgroup (GroupG n m ℓ)) ≃* AbProd 2 1 1 1 :=
  (centralizerSetupG hℓ hℓm hmn).omegaRelInfCenterEquivAbProd

/-- Explicit group isomorphism $\Omega_2(H : H') \cap Z(H) \simeq C_2 \times C_2 \times C_2$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelInfCenterGroupHEquivAbProd {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) ⊓
      Subgroup.center (GroupH n m ℓ) : Subgroup (GroupH n m ℓ)) ≃* AbProd 2 1 1 1 :=
  (centralizerSetupH hℓ hℓm hmn).omegaRelInfCenterEquivAbProd

/-- Explicit group isomorphism $\Omega_2(G : G') \cap Z(G) \simeq \Omega_2(H : H') \cap Z(H)$
when $2 \le \ell < m < n$. -/
noncomputable def omegaRelInfCenterGroupGEquivGroupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) ⊓
      Subgroup.center (GroupG n m ℓ) : Subgroup (GroupG n m ℓ)) ≃*
    (omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) ⊓
      Subgroup.center (GroupH n m ℓ) : Subgroup (GroupH n m ℓ)) :=
  (omegaRelInfCenterGroupGEquivAbProd hℓ hℓm hmn).trans
    (omegaRelInfCenterGroupHEquivAbProd hℓ hℓm hmn).symm

/-- A cyclic subgroup $K \le C_G(G')$ is normal in $G(n, m, \ell)$ if and only if
$K \le Z(G)$ or $K \le \Omega_2(G : G')$, when $2 \le \ell < m < n$. -/
theorem normal_iff_le_center_or_le_omegaRel_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n)
    (K : Subgroup (GroupG n m ℓ)) [IsCyclic K]
    (hK : K ≤ Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))) :
    K.Normal ↔ K ≤ Subgroup.center (GroupG n m ℓ) ∨
      K ≤ omegaRel 2 (GroupG n m ℓ) (_root_.commutator (GroupG n m ℓ)) :=
  (centralizerSetupG hℓ hℓm hmn).normal_iff_le_center_or_le_omegaRel K hK

/-- A cyclic subgroup $K \le C_H(H')$ is normal in $H(n, m, \ell)$ if and only if
$K \le Z(H)$ or $K \le \Omega_2(H : H')$, when $2 \le \ell < m < n$. -/
theorem normal_iff_le_center_or_le_omegaRel_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n)
    (K : Subgroup (GroupH n m ℓ)) [IsCyclic K]
    (hK : K ≤ Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))) :
    K.Normal ↔ K ≤ Subgroup.center (GroupH n m ℓ) ∨
      K ≤ omegaRel 2 (GroupH n m ℓ) (_root_.commutator (GroupH n m ℓ)) :=
  (centralizerSetupH hℓ hℓm hmn).normal_iff_le_center_or_le_omegaRel K hK

end UnifiedCentralizerAndNormalCyclic

end Papers.arxiv_2508_14169
