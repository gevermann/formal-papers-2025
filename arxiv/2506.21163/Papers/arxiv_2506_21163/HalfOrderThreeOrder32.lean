module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Chhajer, Sumana Hatui, Palash
   Sharma, "Finite groups with nearly half as many cyclic subgroups as elements",
   arXiv:2506.21163, https://arxiv.org/abs/2506.21163v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2506_21163.ConcreteGroups
public import Papers.arxiv_2506_21163.HalfOrderThreeProps

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.KeyStep
import Papers.arxiv_2506_21163.TwoGroupThreeInvolutions
import Papers.arxiv_2506_21163.TwoGroupUniqueInv

/-!
# Classification of $2$-Groups with $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 3$

This module formalizes Lemma 3.5, the complete classification of finite groups
satisfying `PropertyP2` with two cyclic subgroups of order $8$, from Chhajer, Hatui, and Sharma
(*Finite groups with nearly half as many cyclic subgroups as elements*, `arXiv:2506.21163v2`),
proved under standard Lean axioms:

* `lemma6_of_cyclicSubgroupCount` and `lemma6`: every finite group satisfying `PropertyP2` with
  two cyclic subgroups of order $8$ is a $2$-group isomorphic to $C_8 \times C_2$, $M_{16}$,
  `SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`, or $Q_{16} \times C_2$.

## Main declarations

* `Papers.arxiv_2506_21163.lemma6_of_cyclicSubgroupCount`
* `Papers.arxiv_2506_21163.lemma6`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* `\label{lemma6}` (Section 3.2, lines 497–504): `lemma6_of_cyclicSubgroupCount`, `lemma6`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 4. Complete $2$-Group Classification for $n_8(G) = 2$ -/

section LemmaSixSection

private def zmodPowerHom {G : Type*} [Group G] {k : ℕ} {x : G} (hx : x ^ k = 1) :
    Multiplicative (ZMod k) →* G :=
  (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    simpa using congrArg Additive.ofMul hx⟩).toMultiplicativeLeft

private lemma zmodPowerHom_ofAdd_one {G : Type*} [Group G] {k : ℕ} {x : G}
    (hx : x ^ k = 1) : zmodPowerHom hx (Multiplicative.ofAdd 1) = x := by
  let p : {f : ℤ →+ Additive G // f (k : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by simpa using congrArg Additive.ofMul hx⟩
  simpa only [zmodPowerHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, Int.cast_one, one_smul] using
    congrArg Additive.toMul (ZMod.lift_coe k p 1)

private lemma zmod_eq_ofAdd_one_pow {k : ℕ} [NeZero k] (y : Multiplicative (ZMod k)) :
    y = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd y).val := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma zmod_hom_ext {G : Type*} [Group G] {k : ℕ} [NeZero k]
    {f₁ f₂ : Multiplicative (ZMod k) →* G}
    (h1 : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) : f₁ = f₂ :=
  MonoidHom.ext fun y ↦ by rw [zmod_eq_ofAdd_one_pow y, map_pow, map_pow, h1]

private lemma zmodPowerHom_injective_and_range {G : Type*} [Group G] {k : ℕ} [Fact (1 < k)]
    {x : G} (hx : x ^ k = 1) (hord : orderOf x = k) :
    Function.Injective (zmodPowerHom hx) ∧ (zmodPowerHom hx).range = Subgroup.zpowers x := by
  have : NeZero k := ⟨(Fact.out : 1 < k).ne_bot⟩
  have hfn1 : zmodPowerHom hx (Multiplicative.ofAdd 1) = x := zmodPowerHom_ofAdd_one hx
  refine ⟨?_, le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨Multiplicative.ofAdd 1, hfn1⟩)⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro y hy
    rw [MonoidHom.mem_ker, zmod_eq_ofAdd_one_pow y, map_pow, hfn1] at hy
    have hdvd : k ∣ (Multiplicative.toAdd y).val := by
      have h1 := orderOf_dvd_of_pow_eq_one hy; rwa [hord] at h1
    have h0 : (Multiplicative.toAdd y).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd y).val_lt
    rw [zmod_eq_ofAdd_one_pow y, h0, pow_zero]
  · rintro _ ⟨y, rfl⟩
    rw [zmod_eq_ofAdd_one_pow y, map_pow, hfn1]; exact Subgroup.npow_mem_zpowers x _

private lemma nonempty_mulEquiv_semidirect_zmod4 {N G : Type*} [Group N] [Finite N]
    [Group G] [Finite G] (φ : Multiplicative (ZMod 4) →* MulAut N)
    (fn : N →* G) (hfn : Function.Injective fn) {s : G} (hs4 : s ^ 4 = 1)
    (hs2 : s ^ 2 ∉ fn.range)
    (hcard : Nat.card (N ⋊[φ] Multiplicative (ZMod 4)) = Nat.card G)
    (hconj : ∀ n : N, fn (φ (Multiplicative.ofAdd 1) n) = s * fn n * s⁻¹) :
    Nonempty (G ≃* N ⋊[φ] Multiplicative (ZMod 4)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  let fg := zmodPowerHom hs4
  have hfg1 : fg (Multiplicative.ofAdd 1) = s := zmodPowerHom_ofAdd_one hs4
  have hpow_conj : ∀ (r : ℕ) (n : N),
      fn (((φ (Multiplicative.ofAdd 1)) ^ r) n) = s ^ r * fn n * (s ^ r)⁻¹ := fun r ↦ by
    induction r with
    | zero => intro n; simp
    | succ r ih => intro n; rw [pow_succ', MulAut.mul_apply, hconj, ih n, pow_succ']; group
  have hcompat : ∀ y : Multiplicative (ZMod 4),
      fn.comp (φ y).toMonoidHom = (MulAut.conj (fg y)).toMonoidHom.comp fn := fun y ↦
    MonoidHom.ext fun n ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [zmod_eq_ofAdd_one_pow y, map_pow, map_pow, hfg1]; exact hpow_conj _ n
  let Φ : N ⋊[φ] Multiplicative (ZMod 4) →* G := SemidirectProduct.lift fn fg hcompat
  have hinj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨n, y⟩ hker
    have hmul : fn n * s ^ (Multiplicative.toAdd y).val = 1 := by
      have h1 : Φ (SemidirectProduct.inl n * SemidirectProduct.inr y) = 1 := by
        rwa [show SemidirectProduct.inl n * SemidirectProduct.inr y = ⟨n, y⟩ by ext <;> simp]
      rwa [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
        zmod_eq_ofAdd_one_pow y, map_pow, hfg1] at h1
    have hsr_mem : s ^ (Multiplicative.toAdd y).val ∈ fn.range :=
      ⟨n⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hmul).symm⟩
    have hr_lt : (Multiplicative.toAdd y).val < 4 := (Multiplicative.toAdd y).val_lt
    rcases (by omega : (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1 ∨
        (Multiplicative.toAdd y).val = 2 ∨ (Multiplicative.toAdd y).val = 3) with h0 | h1 | h2 | h3
    · rw [h0, pow_zero, mul_one] at hmul
      exact SemidirectProduct.ext (hfn (hmul.trans fn.map_one.symm))
        (by change y = 1; rw [zmod_eq_ofAdd_one_pow y, h0, pow_zero])
    · rw [h1, pow_one] at hsr_mem; exact False.elim (hs2 (pow_mem hsr_mem 2))
    · rw [h2] at hsr_mem; exact False.elim (hs2 hsr_mem)
    · rw [h3] at hsr_mem
      have hs_eq : s = (s ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ'])
      exact False.elim (hs2 (pow_mem (hs_eq ▸ inv_mem hsr_mem) 2))
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype (N ⋊[φ] Multiplicative (ZMod 4)) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨(MulEquiv.ofBijective Φ
    ((Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩)).symm⟩

private lemma nonempty_mulEquiv_splitMetacyclic_8_4 {G : Type*} [Group G] [Finite G]
    (u : (ZMod 8)ˣ) (hu : u ^ 4 = 1) (hcard : Nat.card G = 32)
    {a s : G} (ha_ord : orderOf a = 8) (hs4 : s ^ 4 = 1)
    (hs2_notMem : s ^ 2 ∉ Subgroup.zpowers a)
    (hconj : s * a * s⁻¹ = a ^ (u : ZMod 8).val) :
    Nonempty (G ≃* SplitMetacyclicGroup 8 4 u hu) := by
  have : Fact (1 < 8) := ⟨by decide⟩
  have ha8 : a ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  obtain ⟨hfn_inj, hfn_range⟩ := zmodPowerHom_injective_and_range ha8 ha_ord
  let fn := zmodPowerHom ha8
  have hfn1 : fn (Multiplicative.ofAdd 1) = a := zmodPowerHom_ofAdd_one ha8
  have hact_eq : fn.comp (SplitMetacyclicGroup.action 8 4 u hu (Multiplicative.ofAdd 1)).toMonoidHom
      = (MulAut.conj s).toMonoidHom.comp fn := zmod_hom_ext <| by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      SplitMetacyclicGroup.action_ofAdd_one, mul_one, hfn1]
    rw [zmod_eq_ofAdd_one_pow (Multiplicative.ofAdd (u : ZMod 8)), toAdd_ofAdd, map_pow,
      hfn1, hconj]
  exact nonempty_mulEquiv_semidirect_zmod4 _ fn hfn_inj hs4 (hfn_range.symm ▸ hs2_notMem)
    ((SplitMetacyclicGroup.nat_card 8 4 u hu).trans hcard.symm)
    fun n ↦ DFunLike.congr_fun hact_eq n

private lemma nonempty_mulEquiv_q16_prod_zmod2 {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 32) {a₁ s z₁ : G} (ha_ord : orderOf a₁ = 8)
    (hs2 : s ^ 2 = a₁ ^ 4) (hconj : s * a₁ * s⁻¹ = a₁⁻¹)
    (hs_notMem : s ∉ Subgroup.zpowers a₁) (hz₁_sq : z₁ ^ 2 = 1)
    (hz₁_notMem : z₁ ∉ Subgroup.zpowers a₁)
    (haz₁ : Commute a₁ z₁) (hsz₁ : Commute s z₁) :
    Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) := by
  have : Fact (1 < 2) := ⟨by decide⟩
  have ha8 : a₁ ^ (2 * 4) = 1 := by rw [show 2 * 4 = 8 by decide, ← ha_ord, pow_orderOf_eq_one]
  let φQ : QuaternionGroup 4 →* G := QuaternionGroup.liftHom ha8 hs2 hconj
  have hφQ_inj : Function.Injective φQ :=
    QuaternionGroup.liftHom_injective ha_ord hs2 hconj hs_notMem
  let φZ : Multiplicative (ZMod 2) →* G := zmodPowerHom hz₁_sq
  have hφZ1 : φZ (Multiplicative.ofAdd 1) = z₁ := zmodPowerHom_ofAdd_one hz₁_sq
  have hcomm_Q : (MulAut.conj z₁).toMonoidHom.comp φQ = φQ :=
    QuaternionGroup.hom_ext
      (by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φQ,
            QuaternionGroup.liftHom_a_one]; exact mul_inv_eq_iff_eq_mul.mpr haz₁.symm)
      (by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φQ,
            QuaternionGroup.liftHom_xa_zero]; exact mul_inv_eq_iff_eq_mul.mpr hsz₁.symm)
  have hcomm_all : ∀ (q : QuaternionGroup 4) (y : Multiplicative (ZMod 2)),
      Commute (φQ q) (φZ y) := fun q y ↦ by
    have hqz : Commute (φQ q) z₁ :=
      (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hcomm_Q q)).symm
    rw [zmod_eq_ofAdd_one_pow y, map_pow, hφZ1]; exact hqz.pow_right _
  let Φ : QuaternionGroup 4 × Multiplicative (ZMod 2) →* G :=
    { toFun := fun p ↦ φQ p.1 * φZ p.2
      map_one' := by simp
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc φQ p₁.1 * φQ p₂.1 * (φZ p₁.2 * φZ p₂.2)
            = φQ p₁.1 * (φQ p₂.1 * φZ p₁.2) * φZ p₂.2 := by group
          _ = φQ p₁.1 * (φZ p₁.2 * φQ p₂.1) * φZ p₂.2 := by rw [(hcomm_all p₂.1 p₁.2).eq]
          _ = (φQ p₁.1 * φZ p₁.2) * (φQ p₂.1 * φZ p₂.2) := by group }
  have hinj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨q, y⟩ hker
    change φQ q * φZ y = 1 at hker
    have hr_lt : (Multiplicative.toAdd y).val < 2 := (Multiplicative.toAdd y).val_lt
    rcases (by omega : (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1) with
      h0 | h1
    · have hy1 : y = 1 := by rw [zmod_eq_ofAdd_one_pow y, h0, pow_zero]
      subst hy1; rw [map_one, mul_one] at hker
      exact Prod.ext (hφQ_inj (hker.trans φQ.map_one.symm)) rfl
    · have hy_eq : y = Multiplicative.ofAdd 1 := by rw [zmod_eq_ofAdd_one_pow y, h1, pow_one]
      rw [hy_eq, hφZ1] at hker
      have hz_eq : z₁ = φQ q⁻¹ := by rw [map_inv]; exact eq_inv_of_mul_eq_one_right hker
      have hz_ne1 : z₁ ≠ 1 := fun h1' ↦ hz₁_notMem (h1' ▸ (Subgroup.zpowers a₁).one_mem)
      have hq_ord2 : orderOf q⁻¹ = 2 := by
        rw [← orderOf_injective φQ hφQ_inj q⁻¹, ← hz_eq]
        exact Group.IsInvolution.orderOf_eq_two ⟨hz₁_sq, hz_ne1⟩
      have hq_a4 : q⁻¹ = (QuaternionGroup.a 1) ^ 4 :=
        ((QuaternionGroup.orderOf_eq_two_iff (by decide : 4 ≠ 0)).mp hq_ord2).trans (by decide)
      rw [hq_a4, map_pow, QuaternionGroup.liftHom_a_one] at hz_eq
      exact False.elim (hz₁_notMem (hz_eq ▸ Subgroup.npow_mem_zpowers a₁ 4))
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨(MulEquiv.ofBijective Φ
    ((Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using
        natCard_q16_prod_zmod2.trans hcard.symm⟩)).symm⟩

private lemma nonempty_mulEquiv_smallGroup32_10 {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 32) {a₁ z₁ g : G} (ha_ord : orderOf a₁ = 8)
    (hz₁_sq : z₁ ^ 2 = 1) (hz₁_notMem : z₁ ∉ Subgroup.zpowers a₁)
    (haz₁ : Commute a₁ z₁) (hgz₁ : Commute g z₁)
    (hg2 : g ^ 2 = a₁ ^ 4) (hconj : g * a₁ * g⁻¹ = a₁ ^ 3 * z₁) :
    Nonempty (G ≃* SmallGroup32_10) := by
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := fun h4 ↦ by
    have := orderOf_dvd_of_pow_eq_one h4; rw [ha_ord] at this; omega
  let b : G := a₁ ^ 2 * z₁
  have hb_sq : b ^ 2 = g ^ 2 := by
    dsimp only [b]; rw [(haz₁.pow_left 2).mul_pow, ← pow_mul, hz₁_sq, mul_one, hg2]
  have hb_inv : b⁻¹ = a₁ ^ 6 * z₁ := inv_eq_of_mul_eq_one_right <| by
    dsimp only [b]
    calc a₁ ^ 2 * z₁ * (a₁ ^ 6 * z₁) = a₁ ^ 2 * (z₁ * a₁ ^ 6) * z₁ := by group
      _ = (a₁ ^ 2 * a₁ ^ 6) * (z₁ * z₁) := by rw [(haz₁.pow_left 6).symm.eq]; group
      _ = 1 := by rw [← pow_add, ha8, ← sq, hz₁_sq, one_mul]
  have hconj_b : g * b * g⁻¹ = b⁻¹ := by
    have hga2 : g * a₁ ^ 2 * g⁻¹ = (g * a₁ * g⁻¹) ^ 2 := by
      simpa only [MulAut.conj_apply] using map_pow (MulAut.conj g) a₁ 2
    calc g * b * g⁻¹ = (g * a₁ ^ 2 * g⁻¹) * (g * z₁ * g⁻¹) := by dsimp only [b]; group
      _ = (a₁ ^ 3 * z₁) ^ 2 * z₁ := by rw [hga2, hconj, mul_inv_eq_iff_eq_mul.mpr hgz₁]
      _ = a₁ ^ 6 * z₁ := by rw [(haz₁.pow_left 3).mul_pow, ← pow_mul, hz₁_sq, mul_one]
      _ = b⁻¹ := hb_inv.symm
  have hgb : g * b = b⁻¹ * g := mul_inv_eq_iff_eq_mul.mp hconj_b
  have hgb_inv : g * b⁻¹ = b * g := mul_inv_eq_iff_eq_mul.mp <| by
    calc g * b⁻¹ * g⁻¹ = (g * b * g⁻¹)⁻¹ := by group
      _ = b := by rw [hconj_b, inv_inv]
  let i₀ : G := b⁻¹ * g
  let j₀ : G := g
  let t₀ : G := i₀⁻¹ * a₁
  have hi₀_sq : i₀ ^ 2 = a₁ ^ 4 := by
    calc i₀ ^ 2 = b⁻¹ * (g * b⁻¹) * g := by dsimp only [i₀]; rw [sq]; group
      _ = g ^ 2 := by rw [hgb_inv, inv_mul_cancel_left, ← sq]
      _ = a₁ ^ 4 := hg2
  have hi₀_ord : orderOf i₀ = 2 * 2 := by
    have hi₀4 : i₀ ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hi₀_sq, ← pow_mul, ha8]
    have hdvd := orderOf_dvd_of_pow_eq_one hi₀4
    have hpos := orderOf_pos i₀
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hndvd : ¬ orderOf i₀ ∣ 2 := fun h ↦ ha4_ne1 (hi₀_sq ▸ orderOf_dvd_iff_pow_eq_one.mp h)
    interval_cases h : orderOf i₀ <;> simp_all
  have hj₀_sq : j₀ ^ 2 = i₀ ^ 2 := hg2.trans hi₀_sq.symm
  have hconj_ji : j₀ * i₀ * j₀⁻¹ = i₀⁻¹ := by
    have h1 : j₀ * i₀ * j₀⁻¹ = b * g := by
      dsimp only [j₀, i₀]; rw [← mul_assoc, hgb_inv, mul_inv_cancel_right]
    rw [h1]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    calc b⁻¹ * g * (b * g) = b⁻¹ * (g * b) * g := by group
      _ = (b ^ 2)⁻¹ * g ^ 2 := by rw [hgb]; simp only [sq, mul_inv_rev, mul_assoc]
      _ = 1 := by rw [hb_sq, inv_mul_cancel]
  have hit : i₀ * t₀ = a₁ := mul_inv_cancel_left i₀ a₁
  have htj : t₀ * j₀ = a₁ := by
    have hga : g * a₁ = a₁ ^ 3 * z₁ * g := mul_inv_eq_iff_eq_mul.mp hconj
    have hia : i₀ * a₁ = a₁ * g := by
      calc i₀ * a₁ = b⁻¹ * (g * a₁) := by dsimp only [i₀]; group
        _ = a₁ ^ 6 * (z₁ * a₁ ^ 3) * z₁ * g := by rw [hb_inv, hga]; group
        _ = (a₁ ^ 6 * a₁ ^ 3) * z₁ ^ 2 * g := by rw [(haz₁.pow_left 3).symm.eq, sq]; group
        _ = a₁ ^ 8 * a₁ * z₁ ^ 2 * g := by rw [← pow_add, show 6 + 3 = 8 + 1 by decide, pow_succ]
        _ = a₁ * g := by rw [ha8, hz₁_sq, one_mul, mul_one]
    dsimp only [t₀, j₀]; rw [mul_assoc, ← hia, inv_mul_cancel_left]
  have ht₀_j₀ : t₀ * j₀ * t₀⁻¹ = i₀ := mul_inv_eq_iff_eq_mul.mpr (htj.trans hit.symm)
  have ht₀_sq : t₀ ^ 2 = z₁ := by
    have ht_alt : t₀ = a₁ * g⁻¹ := eq_mul_inv_of_mul_eq htj
    have hi_inv : i₀⁻¹ = g⁻¹ * a₁ ^ 2 * z₁ := by
      dsimp only [i₀]; rw [mul_inv_rev, inv_inv]; dsimp only [b]; group
    calc t₀ ^ 2 = (i₀⁻¹ * a₁) * (a₁ * g⁻¹) := by rw [sq]; nth_rewrite 2 [ht_alt]; rfl
      _ = g⁻¹ * a₁ ^ 2 * (z₁ * a₁ ^ 2) * g⁻¹ := by rw [hi_inv, sq (a := a₁)]; group
      _ = g⁻¹ * (a₁ ^ 2 * a₁ ^ 2) * (z₁ * g⁻¹) := by rw [(haz₁.pow_left 2).symm.eq]; group
      _ = g⁻¹ * g ^ 2 * (g⁻¹ * z₁) := by rw [← pow_add, ← hg2, hgz₁.inv_left.symm.eq]
      _ = z₁ := by rw [sq]; group
  have ht₀4 : t₀ ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, ht₀_sq, hz₁_sq]
  have ht₀_i₀ : t₀ * i₀ * t₀⁻¹ = j₀ := by
    rw [← ht₀_j₀]
    have hassoc : t₀ * (t₀ * j₀ * t₀⁻¹) * t₀⁻¹ = (t₀ * t₀) * j₀ * (t₀ * t₀)⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hassoc, ← sq, ht₀_sq]; exact mul_inv_eq_iff_eq_mul.mpr hgz₁.symm
  have hj₀_notMem : j₀ ∉ Subgroup.zpowers i₀ := by
    rintro ⟨k, hk⟩
    have hcomm : Commute j₀ i₀ := by rw [← hk]; exact (Commute.refl i₀).zpow_left k
    have hi_inv : i₀ = i₀⁻¹ := by
      calc i₀ = j₀ * i₀ * j₀⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
        _ = i₀⁻¹ := hconj_ji
    have hi2 : i₀ ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [hi_inv]; exact mul_inv_cancel i₀
    exact ha4_ne1 (hi₀_sq.symm.trans hi2)
  let φQ : QuaternionGroup 2 →* G :=
    QuaternionGroup.liftHom (by rw [← hi₀_ord, pow_orderOf_eq_one]) hj₀_sq hconj_ji
  have hφQ_inj : Function.Injective φQ :=
    QuaternionGroup.liftHom_injective hi₀_ord hj₀_sq hconj_ji hj₀_notMem
  have hact_eq : φQ.comp (smallGroup32_10Action (Multiplicative.ofAdd 1)).toMonoidHom =
      (MulAut.conj t₀).toMonoidHom.comp φQ :=
    QuaternionGroup.hom_ext
      (by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            smallGroup32_10Action_ofAdd_one, q8SwapAut_a_one, φQ,
            QuaternionGroup.liftHom_xa_zero, QuaternionGroup.liftHom_a_one]; exact ht₀_i₀.symm)
      (by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            smallGroup32_10Action_ofAdd_one, q8SwapAut_xa_zero, φQ,
            QuaternionGroup.liftHom_a_one, QuaternionGroup.liftHom_xa_zero]; exact ht₀_j₀.symm)
  have ht₀2_notMem : t₀ ^ 2 ∉ φQ.range := by
    rw [ht₀_sq]; rintro ⟨q, hq⟩
    have hz_ne1 : z₁ ≠ 1 := fun h1 ↦ hz₁_notMem (h1 ▸ (Subgroup.zpowers a₁).one_mem)
    have hq_ord2 : orderOf q = 2 := by
      rw [← orderOf_injective φQ hφQ_inj q, hq]
      exact Group.IsInvolution.orderOf_eq_two ⟨hz₁_sq, hz_ne1⟩
    have hq_a2 : q = (QuaternionGroup.a 1) ^ 2 :=
      ((QuaternionGroup.orderOf_eq_two_iff (by decide : 2 ≠ 0)).mp hq_ord2).trans (by decide)
    rw [hq_a2, map_pow, QuaternionGroup.liftHom_a_one, hi₀_sq] at hq
    exact hz₁_notMem (hq ▸ Subgroup.npow_mem_zpowers a₁ 4)
  exact nonempty_mulEquiv_semidirect_zmod4 _ φQ hφQ_inj ht₀4 ht₀2_notMem
    (natCard_smallGroup32_10.trans hcard.symm) fun q ↦ DFunLike.congr_fun hact_eq q

private lemma mul_sq_eq_conj {G : Type*} [Group G] (x y : G) :
    (x * y) ^ 2 = x * (y * x * y⁻¹) * y ^ 2 := by simp only [sq]; group

private lemma conj_pow_eq {G : Type*} [Group G] (g a : G) (n : ℕ) :
    g * a ^ n * g⁻¹ = (g * a * g⁻¹) ^ n := by
  simpa only [MulAut.conj_apply] using map_pow (MulAut.conj g) a n

private lemma isInvolution_sq_of_orderOf_eq_four {G : Type*} [Group G] {w : G}
    (hw : orderOf w = 4) : Group.IsInvolution (w ^ 2) :=
  ⟨by rw [← pow_mul, show 2 * 2 = 4 by decide, ← hw, pow_orderOf_eq_one],
    mt orderOf_dvd_of_pow_eq_one (by rw [hw]; decide)⟩

private lemma notMem_mul_left {G : Type*} [Group G] {H : Subgroup G} {x y : G}
    (hx : x ∈ H) (hy : y ∉ H) : x * y ∉ H := fun hm ↦
  hy (by simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) hm)

private lemma mem_normalizer_zpowers_of_conj_mem {G : Type*} [Group G] [Finite G]
    {a g : G} (hm : g * a * g⁻¹ ∈ Subgroup.zpowers a) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers a : Set G) := by
  have hle : (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom ≤ Subgroup.zpowers a := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hp : g * a ^ k * g⁻¹ = (g * a * g⁻¹) ^ k := by
      simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj g) a k
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hp] using zpow_mem hm k
  have heq := Subgroup.eq_of_le_of_card_ge hle
    (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm.le
  refine Subgroup.mem_normalizer_iff.mpr fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · exact heq ▸ (⟨n, hn, rfl⟩ : g * n * g⁻¹ ∈ (Subgroup.zpowers a).map _)
  · obtain ⟨y, hy, hy_eq⟩ := heq.symm ▸ hn
    exact (MulAut.conj g).injective hy_eq ▸ hy

private lemma normalizer_index_le_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [hK : IsCyclic K] {d : ℕ} (hKd : Nat.card K = d) :
    (Subgroup.normalizer (K : Set G)).index ≤ Group.cyclicSubgroupCount G d := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := Subtype.finite
  let φ : G → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := fun g ↦
    ⟨K.map (MulAut.conj g).toMonoidHom,
      isCyclic_of_surjective (hH := hK) _
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).surjective,
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hKd⟩
  have hmem_φ : ∀ g y : G, g * y * g⁻¹ ∈ (φ g).1 ↔ y ∈ K := fun g y ↦
    ⟨fun ⟨z, hz, hz_eq⟩ ↦ (MulAut.conj g).injective hz_eq ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hiff : ∀ g₁ g₂ : G, φ g₁ = φ g₂ ↔ g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) := by
    intro g₁ g₂; rw [Subtype.ext_iff, SetLike.ext_iff, Subgroup.mem_normalizer_iff]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have h1 := hmem_φ g₁ ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹)
      have h2 : g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ = g₂ * y * g₂⁻¹ := by group
      rw [h2, h (g₂ * y * g₂⁻¹), hmem_φ g₂ y] at h1; exact h1
    · obtain ⟨y, rfl⟩ := (MulAut.conj g₂).surjective x
      change g₂ * y * g₂⁻¹ ∈ (φ g₁).1 ↔ g₂ * y * g₂⁻¹ ∈ (φ g₂).1
      have h2 : g₂ * y * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by group
      rw [hmem_φ g₂ y]; nth_rewrite 1 [h2]; rw [hmem_φ g₁, (h y).symm]
  let ψ : (G ⧸ Subgroup.normalizer (K : Set G)) →
      {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    Quotient.lift φ fun g₁ g₂ hq ↦ (hiff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)
  rw [Subgroup.index_eq_card, Group.cyclicSubgroupCount_def]
  refine Nat.card_le_card_of_injective ψ fun q₁ q₂ hq ↦ ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact QuotientGroup.eq.mpr ((hiff g₁ g₂).mp hq)

private lemma exists_involution_notMem_of_lt {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hlt : Group.numInvolutions H < Group.numInvolutions G) :
    ∃ t : G, Group.IsInvolution t ∧ t ∉ H := by
  classical
  by_contra hall; push Not at hall
  have : Finite {x : H // Group.IsInvolution x} := Subtype.finite
  have hle : Group.numInvolutions G ≤ Group.numInvolutions H := by
    rw [Group.numInvolutions_def, Group.numInvolutions_def]
    exact Nat.card_le_card_of_injective
      (fun x ↦ (⟨⟨x.1, hall x.1 x.2⟩, Subtype.ext x.2.sq_eq_one,
        fun h1 ↦ x.2.ne_one (congrArg Subtype.val h1)⟩ : {y : H // Group.IsInvolution y}))
      fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) hxy)
  omega

private lemma orderOf_eq_eight_of_pow_eight {G : Type*} [Group G] {x : G}
    (h8 : x ^ 8 = 1) (h4 : x ^ 4 ≠ 1) : orderOf x = 8 := by
  have hdvd := orderOf_dvd_of_pow_eq_one h8
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hndvd : ¬ orderOf x ∣ 4 := fun h ↦ h4 (orderOf_dvd_iff_pow_eq_one.mp h)
  interval_cases h : orderOf x <;> simp_all

private lemma conj_eq_pow_eight {G : Type*} [Group G] {a b y : G}
    (ha : orderOf a = 8) (hb : orderOf b = 8) (hmem : y * a * y⁻¹ ∈ Subgroup.zpowers b) :
    ∃ u : ℕ, (u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7) ∧ y * a * y⁻¹ = b ^ u := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [← zpow_mod_orderOf b m, hb] at hm
  change b ^ (m % 8) = y * a * y⁻¹ at hm
  obtain ⟨u, hu_eq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by decide : (8 : ℤ) ≠ 0))
  have hu_lt : u < 8 := by have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 8); omega
  have hu_pow : y * a * y⁻¹ = b ^ u := by rw [← hm, hu_eq, zpow_natCast]
  have hu_ord : orderOf (b ^ u) = 8 := by
    rw [← hu_pow, ← MulAut.conj_apply y a, (MulAut.conj y).orderOf_eq, ha]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu_ord
  rw [orderOf_pow' b hu0, hb] at hu_ord
  interval_cases u <;> simp_all

private lemma pow_odd_eight {G : Type*} [Group G] {a z : G} (ha8 : a ^ 8 = 1) (hz2 : z ^ 2 = 1)
    {u : ℕ} (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7) :
    a ^ (u * u) = a ∧ a ^ (u * 4) = a ^ 4 ∧ z ^ u = z := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨pow_one a, rfl, pow_one z⟩
  · exact ⟨by rw [show 3 * 3 = 8 + 1 by decide, pow_add, ha8, one_mul, pow_one],
      by rw [show 3 * 4 = 8 + 4 by decide, pow_add, ha8, one_mul],
      by rw [show 3 = 2 + 1 by decide, pow_add, hz2, one_mul, pow_one]⟩
  · exact ⟨by
      rw [show 5 * 5 = 8 * 3 + 1 by decide, pow_add, pow_mul, ha8, one_pow, one_mul, pow_one],
      by rw [show 5 * 4 = 8 * 2 + 4 by decide, pow_add, pow_mul, ha8, one_pow, one_mul],
      by rw [show 5 = 2 * 2 + 1 by decide, pow_add, pow_mul, hz2, one_pow, one_mul, pow_one]⟩
  · exact ⟨by
      rw [show 7 * 7 = 8 * 6 + 1 by decide, pow_add, pow_mul, ha8, one_pow, one_mul, pow_one],
      by rw [show 7 * 4 = 8 * 3 + 4 by decide, pow_add, pow_mul, ha8, one_pow, one_mul],
      by rw [show 7 = 2 * 3 + 1 by decide, pow_add, pow_mul, hz2, one_pow, one_mul, pow_one]⟩

private lemma isPGroup_two_of_propertyP2_of_cyclicSubgroupCount_eight
    {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G)
    (hc8 : Group.cyclicSubgroupCount G 8 = 2) : IsPGroup 2 G := by
  obtain ⟨K₁, hK₁cyc, hK₁8⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 8)
  obtain ⟨a_sub, ha_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
  let a₁ : G := a_sub.1
  have ha_ord : orderOf a₁ = 8 := (Subgroup.orderOf_coe a_sub).trans (ha_gen.trans hK₁8)
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have hK₁_eq : Subgroup.zpowers a₁ = K₁ := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr a_sub.2) (by rw [hK₁8, Nat.card_zpowers, ha_ord])
  let N : Subgroup G := Subgroup.normalizer (K₁ : Set G)
  have hN_idx_le : N.index ≤ 2 :=
    (normalizer_index_le_cyclicSubgroupCount K₁ hK₁8).trans (by omega)
  have hN_norm : N.Normal := by
    have hpos := Subgroup.index_pos (H := N)
    rcases (by omega : N.index = 1 ∨ N.index = 2) with h1 | h2
    · rw [Subgroup.index_eq_one.mp h1]; infer_instance
    · exact Subgroup.normal_of_index_eq_two h2
  have hn3 : ¬ 3 ∣ Nat.card G := fun h3 ↦ by
    obtain ⟨y, hy3⟩ := @exists_prime_orderOf_dvd_card' G _ _ 3 ⟨by decide⟩ h3
    have hdvd2 := orderOf_dvd_natCard (QuotientGroup.mk' N y)
    rw [← Subgroup.index_eq_card] at hdvd2
    have hle1 : orderOf (QuotientGroup.mk' N y) ≤ 2 :=
      (Nat.le_of_dvd (Subgroup.index_pos (H := N)) hdvd2).trans hN_idx_le
    have hpos_q := orderOf_pos (QuotientGroup.mk' N y)
    have hdvd1 := hy3 ▸ orderOf_map_dvd (QuotientGroup.mk' N) y
    have hord1 : orderOf (QuotientGroup.mk' N y) = 1 := by
      interval_cases h : orderOf (QuotientGroup.mk' N y) <;> simp_all
    have hyN : y ∈ N := (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp hord1)
    have hy_mem : y * a₁ * y⁻¹ ∈ Subgroup.zpowers a₁ := by
      rw [hK₁_eq]; exact (Subgroup.mem_normalizer_iff.mp hyN a₁).mp a_sub.2
    obtain ⟨u, hu, hyu⟩ := conj_eq_pow_eight ha_ord ha_ord hy_mem
    have hy2 : y ^ 2 * a₁ * (y ^ 2)⁻¹ = a₁ := by
      have hp : y * a₁ ^ u * y⁻¹ = (y * a₁ * y⁻¹) ^ u := by
        simpa only [MulAut.conj_apply] using map_pow (MulAut.conj y) a₁ u
      calc y ^ 2 * a₁ * (y ^ 2)⁻¹ = y * (y * a₁ * y⁻¹) * y⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = a₁ ^ (u * u) := by rw [hyu, hp, hyu, ← pow_mul]
        _ = a₁ := (pow_odd_eight ha8 (one_pow 2) hu).1
    have hy1 : y * a₁ * y⁻¹ = a₁ := by
      calc y * a₁ * y⁻¹ = y * (y ^ 2 * a₁ * (y ^ 2)⁻¹) * y⁻¹ := by rw [hy2]
        _ = y ^ 3 * a₁ * (y ^ 3)⁻¹ := by simp only [pow_succ, pow_zero, one_mul, mul_inv_rev]; group
        _ = a₁ := by rw [← hy3, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
    have hcomm_ya : Commute y a₁ := mul_inv_eq_iff_eq_mul.mp hy1
    have h24 : orderOf (y * a₁) = 24 := by
      rw [hcomm_ya.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy3, ha_ord]; decide), hy3, ha_ord]
    have hmem := orderOf_mem_of_propertyP2 hP2 (y * a₁)
    rw [h24] at hmem; exact absurd hmem (by decide)
  have hn5 : ¬ 5 ∣ Nat.card G := fun h5 ↦ by
    obtain ⟨y, hy5⟩ := @exists_prime_orderOf_dvd_card' G _ _ 5 ⟨by decide⟩ h5
    exact (lemma5 hP2).2.1 ⟨Subgroup.zpowers y, inferInstance, by rw [Nat.card_zpowers, hy5]⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.iff_orderOf.mpr fun x ↦ ?_
  have hdvd := orderOf_dvd_natCard x
  have hmem := orderOf_mem_of_propertyP2 hP2 x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact False.elim (hn3 (h ▸ hdvd))
  · exact ⟨2, h⟩
  · exact False.elim (hn3 ((by decide : 3 ∣ 6).trans (h ▸ hdvd)))
  · exact False.elim (hn5 (h ▸ hdvd))
  · exact ⟨3, h⟩
  · exact False.elim (hn5 ((by decide : 5 ∣ 10).trans (h ▸ hdvd)))
  · exact False.elim (hn3 ((by decide : 3 ∣ 12).trans (h ▸ hdvd)))

private lemma sub_16_setup {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hinvG : Group.numInvolutions G = 3) (hc8 : Group.cyclicSubgroupCount G 8 = 2)
    (h16 : ∀ x : G, orderOf x ≠ 16) (L : Subgroup G) {a₁ z₁ : G}
    (ha₁L : a₁ ∈ L) (ha_ord : orderOf a₁ = 8) (hz₁L : z₁ ∈ L)
    (hz₁_notMem : z₁ ∉ Subgroup.zpowers a₁) (hz₁_sq : z₁ ^ 2 = 1)
    (ha4z : Commute (a₁ ^ 4) z₁) (haz_ord : orderOf (a₁ * z₁) = 8) :
    (∀ t : G, Group.IsInvolution t → t = a₁ ^ 4 ∨ t = z₁ ∨ t = a₁ ^ 4 * z₁) ∧
      (∀ x : G, orderOf x = 8 → x ∈ Subgroup.zpowers a₁ ∨ x ∈ Subgroup.zpowers (a₁ * z₁)) ∧
      (∀ w : G, w ∉ L → orderOf w = 4) := by
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := mt orderOf_dvd_of_pow_eq_one (by rw [ha_ord]; decide)
  have hz₁_ne1 : z₁ ≠ 1 := fun h1 ↦ hz₁_notMem (h1 ▸ (Subgroup.zpowers a₁).one_mem)
  have hinv_a4 : Group.IsInvolution (a₁ ^ 4) := ⟨by rw [← pow_mul, ha8], ha4_ne1⟩
  have hinv_z : Group.IsInvolution z₁ := ⟨hz₁_sq, hz₁_ne1⟩
  have hinv_az : Group.IsInvolution (a₁ ^ 4 * z₁) :=
    ⟨by rw [ha4z.mul_pow, ← pow_mul, ha8, hz₁_sq, one_mul],
      fun h1 ↦ hz₁_notMem ((eq_inv_of_mul_eq_one_right h1) ▸
        (Subgroup.zpowers a₁).inv_mem (Subgroup.npow_mem_zpowers a₁ 4))⟩
  let ι : Fin 3 → {t : G // Group.IsInvolution t}
    | ⟨0, _⟩ => ⟨a₁ ^ 4, hinv_a4⟩ | ⟨1, _⟩ => ⟨z₁, hinv_z⟩ | ⟨2, _⟩ => ⟨a₁ ^ 4 * z₁, hinv_az⟩
  have hι_inj : Function.Injective ι := by
    intro i j hij; have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [ι] at hv ⊢
    · exact False.elim (hz₁_notMem (hv ▸ Subgroup.npow_mem_zpowers a₁ 4))
    · exact False.elim (hz₁_ne1 (mul_left_cancel (a := a₁ ^ 4) (by rw [mul_one]; exact hv.symm)))
    · exact False.elim (hz₁_notMem (hv.symm ▸ Subgroup.npow_mem_zpowers a₁ 4))
    · exact False.elim (ha4_ne1 (mul_right_cancel (b := z₁) (by rw [one_mul]; exact hv.symm)))
    · exact False.elim (hz₁_ne1 (mul_left_cancel (a := a₁ ^ 4) (by rw [mul_one]; exact hv)))
    · exact False.elim (ha4_ne1 (mul_right_cancel (b := z₁) (by rw [one_mul]; exact hv)))
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {t : G // Group.IsInvolution t} := Fintype.ofFinite _
  have hι_bij : Function.Bijective ι := (Fintype.bijective_iff_injective_and_card ι).mpr
    ⟨hι_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Group.numInvolutions_def, hinvG]⟩
  have hinv_cases : ∀ t : G, Group.IsInvolution t → t = a₁ ^ 4 ∨ t = z₁ ∨ t = a₁ ^ 4 * z₁ := by
    intro t ht; obtain ⟨i, hi⟩ := hι_bij.2 ⟨t, ht⟩
    fin_cases i <;> simp only [ι, Subtype.ext_iff] at hi <;> simp [← hi]
  let K₁ : Subgroup G := Subgroup.zpowers a₁
  let K₂ : Subgroup G := Subgroup.zpowers (a₁ * z₁)
  have hK₁₂_ne : K₁ ≠ K₂ := fun heq ↦ by
    have hm : a₁ * z₁ ∈ K₁ := heq ▸ Subgroup.mem_zpowers (a₁ * z₁)
    exact notMem_mul_left (Subgroup.mem_zpowers a₁) hz₁_notMem hm
  let κ : Fin 2 → {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8}
    | ⟨0, _⟩ => ⟨K₁, inferInstance, (Nat.card_zpowers a₁).trans ha_ord⟩
    | ⟨1, _⟩ => ⟨K₂, inferInstance, (Nat.card_zpowers _).trans haz_ord⟩
  have hκ_inj : Function.Injective κ := by
    intro i j hij; have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [κ] at hv ⊢
    · exact False.elim (hK₁₂_ne hv)
    · exact False.elim (hK₁₂_ne hv.symm)
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  let _ : Fintype {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := Fintype.ofFinite _
  have hκ_bij : Function.Bijective κ := (Fintype.bijective_iff_injective_and_card κ).mpr
    ⟨hκ_inj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Group.cyclicSubgroupCount_def, hc8]⟩
  have hall8 : ∀ x : G, orderOf x = 8 → x ∈ K₁ ∨ x ∈ K₂ := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hκ_bij.2 ⟨Subgroup.zpowers x, inferInstance, (Nat.card_zpowers x).trans hx⟩
    fin_cases i <;> simp only [κ, Subtype.ext_iff] at hi
    · exact Or.inl (hi ▸ Subgroup.mem_zpowers x)
    · exact Or.inr (hi ▸ Subgroup.mem_zpowers x)
  have hord4 : ∀ w : G, w ∉ L → orderOf w = 4 := fun w hw ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) w
    have hk0 : k ≠ 0 := fun h0 ↦ hw <| by
      rw [h0, pow_zero] at hk; rw [orderOf_eq_one_iff.mp hk]; exact L.one_mem
    have hk1 : k ≠ 1 := fun h1 ↦ hw <| by
      rcases hinv_cases w (Group.isInvolution_iff_orderOf_eq_two.mpr (by simpa [h1] using hk)) with
        rfl | rfl | rfl
      · exact pow_mem ha₁L 4
      · exact hz₁L
      · exact L.mul_mem (pow_mem ha₁L 4) hz₁L
    have hk3 : k ≠ 3 := fun h3 ↦ hw <| by
      rcases hall8 w (by simpa [h3] using hk) with hw1 | hw2
      · exact Subgroup.zpowers_le.mpr ha₁L hw1
      · exact Subgroup.zpowers_le.mpr (L.mul_mem ha₁L hz₁L) hw2
    have hk4 : ¬ 4 ≤ k := fun h4 ↦ h16 (w ^ (2 ^ (k - 4))) <| by
      rw [orderOf_pow' w (by positivity), hk, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
        Nat.pow_div (by omega) (by decide), show k - (k - 4) = 4 by omega]
    rw [hk, show k = 2 by omega]; decide
  exact ⟨hinv_cases, hall8, hord4⟩

private lemma comm_16_setup {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hinvG : Group.numInvolutions G = 3) (hc8 : Group.cyclicSubgroupCount G 8 = 2)
    (h16 : ∀ x : G, orderOf x ≠ 16) (L : Subgroup G) [hLcomm : IsMulCommutative L]
    (hL16 : Nat.card L = 16) {a₁ : G} (ha₁L : a₁ ∈ L) (ha_ord : orderOf a₁ = 8) :
    ∃ z₁ ∈ L, z₁ ∉ Subgroup.zpowers a₁ ∧ z₁ ^ 2 = 1 ∧ Commute a₁ z₁ ∧
      (∀ t : G, Group.IsInvolution t → t = a₁ ^ 4 ∨ t = z₁ ∨ t = a₁ ^ 4 * z₁) ∧
      (∀ x : G, orderOf x = 8 → x ∈ Subgroup.zpowers a₁ ∨ x ∈ Subgroup.zpowers (a₁ * z₁)) ∧
      (∀ w : G, w ∉ L → orderOf w = 4) := by
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := fun h4 ↦ by
    have := orderOf_dvd_of_pow_eq_one h4; rw [ha_ord] at this; omega
  obtain ⟨eL⟩ := nonempty_mulEquiv_zmod_eight_prod_two_of_card_16 hL16
    ⟨⟨a₁, ha₁L⟩, (Subgroup.orderOf_coe (⟨a₁, ha₁L⟩ : L)).symm.trans ha_ord⟩
    fun x ↦ (Subgroup.orderOf_coe x).symm ▸ h16 x.1
  have hL_inv : Group.numInvolutions L = 3 := by
    rw [eL.numInvolutions_eq, Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
      Group.numInvolutions_multiplicative_zmod]; decide
  let K₁_L : Subgroup L := (Subgroup.zpowers a₁).subgroupOf L
  have hK₁L_card : Nat.card K₁_L = 8 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr ha₁L)).toEquiv).trans
      ((Nat.card_zpowers a₁).trans ha_ord)
  have : IsCyclic K₁_L := isCyclic_of_surjective _
    (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr ha₁L)).symm.surjective
  have hK₁L_inv : Group.numInvolutions K₁_L = 1 := by
    rw [IsCyclic.numInvolutions_eq, hK₁L_card]; decide
  obtain ⟨z_sub, hz_inv, hz_notK₁L⟩ :=
    exists_involution_notMem_of_lt K₁_L (by rw [hK₁L_inv, hL_inv]; decide)
  let z₁ : G := z_sub.1
  have hz₁_sq : z₁ ^ 2 = 1 := congrArg Subtype.val hz_inv.sq_eq_one
  have haz₁ : Commute a₁ z₁ := congrArg Subtype.val (hLcomm.is_comm.comm ⟨a₁, ha₁L⟩ z_sub)
  have haz₁_ord : orderOf (a₁ * z₁) = 8 := orderOf_eq_eight_of_pow_eight
    (by rw [haz₁.mul_pow, ha8, show 8 = 2 * 4 by decide, pow_mul, hz₁_sq, one_pow, mul_one])
    (by rw [haz₁.mul_pow, show 4 = 2 * 2 by decide, pow_mul (a := z₁), hz₁_sq, one_pow, mul_one]
        exact ha4_ne1)
  obtain ⟨hinv_cases, hall8, hord4⟩ := sub_16_setup hG hinvG hc8 h16 L ha₁L ha_ord z_sub.2
    hz_notK₁L hz₁_sq (haz₁.pow_left 4) haz₁_ord
  exact ⟨z₁, z_sub.2, hz_notK₁L, hz₁_sq, haz₁, hinv_cases, hall8, hord4⟩

private lemma not_conj_one_or_five {G : Type*} [Group G] {L : Subgroup G} {a₁ z₁ w : G}
    (ha₁L : a₁ ∈ L) (ha_ord : orderOf a₁ = 8) (hz₁_sq : z₁ ^ 2 = 1) (ha2z : Commute (a₁ ^ 2) z₁)
    (hinv_cases : ∀ t : G, Group.IsInvolution t → t = a₁ ^ 4 ∨ t = z₁ ∨ t = a₁ ^ 4 * z₁)
    (hall8 : ∀ x : G, orderOf x = 8 → x ∈ L) (hord4 : ∀ y : G, y ∉ L → orderOf y = 4)
    (hw : w ∉ L) {u δ : ℕ} (hu : u = 1 ∨ u = 5) (hconj : w * a₁ * w⁻¹ = a₁ ^ u * z₁ ^ δ) :
    False := by
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne : a₁ ^ 4 ≠ 1 := mt orderOf_dvd_of_pow_eq_one (by rw [ha_ord]; decide)
  have hw2_inv := isInvolution_sq_of_orderOf_eq_four (hord4 w hw)
  have ha2_pow : ∀ m : ℕ, Commute (a₁ ^ (2 * m)) z₁ := fun m ↦ by
    rw [pow_mul]; exact ha2z.pow_left m
  have hcomm_a_zw : ∀ m : ℕ, Commute (a₁ ^ (2 * m)) (z₁ ^ δ * w ^ 2) := fun m ↦ by
    have hw2_c : Commute (a₁ ^ (2 * m)) (w ^ 2) := by
      rcases hinv_cases (w ^ 2) hw2_inv with h2 | h2 | h2
      · rw [h2]; exact ((Commute.refl a₁).pow_left _).pow_right _
      · rw [h2]; exact ha2_pow m
      · rw [h2]; exact (((Commute.refl a₁).pow_left _).pow_right _).mul_right (ha2_pow m)
    exact ((ha2_pow m).pow_right δ).mul_right hw2_c
  have hzw_sq : (z₁ ^ δ * w ^ 2) ^ 2 = 1 := by
    have hc : Commute (z₁ ^ δ) (w ^ 2) := by
      rcases hinv_cases (w ^ 2) hw2_inv with h2 | h2 | h2
      · rw [h2]; exact (ha2_pow 2).symm.pow_left δ
      · rw [h2]; exact (Commute.refl z₁).pow_left δ
      · rw [h2]; exact ((ha2_pow 2).symm.pow_left δ).mul_right ((Commute.refl z₁).pow_left δ)
    rw [hc.mul_pow, ← pow_mul, mul_comm δ 2, pow_mul, hz₁_sq, one_pow, hw2_inv.sq_eq_one, one_mul]
  have haw2 : (a₁ * w) ^ 2 = a₁ ^ (1 + u) * (z₁ ^ δ * w ^ 2) := by
    rw [mul_sq_eq_conj, hconj, pow_add, pow_one]; group
  have h1u_even : 1 + u = 2 * ((1 + u) / 2) := by rcases hu with rfl | rfl <;> decide
  have haw4 : (a₁ * w) ^ 4 = a₁ ^ 4 := by
    calc (a₁ * w) ^ 4 = ((a₁ * w) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (a₁ ^ (1 + u)) ^ 2 * (z₁ ^ δ * w ^ 2) ^ 2 := by
          rw [haw2, h1u_even, (hcomm_a_zw _).mul_pow]
      _ = a₁ ^ (2 * (1 + u)) := by rw [hzw_sq, mul_one, ← pow_mul, mul_comm (1 + u) 2]
      _ = a₁ ^ 4 := by
          rcases hu with rfl | rfl
          · rfl
          · rw [show 2 * (1 + 5) = 8 + 4 by decide, pow_add, ha8, one_mul]
  have haw_ord : orderOf (a₁ * w) = 8 := orderOf_eq_eight_of_pow_eight
    (by rw [show 8 = 4 * 2 by decide, pow_mul, haw4, ← pow_mul, ha8]) (haw4 ▸ ha4_ne)
  exact notMem_mul_left ha₁L hw (hall8 (a₁ * w) haw_ord)

private lemma conj_z_eq_self {G : Type*} [Group G] {L : Subgroup G} {a₁ z₁ s : G}
    (ha_ord : orderOf a₁ = 8) (hz₁L : z₁ ∈ L) (hz₁_notK₁ : z₁ ∉ Subgroup.zpowers a₁)
    (hz₁_sq : z₁ ^ 2 = 1) (ha4z : Commute (a₁ ^ 4) z₁)
    (hinv_cases : ∀ t : G, Group.IsInvolution t → t = a₁ ^ 4 ∨ t = z₁ ∨ t = a₁ ^ 4 * z₁)
    (hord4 : ∀ w : G, w ∉ L → orderOf w = 4) (hsL : s ∉ L)
    (hsa4 : s * a₁ ^ 4 * s⁻¹ = a₁ ^ 4) : s * z₁ * s⁻¹ = z₁ := by
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := mt orderOf_dvd_of_pow_eq_one (by rw [ha_ord]; decide)
  have hs2_inv := isInvolution_sq_of_orderOf_eq_four (hord4 s hsL)
  have hsz_inv : Group.IsInvolution (s * z₁ * s⁻¹) :=
    ⟨by rw [← conj_pow_eq, hz₁_sq, mul_one, mul_inv_cancel],
      fun h1 ↦ hz₁_notK₁ <| by
        rw [(MulAut.conj s).injective (h1.trans (map_one _).symm)]
        exact (Subgroup.zpowers a₁).one_mem⟩
  have hsz_ne_a4 : s * z₁ * s⁻¹ ≠ a₁ ^ 4 := fun h ↦ hz₁_notK₁ <|
    ((MulAut.conj s).injective (h.trans hsa4.symm)) ▸ Subgroup.npow_mem_zpowers a₁ 4
  rcases (hinv_cases _ hsz_inv).resolve_left hsz_ne_a4 with h | h
  · exact h
  · exfalso
    have hs2_a4 : s ^ 2 = a₁ ^ 4 := by
      have hcomm_s2 : s * s ^ 2 * s⁻¹ = s ^ 2 := by rw [sq]; group
      rcases hinv_cases (s ^ 2) hs2_inv with h2 | h2 | h2
      · exact h2
      · rw [h2, h] at hcomm_s2
        exact False.elim (ha4_ne1 (mul_right_cancel (b := z₁) (by rw [one_mul]; exact hcomm_s2)))
      · rw [h2] at hcomm_s2
        have h3 : s * (a₁ ^ 4 * z₁) * s⁻¹ = z₁ := by
          calc s * (a₁ ^ 4 * z₁) * s⁻¹ = (s * a₁ ^ 4 * s⁻¹) * (s * z₁ * s⁻¹) := by group
            _ = z₁ := by rw [hsa4, h, ← mul_assoc, ← pow_add, ha8, one_mul]
        rw [h3] at hcomm_s2
        exact False.elim
          (ha4_ne1 (mul_right_cancel (b := z₁) (by rw [one_mul]; exact hcomm_s2.symm)))
    have hzs_sq : (z₁ * s) ^ 2 = 1 := by
      calc (z₁ * s) ^ 2 = z₁ * (a₁ ^ 4 * z₁) * a₁ ^ 4 := by rw [mul_sq_eq_conj, h, hs2_a4]
        _ = a₁ ^ 4 * (z₁ * z₁) * a₁ ^ 4 := by rw [← mul_assoc z₁, ha4z.symm.eq]; group
        _ = 1 := by rw [← sq, hz₁_sq, mul_one, ← pow_add, ha8]
    exact mt orderOf_dvd_of_pow_eq_one (by rw [hord4 _ (notMem_mul_left hz₁L hsL)]; decide) hzs_sq

private lemma not_card_centralizer_eight {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 32) (hinvG : Group.numInvolutions G = 3)
    {a₁ : G} (ha_ord : orderOf a₁ = 8) [hK₁norm : (Subgroup.zpowers a₁).Normal]
    (hC8 : Nat.card (Subgroup.centralizer (Subgroup.zpowers a₁ : Set G)) = 8) : False := by
  classical
  let K₁ : Subgroup G := Subgroup.zpowers a₁
  let C : Subgroup G := Subgroup.centralizer (K₁ : Set G)
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have hK₁8 : Nat.card K₁ = 8 := (Nat.card_zpowers a₁).trans ha_ord
  have hK₁C : K₁ ≤ C := Subgroup.le_centralizer_iff.mpr fun x hx y hy ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (((Commute.refl a₁).zpow_left m).zpow_right n).eq.symm
  have hCK₁ : K₁ = C := Subgroup.eq_of_le_of_card_ge hK₁C (by rw [hC8, hK₁8])
  have hex : ∀ g : G, ∃ i : Fin 4, g * a₁ * g⁻¹ = a₁ ^ (2 * i.val + 1) := fun g ↦ by
    obtain ⟨u, hu, hgu⟩ := conj_eq_pow_eight ha_ord ha_ord
      (hK₁norm.conj_mem a₁ (Subgroup.mem_zpowers a₁) g)
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, hgu⟩
    · exact ⟨⟨1, by decide⟩, hgu⟩
    · exact ⟨⟨2, by decide⟩, hgu⟩
    · exact ⟨⟨3, by decide⟩, hgu⟩
  let idx : G → Fin 4 := fun g ↦ Classical.choose (hex g)
  have hidx_spec : ∀ g : G, g * a₁ * g⁻¹ = a₁ ^ (2 * (idx g).val + 1) :=
    fun g ↦ Classical.choose_spec (hex g)
  have hpow_inj : ∀ m n : ℕ, m < 8 → n < 8 → a₁ ^ m = a₁ ^ n → m = n := fun m n hm hn heq ↦ by
    have hinj := pow_injOn_Iio_orderOf (x := a₁); rw [ha_ord] at hinj; exact hinj hm hn heq
  have hidx_iff : ∀ g₁ g₂ : G, idx g₁ = idx g₂ ↔ g₁⁻¹ * g₂ ∈ K₁ := fun g₁ g₂ ↦ by
    constructor
    · intro heq
      have hconj_eq : g₁ * a₁ * g₁⁻¹ = g₂ * a₁ * g₂⁻¹ := by rw [hidx_spec, hidx_spec, heq]
      have hcomm : a₁ * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * a₁ := by
        calc a₁ * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * a₁ * g₁⁻¹) * g₂ := by group
          _ = (g₁⁻¹ * g₂) * a₁ := by rw [hconj_eq]; group
      rw [hCK₁, Subgroup.mem_centralizer_iff]
      intro x hx; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact (Commute.zpow_left hcomm m).eq
    · intro hmem
      rw [hCK₁, Subgroup.mem_centralizer_iff] at hmem
      have hcomm := hmem a₁ (Subgroup.mem_zpowers a₁)
      have hconj_eq : g₁ * a₁ * g₁⁻¹ = g₂ * a₁ * g₂⁻¹ := by
        calc g₁ * a₁ * g₁⁻¹ = g₂ * ((g₁⁻¹ * g₂)⁻¹ * a₁ * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
          _ = g₂ * a₁ * g₂⁻¹ := by rw [mul_assoc (g₁⁻¹ * g₂)⁻¹, hcomm, inv_mul_cancel_left]
      rw [hidx_spec, hidx_spec] at hconj_eq
      have h1 := (idx g₁).isLt; have h2 := (idx g₂).isLt
      have hval := hpow_inj _ _ (by omega) (by omega) hconj_eq
      exact Fin.ext (by omega)
  let ψ : G ⧸ K₁ → Fin 4 := Quotient.lift idx fun g₁ g₂ hq ↦
    (hidx_iff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp hq)
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ hq ↦ by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact QuotientGroup.eq.mpr ((hidx_iff g₁ g₂).mp hq)
  let _ : Fintype (G ⧸ K₁) := Fintype.ofFinite _
  have hQ4 : Fintype.card (G ⧸ K₁) = 4 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have hmul := K₁.card_mul_index; rw [hK₁8, hcard] at hmul; omega
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [hQ4, Fintype.card_fin]⟩
  obtain ⟨q, hq⟩ := hψ_bij.2 ⟨1, by decide⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hga : g * a₁ * g⁻¹ = a₁ ^ 3 := by
    have h1 := hidx_spec g; change idx g = ⟨1, by decide⟩ at hq; rw [hq] at h1; exact h1
  have hg2_a : g ^ 2 * a₁ * (g ^ 2)⁻¹ = a₁ := by
    calc g ^ 2 * a₁ * (g ^ 2)⁻¹ = g * (g * a₁ * g⁻¹) * g⁻¹ := by rw [sq, mul_inv_rev]; group
      _ = (a₁ ^ 3) ^ 3 := by rw [hga, conj_pow_eq, hga]
      _ = a₁ := by rw [← pow_mul, show 3 * 3 = 8 + 1 by decide, pow_add, ha8, one_mul, pow_one]
  have hg2_mem : g ^ 2 ∈ K₁ := by
    have hidx0 : ∀ x : G, x * a₁ * x⁻¹ = a₁ → idx x = ⟨0, by decide⟩ := fun x hx ↦ by
      have h1 := hidx_spec x; rw [hx] at h1; have hlt := (idx x).isLt
      have hv := hpow_inj 1 (2 * (idx x).val + 1) (by decide) (by omega) (by rw [pow_one]; exact h1)
      exact Fin.ext (by dsimp; omega)
    have hidx_eq : idx (g ^ 2) = idx 1 :=
      (hidx0 (g ^ 2) hg2_a).trans (hidx0 1 (by simp)).symm
    simpa using (hidx_iff (g ^ 2) 1).mp hidx_eq
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg2_mem
  rw [← zpow_mod_orderOf a₁ m, ha_ord] at hm
  change a₁ ^ (m % 8) = g ^ 2 at hm
  obtain ⟨r, hr_eq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by decide : (8 : ℤ) ≠ 0))
  have hr_lt : r < 8 := by have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 8); omega
  have hg2_pow : g ^ 2 = a₁ ^ r := by rw [← hm, hr_eq, zpow_natCast]
  have har3 : a₁ ^ (3 * r) = a₁ ^ r := by
    calc a₁ ^ (3 * r) = (g * a₁ * g⁻¹) ^ r := by rw [hga, ← pow_mul]
      _ = g * a₁ ^ r * g⁻¹ := (conj_pow_eq g a₁ r).symm
      _ = a₁ ^ r := by rw [← hg2_pow]; group
  have hdvd8 : 8 ∣ 2 * r := by
    rw [← ha_ord, orderOf_dvd_iff_pow_eq_one]
    exact mul_right_cancel (b := a₁ ^ r)
      (by rw [← pow_add, show 2 * r + r = 3 * r by ring, har3, one_mul])
  have hg2_cases : g ^ 2 = 1 ∨ g ^ 2 = a₁ ^ 4 := by
    rcases (by omega : r = 0 ∨ r = 4) with rfl | rfl
    · exact Or.inl (by rw [hg2_pow, pow_zero])
    · exact Or.inr hg2_pow
  let h : G := if g ^ 2 = 1 then g else a₁ * g
  have hh_sq : h ^ 2 = 1 := by
    dsimp only [h]; split_ifs with hg1
    · exact hg1
    · rw [mul_sq_eq_conj, hga, hg2_cases.resolve_left hg1, mul_assoc, ← pow_add, ← pow_succ', ha8]
  have hha : h * a₁ * h⁻¹ = a₁ ^ 3 := by
    dsimp only [h]; split_ifs with hg1
    · exact hga
    · calc (a₁ * g) * a₁ * (a₁ * g)⁻¹ = a₁ * (g * a₁ * g⁻¹) * a₁⁻¹ := by group
        _ = a₁ ^ 3 := by rw [hga]; group
  have hh_notK₁ : h ∉ K₁ := by
    rintro ⟨k, hk⟩
    have hcomm : h * a₁ = a₁ * h := by rw [← hk]; exact ((Commute.refl a₁).zpow_left k).eq
    have ha2 : a₁ ^ 2 = 1 := mul_right_cancel (b := a₁)
      (by rw [← pow_succ, one_mul, ← hha, hcomm, mul_inv_cancel_right])
    exact mt orderOf_dvd_of_pow_eq_one (by rw [ha_ord]; decide) ha2
  have hinv_j : ∀ j : Fin 4, Group.IsInvolution (a₁ ^ (2 * j.val) * h) := fun j ↦ by
    refine ⟨?_, fun h1 ↦ hh_notK₁ ?_⟩
    · rw [mul_sq_eq_conj, conj_pow_eq, hha, ← pow_mul, hh_sq, mul_one, ← pow_add,
        show 2 * j.val + 3 * (2 * j.val) = 8 * j.val by ring, pow_mul, ha8, one_pow]
    · rw [eq_inv_mul_of_mul_eq h1, mul_one]; exact K₁.inv_mem (Subgroup.npow_mem_zpowers _ _)
  have hinj : Function.Injective
      (fun j : Fin 4 ↦ (⟨a₁ ^ (2 * j.val) * h, hinv_j j⟩ : {t : G // Group.IsInvolution t})) := by
    intro j₁ j₂ hj; have h1 := j₁.isLt; have h2 := j₂.isLt
    have hv := hpow_inj (2 * j₁.val) (2 * j₂.val) (by omega) (by omega)
      (mul_right_cancel (congrArg Subtype.val hj))
    exact Fin.ext (by omega)
  have : Finite {t : G // Group.IsInvolution t} := Subtype.finite
  have h4le : 4 ≤ Group.numInvolutions G := by
    rw [Group.numInvolutions_def]; simpa using Nat.card_le_card_of_injective _ hinj
  omega

private lemma isMulCommutative_of_card_16_of_zpowers_center {G : Type*} [Group G]
    (L : Subgroup G) (hL16 : Nat.card L = 16) {a₁ : G} (ha_ord : orderOf a₁ = 8)
    (hK₁L : Subgroup.zpowers a₁ ≤ L)
    (hle : (Subgroup.zpowers a₁).subgroupOf L ≤ Subgroup.center L) : IsMulCommutative L := by
  let K₁L := (Subgroup.zpowers a₁).subgroupOf L
  have : K₁L.Normal := Subgroup.normal_of_le_center hle
  have : IsCyclic (L ⧸ K₁L) := isCyclic_of_prime_card (p := 2) <| by
    have hmul := K₁L.card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁L).toEquiv, Nat.card_zpowers, ha_ord, hL16,
      Subgroup.index_eq_card] at hmul; omega
  exact (QuotientGroup.mk' K₁L).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rwa [QuotientGroup.ker_mk'])

private lemma not_card_centralizer_32 {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hcard : Nat.card G = 32) (hinvG : Group.numInvolutions G = 3)
    (hc8 : Group.cyclicSubgroupCount G 8 = 2) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₁ : G} (ha_ord : orderOf a₁ = 8)
    (hC32 : Nat.card (Subgroup.centralizer (Subgroup.zpowers a₁ : Set G)) = 32) : False := by
  classical
  let K₁ : Subgroup G := Subgroup.zpowers a₁
  let C : Subgroup G := Subgroup.centralizer (K₁ : Set G)
  have hK₁8 : Nat.card K₁ = 8 := (Nat.card_zpowers a₁).trans ha_ord
  have hC_top : C = ⊤ := Subgroup.eq_top_of_card_eq C (hC32.trans hcard.symm)
  have hK₁_center : K₁ ≤ Subgroup.center G := fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦ by
    have hgC : g ∈ C := by rw [hC_top]; trivial
    exact ((Subgroup.mem_centralizer_iff.mp hgC) x hx).symm
  have : K₁.Normal := Subgroup.normal_of_le_center hK₁_center
  have hcomm_a₁ : ∀ g : G, Commute a₁ g := fun g ↦
    (Subgroup.mem_center_iff.mp (hK₁_center (Subgroup.mem_zpowers a₁)) g).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨L, -, hK₁L, -, hL16⟩ := hG.exists_normal_between_card_eq_pow
    (M := K₁) (N := ⊤) le_top (a := 3) (b := 5) (k := 4)
    (by rw [hK₁8]; decide) (by simpa using hcard) (by decide) (by decide)
  have hL16' : Nat.card L = 16 := by simpa using hL16
  have : IsMulCommutative L := isMulCommutative_of_card_16_of_zpowers_center L hL16' ha_ord hK₁L
    fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp (hK₁_center hx) y.1)
  obtain ⟨z₁, hz₁L, -, hz₁_sq, haz₁, hinv_cases, hall8, hord4⟩ :=
    comm_16_setup hG hinvG hc8 h16 L hL16' (hK₁L (Subgroup.mem_zpowers a₁)) ha_ord
  have hL_idx2 : L.index = 2 := by have hmul := L.card_mul_index; rw [hL16', hcard] at hmul; omega
  obtain ⟨w, hwL⟩ : ∃ w : G, w ∉ L := by
    by_contra h; push Not at h
    rw [Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun x _ ↦ h x)] at hL_idx2; omega
  exact not_conj_one_or_five (hK₁L (Subgroup.mem_zpowers a₁)) ha_ord hz₁_sq (haz₁.pow_left 2)
    hinv_cases (fun x hx ↦ (hall8 x hx).elim (hK₁L ·)
      (Subgroup.zpowers_le.mpr (L.mul_mem (hK₁L (Subgroup.mem_zpowers a₁)) hz₁L) ·))
    hord4 hwL (δ := 0) (Or.inl rfl)
    (by rw [pow_zero, mul_one, pow_one]; exact mul_inv_eq_iff_eq_mul.mpr (hcomm_a₁ w).symm)

private lemma classify_card_32_of_normal {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hcard : Nat.card G = 32) (hinvG : Group.numInvolutions G = 3)
    (hc8 : Group.cyclicSubgroupCount G 8 = 2) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₁ : G} (ha_ord : orderOf a₁ = 8) [hK₁norm : (Subgroup.zpowers a₁).Normal] :
    Nonempty (G ≃* SmallGroup32_13) ∨ Nonempty (G ≃* SmallGroup32_14) ∨
      Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) := by
  classical
  let K₁ : Subgroup G := Subgroup.zpowers a₁
  let C : Subgroup G := Subgroup.centralizer (K₁ : Set G)
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have hK₁8 : Nat.card K₁ = 8 := (Nat.card_zpowers a₁).trans ha_ord
  have hK₁C : K₁ ≤ C := Subgroup.le_centralizer_iff.mpr fun x hx y hy ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (((Commute.refl a₁).zpow_left m).zpow_right n).eq.symm
  have hC16 : Nat.card C = 16 := by
    obtain ⟨k, _, hkC⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ((show 32 = 2 ^ 5 by decide) ▸ hcard ▸ C.card_subgroup_dvd_card)
    have h8C : 8 ∣ 2 ^ k := hkC ▸ hK₁8 ▸ Subgroup.card_dvd_of_le hK₁C
    have hkle : k ≤ 5 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hkC ▸ (show 32 = 2 ^ 5 by decide) ▸ hcard ▸ C.card_subgroup_dvd_card)
    have h3le : 3 ≤ k := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((show 8 = 2 ^ 3 by decide) ▸ h8C)
    interval_cases k
    · exact False.elim (not_card_centralizer_eight hcard hinvG ha_ord (by simpa using hkC))
    · simpa using hkC
    · exact False.elim (not_card_centralizer_32 hG hcard hinvG hc8 h16 ha_ord (by simpa using hkC))
  have hCcomm : IsMulCommutative C :=
    isMulCommutative_of_card_16_of_zpowers_center C hC16 ha_ord hK₁C fun x hx ↦
      Subgroup.mem_center_iff.mpr fun y ↦
        Subtype.ext ((Subgroup.mem_centralizer_iff.mp y.2) x.1 hx).symm
  obtain ⟨z₁, hz₁C, hz₁_notK₁, hz₁_sq, haz₁, hinv_cases, hall8, hord4⟩ :=
    comm_16_setup hG hinvG hc8 h16 C hC16 (hK₁C (Subgroup.mem_zpowers a₁)) ha_ord
  have hC_idx2 : C.index = 2 := by have hmul := C.card_mul_index; rw [hC16, hcard] at hmul; omega
  obtain ⟨s, hsC⟩ : ∃ s : G, s ∉ C := by
    by_contra h; push Not at h
    rw [Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun x _ ↦ h x)] at hC_idx2; omega
  have hs_ord : orderOf s = 4 := hord4 s hsC
  have hs4 : s ^ 4 = 1 := by rw [← hs_ord, pow_orderOf_eq_one]
  have hs2_inv := isInvolution_sq_of_orderOf_eq_four hs_ord
  have hall8C : ∀ x : G, orderOf x = 8 → x ∈ C := fun x hx ↦
    (hall8 x hx).elim (hK₁C ·)
      (Subgroup.zpowers_le.mpr (C.mul_mem (hK₁C (Subgroup.mem_zpowers a₁)) hz₁C) ·)
  obtain ⟨u, hu_odd, hsa⟩ := conj_eq_pow_eight ha_ord ha_ord
    (hK₁norm.conj_mem a₁ (Subgroup.mem_zpowers a₁) s)
  have hu37 : u = 3 ∨ u = 7 := by
    rcases hu_odd with rfl | rfl | rfl | rfl
    · exact False.elim (not_conj_one_or_five (hK₁C (Subgroup.mem_zpowers a₁)) ha_ord hz₁_sq
        (haz₁.pow_left 2) hinv_cases hall8C hord4 hsC (δ := 0) (Or.inl rfl) (by simpa using hsa))
    · exact Or.inl rfl
    · exact False.elim (not_conj_one_or_five (hK₁C (Subgroup.mem_zpowers a₁)) ha_ord hz₁_sq
        (haz₁.pow_left 2) hinv_cases hall8C hord4 hsC (δ := 0) (Or.inr rfl) (by simpa using hsa))
    · exact Or.inr rfl
  have hsa4 : s * a₁ ^ 4 * s⁻¹ = a₁ ^ 4 := by
    rw [conj_pow_eq, hsa, ← pow_mul, (pow_odd_eight ha8 hz₁_sq hu_odd).2.1]
  have hsz_comm : Commute s z₁ := mul_inv_eq_iff_eq_mul.mp <|
    conj_z_eq_self ha_ord hz₁C hz₁_notK₁ hz₁_sq (haz₁.pow_left 4) hinv_cases hord4 hsC hsa4
  rcases hu37 with rfl | rfl
  · left
    have hs2_ne_a4 : s ^ 2 ≠ a₁ ^ 4 := fun h2 ↦ by
      have has_sq : (a₁ * s) ^ 2 = 1 := by
        rw [mul_sq_eq_conj, hsa, h2, mul_assoc, ← pow_add, ← pow_succ', ha8]
      exact mt orderOf_dvd_of_pow_eq_one
        (by rw [hord4 _ (notMem_mul_left (hK₁C (Subgroup.mem_zpowers a₁)) hsC)]; decide) has_sq
    have hs2_notK₁ : s ^ 2 ∉ K₁ := by
      rcases (hinv_cases (s ^ 2) hs2_inv).resolve_left hs2_ne_a4 with h | h
      · exact h ▸ hz₁_notK₁
      · exact h ▸ notMem_mul_left (Subgroup.npow_mem_zpowers a₁ 4) hz₁_notK₁
    exact nonempty_mulEquiv_splitMetacyclic_8_4 (ZMod.unitOfCoprime 3 (by decide)) (by decide)
      hcard ha_ord hs4 hs2_notK₁ hsa
  · by_cases hs2_a4 : s ^ 2 = a₁ ^ 4
    · right; right
      have hsa_inv : s * a₁ * s⁻¹ = a₁⁻¹ := by
        rw [hsa]; exact (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha8])).symm
      exact nonempty_mulEquiv_q16_prod_zmod2 hcard ha_ord hs2_a4 hsa_inv (fun hm ↦ hsC (hK₁C hm))
        hz₁_sq hz₁_notK₁ haz₁ hsz_comm
    · right; left
      have hs2_notK₁ : s ^ 2 ∉ K₁ := by
        rcases (hinv_cases (s ^ 2) hs2_inv).resolve_left hs2_a4 with h | h
        · exact h ▸ hz₁_notK₁
        · exact h ▸ notMem_mul_left (Subgroup.npow_mem_zpowers a₁ 4) hz₁_notK₁
      exact nonempty_mulEquiv_splitMetacyclic_8_4 (ZMod.unitOfCoprime 7 (by decide)) (by decide)
        hcard ha_ord hs4 hs2_notK₁ hsa

private lemma not_normalizer_modular_16 {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hinvG : Group.numInvolutions G = 3) (hc8 : Group.cyclicSubgroupCount G 8 = 2)
    (h16 : ∀ x : G, orderOf x ≠ 16) (N : Subgroup G) (eN : N ≃* ModularMaximalCyclicGroup 2 1)
    (g : G) (hgN : g ∉ N) : False := by
  let uM := ModularMaximalCyclicGroup.scaleUnit 2 1
  let huM := ModularMaximalCyclicGroup.scaleUnit_pow 2 1
  let aM : ModularMaximalCyclicGroup 2 1 := SplitMetacyclicGroup.a (2 ^ (1 + 2)) 2 uM huM
  let sM : ModularMaximalCyclicGroup 2 1 := SplitMetacyclicGroup.s (2 ^ (1 + 2)) 2 uM huM
  have haM_pow : ∀ k : ℕ, aM ^ k =
      SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod (2 ^ (1 + 2)))) := fun k ↦ by
    dsimp only [aM]
    rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hM8 : aM ^ 8 = 1 := by
    rw [haM_pow 8]
    have h0 : ((8 : ℕ) : ZMod (2 ^ (1 + 2))) = 0 := by decide
    rw [h0, ofAdd_zero, map_one]
  have hM4 : aM ^ 4 ≠ 1 := fun h4 ↦ by
    rw [haM_pow 4] at h4
    have h0 := SemidirectProduct.inl_injective (h4.trans SemidirectProduct.inl.map_one.symm)
    revert h0; decide
  have hM2 : sM ^ 2 = 1 := by
    dsimp only [sM]
    rw [SplitMetacyclicGroup.s_def, ← map_pow,
      show Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 by decide, map_one]
  have hMconj : sM * aM * sM⁻¹ = aM ^ 5 := by
    rw [haM_pow 5]; dsimp only [aM, sM]
    rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl,
      ModularMaximalCyclicGroup.val_scaleUnit 2 1]; congr 2
  let a₁ : G := (eN.symm aM : G)
  let z₁ : G := (eN.symm sM : G)
  have ha₁N : a₁ ∈ N := (eN.symm aM).2
  have hz₁N : z₁ ∈ N := (eN.symm sM).2
  have ha8 : a₁ ^ 8 = 1 := by
    simp only [a₁, ← Subgroup.coe_pow, ← map_pow, hM8, map_one, OneMemClass.coe_one]
  have ha_ord : orderOf a₁ = 8 := by
    rw [show a₁ = (eN.symm aM : G) from rfl, Subgroup.orderOf_coe, eN.symm.orderOf_eq]
    exact orderOf_eq_eight_of_pow_eight hM8 hM4
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := mt orderOf_dvd_of_pow_eq_one (by rw [ha_ord]; decide)
  have hz₁_sq : z₁ ^ 2 = 1 := by
    simp only [z₁, ← Subgroup.coe_pow, ← map_pow, hM2, map_one, OneMemClass.coe_one]
  have hza : z₁ * a₁ * z₁⁻¹ = a₁ ^ 5 := by
    simp only [a₁, z₁, ← Subgroup.coe_mul, ← Subgroup.coe_inv, ← Subgroup.coe_pow, ← map_mul,
      ← map_inv, ← map_pow, hMconj]
  have hza_pow : ∀ k : ℕ, z₁ * a₁ ^ k * z₁⁻¹ = a₁ ^ (5 * k) := fun k ↦ by
    rw [conj_pow_eq, hza, ← pow_mul]
  have haz_pow_sq : ∀ k : ℕ, (a₁ ^ k * z₁) ^ 2 = a₁ ^ (6 * k) := fun k ↦ by
    rw [mul_sq_eq_conj, hza_pow k, hz₁_sq, mul_one, ← pow_add]; congr 1; ring
  have ha2z : Commute (a₁ ^ 2) z₁ := (mul_inv_eq_iff_eq_mul.mp <| by
    rw [hza_pow 2, show 5 * 2 = 8 + 2 by decide, pow_add, ha8, one_mul]).symm
  have ha4z : Commute (a₁ ^ 4) z₁ := by
    rw [show 4 = 2 * 2 by decide, pow_mul]; exact ha2z.pow_left 2
  have hz₁_notK₁ : z₁ ∉ Subgroup.zpowers a₁ := by
    rintro ⟨k, hk⟩
    have hcomm : z₁ * a₁ = a₁ * z₁ := by rw [← hk]; exact ((Commute.refl a₁).zpow_left k).eq
    exact ha4_ne1 (mul_right_cancel (b := a₁)
      (by rw [← pow_succ, one_mul, ← hza, hcomm, mul_inv_cancel_right]))
  have haz_sq : (a₁ * z₁) ^ 2 = a₁ ^ 6 := by simpa using haz_pow_sq 1
  have haz_ord : orderOf (a₁ * z₁) = 8 := orderOf_eq_eight_of_pow_eight
    (by rw [show 8 = 2 * 4 by decide, pow_mul, haz_sq, ← pow_mul, show 6 * 4 = 8 * 3 by decide,
          pow_mul, ha8, one_pow])
    (by rw [show 4 = 2 * 2 by decide, pow_mul, haz_sq, ← pow_mul, show 6 * 2 = 8 + 4 by decide,
          pow_add, ha8, one_mul]; exact ha4_ne1)
  obtain ⟨hinv_cases, hall8_z, hord4⟩ := sub_16_setup hG hinvG hc8 h16 N ha₁N ha_ord hz₁N
    hz₁_notK₁ hz₁_sq ha4z haz_ord
  have hall8 : ∀ x : G, orderOf x = 8 → x ∈ N := fun x hx ↦
    (hall8_z x hx).elim (Subgroup.zpowers_le.mpr ha₁N ·)
      (Subgroup.zpowers_le.mpr (N.mul_mem ha₁N hz₁N) ·)
  have hno_inv_out : ∀ w : G, w ∉ N → w ^ 2 ≠ 1 := fun w hw ↦
    mt orderOf_dvd_of_pow_eq_one (by rw [hord4 w hw]; decide)
  have hg2_inv := isInvolution_sq_of_orderOf_eq_four (hord4 g hgN)
  have hga_ord : orderOf (g * a₁ * g⁻¹) = 8 := by
    rw [← MulAut.conj_apply g a₁, (MulAut.conj g).orderOf_eq, ha_ord]
  have hga_cases : ∃ v : ℕ, (v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7) ∧
      (g * a₁ * g⁻¹ = a₁ ^ v ∨ g * a₁ * g⁻¹ = a₁ ^ v * z₁) := by
    rcases hall8_z (g * a₁ * g⁻¹) hga_ord with hm1 | hm2
    · obtain ⟨v, hv, heq⟩ := conj_eq_pow_eight ha_ord ha_ord hm1
      exact ⟨v, hv, Or.inl heq⟩
    · obtain ⟨u, hu, heq⟩ := conj_eq_pow_eight ha_ord haz_ord hm2
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨1, Or.inl rfl, Or.inr (by simpa using heq)⟩
      · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), Or.inr <| by
          rw [heq, show 3 = 2 + 1 by decide, pow_add, pow_one, haz_sq, ← mul_assoc, ← pow_succ]⟩
      · exact ⟨5, Or.inr (Or.inr (Or.inl rfl)), Or.inr <| by
          rw [heq, show 5 = 2 * 2 + 1 by decide, pow_add, pow_mul, haz_sq, ← pow_mul, pow_one,
            ← mul_assoc, ← pow_succ, show 6 * 2 + 1 = 8 + 5 by decide, pow_add, ha8, one_mul]⟩
      · exact ⟨3, Or.inr (Or.inl rfl), Or.inr <| by
          rw [heq, show 7 = 2 * 3 + 1 by decide, pow_add, pow_mul, haz_sq, ← pow_mul, pow_one,
            ← mul_assoc, ← pow_succ, show 6 * 3 + 1 = 8 * 2 + 3 by decide, pow_add, pow_mul, ha8,
            one_pow, one_mul]⟩
  have hga4 : g * a₁ ^ 4 * g⁻¹ = a₁ ^ 4 := by
    obtain ⟨v, hv, heq | heq⟩ := hga_cases
    · rw [conj_pow_eq, heq, ← pow_mul, (pow_odd_eight ha8 hz₁_sq hv).2.1]
    · rw [conj_pow_eq, heq, show 4 = 2 * 2 by decide, pow_mul, haz_pow_sq v, ← pow_mul,
        show 6 * v * 2 = 8 * v + v * 4 by ring, pow_add, pow_mul a₁ 8 v, ha8, one_pow, one_mul]
      exact (pow_odd_eight ha8 hz₁_sq hv).2.1
  have hgz_eq : g * z₁ * g⁻¹ = z₁ :=
    conj_z_eq_self ha_ord hz₁N hz₁_notK₁ hz₁_sq ha4z hinv_cases hord4 hgN hga4
  have hg2_cases := hinv_cases (g ^ 2) hg2_inv
  obtain ⟨v, hv, hga | hga⟩ := hga_cases
  · have hv37 : v = 3 ∨ v = 7 := by
      rcases hv with rfl | rfl | rfl | rfl
      · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq ha2z hinv_cases hall8 hord4 hgN
          (δ := 0) (Or.inl rfl) (by simpa using hga))
      · exact Or.inl rfl
      · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq ha2z hinv_cases hall8 hord4 hgN
          (δ := 0) (Or.inr rfl) (by simpa using hga))
      · exact Or.inr rfl
    have hg2_conj : g ^ 2 * a₁ * (g ^ 2)⁻¹ = a₁ := by
      calc g ^ 2 * a₁ * (g ^ 2)⁻¹ = g * (g * a₁ * g⁻¹) * g⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = a₁ ^ (v * v) := by rw [hga, conj_pow_eq, hga, ← pow_mul]
        _ = a₁ := (pow_odd_eight ha8 hz₁_sq hv).1
    have hg2_a4 : g ^ 2 = a₁ ^ 4 := by
      rcases hg2_cases with h2 | h2 | h2
      · exact h2
      · rw [h2, hza] at hg2_conj
        exact False.elim
          (ha4_ne1 (mul_right_cancel (b := a₁) (by rw [← pow_succ, one_mul]; exact hg2_conj)))
      · rw [h2] at hg2_conj
        have h3 : (a₁ ^ 4 * z₁) * a₁ * (a₁ ^ 4 * z₁)⁻¹ = a₁ ^ 5 := by
          calc (a₁ ^ 4 * z₁) * a₁ * (a₁ ^ 4 * z₁)⁻¹ = a₁ ^ 4 * (z₁ * a₁ * z₁⁻¹) * (a₁ ^ 4)⁻¹ := by
                group
            _ = a₁ ^ 5 := by rw [hza]; group
        rw [h3] at hg2_conj
        exact False.elim
          (ha4_ne1 (mul_right_cancel (b := a₁) (by rw [← pow_succ, one_mul]; exact hg2_conj)))
    rcases hv37 with rfl | rfl
    · exact hno_inv_out (a₁ * g) (notMem_mul_left ha₁N hgN)
        (by rw [mul_sq_eq_conj, hga, hg2_a4, mul_assoc, ← pow_add, ← pow_succ', ha8])
    · have hzg_a : (z₁ * g) * a₁ * (z₁ * g)⁻¹ = a₁ ^ 3 := by
        calc (z₁ * g) * a₁ * (z₁ * g)⁻¹ = z₁ * (g * a₁ * g⁻¹) * z₁⁻¹ := by group
          _ = a₁ ^ 3 := by
              rw [hga, hza_pow 7, show 5 * 7 = 8 * 4 + 3 by decide, pow_add, pow_mul, ha8,
                one_pow, one_mul]
      have hzg_sq : (z₁ * g) ^ 2 = a₁ ^ 4 := by
        rw [mul_sq_eq_conj, hgz_eq, ← sq, hz₁_sq, one_mul, hg2_a4]
      exact hno_inv_out (a₁ * (z₁ * g)) (notMem_mul_left ha₁N (notMem_mul_left hz₁N hgN))
        (by rw [mul_sq_eq_conj, hzg_a, hzg_sq, mul_assoc, ← pow_add, ← pow_succ', ha8])
  · have hv37 : v = 3 ∨ v = 7 := by
      rcases hv with rfl | rfl | rfl | rfl
      · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq ha2z hinv_cases hall8 hord4 hgN
          (δ := 1) (Or.inl rfl) (by simpa using hga))
      · exact Or.inl rfl
      · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq ha2z hinv_cases hall8 hord4 hgN
          (δ := 1) (Or.inr rfl) (by simpa using hga))
      · exact Or.inr rfl
    have hg2_conj : g ^ 2 * a₁ * (g ^ 2)⁻¹ = a₁ ^ 5 := by
      have h1 : g ^ 2 * a₁ * (g ^ 2)⁻¹ = (a₁ ^ v * z₁) ^ v * z₁ := by
        calc g ^ 2 * a₁ * (g ^ 2)⁻¹ = g * (g * a₁ * g⁻¹) * g⁻¹ := by rw [sq, mul_inv_rev]; group
          _ = (g * a₁ ^ v * g⁻¹) * (g * z₁ * g⁻¹) := by rw [hga]; group
          _ = (a₁ ^ v * z₁) ^ v * z₁ := by rw [conj_pow_eq, hga, hgz_eq]
      rw [h1]
      rcases hv37 with rfl | rfl
      · calc (a₁ ^ 3 * z₁) ^ 3 * z₁ = (a₁ ^ 3 * z₁) ^ 2 * (a₁ ^ 3 * z₁) * z₁ := by
              rw [show 3 = 2 + 1 by decide, pow_add, pow_one]
          _ = (a₁ ^ (6 * 3) * a₁ ^ 3) * (z₁ * z₁) := by rw [haz_pow_sq 3]; group
          _ = a₁ ^ 5 := by
              rw [← pow_add, ← sq, hz₁_sq, mul_one, show 6 * 3 + 3 = 8 * 2 + 5 by decide,
                pow_add, pow_mul, ha8, one_pow, one_mul]
      · calc (a₁ ^ 7 * z₁) ^ 7 * z₁ = ((a₁ ^ 7 * z₁) ^ 2) ^ 3 * (a₁ ^ 7 * z₁) * z₁ := by
              rw [show 7 = 2 * 3 + 1 by decide, pow_add, pow_mul, pow_one]
          _ = (a₁ ^ (6 * 7 * 3) * a₁ ^ 7) * (z₁ * z₁) := by rw [haz_pow_sq 7, ← pow_mul]; group
          _ = a₁ ^ 5 := by
              rw [← pow_add, ← sq, hz₁_sq, mul_one, show 6 * 7 * 3 + 7 = 8 * 16 + 5 by decide,
                pow_add, pow_mul, ha8, one_pow, one_mul]
    have hg2_ne_a4 : g ^ 2 ≠ a₁ ^ 4 := fun h2 ↦ by
      rw [h2, show a₁ ^ 4 * a₁ * (a₁ ^ 4)⁻¹ = a₁ by group] at hg2_conj
      exact ha4_ne1 (mul_right_cancel (b := a₁) (by rw [← pow_succ, one_mul]; exact hg2_conj.symm))
    rcases hg2_cases.resolve_left hg2_ne_a4 with hg2_z | hg2_az
    · rcases hv37 with rfl | rfl
      · have h1 : g * (a₁ * z₁) * g⁻¹ = a₁ ^ 3 := by
          calc g * (a₁ * z₁) * g⁻¹ = (g * a₁ * g⁻¹) * (g * z₁ * g⁻¹) := by group
            _ = a₁ ^ 3 * (z₁ * z₁) := by rw [hga, hgz_eq]; group
            _ = a₁ ^ 3 := by rw [← sq, hz₁_sq, mul_one]
        have hsq : (a₁ * z₁ * g) ^ 2 = 1 := by
          calc (a₁ * z₁ * g) ^ 2 = a₁ * (z₁ * a₁ ^ 3 * z₁⁻¹) * (z₁ * z₁) := by
                rw [mul_sq_eq_conj, h1, hg2_z]; group
            _ = 1 := by
                rw [hza_pow 3, ← sq, hz₁_sq, mul_one, ← pow_succ',
                  show 5 * 3 + 1 = 8 * 2 by decide, pow_mul, ha8, one_pow]
        exact hno_inv_out (a₁ * z₁ * g) (notMem_mul_left (N.mul_mem ha₁N hz₁N) hgN) hsq
      · have hsq : (a₁ * g) ^ 2 = 1 := by
          calc (a₁ * g) ^ 2 = (a₁ * a₁ ^ 7) * (z₁ * z₁) := by
                rw [mul_sq_eq_conj, hga, hg2_z]; group
            _ = 1 := by rw [← pow_succ', ha8, ← sq, hz₁_sq, one_mul]
        exact hno_inv_out (a₁ * g) (notMem_mul_left ha₁N hgN) hsq
    · rcases hv37 with rfl | rfl
      · have hsq : (a₁ * g) ^ 2 = 1 := by
          calc (a₁ * g) ^ 2 = (a₁ * a₁ ^ 3) * (z₁ * a₁ ^ 4) * z₁ := by
                rw [mul_sq_eq_conj, hga, hg2_az]; group
            _ = (a₁ ^ 4 * a₁ ^ 4) * (z₁ * z₁) := by rw [← pow_succ', ha4z.symm.eq]; group
            _ = 1 := by rw [← pow_add, ha8, ← sq, hz₁_sq, one_mul]
        exact hno_inv_out (a₁ * g) (notMem_mul_left ha₁N hgN) hsq
      · have h1 : g * (a₁ * z₁) * g⁻¹ = a₁ ^ 7 := by
          calc g * (a₁ * z₁) * g⁻¹ = (g * a₁ * g⁻¹) * (g * z₁ * g⁻¹) := by group
            _ = a₁ ^ 7 * (z₁ * z₁) := by rw [hga, hgz_eq]; group
            _ = a₁ ^ 7 := by rw [← sq, hz₁_sq, mul_one]
        have hsq : (a₁ * z₁ * g) ^ 2 = 1 := by
          calc (a₁ * z₁ * g) ^ 2 = a₁ * (z₁ * a₁ ^ 7 * z₁⁻¹) * (z₁ * a₁ ^ 4) * z₁ := by
                rw [mul_sq_eq_conj, h1, hg2_az]; group
            _ = (a₁ * a₁ ^ (5 * 7) * a₁ ^ 4) * (z₁ * z₁) := by
                rw [hza_pow 7, ha4z.symm.eq]; group
            _ = 1 := by
                rw [← pow_succ', ← pow_add, show 5 * 7 + 1 + 4 = 8 * 5 by decide, pow_mul, ha8,
                  ← sq, hz₁_sq, one_pow, one_mul]
        exact hno_inv_out (a₁ * z₁ * g) (notMem_mul_left (N.mul_mem ha₁N hz₁N) hgN) hsq

private lemma classify_card_32_of_not_normal {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hcard : Nat.card G = 32) (hinvG : Group.numInvolutions G = 3)
    (hc8 : Group.cyclicSubgroupCount G 8 = 2) (h16 : ∀ x : G, orderOf x ≠ 16)
    {a₁ : G} (ha_ord : orderOf a₁ = 8) (hnot_norm : ¬ (Subgroup.zpowers a₁).Normal) :
    Nonempty (G ≃* SmallGroup32_10) := by
  classical
  let K₁ : Subgroup G := Subgroup.zpowers a₁
  let N : Subgroup G := Subgroup.normalizer (K₁ : Set G)
  have ha8 : a₁ ^ 8 = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha4_ne1 : a₁ ^ 4 ≠ 1 := fun h4 ↦ by
    have := orderOf_dvd_of_pow_eq_one h4; rw [ha_ord] at this; omega
  have hK₁8 : Nat.card K₁ = 8 := (Nat.card_zpowers a₁).trans ha_ord
  have hN_idx_le : N.index ≤ 2 :=
    (normalizer_index_le_cyclicSubgroupCount K₁ hK₁8).trans (by omega)
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ hnot_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  have hN_idx2 : N.index = 2 := by
    have := Subgroup.index_pos (H := N); have := mt Subgroup.index_eq_one.mp hN_ne_top; omega
  have hN_norm : N.Normal := Subgroup.normal_of_index_eq_two hN_idx2
  have hN16 : Nat.card N = 16 := by
    have hmul := N.card_mul_index; rw [hN_idx2, hcard] at hmul; omega
  obtain ⟨g, hgN⟩ : ∃ g : G, g ∉ N := by
    by_contra h; push Not at h
    exact hN_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
  have hN_nc : ¬ IsCyclic N := fun hcyc ↦ by
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
    exact h16 x.1 ((Subgroup.orderOf_coe x).trans (hx.trans hN16))
  have ha₁N : a₁ ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers a₁)
  have hK₁N_idx : (Subgroup.zpowers (⟨a₁, ha₁N⟩ : N)).index = 2 := by
    have hmul := (Subgroup.zpowers (⟨a₁, ha₁N⟩ : N)).card_mul_index
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ha_ord, hN16] at hmul; omega
  have hN_inv_le : Group.numInvolutions N ≤ 3 := hinvG ▸ numInvolutions_subgroup_le N
  have hN_comm : IsMulCommutative N := by
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two (n := 4)
        (by simpa using hN16) hN_nc hK₁N_idx with h1 | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
    · obtain ⟨e⟩ := h1
      exact { is_comm := ⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩ }
    · exact False.elim (not_normalizer_modular_16 hG hinvG hc8 h16 N e g hgN)
    · exfalso; have h9 := e.numInvolutions_eq
      rw [DihedralGroup.numInvolutions_eq] at h9; simp at h9; omega
    · exfalso
      change N ≃* QuaternionGroup 4 at e
      have hord_rot : ∀ x : QuaternionGroup 4, orderOf x = 8 → x ∈ TauCeti.quaternionRotations 4 :=
        fun x hx ↦ by
          rcases x with i | i
          · exact TauCeti.a_mem_quaternionRotations i
          · exfalso
            have h4 : (QuaternionGroup.xa i : QuaternionGroup 4) ^ 4 = 1 := by
              rw [show (QuaternionGroup.xa i : QuaternionGroup 4) ^ 4 =
                ((QuaternionGroup.xa i) ^ 2) ^ 2 from pow_mul _ 2 2, QuaternionGroup.xa_sq]
              decide
            have := orderOf_dvd_of_pow_eq_one h4; rw [hx] at this; omega
      have hmap_rot : ∀ M : Subgroup N, IsCyclic M → Nat.card M = 8 →
          M.map e.toMonoidHom = TauCeti.quaternionRotations 4 := fun M _ hM8 ↦ by
        obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := M)
        refine Subgroup.eq_of_le_of_card_ge ?_ (by
          rw [Subgroup.card_map_of_injective e.injective, hM8,
            QuaternionGroup.card_quaternionRotations])
        rintro _ ⟨x, hx, rfl⟩
        have hMy : M = Subgroup.zpowers y.1 := (Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr y.2)
          (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy, hM8])).symm
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hMy ▸ hx)
        rw [MulEquiv.coe_toMonoidHom, map_zpow]
        exact zpow_mem (hord_rot (e y.1) (by rw [e.orderOf_eq, Subgroup.orderOf_coe, hy, hM8])) k
      have hconj_in : K₁.map (MulAut.conj g).toMonoidHom ≤ N := by
        rintro _ ⟨x, hx, rfl⟩; exact hN_norm.conj_mem x (Subgroup.le_normalizer hx) g
      let H : Subgroup N := (K₁.map (MulAut.conj g).toMonoidHom).subgroupOf N
      have hH8 : Nat.card H = 8 :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hconj_in).toEquiv).trans
          ((Subgroup.card_map_of_injective (MulAut.conj g).injective).trans hK₁8)
      have hHcyc : IsCyclic H := isCyclic_of_surjective _
        ((Subgroup.equivMapOfInjective K₁ _ (MulAut.conj g).injective).trans
          (Subgroup.subgroupOfEquivOfLe hconj_in).symm).surjective
      have hHeq : H = Subgroup.zpowers (⟨a₁, ha₁N⟩ : N) := Subgroup.map_injective e.injective
        ((hmap_rot H hHcyc hH8).trans
          (hmap_rot _ inferInstance
            (by rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ha_ord])).symm)
      have hm : ⟨g * a₁ * g⁻¹, hN_norm.conj_mem a₁ ha₁N g⟩ ∈ H :=
        ⟨a₁, Subgroup.mem_zpowers a₁, rfl⟩
      rw [hHeq] at hm; obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
      exact hgN (mem_normalizer_zpowers_of_conj_mem
        (Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩))
    · exfalso; have h5 := e.numInvolutions_eq
      rw [numInvolutions_semidihedralGroup] at h5; omega
  obtain ⟨z₁, hz₁N, hz₁_notK₁, hz₁_sq, haz₁, hinv_cases, hall8, hord4⟩ :=
    comm_16_setup hG hinvG hc8 h16 N hN16 ha₁N ha_ord
  have hg2_inv := isInvolution_sq_of_orderOf_eq_four (hord4 g hgN)
  have hg2N : g ^ 2 ∈ N := by
    rcases hinv_cases (g ^ 2) hg2_inv with h | h | h
    · rw [h]; exact pow_mem ha₁N 4
    · rw [h]; exact hz₁N
    · rw [h]; exact N.mul_mem (pow_mem ha₁N 4) hz₁N
  have hall8N : ∀ x : G, orderOf x = 8 → x ∈ N := fun x hx ↦
    (hall8 x hx).elim (Subgroup.zpowers_le.mpr ha₁N ·)
      (Subgroup.zpowers_le.mpr (N.mul_mem ha₁N hz₁N) ·)
  have hga_notK₁ : g * a₁ * g⁻¹ ∉ K₁ := mt mem_normalizer_zpowers_of_conj_mem hgN
  have hga_ord : orderOf (g * a₁ * g⁻¹) = 8 := by
    rw [← MulAut.conj_apply g a₁, (MulAut.conj g).orderOf_eq, ha_ord]
  have hga_memK₂ : g * a₁ * g⁻¹ ∈ Subgroup.zpowers (a₁ * z₁) :=
    (hall8 _ hga_ord).resolve_left hga_notK₁
  have haz_ord : orderOf (a₁ * z₁) = 8 := orderOf_eq_eight_of_pow_eight
    (by rw [haz₁.mul_pow, ha8, show 8 = 2 * 4 by decide, pow_mul, hz₁_sq, one_pow, mul_one])
    (by rw [haz₁.mul_pow, show 4 = 2 * 2 by decide, pow_mul (a := z₁), hz₁_sq, one_pow, mul_one]
        exact ha4_ne1)
  obtain ⟨u, hu_odd, hga_pow⟩ := conj_eq_pow_eight ha_ord haz_ord hga_memK₂
  have hga : g * a₁ * g⁻¹ = a₁ ^ u * z₁ := by
    rw [hga_pow, haz₁.mul_pow, (pow_odd_eight ha8 hz₁_sq hu_odd).2.2]
  have hu37 : u = 3 ∨ u = 7 := by
    rcases hu_odd with rfl | rfl | rfl | rfl
    · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq (haz₁.pow_left 2) hinv_cases hall8N
        hord4 hgN (δ := 1) (Or.inl rfl) (by simpa using hga))
    · exact Or.inl rfl
    · exact False.elim (not_conj_one_or_five ha₁N ha_ord hz₁_sq (haz₁.pow_left 2) hinv_cases hall8N
        hord4 hgN (δ := 1) (Or.inr rfl) (by simpa using hga))
    · exact Or.inr rfl
  have hgz : g * z₁ * g⁻¹ = z₁ := by
    have hg2_a : g ^ 2 * a₁ * (g ^ 2)⁻¹ = a₁ := mul_inv_eq_iff_eq_mul.mpr <|
      congrArg Subtype.val (hN_comm.is_comm.comm ⟨g ^ 2, hg2N⟩ ⟨a₁, ha₁N⟩)
    have hp_odd := pow_odd_eight ha8 hz₁_sq hu_odd
    have hcalc : g ^ 2 * a₁ * (g ^ 2)⁻¹ = a₁ * z₁ * (g * z₁ * g⁻¹) := by
      calc g ^ 2 * a₁ * (g ^ 2)⁻¹ = g * (g * a₁ * g⁻¹) * g⁻¹ := by rw [sq, mul_inv_rev]; group
        _ = (g * a₁ ^ u * g⁻¹) * (g * z₁ * g⁻¹) := by rw [hga]; group
        _ = (a₁ ^ u * z₁) ^ u * (g * z₁ * g⁻¹) := by rw [conj_pow_eq, hga]
        _ = a₁ * z₁ * (g * z₁ * g⁻¹) := by
            rw [(haz₁.pow_left u).mul_pow, ← pow_mul, hp_odd.1, hp_odd.2.2]
    have h1 : z₁ * (g * z₁ * g⁻¹) = 1 :=
      mul_left_cancel (a := a₁) (by rw [mul_one, ← mul_assoc, ← hcalc, hg2_a])
    exact (eq_inv_of_mul_eq_one_right h1).trans (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  have hgz_comm : Commute g z₁ := mul_inv_eq_iff_eq_mul.mp hgz
  suffices h3 : ∀ (z : G), z ∉ K₁ → z ^ 2 = 1 → Commute a₁ z → Commute g z →
      g * a₁ * g⁻¹ = a₁ ^ 3 * z → Nonempty (G ≃* SmallGroup32_10) by
    rcases hu37 with rfl | rfl
    · exact h3 z₁ hz₁_notK₁ hz₁_sq haz₁ hgz_comm hga
    · have hz'_notK₁ : a₁ ^ 4 * z₁ ∉ K₁ :=
        notMem_mul_left (Subgroup.npow_mem_zpowers a₁ 4) hz₁_notK₁
      have hz'_sq : (a₁ ^ 4 * z₁) ^ 2 = 1 := by
        rw [(haz₁.pow_left 4).mul_pow, ← pow_mul, ha8, hz₁_sq, one_mul]
      have hz4 : z₁ ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hz₁_sq, one_pow]
      have hga4 : g * a₁ ^ 4 * g⁻¹ = a₁ ^ 4 := by
        rw [conj_pow_eq, hga, (haz₁.pow_left 7).mul_pow, ← pow_mul,
          show 7 * 4 = 8 * 3 + 4 by decide, pow_add, pow_mul, ha8, one_pow, one_mul, hz4, mul_one]
      have hgz' : Commute g (a₁ ^ 4 * z₁) :=
        Commute.mul_right (mul_inv_eq_iff_eq_mul.mp hga4) hgz_comm
      exact h3 (a₁ ^ 4 * z₁) hz'_notK₁ hz'_sq (((Commute.refl a₁).pow_right 4).mul_right haz₁)
        hgz' (by rw [hga, ← mul_assoc, ← pow_add])
  intro z hz_notK₁ hz_sq haz hgz_c hga3
  have hz_ne1 : z ≠ 1 := fun h1 ↦ hz_notK₁ (h1 ▸ K₁.one_mem)
  have hag_conj : (a₁ * g) * a₁ * (a₁ * g)⁻¹ = a₁ ^ 3 * z := by
    calc (a₁ * g) * a₁ * (a₁ * g)⁻¹ = a₁ * (g * a₁ * g⁻¹) * a₁⁻¹ := by group
      _ = a₁ * a₁ ^ 3 * (z * a₁⁻¹) := by rw [hga3]; group
      _ = a₁ ^ 3 * z := by rw [haz.inv_left.symm.eq]; group
  have hag_sq : (a₁ * g) ^ 2 = (a₁ ^ 4 * z) * g ^ 2 := by
    rw [mul_sq_eq_conj, hga3, ← mul_assoc, ← pow_succ']
  have hinv_z_cases : g ^ 2 = a₁ ^ 4 ∨ g ^ 2 = z ∨ g ^ 2 = a₁ ^ 4 * z := by
    have hz_in : z = z₁ ∨ z = a₁ ^ 4 * z₁ := (hinv_cases z ⟨hz_sq, hz_ne1⟩).resolve_left fun h ↦
      hz_notK₁ (h ▸ Subgroup.npow_mem_zpowers a₁ 4)
    rcases hinv_cases (g ^ 2) hg2_inv with h | h | h
    · exact Or.inl h
    · rcases hz_in with rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr <| by rw [h, ← mul_assoc, ← pow_add, ha8, one_mul])
    · rcases hz_in with rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rcases hinv_z_cases with hg2_a4 | hg2_z | hg2_az
  · exact nonempty_mulEquiv_smallGroup32_10 hcard ha_ord hz_sq hz_notK₁ haz hgz_c hg2_a4 hga3
  · have hag_sq' : (a₁ * g) ^ 2 = a₁ ^ 4 := by rw [hag_sq, hg2_z, mul_assoc, ← sq, hz_sq, mul_one]
    exact nonempty_mulEquiv_smallGroup32_10 hcard ha_ord hz_sq hz_notK₁ haz (haz.mul_left hgz_c)
      hag_sq' hag_conj
  · exfalso
    have hag_sq1 : (a₁ * g) ^ 2 = 1 := by
      rw [hag_sq, hg2_az, ← sq, (haz.pow_left 4).mul_pow, ← pow_mul, ha8, hz_sq, one_mul]
    have := orderOf_dvd_of_pow_eq_one hag_sq1
    rw [hord4 _ (notMem_mul_left ha₁N hgN)] at this; omega

/-- Complete classification of finite groups satisfying `PropertyP2` with $n_8(G) = 2$:
every such group is a $2$-group isomorphic to one of $C_8 \times C_2$, $M_{16}$,
`SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`, or $Q_{16} \times C_2$. -/
theorem lemma6_of_cyclicSubgroupCount {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G)
    (hc8 : Group.cyclicSubgroupCount G 8 = 2) :
    IsPGroup 2 G ∧
      (Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2))) := by
  have hG : IsPGroup 2 G := isPGroup_two_of_propertyP2_of_cyclicSubgroupCount_eight hP2 hc8
  refine ⟨hG, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hG.exists_card_eq
  have h16 : ∀ x : G, orderOf x ≠ 16 := fun x hx ↦ by
    have hmem := orderOf_mem_of_propertyP2 hP2 x; rw [hx] at hmem; exact absurd hmem (by decide)
  have ha_lt6 : a < 6 := by
    by_contra hge
    exact not_card_two_pow_ge_64_of_numInvolutions_le_three (by omega) ha (by rw [hP2.1])
      (by omega) (by omega) h16
  have ha_ge4 : 4 ≤ a := by
    have h12 : 12 ≤ Nat.card G := by have := hP2.2.2; omega
    by_contra hlt; have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  obtain ⟨K₁, hK₁cyc, hK₁8⟩ :=
    exists_cyclicSubgroup_of_cyclicSubgroupCount_pos (by omega : 0 < Group.cyclicSubgroupCount G 8)
  obtain ⟨a₁_sub, ha₁_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₁)
  let a₁ : G := a₁_sub.1
  have ha₁_ord : orderOf a₁ = 8 := (Subgroup.orderOf_coe a₁_sub).trans (ha₁_gen.trans hK₁8)
  rcases (by omega : a = 4 ∨ a = 5) with rfl | rfl
  · rcases nonempty_mulEquiv_card_16_of_orderOf_eight_of_numInv_eq_three
        (by simpa using ha) ⟨a₁, ha₁_ord⟩ hP2.1 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · have h32 : Nat.card G = 32 := by simpa using ha
    by_cases hnorm : (Subgroup.zpowers a₁).Normal
    · rcases classify_card_32_of_normal hG h32 hP2.1 hc8 h16 ha₁_ord with h13 | h14 | hq16
      · exact Or.inr (Or.inr (Or.inr (Or.inl h13)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq16))))
    · exact Or.inr (Or.inr (Or.inl
        (classify_card_32_of_not_normal hG h32 hP2.1 hc8 h16 ha₁_ord hnorm)))

/-- If a finite group $G$ satisfies `PropertyP2` and contains two distinct cyclic subgroups of
order $8$, then $G$ is a $2$-group isomorphic to one of $C_8 \times C_2$, $M_{16}$,
`SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`, or $Q_{16} \times C_2$. -/
theorem lemma6 {G : Type*} [Group G] [Finite G] (hP2 : PropertyP2 G)
    {K₁ K₂ : Subgroup G} (hne : K₁ ≠ K₂)
    (hK₁ : IsCyclic K₁ ∧ Nat.card K₁ = 8) (hK₂ : IsCyclic K₂ ∧ Nat.card K₂ = 8) :
    IsPGroup 2 G ∧
      (Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2))) := by
  have hc8_ge2 : 2 ≤ Group.cyclicSubgroupCount G 8 := by
    have : Finite (Subgroup G) :=
      Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
    have : Finite {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8} := Subtype.finite
    let f : Fin 2 → {H : Subgroup G // IsCyclic H ∧ Nat.card H = 8}
      | ⟨0, _⟩ => ⟨K₁, hK₁⟩ | ⟨1, _⟩ => ⟨K₂, hK₂⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hv ⊢
      · exact False.elim (hne hv)
      · exact False.elim (hne hv.symm)
    rw [Group.cyclicSubgroupCount_def]; simpa using Nat.card_le_card_of_injective f hf_inj
  have hc8_eq : Group.cyclicSubgroupCount G 8 = 2 := by have := hP2.2.1; omega
  exact lemma6_of_cyclicSubgroupCount hP2 hc8_eq

end LemmaSixSection

end Papers.arxiv_2506_21163

end
