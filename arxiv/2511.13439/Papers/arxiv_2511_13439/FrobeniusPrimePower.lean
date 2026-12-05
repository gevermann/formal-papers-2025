module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2511_13439.FrobeniusPrime

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_2511_13439.DihedralWidth

/-!
# Prime-Power Frobenius Groups: Lossiness, Subgroup Covers, and Transfer Width

Lossiness, conjugacy-poset cover structure, meet-irreducible subgroup classification, and exact
transfer width evaluations for the prime-power Frobenius groups $F_8$, $F_9$, and $F_{16}$
realized as `TauCeti.AffineGroup (GaloisField p n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_13439.isLossy_affineGroup_of_card_eq_eight`,
  `Papers.arxiv_2511_13439.c2_not_isMeetIrreducible_and_unique_conjClass_cover_of_card_eq_eight`
- `Papers.arxiv_2511_13439.transferWidth_affineGroup_of_card_eq_eight`,
  `Papers.arxiv_2511_13439.card_f8`, `Papers.arxiv_2511_13439.isLossy_f8`,
  `Papers.arxiv_2511_13439.f8_c2_not_isMeetIrreducible_and_unique_conjClass_cover`,
  `Papers.arxiv_2511_13439.transferWidth_f8`
- `Papers.arxiv_2511_13439.transferWidth_affineGroup_of_card_eq_nine`,
  `Papers.arxiv_2511_13439.card_f9`, `Papers.arxiv_2511_13439.transferWidth_f9`
- `Papers.arxiv_2511_13439.transferWidth_affineGroup_of_card_eq_sixteen`,
  `Papers.arxiv_2511_13439.card_f16`, `Papers.arxiv_2511_13439.transferWidth_f16`,
  `Papers.arxiv_2511_13439.f16_exponent_sum_discrepancy`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2): `\label{sec: width}` (line 625, `[rainbowMRC, Remark 4.8]`) and
  `\label{sec: Frobenius}` (lines 980–1000).

## Formalization Notes

- In `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex` (arXiv:2511.13439v2), line 984
  states in prose that $w(F_{16})$ is "one more than the sum
  of the exponents" in the prime factorization of $|F_{16}|$, whereas the table on line 996 lists
  $|F_{16}| = 2^4 \cdot 3 \cdot 5$ and $w(F_{16}) = 5$. Since $4 + 1 + 1 = 6$, the value
  $w(F_{16}) = 5$ recorded in the table is one *less* than (not one more than) the sum of the
  prime-factorization exponents (`f16_exponent_sum_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-! ### 1. Orbit Reduction, Minimal Overgroups, and Characteristic-`2` Hyperplanes -/

private lemma charP_of_card_eq_prime_pow (F : Type*) [Field F] [Finite F] {p k : ℕ}
    (hp : p.Prime) (hcard : Nat.card F = p ^ k) : CharP F p := by
  cases nonempty_fintype F; obtain ⟨q, hchar, n, hq, hqcard⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card, hcard] at hqcard
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (hqcard ▸ dvd_pow_self q n.ne_zero)) ▸ hchar

private lemma card_addSubgroup_eq_pow {F : Type*} [Field F] {p k : ℕ}
    (hp : p.Prime) (hF : Nat.card F = p ^ k) (V : AddSubgroup F) :
    ∃ j ≤ k, Nat.card V = p ^ j :=
  (Nat.dvd_prime_pow hp).mp (hF ▸ AddSubgroup.card_top (G := F) ▸
    AddSubgroup.card_dvd_of_le (le_top : V ≤ ⊤))
private lemma addSubgroup_eq_top_of_card_ge {F : Type*} [Field F] [Finite F] {V : AddSubgroup F}
    (h : Nat.card F ≤ Nat.card V) : V = ⊤ :=
  AddSubgroup.eq_of_le_of_card_ge le_top (AddSubgroup.card_top (G := F) ▸ h)
private lemma addSubgroup_lt_top_of_card_lt {F : Type*} [Field F] {V : AddSubgroup F}
    (h : Nat.card V < Nat.card F) : V < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    h.ne ((congrArg (fun W : AddSubgroup F ↦ Nat.card W) htop).trans AddSubgroup.card_top)
private lemma exists_notMem_of_card_lt {F : Type*} [Field F] {V : AddSubgroup F}
    (hlt : Nat.card V < Nat.card F) : ∃ x : F, x ∉ V := by
  by_contra! hall; exact (addSubgroup_lt_top_of_card_lt hlt).ne (eq_top_iff.mpr fun x _ ↦ hall x)
private lemma exists_ne_zero_mem_of_one_lt_card {F : Type*} [Field F]
    {V : AddSubgroup F} (hV : 1 < Nat.card V) : ∃ v ∈ V, v ≠ 0 := by
  by_contra! hall
  have hbot : V = ⊥ := le_bot_iff.mp fun v hv ↦ AddSubgroup.mem_bot.mpr (hall v hv)
  exact (hbot ▸ hV).ne' AddSubgroup.card_bot

private lemma mem_units_smul_iff {F : Type*} [Field F] (u : Fˣ) (V : AddSubgroup F) (x : F) :
    x ∈ u • V ↔ ((u⁻¹ : Fˣ) : F) * x ∈ V := by
  rw [Units.smul_def, AddSubgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul],
    fun hx ↦ ⟨((u⁻¹ : Fˣ) : F) * x, hx, by rw [smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]⟩⟩
private lemma units_smul_le_iff {F : Type*} [Field F] {u : Fˣ} {V W : AddSubgroup F} :
    u • V ≤ W ↔ V ≤ u⁻¹ • W :=
  ⟨fun h x hv ↦ (mem_units_smul_iff u⁻¹ W x).mpr (by
      rw [inv_inv]; exact h ((mem_units_smul_iff u V ((u : F) * x)).mpr
        (by rw [← mul_assoc, Units.inv_mul, one_mul]; exact hv))),
    fun h x hx ↦ by
      have hx' := (mem_units_smul_iff u⁻¹ W _).mp (h ((mem_units_smul_iff u V x).mp hx))
      rwa [inv_inv, ← mul_assoc, Units.mul_inv, one_mul] at hx'⟩
private lemma card_units_smul_addSubgroup {F : Type*} [Field F] (u : Fˣ) (V : AddSubgroup F) :
    Nat.card ↥(u • V) = Nat.card V :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨((u⁻¹ : Fˣ) : F) * x.1, (mem_units_smul_iff u V x.1).mp x.2⟩
      invFun := fun v ↦ ⟨(u : F) * v.1, (mem_units_smul_iff u V _).mpr
        (by rw [← mul_assoc, Units.inv_mul, one_mul]; exact v.2)⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul])
      right_inv := fun v ↦ Subtype.ext (by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]) }
private lemma card_subgrp_smul {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card ↥(ConjAct.toConjAct g • H) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivSMul (ConjAct.toConjAct g) H).toEquiv).symm
private lemma card_affineTranslationPart_eq_of_orbit_eq {F : Type*} [Field F]
    {H₁ H₂ : Subgroup (TauCeti.AffineGroup F)}
    (horb : MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) H₁ =
      MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) H₂) :
    Nat.card ↥(affineTranslationPart H₁) = Nat.card ↥(affineTranslationPart H₂) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (horb ▸ MulAction.mem_orbit_self H₁)
  induction g using ConjAct.rec with | h g =>
  rw [← hg, affineTranslationPart_conjAct_smul, card_units_smul_addSubgroup]

private lemma infIrred_semidirect_of_forall_gt_eq_top {F : Type*} [Field F] [Finite F]
    {V₀ : AddSubgroup F} {D : Subgroup Fˣ} (hV₀ : V₀ < ⊤) (hstab : affineUnitStab V₀ = D)
    (hmax : ∀ W : AddSubgroup F, V₀ < W → Nat.card D ∣ Nat.card W - 1 → W = ⊤) :
    InfIrred (affineSemidirectSubgroup V₀ D (le_of_eq hstab.symm)) := by
  refine infIrred_of_lt_of_forall_gt_le
    (lt_of_le_of_ne (affineSemidirectSubgroup_le_iff.mpr ⟨le_top, le_rfl⟩) fun heq ↦
      hV₀.ne (affineSemidirectSubgroup_inj.mp heq).1 :
      _ < affineSemidirectSubgroup (⊤ : AddSubgroup F) D (le_affineUnitStab_top D))
    fun M hHM ↦ ?_
  have hD_DM : D ≤ M.map SemidirectProduct.rightHom :=
    fun d hd ↦ ⟨SemidirectProduct.inr d, hHM.le ⟨V₀.zero_mem, hd⟩, rfl⟩
  obtain ⟨c, hVD, hconj⟩ := exists_inl_conj_eq_affineSemidirectSubgroup M
  have hV₀_lt : V₀ < affineTranslationPart M :=
    lt_of_le_of_ne (fun v hv ↦ hHM.le ⟨hv, D.one_mem⟩) fun heq ↦ by
      have hc := congrArg (fun H : Subgroup (TauCeti.AffineGroup F) ↦ Nat.card H) hconj
      rw [card_subgrp_smul, card_affineSemidirectSubgroup, ← heq,
        le_antisymm (hVD.trans_eq (heq ▸ hstab)) hD_DM] at hc
      have hlt_c := Subgroup.card_lt_of_lt hHM
      rw [card_affineSemidirectSubgroup, hc] at hlt_c; exact hlt_c.false
  have hVM_top : affineTranslationPart M = ⊤ := hmax _ hV₀_lt <|
    (Subgroup.card_dvd_of_le (hD_DM.trans hVD)).trans
      (card_affineUnitStab_dvd_pred_card (affineTranslationPart M))
  rintro g ⟨_, hgD⟩
  have hmem : g.left.toAdd ∈ affineTranslationPart M := by rw [hVM_top]; trivial
  have hgl : (SemidirectProduct.inl g.left : TauCeti.AffineGroup F) ∈ M := by
    simpa using mem_affineTranslationPart_iff.mp hmem
  have hprod := M.mul_mem hgl (hHM.le ⟨V₀.zero_mem, hgD⟩ : SemidirectProduct.inr g.right ∈ M)
  rwa [SemidirectProduct.inl_left_mul_inr_right] at hprod

private lemma transferWidth_affineGroup_eq_add_of_proper_reps {F : Type*} [Field F] [Finite F]
    {m : ℕ} (V : Fin m → AddSubgroup F) (D : Fin m → Subgroup Fˣ)
    (hVD : ∀ i, D i ≤ affineUnitStab (V i))
    (hbounds : ∀ i, 1 < Nat.card ↥(V i) ∧ Nat.card ↥(V i) < Nat.card F)
    (hinjV : Function.Injective (fun i ↦ Nat.card ↥(V i)))
    (hinfV : ∀ i, InfIrred (affineSemidirectSubgroup (V i) (D i) (hVD i)))
    (hsurjV : ∀ (U : AddSubgroup F) (E : Subgroup Fˣ) (hUE : E ≤ affineUnitStab U),
      1 < Nat.card U → Nat.card U < Nat.card F → InfIrred (affineSemidirectSubgroup U E hUE) →
      ∃ (i : Fin m) (u : Fˣ), u • V i = U ∧ E = D i) :
    transferWidth (TauCeti.AffineGroup F) =
      1 + m + ∑ q ∈ (Nat.card F - 1).primeFactors, (Nat.card F - 1).factorization q := by
  rw [transferWidth_eq_card_infIrred_orbits, ← card_infIrred_units F]
  let rep : Unit ⊕ Fin m ⊕ {E : Subgroup Fˣ // InfIrred E} → Subgroup (TauCeti.AffineGroup F)
    | Sum.inl () => affineSemidirectSubgroup ⊥ ⊤ (le_of_eq affineUnitStab_bot.symm)
    | Sum.inr (Sum.inl i) => affineSemidirectSubgroup (V i) (D i) (hVD i)
    | Sum.inr (Sum.inr E) => affineSemidirectSubgroup ⊤ E.1 (le_affineUnitStab_top E.1)
  have hmem : ∀ x, InfIrred (rep x) := fun
    | Sum.inl () => by dsimp [rep]; rw [affineSemidirectSubgroup_bot_top]; exact
        infIrred_affineLinearSubgroup
    | Sum.inr (Sum.inl i) => hinfV i
    | Sum.inr (Sum.inr E) => (infIrred_affineSemidirectSubgroup_top_iff E.1 _).mpr E.2
  rw [natCard_image_orbit_eq _ rep hmem (fun H hH ↦ ?_) (fun x₁ x₂ heq ↦ ?_),
    Nat.card_sum, Nat.card_sum, Nat.card_unique, Nat.card_fin, add_assoc]
  · obtain ⟨c, hHE, hconj⟩ := exists_inl_conj_eq_affineSemidirectSubgroup H
    let g := ConjAct.toConjAct
      (SemidirectProduct.inl (Multiplicative.ofAdd c) : TauCeti.AffineGroup F)
    have horb : MulAction.orbit (ConjAct (TauCeti.AffineGroup F))
        (affineSemidirectSubgroup (affineTranslationPart H)
          (H.map SemidirectProduct.rightHom) hHE) =
        MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) H := by
      rw [← hconj, MulAction.orbit_smul]
    have hinf' := hconj ▸ infIrred_conjAct_smul g hH
    have hle_top : Nat.card ↥(affineTranslationPart H) ≤ Nat.card F :=
      AddSubgroup.card_top (G := F) ▸ AddSubgroup.card_le_of_le le_top
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := ↥(affineTranslationPart H))))
      with h1 | hgt1
    · have hVbot : affineTranslationPart H = ⊥ := AddSubgroup.card_eq_one.mp h1.symm
      have hDtop : H.map SemidirectProduct.rightHom = ⊤ :=
        (eq_affineUnitStab_of_infIrred (hVbot ▸ bot_lt_top) hinf').trans
          (by rw [hVbot, affineUnitStab_bot])
      exact ⟨Sum.inl (), horb ▸ congrArg _ (affineSemidirectSubgroup_inj.mpr ⟨hVbot.symm,
        hDtop.symm⟩)⟩
    · rcases lt_or_eq_of_le hle_top with hltF | heqF
      · obtain ⟨i, u, huV, hED⟩ := hsurjV _ _ hHE hgt1 hltF hinf'
        refine ⟨Sum.inr (Sum.inl i), ?_⟩; rw [← horb]
        have hsmul : ConjAct.toConjAct (SemidirectProduct.inr u : TauCeti.AffineGroup F) •
            rep (Sum.inr (Sum.inl i)) = affineSemidirectSubgroup (affineTranslationPart H)
              (H.map SemidirectProduct.rightHom) hHE := by
          dsimp only [rep]; rw [conjAct_inr_smul_affineSemidirectSubgroup]
          exact affineSemidirectSubgroup_inj.mpr ⟨huV, hED.symm⟩
        rw [← hsmul, MulAction.orbit_smul]
      · have heqS : affineSemidirectSubgroup (affineTranslationPart H)
            (H.map SemidirectProduct.rightHom) hHE =
            affineSemidirectSubgroup ⊤ (H.map SemidirectProduct.rightHom)
              (le_affineUnitStab_top _) :=
          affineSemidirectSubgroup_inj.mpr ⟨addSubgroup_eq_top_of_card_ge heqF.symm.le, rfl⟩
        exact ⟨Sum.inr (Sum.inr ⟨H.map SemidirectProduct.rightHom,
            (infIrred_affineSemidirectSubgroup_top_iff _ _).mp (heqS ▸ hinf')⟩),
          horb ▸ congrArg _ heqS.symm⟩
  · have hce := card_affineTranslationPart_eq_of_orbit_eq heq
    have hgt1 : 1 < Nat.card F := Finite.one_lt_card
    rcases x₁ with ⟨⟨⟩⟩ | (i₁ | E₁) <;> rcases x₂ with ⟨⟨⟩⟩ | (i₂ | E₂) <;>
      dsimp only [rep] at heq hce <;> simp only [affineTranslationPart_affineSemidirectSubgroup,
        AddSubgroup.card_bot, AddSubgroup.card_top] at hce
    exacts [rfl, absurd hce (hbounds i₂).1.ne, absurd hce hgt1.ne,
      absurd hce (hbounds i₁).1.ne', congrArg (Sum.inr ∘ Sum.inl) (hinjV hce),
      absurd hce (hbounds i₁).2.ne, absurd hce hgt1.ne', absurd hce (hbounds i₂).2.ne',
      congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext
        (mem_orbit_affineSemidirectSubgroup_iff.mp (heq ▸ MulAction.mem_orbit_self _)).1)]

private lemma affineUnitStab_eq_bot_of_hyperplane {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hk : 1 ≤ k) (hF : Nat.card F = 2 ^ k) {W : AddSubgroup F} (hW : Nat.card W = 2 ^ (k - 1)) :
    affineUnitStab W = ⊥ := by
  have hm : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
  have htwo : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hgcd := Nat.dvd_sub (Nat.gcd_dvd_left (2 ^ k - 1) (2 ^ (k - 1) - 1))
    ((Nat.gcd_dvd_right (2 ^ k - 1) (2 ^ (k - 1) - 1)).mul_left 2)
  rw [show (2 ^ k - 1) - 2 * (2 ^ (k - 1) - 1) = 1 by omega, Nat.dvd_one] at hgcd
  have hdvd := card_affineUnitStab_dvd_gcd W; rw [hF, hW, hgcd] at hdvd
  exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp hdvd)

private lemma infIrred_hyperplane_semidirect {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hk : 1 ≤ k) (hF : Nat.card F = 2 ^ k) {W : AddSubgroup F} (hW : Nat.card W = 2 ^ (k - 1)) :
    InfIrred (affineSemidirectSubgroup W ⊥ bot_le) := by
  have htwo : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hpos : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
  refine infIrred_semidirect_of_forall_gt_eq_top
    (addSubgroup_lt_top_of_card_lt (by rw [hW, hF, ← htwo]; omega))
    (affineUnitStab_eq_bot_of_hyperplane hk hF hW) fun M hWM _ ↦ ?_
  obtain ⟨c, hc⟩ := AddSubgroup.card_dvd_of_le hWM.le
  have hlt_c : 2 ^ (k - 1) < Nat.card M := hW ▸ AddSubgroup.card_lt_of_lt hWM
  have hd2 : Nat.card M ∣ 2 * 2 ^ (k - 1) := by
    rw [htwo, ← hF, ← AddSubgroup.card_top (G := F)]; exact AddSubgroup.card_dvd_of_le le_top
  rw [hW] at hc
  rcases (Nat.dvd_prime Nat.prime_two).mp
    ((Nat.mul_dvd_mul_iff_left hpos).mp (mul_comm 2 (2 ^ (k - 1)) ▸ hc ▸ hd2)) with rfl | rfl
  exacts [by omega, addSubgroup_eq_top_of_card_ge (by rw [hF, ← htwo, hc]; omega)]

section CharTwoSubspaces

variable {F : Type*} [Field F] [CharP F 2]

private def extendCharTwo (V : AddSubgroup F) (x : F) : AddSubgroup F where
  carrier := {y : F | y ∈ V ∨ y + x ∈ V}
  zero_mem' := Or.inl V.zero_mem
  add_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    exacts [Or.inl (V.add_mem ha hb), Or.inr (add_assoc a b x ▸ V.add_mem ha hb),
      Or.inr (add_right_comm a x b ▸ V.add_mem ha hb),
      Or.inl (by simpa [show a + x + (b + x) = a + b + (x + x) by ring, CharTwo.add_self_eq_zero]
        using V.add_mem ha hb)]
  neg_mem' {a} ha := by rwa [CharTwo.neg_eq]

private lemma le_extendCharTwo (V : AddSubgroup F) (x : F) : V ≤ extendCharTwo V x :=
  fun _ hy ↦ Or.inl hy
private lemma mem_extendCharTwo_self (V : AddSubgroup F) (x : F) : x ∈ extendCharTwo V x :=
  Or.inr (by rw [CharTwo.add_self_eq_zero]; exact V.zero_mem)
private lemma lt_extendCharTwo_of_notMem {V : AddSubgroup F} {x : F} (hx : x ∉ V) :
    V < extendCharTwo V x :=
  lt_of_le_of_ne (le_extendCharTwo V x) fun heq ↦ hx (heq ▸ mem_extendCharTwo_self V x)

private lemma extendCharTwo_le_iff {V W : AddSubgroup F} {x : F} :
    extendCharTwo V x ≤ W ↔ V ≤ W ∧ x ∈ W :=
  ⟨fun h ↦ ⟨(le_extendCharTwo V x).trans h, h (mem_extendCharTwo_self V x)⟩,
    fun ⟨hVW, hxW⟩ y hy ↦ hy.elim (fun hyV ↦ hVW hyV) fun hyxV ↦
      CharTwo.add_cancel_right y x ▸ W.add_mem (hVW hyxV) hxW⟩

private lemma card_extendCharTwo [Finite F] {V : AddSubgroup F} {x : F} (hx : x ∉ V) :
    Nat.card ↥(extendCharTwo V x) = 2 * Nat.card V := by
  let f : V ⊕ V → ↥(extendCharTwo V x)
    | Sum.inl v => ⟨v.1, Or.inl v.2⟩
    | Sum.inr v => ⟨v.1 + x, Or.inr (by rw [CharTwo.add_cancel_right]; exact v.2)⟩
  have hbij : Function.Bijective f := ⟨fun s₁ s₂ h ↦ by
      rcases s₁ with v₁ | v₁ <;> rcases s₂ with v₂ | v₂ <;> dsimp only [f] at h
      · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
      · exact (hx ((by rw [Subtype.mk.inj h, add_right_comm, CharTwo.add_self_eq_zero, zero_add] :
          x = v₁.1 + v₂.1) ▸ V.add_mem v₁.2 v₂.2)).elim
      · exact (hx ((by rw [← Subtype.mk.inj h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] :
          x = v₁.1 + v₂.1) ▸ V.add_mem v₁.2 v₂.2)).elim
      · exact congrArg Sum.inr (Subtype.ext (add_right_cancel (Subtype.mk.inj h))),
    fun ⟨y, hy⟩ ↦ hy.elim (fun hyV ↦ ⟨Sum.inl ⟨y, hyV⟩, rfl⟩)
      (fun hyxV ↦ ⟨Sum.inr ⟨y + x, hyxV⟩, Subtype.ext (CharTwo.add_cancel_right y x)⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum, two_mul]

private def charTwoLine : AddSubgroup F := extendCharTwo ⊥ 1
private lemma charTwoLine_le_iff {W : AddSubgroup F} : charTwoLine ≤ W ↔ (1 : F) ∈ W := by
  rw [charTwoLine, extendCharTwo_le_iff]; exact and_iff_right bot_le
private lemma card_charTwoLine [Finite F] : Nat.card ↥(charTwoLine (F := F)) = 2 := by
  rw [charTwoLine, card_extendCharTwo (by simp : (1 : F) ∉ (⊥ : AddSubgroup F)),
    AddSubgroup.card_bot, mul_one]

private lemma card_hom_zmod2_extend_le [Finite F] (V : AddSubgroup F) (x : F) :
    Nat.card (↥(extendCharTwo V x) →+ ZMod 2) ≤ Nat.card (↥V →+ ZMod 2) * 2 := by
  have : Finite (↥V →+ ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let res : (↥(extendCharTwo V x) →+ ZMod 2) → (↥V →+ ZMod 2) × ZMod 2 :=
    fun φ ↦ (φ.comp (AddSubgroup.inclusion (le_extendCharTwo V x)),
      φ ⟨x, mem_extendCharTwo_self V x⟩)
  refine (Nat.card_le_card_of_injective res fun φ₁ φ₂ h ↦ ?_).trans_eq
    (by rw [Nat.card_prod, Nat.card_zmod])
  ext ⟨y, hy⟩; rcases hy with hyV | hyxV
  · exact DFunLike.congr_fun (congrArg Prod.fst h) ⟨y, hyV⟩
  · have hd : (⟨y, Or.inr hyxV⟩ : ↥(extendCharTwo V x)) =
        ⟨y + x, le_extendCharTwo V x hyxV⟩ + ⟨x, mem_extendCharTwo_self V x⟩ :=
      Subtype.ext (CharTwo.add_cancel_right y x).symm
    rw [hd, map_add, map_add]
    exact congrArg₂ (· + ·)
      (DFunLike.congr_fun (congrArg Prod.fst h) ⟨y + x, hyxV⟩) (congrArg Prod.snd h)

private lemma zpowers_inl_one_eq_semidirect :
    Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F))) =
      affineSemidirectSubgroup charTwoLine ⊥ bot_le := by
  let t₀ : TauCeti.AffineGroup F := SemidirectProduct.inl (Multiplicative.ofAdd (1 : F))
  refine le_antisymm (Subgroup.zpowers_le.mpr ⟨mem_extendCharTwo_self ⊥ 1, rfl⟩) ?_
  rintro g ⟨hgV, hgr⟩
  exact hgV.elim (fun h0 ↦ (SemidirectProduct.ext (Multiplicative.ext (AddSubgroup.mem_bot.mp h0))
      (Subgroup.mem_bot.mp hgr) : g = 1) ▸ Subgroup.one_mem _)
    (fun h1 ↦ (SemidirectProduct.ext
      (Multiplicative.ext (CharTwo.add_eq_zero.mp (AddSubgroup.mem_bot.mp h1)))
      (Subgroup.mem_bot.mp hgr) : g = t₀) ▸ Subgroup.mem_zpowers t₀)

end CharTwoSubspaces

private lemma not_infIrred_affineSemidirectSubgroup_bot_of_two_mul_lt {F : Type*} [Field F]
    [CharP F 2] [Finite F] {V : AddSubgroup F} (hlt : 2 * Nat.card V < Nat.card F) :
    ¬ InfIrred (affineSemidirectSubgroup V ⊥ bot_le) := by
  obtain ⟨x, hx⟩ := exists_notMem_of_card_lt (by omega : Nat.card V < Nat.card F)
  obtain ⟨z, hz⟩ := exists_notMem_of_card_lt (card_extendCharTwo hx ▸ hlt)
  have hzV : z ∉ V := fun h ↦ hz (le_extendCharTwo V x h)
  have hinf : extendCharTwo V x ⊓ extendCharTwo V z = V := le_antisymm
    (fun y ⟨hy₁, hy₂⟩ ↦ hy₁.elim id fun hyx ↦ hy₂.elim id fun hyz ↦
      (hz (Or.inr (by simpa [show y + z + (y + x) = z + x + (y + y) by ring,
        CharTwo.add_self_eq_zero] using V.add_mem hyz hyx))).elim)
    (le_inf (le_extendCharTwo V x) (le_extendCharTwo V z))
  intro h_irred
  have hmeet : affineSemidirectSubgroup (extendCharTwo V x) ⊥ bot_le ⊓
      affineSemidirectSubgroup (extendCharTwo V z) ⊥ bot_le =
      affineSemidirectSubgroup V ⊥ bot_le :=
    (affineSemidirectSubgroup_inf _ _).trans (affineSemidirectSubgroup_inj.mpr ⟨hinf, inf_idem _⟩)
  rcases h_irred.2 hmeet with h1 | h2
  · exact (lt_extendCharTwo_of_notMem hx).ne' (affineSemidirectSubgroup_inj.mp h1).1
  · exact (lt_extendCharTwo_of_notMem hzV).ne' (affineSemidirectSubgroup_inj.mp h2).1

private lemma not_infIrred_of_card_stab_eq_one {F : Type*} [Field F] [CharP F 2] [Finite F]
    {U : AddSubgroup F} {E : Subgroup Fˣ} {hUE : E ≤ affineUnitStab U}
    (hlt : 2 * Nat.card U < Nat.card F) (h1 : Nat.card ↥(affineUnitStab U) = 1) :
    ¬ InfIrred (affineSemidirectSubgroup U E hUE) := fun hinf ↦
  not_infIrred_affineSemidirectSubgroup_bot_of_two_mul_lt hlt
    (affineSemidirectSubgroup_inj.mpr ⟨rfl, (eq_affineUnitStab_of_infIrred
      (addSubgroup_lt_top_of_card_lt (by omega)) hinf).trans (Subgroup.card_eq_one.mp h1)⟩ ▸ hinf)

private lemma exists_subspace_and_card_hom_le {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hF : Nat.card F = 2 ^ k) :
    ∀ j ≤ k, ∃ W : AddSubgroup F, Nat.card W = 2 ^ j ∧ Nat.card (↥W →+ ZMod 2) ≤ 2 ^ j
  | 0, _ => ⟨⊥, AddSubgroup.card_bot, by
      have : Unique (↥(⊥ : AddSubgroup F) →+ ZMod 2) :=
        ⟨⟨0⟩, fun φ ↦ by
          ext ⟨y, hy⟩
          rw [(Subtype.ext (AddSubgroup.mem_bot.mp hy) : (⟨y, hy⟩ : ↥(⊥ : AddSubgroup F)) = 0),
            map_zero]
          rfl⟩
      rw [Nat.card_unique, pow_zero]⟩
  | j + 1, hj => by
      have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two hF
      obtain ⟨W, hWcard, hWhom⟩ := exists_subspace_and_card_hom_le hF j (Nat.le_of_succ_le hj)
      obtain ⟨x, hx⟩ := exists_notMem_of_card_lt
        (by rw [hWcard, hF]; exact Nat.pow_lt_pow_right (by decide) hj)
      exact ⟨extendCharTwo W x, by rw [card_extendCharTwo hx, hWcard, pow_succ'],
        (card_hom_zmod2_extend_le W x).trans
          ((Nat.mul_le_mul_right 2 hWhom).trans_eq (pow_succ 2 j).symm)⟩

private lemma card_hyperplanes_le {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k)
    (hF : Nat.card F = 2 ^ k) :
    Nat.card {W : AddSubgroup F // Nat.card W = 2 ^ (k - 1)} ≤ 2 ^ k - 1 := by
  classical
  have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two hF
  have : Finite (F →+ ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨Wtop, hWtop_card, hWtop_hom⟩ := exists_subspace_and_card_hom_le hF k le_rfl
  have : Finite (↥Wtop →+ ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have htop_eq : Wtop = ⊤ := addSubgroup_eq_top_of_card_ge (hF.trans hWtop_card.symm).le
  have hF_hom : Nat.card (F →+ ZMod 2) ≤ 2 ^ k :=
    (Nat.card_le_card_of_injective (fun φ : F →+ ZMod 2 ↦ φ.comp Wtop.subtype)
      fun _ _ h ↦ by ext a; exact DFunLike.congr_fun h ⟨a, htop_eq ▸ trivial⟩).trans hWtop_hom
  have htwo : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let toHom : Option {W : AddSubgroup F // Nat.card W = 2 ^ (k - 1)} → (F →+ ZMod 2)
    | none => 0
    | some W =>
      have hcoset : ∀ {a b : F}, a ∉ W.1 → b ∉ W.1 → a + b ∈ W.1 := fun {a b} ha hb ↦ by
        have hle : Nat.card F ≤ Nat.card ↥(extendCharTwo W.1 a) := by
          rw [hF, card_extendCharTwo ha, W.2, htwo]
        exact add_comm b a ▸
          (addSubgroup_eq_top_of_card_ge hle ▸ trivial : b ∈ extendCharTwo W.1 a).resolve_left hb
      { toFun := fun a ↦ if a ∈ W.1 then 0 else 1
        map_zero' := by simp [W.1.zero_mem]
        map_add' := fun a b ↦ by
          by_cases ha : a ∈ W.1 <;> by_cases hb : b ∈ W.1
          · simp [ha, hb, W.1.add_mem ha hb]
          · simp [ha, hb, W.1.add_mem_cancel_left ha]
          · simp [ha, hb, W.1.add_mem_cancel_right hb]
          · simp only [ha, hb, hcoset ha hb, ↓reduceIte]; rfl }
  have hinj : Function.Injective toHom := fun o₁ o₂ h ↦ by
    have hne0 : ∀ W : {W : AddSubgroup F // Nat.card W = 2 ^ (k - 1)}, toHom (some W) ≠ 0 :=
      fun W h0 ↦ by
        have hp : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
        obtain ⟨x₀, hx₀⟩ := exists_notMem_of_card_lt
          (by rw [W.2, hF, ← htwo]; omega : Nat.card W.1 < Nat.card F)
        have hx := DFunLike.congr_fun h0 x₀; simp [toHom, hx₀] at hx
    rcases o₁ with _ | W₁ <;> rcases o₂ with _ | W₂
    · rfl
    · exact absurd h.symm (hne0 W₂)
    · exact absurd h (hne0 W₁)
    · refine congrArg some (Subtype.ext ?_); ext a
      have ha := DFunLike.congr_fun h a
      change (if a ∈ W₁.1 then (0 : ZMod 2) else 1) = (if a ∈ W₂.1 then 0 else 1) at ha
      by_cases h₁ : a ∈ W₁.1 <;> by_cases h₂ : a ∈ W₂.1 <;> simp [h₁, h₂] at ha ⊢
  cases nonempty_fintype {W : AddSubgroup F // Nat.card W = 2 ^ (k - 1)}
  have hle := (Nat.card_le_card_of_injective toHom hinj).trans hF_hom
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hle
  omega

private lemma mem_orbit_units_hyperplane {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k)
    (hF : Nat.card F = 2 ^ k) {W₀ W : AddSubgroup F}
    (hW₀ : Nat.card W₀ = 2 ^ (k - 1)) (hW : Nat.card W = 2 ^ (k - 1)) :
    W ∈ MulAction.orbit Fˣ W₀ := by
  have hcard_orb : Nat.card (MulAction.orbit Fˣ W₀) = 2 ^ k - 1 := by
    have horb := card_orbit_units_mul_card_affineUnitStab W₀
    rwa [affineUnitStab_eq_bot_of_hyperplane hk hF hW₀, Subgroup.card_bot, mul_one, hF] at horb
  let f : MulAction.orbit Fˣ W₀ → {U : AddSubgroup F // Nat.card U = 2 ^ (k - 1)} :=
    fun x ↦ ⟨x.1, by obtain ⟨u, hu⟩ := x.2; rw [← hu, card_units_smul_addSubgroup, hW₀]⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hle := card_hyperplanes_le hk hF
  cases nonempty_fintype (MulAction.orbit Fˣ W₀)
  cases nonempty_fintype {U : AddSubgroup F // Nat.card U = 2 ^ (k - 1)}
  rw [Nat.card_eq_fintype_card] at hcard_orb hle
  obtain ⟨⟨U, hU⟩, heq⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, le_antisymm (Fintype.card_le_of_injective f hf_inj) (hcard_orb ▸ hle)⟩).2 ⟨W, hW⟩
  exact (Subtype.mk.inj heq : U = W) ▸ hU

/-! ### 2. Frobenius Group $F_8$: Lossiness, $C_2$ Cover Anomaly, and Width `3` -/

private lemma existsUnique_covBy_and_minimal_of_least_gt {P : Type*} [PartialOrder P] {a b : P}
    (hab : a < b) (hleast : ∀ c : P, a < c → b ≤ c) :
    (∃! c : P, a ⋖ c) ∧ (∃! c : P, Minimal (fun d ↦ a < d) c) :=
  ⟨⟨b, ⟨hab, fun c hac hcb ↦ hcb.not_ge (hleast c hac)⟩,
      fun c hc ↦ (eq_of_le_of_not_lt (hleast c hc.lt) fun hbc ↦ hc.2 hab hbc).symm⟩,
    ⟨b, ⟨hab, fun c hac _ ↦ hleast c hac⟩,
      fun c hc ↦ le_antisymm (hc.2 hab (hleast c hc.1)) (hleast c hc.1)⟩⟩

/-- Over any finite field `F` of cardinality `8`, `TauCeti.AffineGroup F` is a lossy group. -/
theorem isLossy_affineGroup_of_card_eq_eight (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F = 8) : IsLossy (TauCeti.AffineGroup F) := by
  have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two (by omega : Nat.card F = 2 ^ 3)
  rw [isLossy_iff, isLossless_iff]; push Not
  have hcV₁ : Nat.card ↥(charTwoLine (F := F)) = 2 := card_charTwoLine
  obtain ⟨x, hx⟩ := exists_notMem_of_card_lt (by omega : Nat.card ↥(charTwoLine (F := F)) < _)
  let W : AddSubgroup F := extendCharTwo charTwoLine x
  have hcardW : Nat.card W = 2 ^ (3 - 1) := by rw [card_extendCharTwo hx, hcV₁]; rfl
  let u : Fˣ := Units.mk0 x (fun h0 ↦ hx (h0 ▸ charTwoLine.zero_mem))
  have hgKH : ConjAct.toConjAct (SemidirectProduct.inr u : TauCeti.AffineGroup F) •
      affineSemidirectSubgroup charTwoLine ⊥ bot_le ≤ affineSemidirectSubgroup W ⊥ bot_le := by
    rw [conjAct_smul_affineSemidirectSubgroup_bot, SemidirectProduct.right_inr,
      affineSemidirectSubgroup_le_iff, units_smul_le_iff, charTwoLine_le_iff,
      mem_units_smul_iff, inv_inv, mul_one]
    exact ⟨mem_extendCharTwo_self charTwoLine x, le_rfl⟩
  refine ⟨_, _, SemidirectProduct.inr u,
    affineSemidirectSubgroup_le_iff.mpr ⟨le_extendCharTwo charTwoLine x, le_rfl⟩, hgKH,
    fun h hh_norm hh_eq ↦ ?_⟩
  have hstab := affineUnitStab_eq_bot_of_hyperplane (k := 3) (by decide) (by omega) hcardW
  rw [normalizer_affineSemidirectSubgroup_bot, mem_affineSemidirectSubgroup_iff, hstab,
    Subgroup.mem_bot] at hh_norm
  rw [conjAct_smul_affineSemidirectSubgroup_bot, hh_norm.2, one_smul,
    conjAct_smul_affineSemidirectSubgroup_bot, affineSemidirectSubgroup_inj] at hh_eq
  exact hx (hh_eq.1.symm ▸ (mem_units_smul_iff u charTwoLine x).mpr
    (by change (u⁻¹ : Fˣ).1 * (u : F) ∈ _; rw [Units.inv_mul]; exact mem_extendCharTwo_self ⊥ 1))

/-- Over any finite field `F` of cardinality `8`, the translation subgroup `K` generated by
`1 : F` has order `2` and is not meet-irreducible in `Subgroup (TauCeti.AffineGroup F)`, yet
`mkConjClass K` has a unique cover and minimal strict upper bound in `ConjClass`. -/
theorem c2_not_isMeetIrreducible_and_unique_conjClass_cover_of_card_eq_eight (F : Type*) [Field F]
    [Finite F] (hF : Nat.card F = 8) :
    let K : Subgroup (TauCeti.AffineGroup F) :=
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)))
    Nat.card K = 2 ∧ ¬ IsMeetIrreducible K ∧
      (∃! c : ConjClass (TauCeti.AffineGroup F), mkConjClass K ⋖ c) ∧
      (∃! c : ConjClass (TauCeti.AffineGroup F), Minimal (fun d ↦ mkConjClass K < d) c) := by
  have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two (by omega : Nat.card F = 2 ^ 3)
  intro K
  have hK_eq : K = affineSemidirectSubgroup charTwoLine ⊥ bot_le := zpowers_inl_one_eq_semidirect
  have hcV₁ : Nat.card ↥(charTwoLine (F := F)) = 2 := card_charTwoLine
  have hcardK : Nat.card K = 2 := by
    rw [hK_eq, card_affineSemidirectSubgroup, hcV₁, Subgroup.card_bot, mul_one]
  obtain ⟨x, hx⟩ := exists_notMem_of_card_lt (by omega : Nat.card ↥(charTwoLine (F := F)) < _)
  let W₀ : AddSubgroup F := extendCharTwo charTwoLine x
  have hcardW₀ : Nat.card W₀ = 2 ^ (3 - 1) := by rw [card_extendCharTwo hx, hcV₁]; rfl
  let H₄ := affineSemidirectSubgroup W₀ ⊥ bot_le
  have hcardH₄ : Nat.card H₄ = 4 := by
    rw [card_affineSemidirectSubgroup, hcardW₀, Subgroup.card_bot, mul_one]; rfl
  have hKH₄_le : K ≤ H₄ := hK_eq ▸
    affineSemidirectSubgroup_le_iff.mpr ⟨le_extendCharTwo charTwoLine x, le_rfl⟩
  have hcK_lt : mkConjClass K < mkConjClass H₄ :=
    lt_of_le_of_ne (ConjClass.mkConjClass_le_iff.mpr ⟨1, by simpa using hKH₄_le⟩) fun heq ↦ by
      have := ConjClass.card_eq_of_mkConjClass_eq heq; omega
  refine ⟨hcardK, by rw [isMeetIrreducible_iff_infIrred, hK_eq]; exact
      not_infIrred_affineSemidirectSubgroup_bot_of_two_mul_lt (by omega),
    existsUnique_covBy_and_minimal_of_least_gt hcK_lt fun c hc ↦ ?_⟩
  obtain ⟨M, rfl⟩ := ConjClass.exists_rep c
  obtain ⟨g, hgKM⟩ := ConjClass.mkConjClass_le_iff.mp hc.le
  have hcard_lt : 2 < Nat.card M := by
    have hle := Subgroup.card_le_of_le hgKM; rw [card_subgrp_smul, hcardK] at hle
    exact lt_of_le_of_ne hle fun heq ↦ hc.ne <| by
      rw [← Subgroup.eq_of_le_of_card_ge hgKM (by rw [card_subgrp_smul, hcardK, ← heq]),
        ConjClass.mkConjClass_toConjAct_smul]
  have h2_dvd : 2 ∣ Nat.card M := by
    have hd := Subgroup.card_dvd_of_le hgKM; rwa [card_subgrp_smul, hcardK] at hd
  obtain ⟨a, hVD, hconj⟩ := exists_inl_conj_eq_affineSemidirectSubgroup M
  let t : TauCeti.AffineGroup F := SemidirectProduct.inl (Multiplicative.ofAdd a)
  have hM_card : Nat.card M =
      Nat.card ↥(affineTranslationPart M) * Nat.card ↥(M.map SemidirectProduct.rightHom) := by
    have hc' := congrArg (fun H : Subgroup (TauCeti.AffineGroup F) ↦ Nat.card H) hconj
    rwa [card_subgrp_smul, card_affineSemidirectSubgroup] at hc'
  have hDM_7 : Nat.card ↥(M.map SemidirectProduct.rightHom) ∣ 7 := by
    have hd := Subgroup.card_dvd_of_le (le_top : M.map SemidirectProduct.rightHom ≤ ⊤)
    rwa [Subgroup.card_top, Nat.card_units, hF] at hd
  obtain ⟨j, hj, hVM_eq⟩ := card_addSubgroup_eq_pow Nat.prime_two (by omega : Nat.card F = 2 ^ 3)
    (affineTranslationPart M)
  interval_cases j
  · rw [hM_card, hVM_eq, pow_zero, one_mul] at h2_dvd
    have := h2_dvd.trans hDM_7; omega
  · have hstab := card_affineUnitStab_dvd_gcd (affineTranslationPart M); rw [hF, hVM_eq] at hstab
    have hDM_1 := Nat.dvd_one.mp ((Subgroup.card_dvd_of_le hVD).trans hstab)
    rw [hM_card, hVM_eq, hDM_1] at hcard_lt; omega
  · obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
      (mem_orbit_units_hyperplane (k := 3) (by decide) (by omega) hcardW₀ hVM_eq)
    rw [← ConjClass.mkConjClass_toConjAct_smul t M, hconj]
    refine ConjClass.mkConjClass_le_iff.mpr ⟨SemidirectProduct.inr u, ?_⟩
    rw [conjAct_smul_affineSemidirectSubgroup_bot, SemidirectProduct.right_inr,
      affineSemidirectSubgroup_le_iff]
    exact ⟨le_of_eq hu, bot_le⟩
  · have hVM_top : affineTranslationPart M = ⊤ := addSubgroup_eq_top_of_card_ge (by omega)
    rw [← ConjClass.mkConjClass_toConjAct_smul t M, hconj]
    exact ConjClass.mkConjClass_le_iff.mpr
      ⟨1, by simpa using affineSemidirectSubgroup_le_iff.mpr ⟨hVM_top ▸ le_top, bot_le⟩⟩

/-- Over any finite field `F` of cardinality `8`, `transferWidth (TauCeti.AffineGroup F) = 3`. -/
theorem transferWidth_affineGroup_of_card_eq_eight (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F = 8) : transferWidth (TauCeti.AffineGroup F) = 3 := by
  have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two (by omega : Nat.card F = 2 ^ 3)
  obtain ⟨W₀, hW₀, _⟩ := exists_subspace_and_card_hom_le (by omega : Nat.card F = 2 ^ 3) 2
    (by decide)
  rw [transferWidth_affineGroup_eq_add_of_proper_reps (fun _ : Fin 1 ↦ W₀) (fun _ ↦ ⊥)
    (fun _ ↦ bot_le) (fun _ ↦ ⟨by omega, by omega⟩) (fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂)
    (fun _ ↦ infIrred_hyperplane_semidirect (k := 3) (by decide) (by omega) hW₀)
    (fun U E _ hgt1 hltF hinf ↦ ?_),
    hF, show (8 - 1 : ℕ) = 7 ^ 1 by rfl, sum_factorization_prime_pow (by decide)]
  obtain ⟨j, hj, hUj⟩ := card_addSubgroup_eq_pow Nat.prime_two (by omega : Nat.card F = 2 ^ 3) U
  interval_cases j
  · omega
  · have hd := card_affineUnitStab_dvd_gcd U; rw [hF, hUj] at hd
    exact (not_infIrred_of_card_stab_eq_one (by omega) (Nat.dvd_one.mp hd) hinf).elim
  · obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
      (mem_orbit_units_hyperplane (k := 3) (by decide) (by omega) hW₀ hUj)
    exact ⟨0, u, hu, (eq_affineUnitStab_of_infIrred (addSubgroup_lt_top_of_card_lt hltF)
      hinf).trans (affineUnitStab_eq_bot_of_hyperplane (k := 3) (by decide) (by omega) hUj)⟩
  · omega

/-- The order of $F_8 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 3)$ is $2^3 \cdot 7$. -/
theorem card_f8 : Nat.card (TauCeti.AffineGroup (GaloisField 2 3)) = 2 ^ 3 * 7 := by
  rw [TauCeti.card_affineGroup, GaloisField.card 2 3 (by decide)]; rfl

/-- The Frobenius group $F_8 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 3)$ is lossy. -/
theorem isLossy_f8 : IsLossy (TauCeti.AffineGroup (GaloisField 2 3)) :=
  isLossy_affineGroup_of_card_eq_eight _ (GaloisField.card 2 3 (by decide))

/-- In $F_8 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 3)$, the translation subgroup `K`
generated by `1` has order `2` and is not meet-irreducible, yet `mkConjClass K` has a unique
cover and a unique minimal strict upper bound in `ConjClass`. -/
theorem f8_c2_not_isMeetIrreducible_and_unique_conjClass_cover :
    let K : Subgroup (TauCeti.AffineGroup (GaloisField 2 3)) :=
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField 2 3)))
    Nat.card K = 2 ∧ ¬ IsMeetIrreducible K ∧
      (∃! c : ConjClass (TauCeti.AffineGroup (GaloisField 2 3)), mkConjClass K ⋖ c) ∧
      (∃! c : ConjClass (TauCeti.AffineGroup (GaloisField 2 3)),
        Minimal (fun d ↦ mkConjClass K < d) c) :=
  c2_not_isMeetIrreducible_and_unique_conjClass_cover_of_card_eq_eight _
    (GaloisField.card 2 3 (by decide))

/-- The transfer width of $F_8 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 3)$ is `3`. -/
theorem transferWidth_f8 : transferWidth (TauCeti.AffineGroup (GaloisField 2 3)) = 3 :=
  transferWidth_affineGroup_of_card_eq_eight _ (GaloisField.card 2 3 (by decide))

/-! ### 3. Frobenius Group $F_9$: Subgroup Orbits and Width `5` -/

/-- Over any finite field `F` of cardinality `9`, `transferWidth (TauCeti.AffineGroup F) = 5`. -/
theorem transferWidth_affineGroup_of_card_eq_nine (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F = 9) : transferWidth (TauCeti.AffineGroup F) = 5 := by
  have : CharP F 3 := charP_of_card_eq_prime_pow F Nat.prime_three (by omega : Nat.card F = 3 ^ 2)
  let ι₃ : ZMod 3 →+* F := ZMod.castHom dvd_rfl F
  let L₀ : AddSubgroup F := ι₃.toAddMonoidHom.range
  have hcL : Nat.card L₀ = 3 :=
    (Nat.card_congr (Equiv.ofInjective ι₃ ι₃.injective)).symm.trans (Nat.card_zmod 3)
  let C₂ : Subgroup Fˣ := Subgroup.zpowers (-1 : Fˣ)
  have hm1_ne : (-1 : F) ≠ 1 := fun h ↦
    absurd (ι₃.injective (by simpa using h : ι₃ (-1) = ι₃ 1)) (by decide)
  have hstab_L₀ : affineUnitStab L₀ = C₂ := by
    have hcardC₂ : Nat.card C₂ = 2 := (Nat.card_zpowers (-1 : Fˣ)).trans
      (orderOf_eq_prime neg_one_sq fun h ↦ hm1_ne (congrArg Units.val h))
    have hle : C₂ ≤ affineUnitStab L₀ := Subgroup.zpowers_le.mpr fun v ↦ by
      rw [Units.val_neg, Units.val_one, neg_one_mul, AddSubgroup.neg_mem_iff]
    have hdvd : Nat.card ↥(affineUnitStab L₀) ∣ 2 := by
      simpa [hcL] using card_affineUnitStab_dvd_pred_card L₀
    exact (Subgroup.eq_of_le_of_card_ge hle
      ((Nat.le_of_dvd (by decide) hdvd).trans_eq hcardC₂.symm)).symm
  have hinf_L₀ : InfIrred (affineSemidirectSubgroup L₀ C₂ (le_of_eq hstab_L₀.symm)) :=
    infIrred_semidirect_of_forall_gt_eq_top (addSubgroup_lt_top_of_card_lt (by omega)) hstab_L₀
      fun W hLW _ ↦ by
        have hlt_W : 3 < Nat.card W := hcL ▸ AddSubgroup.card_lt_of_lt hLW
        obtain ⟨j, hj, hWj⟩ := card_addSubgroup_eq_pow Nat.prime_three
          (by omega : Nat.card F = 3 ^ 2) W
        interval_cases j <;> try omega
        exact addSubgroup_eq_top_of_card_ge (by omega)
  rw [transferWidth_affineGroup_eq_add_of_proper_reps (fun _ : Fin 1 ↦ L₀) (fun _ ↦ C₂)
    (fun _ ↦ le_of_eq hstab_L₀.symm) (fun _ ↦ ⟨by omega, by omega⟩)
    (fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂) (fun _ ↦ hinf_L₀)
    (fun U E _ hgt1 hltF hinf ↦ ?_),
    hF, show (9 - 1 : ℕ) = 2 ^ 3 by rfl, sum_factorization_prime_pow (by decide)]
  obtain ⟨j, hj, hUj⟩ := card_addSubgroup_eq_pow Nat.prime_three (by omega : Nat.card F = 3 ^ 2) U
  interval_cases j
  · omega
  · obtain ⟨v, hvU, hv0⟩ := exists_ne_zero_mem_of_one_lt_card (by omega : 1 < Nat.card U)
    let u : Fˣ := Units.mk0 v hv0
    have huU : u • L₀ = U := AddSubgroup.eq_of_le_of_card_ge (fun x hx ↦ by
      obtain ⟨c, hc⟩ := (mem_units_smul_iff u L₀ x).mp hx
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
      have hx_eq : x = n • v := by
        calc x = (u : F) * (((u⁻¹ : Fˣ) : F) * x) := by rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = v * ι₃ (n : ZMod 3) := by rw [← hc]; rfl
          _ = n • v := by rw [map_intCast, mul_comm, zsmul_eq_mul]
      exact hx_eq ▸ U.zsmul_mem hvU n)
      (by rw [card_units_smul_addSubgroup, hcL, hUj]; omega)
    exact ⟨0, u, huU, (eq_affineUnitStab_of_infIrred (addSubgroup_lt_top_of_card_lt hltF)
      hinf).trans ((huU ▸ affineUnitStab_smul u L₀).trans hstab_L₀)⟩
  · omega

/-- The order of $F_9 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 3\ 2)$ is $2^3 \cdot 3^2$. -/
theorem card_f9 : Nat.card (TauCeti.AffineGroup (GaloisField 3 2)) = 2 ^ 3 * 3 ^ 2 := by
  rw [TauCeti.card_affineGroup, GaloisField.card 3 2 (by decide)]; rfl

/-- The transfer width of $F_9 = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 3\ 2)$ is `5`. -/
theorem transferWidth_f9 : transferWidth (TauCeti.AffineGroup (GaloisField 3 2)) = 5 :=
  transferWidth_affineGroup_of_card_eq_nine _ (GaloisField.card 3 2 (by decide))

/-! ### 4. Frobenius Group $F_{16}$: Width `5` and Exponent-Sum Discrepancy -/

private lemma sum_factorization_prime_pow_mul' {p₁ k₁ p₂ k₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ∑ q ∈ (p₁ ^ k₁ * p₂ ^ k₂).primeFactors, (p₁ ^ k₁ * p₂ ^ k₂).factorization q = k₁ + k₂ := by
  rw [sum_factorization_mul_of_coprime (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero)
    ((hp₁.coprime_iff_not_dvd.mpr fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)).pow
      _ _), sum_factorization_prime_pow hp₁, sum_factorization_prime_pow hp₂]

/-- Over any finite field `F` of cardinality `16`, `transferWidth (TauCeti.AffineGroup F) = 5`. -/
theorem transferWidth_affineGroup_of_card_eq_sixteen (F : Type*) [Field F] [Finite F]
    (hF : Nat.card F = 16) : transferWidth (TauCeti.AffineGroup F) = 5 := by
  have : CharP F 2 := charP_of_card_eq_prime_pow F Nat.prime_two (by omega : Nat.card F = 2 ^ 4)
  obtain ⟨W₈, hW₈, _⟩ := exists_subspace_and_card_hom_le (by omega : Nat.card F = 2 ^ 4) 3
    (by decide)
  obtain ⟨u₀, hu₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
  have hcardU : Nat.card Fˣ = 15 := by rw [Nat.card_units, hF]
  let ω : Fˣ := u₀ ^ 5
  have hord_ω : orderOf ω = 3 := by
    rw [orderOf_pow, (orderOf_eq_card_of_zpowers_eq_top hu₀).trans hcardU]; decide
  let C₃ : Subgroup Fˣ := Subgroup.zpowers ω
  have hcardC₃ : Nat.card C₃ = 3 := (Nat.card_zpowers ω).trans hord_ω
  have hC₃_uniq : ∀ D : Subgroup Fˣ, Nat.card D = 3 → D = C₃ := fun D hD ↦ by
    apply IsCyclic.subgroup_eq_iff_index_eq.mpr
    have h₁ := D.card_mul_index; have h₂ := C₃.card_mul_index
    rw [hD, hcardU] at h₁; rw [hcardC₃, hcardU] at h₂; omega
  have hω_ne1 : (ω : F) ≠ 1 := fun h1 ↦ by
    have : ω = 1 := Units.ext h1; rw [this, orderOf_one] at hord_ω; omega
  have hω_sq : (ω : F) ^ 2 = 1 + (ω : F) := by
    have hfac : ((ω : F) - 1) * (1 + (ω : F) + (ω : F) ^ 2) = 0 :=
      (by ring : ((ω : F) - 1) * (1 + (ω : F) + (ω : F) ^ 2) = (ω : F) ^ 3 - 1).trans
        (by rw [← Units.val_pow_eq_pow_val, ← hord_ω, pow_orderOf_eq_one, Units.val_one,
              sub_self])
    exact (CharTwo.add_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1))).symm
  have hω_not_V₁ : (ω : F) ∉ charTwoLine := fun h ↦
    h.elim (fun h0 ↦ ω.ne_zero (AddSubgroup.mem_bot.mp h0))
      (fun h1 ↦ hω_ne1 (CharTwo.add_eq_zero.mp (AddSubgroup.mem_bot.mp h1)))
  let V₀ : AddSubgroup F := extendCharTwo charTwoLine (ω : F)
  have hcardV₀ : Nat.card V₀ = 4 := by rw [card_extendCharTwo hω_not_V₁, card_charTwoLine]
  have hstab_V₀ : affineUnitStab V₀ = C₃ := by
    have hω_le : ω • V₀ ≤ V₀ := by
      rw [units_smul_le_iff, extendCharTwo_le_iff, charTwoLine_le_iff, mem_units_smul_iff,
        mem_units_smul_iff, inv_inv, mul_one, ← sq, hω_sq]
      exact ⟨mem_extendCharTwo_self _ _,
        V₀.add_mem (le_extendCharTwo _ _ (mem_extendCharTwo_self ⊥ 1))
          (mem_extendCharTwo_self _ _)⟩
    have hω_stab : ω ∈ affineUnitStab V₀ := stabilizer_units_addSubgroup V₀ ▸
      MulAction.mem_stabilizer_iff.mpr
        (AddSubgroup.eq_of_le_of_card_ge hω_le (card_units_smul_addSubgroup ω V₀).ge)
    have hdvd := card_affineUnitStab_dvd_gcd V₀
    rw [hF, hcardV₀, show Nat.gcd (16 - 1) (4 - 1) = 3 by decide] at hdvd
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hω_stab)
      ((Nat.le_of_dvd (by decide) hdvd).trans_eq hcardC₃.symm)).symm
  have hV₀_orb : ∀ V : AddSubgroup F, Nat.card V = 4 → C₃ ≤ affineUnitStab V →
      V ∈ MulAction.orbit Fˣ V₀ := fun V hV hCV ↦ by
    obtain ⟨v, hvV, hv0⟩ := exists_ne_zero_mem_of_one_lt_card (by omega : 1 < Nat.card V)
    let u : Fˣ := Units.mk0 v hv0
    have hu_le : u • V₀ ≤ V := by
      rw [units_smul_le_iff, extendCharTwo_le_iff, charTwoLine_le_iff, mem_units_smul_iff,
        mem_units_smul_iff, inv_inv, mul_one, mul_comm (u : F) (ω : F)]
      exact ⟨hvV, (hCV (Subgroup.mem_zpowers ω) v).mpr hvV⟩
    exact ⟨u, AddSubgroup.eq_of_le_of_card_ge hu_le
      (by rw [card_units_smul_addSubgroup, hcardV₀, hV])⟩
  have hinf_V₀ : InfIrred (affineSemidirectSubgroup V₀ C₃ (le_of_eq hstab_V₀.symm)) :=
    infIrred_semidirect_of_forall_gt_eq_top (addSubgroup_lt_top_of_card_lt (by omega)) hstab_V₀
      fun W hVW h3dvd ↦ by
        have hlt_W : 4 < Nat.card W := hcardV₀ ▸ AddSubgroup.card_lt_of_lt hVW
        rw [hcardC₃] at h3dvd
        obtain ⟨j, hj, hWj⟩ := card_addSubgroup_eq_pow Nat.prime_two
          (by omega : Nat.card F = 2 ^ 4) W
        interval_cases j <;> try (rw [hWj] at hlt_W h3dvd; omega)
        exact addSubgroup_eq_top_of_card_ge (by omega)
  let Vrep : Fin 2 → AddSubgroup F | 0 => V₀ | 1 => W₈
  let Drep : Fin 2 → Subgroup Fˣ | 0 => C₃ | 1 => ⊥
  have hVDrep : ∀ i, Drep i ≤ affineUnitStab (Vrep i) | 0 => le_of_eq hstab_V₀.symm | 1 => bot_le
  have hbounds : ∀ i, 1 < Nat.card ↥(Vrep i) ∧ Nat.card ↥(Vrep i) < Nat.card F
    | 0 => ⟨by dsimp [Vrep]; omega, by dsimp [Vrep]; omega⟩
    | 1 => ⟨by dsimp [Vrep]; omega, by dsimp [Vrep]; omega⟩
  have hinjV : Function.Injective (fun i ↦ Nat.card ↥(Vrep i)) := fun i₁ i₂ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [Vrep] at h <;> first | rfl | omega
  have hinfV : ∀ i, InfIrred (affineSemidirectSubgroup (Vrep i) (Drep i) (hVDrep i))
    | 0 => hinf_V₀ | 1 => infIrred_hyperplane_semidirect (k := 4) (by decide) (by omega) hW₈
  rw [transferWidth_affineGroup_eq_add_of_proper_reps Vrep Drep hVDrep hbounds hinjV hinfV
    (fun U E _ hgt1 hltF hinf ↦ ?_),
    hF, show (16 - 1 : ℕ) = 3 ^ 1 * 5 ^ 1 by rfl,
    sum_factorization_prime_pow_mul' (by decide) (by decide) (by decide)]
  obtain ⟨j, hj, hUj⟩ := card_addSubgroup_eq_pow Nat.prime_two (by omega : Nat.card F = 2 ^ 4) U
  interval_cases j
  · omega
  · have hd := card_affineUnitStab_dvd_pred_card U; rw [hUj] at hd
    exact (not_infIrred_of_card_stab_eq_one (by omega) (Nat.dvd_one.mp hd) hinf).elim
  · have hdvd3 := card_affineUnitStab_dvd_gcd U
    rw [hF, hUj, show Nat.gcd (16 - 1) (2 ^ 2 - 1) = 3 by decide] at hdvd3
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
    · exact (not_infIrred_of_card_stab_eq_one (by omega) h1 hinf).elim
    · have hstab_C₃ : affineUnitStab U = C₃ := hC₃_uniq _ h3
      obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (hV₀_orb U hUj (le_of_eq hstab_C₃.symm))
      exact ⟨0, u, hu, (eq_affineUnitStab_of_infIrred (addSubgroup_lt_top_of_card_lt hltF)
        hinf).trans hstab_C₃⟩
  · obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
      (mem_orbit_units_hyperplane (k := 4) (by decide) (by omega) hW₈ hUj)
    exact ⟨1, u, hu, (eq_affineUnitStab_of_infIrred (addSubgroup_lt_top_of_card_lt hltF)
      hinf).trans (affineUnitStab_eq_bot_of_hyperplane (k := 4) (by decide) (by omega) hUj)⟩
  · omega

/-- The order of $F_{16} = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 4)$ is
$2^4 \cdot 3 \cdot 5$. -/
theorem card_f16 : Nat.card (TauCeti.AffineGroup (GaloisField 2 4)) = 2 ^ 4 * 3 * 5 := by
  rw [TauCeti.card_affineGroup, GaloisField.card 2 4 (by decide)]; rfl

/-- The transfer width of $F_{16} = \mathrm{AffineGroup}(\mathrm{GaloisField}\ 2\ 4)$ is `5`. -/
theorem transferWidth_f16 : transferWidth (TauCeti.AffineGroup (GaloisField 2 4)) = 5 :=
  transferWidth_affineGroup_of_card_eq_sixteen _ (GaloisField.card 2 4 (by decide))

/-- The sum of the prime-factorization exponents of $|F_{16}| = 2^4 \cdot 3 \cdot 5 = 240$ is `6`,
so $w(F_{16}) = 5$ is one less than (rather than one more than) that exponent sum. -/
theorem f16_exponent_sum_discrepancy :
    (∑ q ∈ (Nat.card (TauCeti.AffineGroup (GaloisField 2 4))).primeFactors,
        (Nat.card (TauCeti.AffineGroup (GaloisField 2 4))).factorization q) = 6 ∧
      transferWidth (TauCeti.AffineGroup (GaloisField 2 4)) + 1 = 6 ∧
      transferWidth (TauCeti.AffineGroup (GaloisField 2 4)) ≠ 6 + 1 := by
  refine ⟨?_, by rw [transferWidth_f16], by rw [transferWidth_f16]; decide⟩
  rw [card_f16, show (2 ^ 4 * 3 * 5 : ℕ) = 2 ^ 4 * (3 ^ 1 * 5 ^ 1) by rfl,
    sum_factorization_mul_of_coprime (by decide) (by decide) (by decide),
    sum_factorization_prime_pow (by decide),
    sum_factorization_prime_pow_mul' (by decide) (by decide) (by decide)]

end Papers.arxiv_2511_13439
