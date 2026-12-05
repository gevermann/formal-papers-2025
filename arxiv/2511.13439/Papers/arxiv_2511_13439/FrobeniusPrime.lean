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

public import PaperLib.GroupTheory.SpecificGroups.Affine
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2511_13439.WidthTheory

import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_2511_13439.DihedralWidth

/-!
# Subgroup Structure and Transfer Width of Finite-Field Affine Frobenius Groups

Subgroup classification, conjugacy orbits, and meet-irreducible subgroup theory for
`TauCeti.AffineGroup F` over finite fields `F`, together with closed-form transfer width formulas
and evaluations for prime-order fields `ZMod p`, proved under standard Lean axioms.

## Main declarations

- `affineTranslationPart`, `affineUnitStab`, `mem_affineUnitStab_iff`,
  `mem_affineUnitStab_iff_forall_mem`, `stabilizer_units_addSubgroup`,
  `card_affineUnitStab_dvd_pred_card`, `card_affineUnitStab_dvd_gcd`,
  `card_orbit_units_mul_card_affineUnitStab`
- `affineSemidirectSubgroup`, `mem_affineSemidirectSubgroup_iff`, `card_affineSemidirectSubgroup`,
  `affineSemidirectSubgroup_le_iff`, `affineSemidirectSubgroup_inj`,
  `affineSemidirectSubgroup_inf`, `exists_inl_conj_eq_affineSemidirectSubgroup`,
  `conjAct_inr_smul_affineSemidirectSubgroup`, `conjAct_smul_affineSemidirectSubgroup_bot`,
  `normalizer_affineSemidirectSubgroup_bot`, `mem_orbit_affineSemidirectSubgroup_iff`
- `infIrred_affineLinearSubgroup`, `eq_affineUnitStab_of_infIrred`,
  `infIrred_affineSemidirectSubgroup_top_iff`, `infIrred_iff_isPrimePow_index`,
  `card_infIrred_of_isCyclic`, `card_infIrred_units`, `card_infIrred_orbits_translation_le`,
  `transferWidth_affineGroup_of_prime_card`, `transferWidth_affineGroup_zmod_prime`,
  `transferWidth_affineGroup_zmod_prime_eq_sum_factorization`, `card_f5`, `transferWidth_f5`,
  `card_f7`, `transferWidth_f7`, `card_f11`, `transferWidth_f11`, `card_f13`, `transferWidth_f13`,
  `card_f17`, `transferWidth_f17`, `card_f19`, `transferWidth_f19`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2), `\label{sec: Frobenius}` (lines 980–1002):
  `transferWidth_affineGroup_zmod_prime`,
  `transferWidth_affineGroup_zmod_prime_eq_sum_factorization`, `card_f5`, `transferWidth_f5`,
  `card_f7`, `transferWidth_f7`, `card_f11`, `transferWidth_f11`, `card_f13`, `transferWidth_f13`,
  `card_f17`, `transferWidth_f17`, `card_f19`, `transferWidth_f19`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-! ### 1. Unit Stabilizers and Semidirect Subgroups of `TauCeti.AffineGroup F` -/

/-- Additive subgroup of `R` consisting of translations belonging to `H`. -/
def affineTranslationPart {R : Type*} [Ring R] (H : Subgroup (TauCeti.AffineGroup R)) :
    AddSubgroup R where
  carrier :=
    {a : R | (SemidirectProduct.inl (Multiplicative.ofAdd a) : TauCeti.AffineGroup R) ∈ H}
  zero_mem' := by simp
  add_mem' ha hb := by simpa [ofAdd_add, map_mul] using H.mul_mem ha hb
  neg_mem' ha := by simpa [ofAdd_neg, map_inv] using H.inv_mem ha

theorem affineTranslationPart_def {R : Type*} [Ring R] (H : Subgroup (TauCeti.AffineGroup R)) :
    (affineTranslationPart H : Set R) =
      {a : R |
        (SemidirectProduct.inl (Multiplicative.ofAdd a) : TauCeti.AffineGroup R) ∈ H} := rfl

@[simp, grind =] theorem mem_affineTranslationPart_iff {R : Type*} [Ring R]
    {H : Subgroup (TauCeti.AffineGroup R)} {a : R} : a ∈ affineTranslationPart H ↔
      (SemidirectProduct.inl (Multiplicative.ofAdd a) : TauCeti.AffineGroup R) ∈ H := Iff.rfl

section AffineField

variable {F : Type*} [Field F]

private lemma mem_units_smul_addSubgroup_iff (w : Fˣ) (V : AddSubgroup F) (x : F) :
    x ∈ w • V ↔ ((w⁻¹ : Fˣ) : F) * x ∈ V := by
  rw [Units.smul_def, AddSubgroup.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_,
    fun hx ↦ ⟨((w⁻¹ : Fˣ) : F) * x, hx, by rw [smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]⟩⟩
  rw [← hyx, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]; exact hy

/-- Subgroup of units `u : Fˣ` stabilizing `V : AddSubgroup F` under left multiplication. -/
def affineUnitStab (V : AddSubgroup F) : Subgroup Fˣ where
  carrier := {u : Fˣ | ∀ v : F, (u : F) * v ∈ V ↔ v ∈ V}
  one_mem' v := by simp
  mul_mem' h₁ h₂ v := by rw [Units.val_mul, mul_assoc, h₁, h₂]
  inv_mem' {u} h v := by
    have hv := h (((u⁻¹ : Fˣ) : F) * v)
    rwa [← mul_assoc, Units.mul_inv, one_mul, Iff.comm] at hv

theorem affineUnitStab_def (V : AddSubgroup F) :
    (affineUnitStab V : Set Fˣ) = {u : Fˣ | ∀ v : F, (u : F) * v ∈ V ↔ v ∈ V} := rfl

@[simp, grind =] theorem mem_affineUnitStab_iff {V : AddSubgroup F} {u : Fˣ} :
    u ∈ affineUnitStab V ↔ ∀ v : F, (u : F) * v ∈ V ↔ v ∈ V := Iff.rfl

/-- Over a finite field, closure under `(u : F) * ·` characterizes `u ∈ affineUnitStab V`. -/
theorem mem_affineUnitStab_iff_forall_mem [Finite F] {V : AddSubgroup F} {u : Fˣ} :
    u ∈ affineUnitStab V ↔ ∀ v ∈ V, (u : F) * v ∈ V := by
  refine ⟨fun hu v hv ↦ (hu v).mpr hv, fun h v ↦ ⟨fun huv ↦ ?_, h v⟩⟩
  have hpow : ∀ n : ℕ, ∀ w ∈ V, ((u ^ n : Fˣ) : F) * w ∈ V :=
    Nat.rec (fun _ hw ↦ by simpa using hw) fun _ ih _ hw ↦ by
      rw [pow_succ', Units.val_mul, mul_assoc]; exact h _ (ih _ hw)
  have hback := hpow (orderOf u - 1) ((u : F) * v) huv
  rwa [← mul_assoc, ← Units.val_mul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos u),
    pow_orderOf_eq_one, Units.val_one, one_mul] at hback

@[simp] theorem affineUnitStab_bot : affineUnitStab (⊥ : AddSubgroup F) = ⊤ := by
  ext u; simp [u.ne_zero]
@[simp] theorem affineUnitStab_top : affineUnitStab (⊤ : AddSubgroup F) = ⊤ := by ext u; simp

/-- Every subgroup of `Fˣ` stabilizes `(⊤ : AddSubgroup F)`. -/
theorem le_affineUnitStab_top (D : Subgroup Fˣ) :
    D ≤ affineUnitStab (⊤ : AddSubgroup F) := fun _ _ _ ↦ Iff.rfl

@[simp] theorem affineUnitStab_smul (w : Fˣ) (V : AddSubgroup F) :
    affineUnitStab (w • V) = affineUnitStab V := by
  ext u; simp only [mem_affineUnitStab_iff, mem_units_smul_addSubgroup_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ by rw [mul_left_comm ((w⁻¹ : Fˣ) : F) (u : F) v, h]⟩
  have hv := h ((w : F) * v)
  rwa [mul_left_comm (u : F) (w : F) v, ← mul_assoc ((w⁻¹ : Fˣ) : F), Units.inv_mul, one_mul,
    ← mul_assoc ((w⁻¹ : Fˣ) : F), Units.inv_mul, one_mul] at hv

/-- Pointwise `Fˣ`-stabilizer of `V : AddSubgroup F` equals `affineUnitStab V`. -/
theorem stabilizer_units_addSubgroup (V : AddSubgroup F) :
    MulAction.stabilizer Fˣ V = affineUnitStab V := by
  ext u; rw [MulAction.mem_stabilizer_iff, SetLike.ext_iff]
  simp only [mem_units_smul_addSubgroup_iff]
  exact ⟨fun h ↦ inv_inv u ▸ (affineUnitStab V).inv_mem (mem_affineUnitStab_iff.mpr h),
    fun hu ↦ mem_affineUnitStab_iff.mp ((affineUnitStab V).inv_mem hu)⟩

/-- Meet compatibility for `affineUnitStab`. -/
theorem inf_le_affineUnitStab_inf {V₁ V₂ : AddSubgroup F} {D₁ D₂ : Subgroup Fˣ}
    (h₁ : D₁ ≤ affineUnitStab V₁) (h₂ : D₂ ≤ affineUnitStab V₂) :
    D₁ ⊓ D₂ ≤ affineUnitStab (V₁ ⊓ V₂) := fun _ ⟨hu₁, hu₂⟩ v ↦ and_congr (h₁ hu₁ v) (h₂ hu₂ v)

/-- Semidirect subgroup `V ⋊ D` in `TauCeti.AffineGroup F` for `D ≤ affineUnitStab V`. -/
def affineSemidirectSubgroup (V : AddSubgroup F) (D : Subgroup Fˣ)
    (hVD : D ≤ affineUnitStab V) : Subgroup (TauCeti.AffineGroup F) where
  carrier := {g | g.left.toAdd ∈ V ∧ g.right ∈ D}
  one_mem' := ⟨V.zero_mem, D.one_mem⟩
  mul_mem' {g h} hg hh := ⟨by
    rw [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd]
    exact V.add_mem hg.1 ((hVD hg.2 h.left.toAdd).mpr hh.1), D.mul_mem hg.2 hh.2⟩
  inv_mem' {g} hg := ⟨by
    rw [SemidirectProduct.inv_left, TauCeti.affineAction_apply_toAdd, toAdd_inv]
    exact (hVD (D.inv_mem hg.2) (-g.left.toAdd)).mpr (V.neg_mem hg.1), D.inv_mem hg.2⟩

theorem affineSemidirectSubgroup_def (V : AddSubgroup F) (D : Subgroup Fˣ)
    (hVD : D ≤ affineUnitStab V) :
    (affineSemidirectSubgroup V D hVD : Set (TauCeti.AffineGroup F)) =
      {g | g.left.toAdd ∈ V ∧ g.right ∈ D} := rfl

@[simp, grind =] theorem mem_affineSemidirectSubgroup_iff {V : AddSubgroup F} {D : Subgroup Fˣ}
    {hVD : D ≤ affineUnitStab V} {g : TauCeti.AffineGroup F} :
    g ∈ affineSemidirectSubgroup V D hVD ↔ g.left.toAdd ∈ V ∧ g.right ∈ D := Iff.rfl

@[simp] theorem affineSemidirectSubgroup_top_bot :
    affineSemidirectSubgroup (⊤ : AddSubgroup F) (⊥ : Subgroup Fˣ) bot_le =
      TauCeti.affineTranslationSubgroup F := by ext g; simp
@[simp] theorem affineSemidirectSubgroup_bot_top
    (h : (⊤ : Subgroup Fˣ) ≤ affineUnitStab (⊥ : AddSubgroup F)) :
    affineSemidirectSubgroup (⊥ : AddSubgroup F) (⊤ : Subgroup Fˣ) h =
      TauCeti.affineLinearSubgroup F := by ext g; simp
@[simp] theorem affineSemidirectSubgroup_top_top
    (h : (⊤ : Subgroup Fˣ) ≤ affineUnitStab (⊤ : AddSubgroup F)) :
    affineSemidirectSubgroup (⊤ : AddSubgroup F) (⊤ : Subgroup Fˣ) h = ⊤ := by ext g; simp

/-- Cardinality of `affineSemidirectSubgroup V D hVD` is `Nat.card V * Nat.card D`. -/
theorem card_affineSemidirectSubgroup (V : AddSubgroup F) (D : Subgroup Fˣ)
    (hVD : D ≤ affineUnitStab V) :
    Nat.card (affineSemidirectSubgroup V D hVD) = Nat.card V * Nat.card D :=
  (Nat.card_congr { toFun := fun g ↦ (⟨g.1.left.toAdd, g.2.1⟩, ⟨g.1.right, g.2.2⟩)
                    invFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
                    left_inv := fun _ ↦ Subtype.ext (SemidirectProduct.ext (by simp) rfl)
                    right_inv := fun _ ↦ Prod.ext (Subtype.ext (by simp)) rfl }).trans
    (Nat.card_prod V D)

/-- Inclusion of semidirect subgroups reduces componentwise to `V₁ ≤ V₂ ∧ D₁ ≤ D₂`. -/
theorem affineSemidirectSubgroup_le_iff {V₁ V₂ : AddSubgroup F} {D₁ D₂ : Subgroup Fˣ}
    {h₁ : D₁ ≤ affineUnitStab V₁} {h₂ : D₂ ≤ affineUnitStab V₂} :
    affineSemidirectSubgroup V₁ D₁ h₁ ≤ affineSemidirectSubgroup V₂ D₂ h₂ ↔ V₁ ≤ V₂ ∧ D₁ ≤ D₂ :=
  ⟨fun hle ↦ ⟨fun v hv ↦ (hle (x := (SemidirectProduct.inl (Multiplicative.ofAdd v) :
      TauCeti.AffineGroup F)) ⟨hv, D₁.one_mem⟩).1,
    fun u hu ↦ (hle (x := (SemidirectProduct.inr u : TauCeti.AffineGroup F))
      ⟨V₁.zero_mem, hu⟩).2⟩, fun ⟨hV, hD⟩ _ ⟨hgV, hgD⟩ ↦ ⟨hV hgV, hD hgD⟩⟩

/-- Equality of semidirect subgroups reduces componentwise to `V₁ = V₂ ∧ D₁ = D₂`. -/
theorem affineSemidirectSubgroup_inj {V₁ V₂ : AddSubgroup F} {D₁ D₂ : Subgroup Fˣ}
    {h₁ : D₁ ≤ affineUnitStab V₁} {h₂ : D₂ ≤ affineUnitStab V₂} :
    affineSemidirectSubgroup V₁ D₁ h₁ = affineSemidirectSubgroup V₂ D₂ h₂ ↔
      V₁ = V₂ ∧ D₁ = D₂ := by
  rw [le_antisymm_iff, affineSemidirectSubgroup_le_iff, affineSemidirectSubgroup_le_iff,
    le_antisymm_iff, le_antisymm_iff, and_and_and_comm]

/-- The meet of two semidirect subgroups is computed componentwise. -/
theorem affineSemidirectSubgroup_inf {V₁ V₂ : AddSubgroup F} {D₁ D₂ : Subgroup Fˣ}
    (h₁ : D₁ ≤ affineUnitStab V₁) (h₂ : D₂ ≤ affineUnitStab V₂) :
    affineSemidirectSubgroup V₁ D₁ h₁ ⊓ affineSemidirectSubgroup V₂ D₂ h₂ =
      affineSemidirectSubgroup (V₁ ⊓ V₂) (D₁ ⊓ D₂) (inf_le_affineUnitStab_inf h₁ h₂) := by
  ext g; simp [and_left_comm, and_assoc]

/-! ### 2. Translation Normal Form, Conjugacy Action, and Orbit Characterization -/

@[simp] theorem affineTranslationPart_affineSemidirectSubgroup (V : AddSubgroup F)
    (D : Subgroup Fˣ) (hVD : D ≤ affineUnitStab V) :
    affineTranslationPart (affineSemidirectSubgroup V D hVD) = V := by ext a; simp [D.one_mem]

@[simp] theorem map_rightHom_affineSemidirectSubgroup (V : AddSubgroup F) (D : Subgroup Fˣ)
    (hVD : D ≤ affineUnitStab V) :
    (affineSemidirectSubgroup V D hVD).map SemidirectProduct.rightHom = D := by
  ext u; simp only [Subgroup.mem_map, mem_affineSemidirectSubgroup_iff]
  exact ⟨fun ⟨g, ⟨_, hgD⟩, hgu⟩ ↦ hgu ▸ hgD,
    fun hu ↦ ⟨SemidirectProduct.inr u, ⟨V.zero_mem, hu⟩, rfl⟩⟩

private lemma conj_inl_eq (g : TauCeti.AffineGroup F) (a : F) :
    g * SemidirectProduct.inl (Multiplicative.ofAdd a) * g⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((g.right : F) * a)) :=
  SemidirectProduct.ext (Multiplicative.ext
    (by simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left])) (by simp)
private lemma conj_inr_eq (w : Fˣ) (g : TauCeti.AffineGroup F) :
    (SemidirectProduct.inr w : TauCeti.AffineGroup F) * g * (SemidirectProduct.inr w)⁻¹ =
      ⟨Multiplicative.ofAdd ((w : F) * g.left.toAdd), g.right⟩ :=
  SemidirectProduct.ext (Multiplicative.ext
    (by simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]))
    (by simp [mul_right_comm w g.right w⁻¹])
private lemma conj_inl_apply (c : F) (x : TauCeti.AffineGroup F) :
    (SemidirectProduct.inl (Multiplicative.ofAdd c) : TauCeti.AffineGroup F) * x *
        (SemidirectProduct.inl (Multiplicative.ofAdd c))⁻¹ =
      ⟨Multiplicative.ofAdd (c + x.left.toAdd - (x.right : F) * c), x.right⟩ :=
  SemidirectProduct.ext (Multiplicative.ext
    (by simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, sub_eq_add_neg])) (by simp)
private lemma inl_left_eq_mul_inr_inv (g : TauCeti.AffineGroup F) :
    (SemidirectProduct.inl (Multiplicative.ofAdd g.left.toAdd) : TauCeti.AffineGroup F) =
      g * (SemidirectProduct.inr g.right)⁻¹ :=
  SemidirectProduct.ext (Multiplicative.ext
    (by simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left])) (by simp)

@[simp] theorem affineTranslationPart_conjAct_smul (g : TauCeti.AffineGroup F)
    (H : Subgroup (TauCeti.AffineGroup F)) :
    affineTranslationPart (ConjAct.toConjAct g • H) = g.right • affineTranslationPart H := by
  ext a; simp only [mem_affineTranslationPart_iff, Subgroup.mem_smul_pointwise_iff_exists,
    ConjAct.toConjAct_smul, mem_units_smul_addSubgroup_iff]
  refine ⟨fun ⟨h, hh, hconj⟩ ↦ ?_, fun hh ↦
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd (((g.right⁻¹ : Fˣ) : F) * a)), hh, by
      rw [conj_inl_eq, ← mul_assoc, Units.mul_inv, one_mul]⟩⟩
  have ha : g⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd a) * g = h := by rw [← hconj]; group
  have hl := conj_inl_eq g⁻¹ a; rw [inv_inv, SemidirectProduct.inv_right, ha] at hl; exact hl ▸ hh

@[simp] theorem map_rightHom_conjAct_smul (g : TauCeti.AffineGroup F)
    (H : Subgroup (TauCeti.AffineGroup F)) :
    (ConjAct.toConjAct g • H).map SemidirectProduct.rightHom =
      H.map SemidirectProduct.rightHom := by
  have hr (h : TauCeti.AffineGroup F) : (ConjAct.toConjAct g • h).right = h.right := by
    simp [ConjAct.toConjAct_smul, mul_right_comm g.right h.right g.right⁻¹]
  ext u; simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hgu⟩ ↦ ⟨h, hh, (hr h).symm.trans hgu⟩,
    fun ⟨h, hh, hgu⟩ ↦ ⟨_, ⟨h, hh, rfl⟩, (hr h).trans hgu⟩⟩

/-- Every subgroup of `TauCeti.AffineGroup F` over a finite field is conjugate by a translation
`SemidirectProduct.inl (Multiplicative.ofAdd c)` to `affineSemidirectSubgroup V D hVD`. -/
theorem exists_inl_conj_eq_affineSemidirectSubgroup [Finite F]
    (H : Subgroup (TauCeti.AffineGroup F)) :
    ∃ (c : F) (hVD : H.map SemidirectProduct.rightHom ≤ affineUnitStab (affineTranslationPart H)),
      ConjAct.toConjAct
          (SemidirectProduct.inl (Multiplicative.ofAdd c) : TauCeti.AffineGroup F) • H =
        affineSemidirectSubgroup (affineTranslationPart H)
          (H.map SemidirectProduct.rightHom) hVD := by
  set V := affineTranslationPart H; set D := H.map SemidirectProduct.rightHom
  obtain ⟨⟨u, huD⟩, hgen⟩ := IsCyclic.exists_generator (α := D)
  have hD_eq : D = Subgroup.zpowers u := le_antisymm
    (fun d hd ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨d, hd⟩)
      Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩) (Subgroup.zpowers_le.mpr huD)
  have hc_ex : ∃ c : F, (SemidirectProduct.inr u : TauCeti.AffineGroup F) ∈
      ConjAct.toConjAct (SemidirectProduct.inl (Multiplicative.ofAdd c) :
        TauCeti.AffineGroup F) • H := by
    by_cases hu1 : u = 1
    · exact ⟨0, by subst hu1; rw [map_one]; exact Subgroup.one_mem _⟩
    · obtain ⟨x, hxH, hxr⟩ := Subgroup.mem_map.mp huD
      have h1u : 1 - (u : F) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu1 (Units.ext h.symm))
      let c : F := -x.left.toAdd * (1 - (u : F))⁻¹
      refine ⟨c, ?_⟩; rw [Subgroup.mem_smul_pointwise_iff_exists]
      refine ⟨x, hxH, ?_⟩; rw [ConjAct.toConjAct_smul, conj_inl_apply]
      refine SemidirectProduct.ext (Multiplicative.ext ?_) hxr
      change c + x.left.toAdd - (x.right : F) * c = 0; rw [show x.right = u from hxr]
      have hcalc : c + x.left.toAdd - (u : F) * c =
          x.left.toAdd + -x.left.toAdd * ((1 - (u : F)) * (1 - (u : F))⁻¹) := by ring
      rw [hcalc, mul_inv_cancel₀ h1u, mul_one, add_neg_cancel]
  obtain ⟨c, hinr_u⟩ := hc_ex
  set t : TauCeti.AffineGroup F := SemidirectProduct.inl (Multiplicative.ofAdd c)
  set H' := ConjAct.toConjAct t • H
  have hV' : affineTranslationPart H' = V := by
    rw [affineTranslationPart_conjAct_smul, SemidirectProduct.right_inl, one_smul]
  have hinr_D : ∀ d ∈ D, (SemidirectProduct.inr d : TauCeti.AffineGroup F) ∈ H' := fun d hd ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hD_eq ▸ hd)
    rw [map_zpow]; exact H'.zpow_mem hinr_u k
  have hVD : D ≤ affineUnitStab V := fun d hd ↦
    mem_affineUnitStab_iff_forall_mem.mpr fun v hv ↦ by
      rw [← hV', mem_affineTranslationPart_iff] at hv ⊢
      have hc := H'.mul_mem (H'.mul_mem (hinr_D d hd) hv) (H'.inv_mem (hinr_D d hd))
      rwa [conj_inl_eq, SemidirectProduct.right_inr] at hc
  refine ⟨c, hVD, le_antisymm (fun g hg ↦ ?_) (fun g ⟨hgV, hgD⟩ ↦ ?_)⟩
  · have hgr : g.right ∈ H'.map SemidirectProduct.rightHom := ⟨g, hg, rfl⟩
    rw [map_rightHom_conjAct_smul] at hgr
    refine ⟨?_, hgr⟩; rw [← hV', mem_affineTranslationPart_iff, inl_left_eq_mul_inr_inv]
    exact H'.mul_mem hg (H'.inv_mem (hinr_D g.right hgr))
  · rw [← hV', mem_affineTranslationPart_iff] at hgV
    have hprod := H'.mul_mem hgV (hinr_D g.right hgD)
    change SemidirectProduct.inl g.left * SemidirectProduct.inr g.right ∈ H' at hprod
    rwa [SemidirectProduct.inl_left_mul_inr_right] at hprod

@[simp] theorem conjAct_inr_smul_affineSemidirectSubgroup (w : Fˣ) (V : AddSubgroup F)
    (D : Subgroup Fˣ) (hVD : D ≤ affineUnitStab V) :
    ConjAct.toConjAct (SemidirectProduct.inr w : TauCeti.AffineGroup F) •
        affineSemidirectSubgroup V D hVD =
      affineSemidirectSubgroup (w • V) D (hVD.trans_eq (affineUnitStab_smul w V).symm) := by
  ext g; simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul,
    mem_affineSemidirectSubgroup_iff, mem_units_smul_addSubgroup_iff]
  refine ⟨fun ⟨h, ⟨hhV, hhD⟩, heq⟩ ↦ ?_, fun ⟨hgV, hgD⟩ ↦
    ⟨(SemidirectProduct.inr w⁻¹ : TauCeti.AffineGroup F) * g * (SemidirectProduct.inr w⁻¹)⁻¹,
      by rw [conj_inr_eq]; exact ⟨hgV, hgD⟩, by rw [map_inv]; group⟩⟩
  subst heq; rw [conj_inr_eq]; exact ⟨by simpa [← mul_assoc] using hhV, hhD⟩

@[simp] theorem conjAct_smul_affineSemidirectSubgroup_bot (g : TauCeti.AffineGroup F)
    (V : AddSubgroup F) : ConjAct.toConjAct g • affineSemidirectSubgroup V ⊥ bot_le =
      affineSemidirectSubgroup (g.right • V) ⊥ bot_le := by
  ext x; simp only [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul,
    mem_affineSemidirectSubgroup_iff, Subgroup.mem_bot, mem_units_smul_addSubgroup_iff]
  refine ⟨fun ⟨h, ⟨hhV, hhr⟩, heq⟩ ↦ ?_, fun ⟨hxV, hxr⟩ ↦
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd (((g.right⁻¹ : Fˣ) : F) * x.left.toAdd)),
      ⟨hxV, rfl⟩, by rw [conj_inl_eq, ← mul_assoc, Units.mul_inv, one_mul]; exact
        SemidirectProduct.ext rfl hxr.symm⟩⟩
  subst heq; rw [← (SemidirectProduct.ext rfl hhr.symm :
    (SemidirectProduct.inl (Multiplicative.ofAdd h.left.toAdd) : TauCeti.AffineGroup F) = h),
    conj_inl_eq]
  exact ⟨by simpa [← mul_assoc] using hhV, rfl⟩

/-- Normalizer of `affineSemidirectSubgroup V ⊥ bot_le` is
`affineSemidirectSubgroup ⊤ (affineUnitStab V) _`. -/
theorem normalizer_affineSemidirectSubgroup_bot (V : AddSubgroup F) :
    Subgroup.normalizer (affineSemidirectSubgroup V ⊥ bot_le : Set (TauCeti.AffineGroup F)) =
      affineSemidirectSubgroup ⊤ (affineUnitStab V) (le_affineUnitStab_top _) := by
  ext g; rw [← Subgroup.conjAct_pointwise_smul_iff, conjAct_smul_affineSemidirectSubgroup_bot,
    affineSemidirectSubgroup_inj]
  simp [← stabilizer_units_addSubgroup, MulAction.mem_stabilizer_iff]

/-- Every semidirect subgroup with `V = ⊤` is normal in `TauCeti.AffineGroup F`. -/
theorem normal_affineSemidirectSubgroup_top (D : Subgroup Fˣ)
    (hD : D ≤ affineUnitStab (⊤ : AddSubgroup F)) :
    (affineSemidirectSubgroup (⊤ : AddSubgroup F) D hD).Normal := by
  rw [show affineSemidirectSubgroup (⊤ : AddSubgroup F) D hD = D.comap SemidirectProduct.rightHom
    by ext g; simp]; infer_instance

/-- Two semidirect subgroups lie in the same `ConjAct (TauCeti.AffineGroup F)`-orbit iff they have
the same unit part and `Fˣ`-conjugate translation parts. -/
theorem mem_orbit_affineSemidirectSubgroup_iff {V₁ V₂ : AddSubgroup F} {D₁ D₂ : Subgroup Fˣ}
    {h₁ : D₁ ≤ affineUnitStab V₁} {h₂ : D₂ ≤ affineUnitStab V₂} :
    affineSemidirectSubgroup V₁ D₁ h₁ ∈
        MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) (affineSemidirectSubgroup V₂ D₂ h₂) ↔
      D₁ = D₂ ∧ ∃ w : Fˣ, ∀ x : F, x ∈ V₁ ↔ ((w⁻¹ : Fˣ) : F) * x ∈ V₂ := by
  rw [MulAction.mem_orbit_iff]; refine ⟨?_, fun ⟨hD, w, hw⟩ ↦ ?_⟩
  · rintro ⟨g, hg⟩; induction g using ConjAct.rec with | h g =>
    have hD := congrArg (Subgroup.map SemidirectProduct.rightHom) hg
    have hV := congrArg affineTranslationPart hg
    simp only [map_rightHom_conjAct_smul, map_rightHom_affineSemidirectSubgroup] at hD
    simp only [affineTranslationPart_conjAct_smul,
      affineTranslationPart_affineSemidirectSubgroup] at hV
    exact ⟨hD.symm, g.right, fun x ↦ by rw [← hV, mem_units_smul_addSubgroup_iff]⟩
  · subst hD; refine ⟨ConjAct.toConjAct (SemidirectProduct.inr w : TauCeti.AffineGroup F), ?_⟩
    rw [conjAct_inr_smul_affineSemidirectSubgroup, affineSemidirectSubgroup_inj]
    exact ⟨by ext x; rw [mem_units_smul_addSubgroup_iff, hw], rfl⟩

/-! ### 3. Stabilizer Divisibility and Meet-Irreducible Subgroup Classification -/

/-- Free unit-action divisibility: `Nat.card (affineUnitStab V) ∣ Nat.card V - 1`. -/
theorem card_affineUnitStab_dvd_pred_card [Finite F] (V : AddSubgroup F) :
    Nat.card (affineUnitStab V) ∣ Nat.card V - 1 := by
  classical
  let S : SubMulAction ↥(affineUnitStab V) F :=
    { carrier := {v : F | v ∈ V ∧ v ≠ 0}
      smul_mem' := fun u v hv ↦ ⟨(u.2 v).mpr hv.1, mul_ne_zero u.1.ne_zero hv.2⟩ }
  have hcardS : Nat.card S = Nat.card V - 1 := by
    cases nonempty_fintype V; cases nonempty_fintype S
    have hopt := Fintype.card_congr ((Equiv.optionSubtypeNe (0 : V)).symm.trans (Equiv.optionCongr
      ({ toFun := fun v ↦ ⟨v.1.1, v.1.2, fun h0 ↦ v.2 (Subtype.ext h0)⟩
         invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, fun h0 ↦ v.2.2 (congrArg Subtype.val h0)⟩
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } : {v : V // v ≠ 0} ≃ S)))
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hopt
    omega
  rw [← hcardS]
  have hfree : ∀ x : S, Nat.card (MulAction.orbit ↥(affineUnitStab V) x) =
      Nat.card ↥(affineUnitStab V) := fun x ↦ (Nat.card_congr (Equiv.ofBijective
    (fun u : ↥(affineUnitStab V) ↦ (⟨u • x, ⟨u, rfl⟩⟩ : MulAction.orbit ↥(affineUnitStab V) x))
    ⟨fun u₁ u₂ h ↦ Subtype.ext (Units.ext (mul_right_cancel₀ x.2.2
      (congrArg (fun z : MulAction.orbit ↥(affineUnitStab V) x ↦ z.1.1) h))),
     fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩)).symm
  let Q := MulAction.orbitRel.Quotient ↥(affineUnitStab V) S; cases nonempty_fintype Q
  have hsum : (∑ c : Q, Nat.card {x : S // Quotient.mk'' x = c}) =
      ∑ _c : Q, Nat.card ↥(affineUnitStab V) := Finset.sum_congr rfl fun c _ ↦ by
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c; rw [← hfree x₀]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [Quotient.eq'', MulAction.orbitRel_apply])
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk'' : S → Q)), Nat.card_sigma, hsum,
    Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

/-- `Nat.card (affineUnitStab V)` divides `Nat.gcd (Nat.card F - 1) (Nat.card V - 1)`. -/
theorem card_affineUnitStab_dvd_gcd [Finite F] (V : AddSubgroup F) :
    Nat.card (affineUnitStab V) ∣ Nat.gcd (Nat.card F - 1) (Nat.card V - 1) := by
  refine Nat.dvd_gcd ?_ (card_affineUnitStab_dvd_pred_card V)
  rw [← Nat.card_units F, ← Subgroup.card_top (G := Fˣ)]; exact Subgroup.card_dvd_of_le le_top

/-- Orbit-stabilizer identity for the action of `Fˣ` on `AddSubgroup F`. -/
theorem card_orbit_units_mul_card_affineUnitStab [Finite F] (V : AddSubgroup F) :
    Nat.card (MulAction.orbit Fˣ V) * Nat.card (affineUnitStab V) = Nat.card F - 1 := by
  classical
  cases nonempty_fintype Fˣ; cases nonempty_fintype (MulAction.orbit Fˣ V)
  cases nonempty_fintype ↥(MulAction.stabilizer Fˣ V)
  rw [← stabilizer_units_addSubgroup, ← Nat.card_units F]
  simpa only [Nat.card_eq_fintype_card] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ V

/-- The linear complement `TauCeti.affineLinearSubgroup F` is maximal (hence meet-irreducible) in
`TauCeti.AffineGroup F` over every field `F`. -/
theorem infIrred_affineLinearSubgroup : InfIrred (TauCeti.affineLinearSubgroup F) := by
  have hlt : TauCeti.affineLinearSubgroup F < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    one_ne_zero ((TauCeti.mem_affineLinearSubgroup_iff _).mp (htop ▸ Subgroup.mem_top
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)))))
  refine infIrred_of_lt_of_forall_gt_le hlt fun M hM ↦
    top_le_iff.mpr (eq_top_iff.mpr fun g _ ↦ ?_)
  obtain ⟨x, hxM, hxL⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle ↦ hM.not_ge hle)
  rw [TauCeti.mem_affineLinearSubgroup_iff] at hxL
  have hinr : ∀ u : Fˣ, (SemidirectProduct.inr u : TauCeti.AffineGroup F) ∈ M :=
    fun _ ↦ hM.le ((TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl)
  have hv₀ : (SemidirectProduct.inl (Multiplicative.ofAdd x.left.toAdd) :
      TauCeti.AffineGroup F) ∈ M :=
    inl_left_eq_mul_inr_inv x ▸ M.mul_mem hxM (M.inv_mem (hinr x.right))
  have hinl : ∀ a : F, (SemidirectProduct.inl (Multiplicative.ofAdd a) :
      TauCeti.AffineGroup F) ∈ M := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    let u : Fˣ := Units.mk0 a ha * (Units.mk0 x.left.toAdd hxL)⁻¹
    have hc := M.mul_mem (M.mul_mem (hinr u) hv₀) (M.inv_mem (hinr u))
    rwa [conj_inl_eq, SemidirectProduct.right_inr,
      show (u : F) * x.left.toAdd = a by simp [u, mul_assoc, inv_mul_cancel₀ hxL]] at hc
  have hprod : SemidirectProduct.inl g.left * SemidirectProduct.inr g.right ∈ M :=
    M.mul_mem (hinl g.left.toAdd) (hinr g.right)
  rwa [SemidirectProduct.inl_left_mul_inr_right] at hprod

/-- If `V < ⊤` and `affineSemidirectSubgroup V D hVD` is meet-irreducible, then
`D = affineUnitStab V`. -/
theorem eq_affineUnitStab_of_infIrred {V : AddSubgroup F} {D : Subgroup Fˣ}
    {hVD : D ≤ affineUnitStab V} (hV : V < ⊤)
    (hinf : InfIrred (affineSemidirectSubgroup V D hVD)) : D = affineUnitStab V :=
  (hinf.2 ((affineSemidirectSubgroup_inf (le_affineUnitStab_top D) le_rfl).trans
    (affineSemidirectSubgroup_inj.mpr ⟨top_inf_eq V, inf_eq_left.mpr hVD⟩))).elim
    (fun h1 ↦ absurd (affineSemidirectSubgroup_inj.mp h1).1 hV.ne')
    (fun h2 ↦ (affineSemidirectSubgroup_inj.mp h2).2.symm)

/-- Every subgroup containing `TauCeti.affineTranslationSubgroup F` has the form
`affineSemidirectSubgroup ⊤ (H.map SemidirectProduct.rightHom) _`. -/
theorem eq_affineSemidirectSubgroup_top_of_translation_le
    {H : Subgroup (TauCeti.AffineGroup F)} (hT : TauCeti.affineTranslationSubgroup F ≤ H) :
    H = affineSemidirectSubgroup ⊤ (H.map SemidirectProduct.rightHom)
      (le_affineUnitStab_top _) := by
  refine le_antisymm (fun g hg ↦ ⟨trivial, g, hg, rfl⟩) fun g ⟨_, x, hxH, hxr⟩ ↦ ?_
  have hdiff : g * x⁻¹ ∈ TauCeti.affineTranslationSubgroup F := by
    rw [TauCeti.mem_affineTranslationSubgroup_iff, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, show g.right = x.right from hxr.symm, mul_inv_cancel]
  simpa using H.mul_mem (hT hdiff) hxH

/-- `affineSemidirectSubgroup ⊤ D hD` is meet-irreducible iff `D` is meet-irreducible in `Fˣ`. -/
theorem infIrred_affineSemidirectSubgroup_top_iff (D : Subgroup Fˣ)
    (hD : D ≤ affineUnitStab (⊤ : AddSubgroup F)) :
    InfIrred (affineSemidirectSubgroup (⊤ : AddSubgroup F) D hD) ↔ InfIrred D := by
  refine ⟨fun ⟨hmax, hirr⟩ ↦ ⟨fun hm ↦ hmax fun K _ ↦ ?_, fun D₁ D₂ h12 ↦ ?_⟩,
    fun ⟨hmax, hirr⟩ ↦ ⟨fun hm ↦ hmax fun K _ ↦ ?_, fun K₁ K₂ h12 ↦ ?_⟩⟩
  · obtain rfl : D = ⊤ := eq_top_iff.mpr (hm le_top)
    rw [affineSemidirectSubgroup_top_top]; exact le_top
  · exact (hirr ((affineSemidirectSubgroup_inf (le_affineUnitStab_top D₁)
        (le_affineUnitStab_top D₂)).trans
          (affineSemidirectSubgroup_inj.mpr ⟨top_inf_eq ⊤, h12⟩))).imp
      (fun h ↦ (affineSemidirectSubgroup_inj.mp h).2)
      (fun h ↦ (affineSemidirectSubgroup_inj.mp h).2)
  · exact le_top.trans (affineSemidirectSubgroup_le_iff.mp
      (hm (affineSemidirectSubgroup_le_iff.mpr ⟨le_rfl, (le_top : D ≤ ⊤)⟩ :
        _ ≤ affineSemidirectSubgroup ⊤ ⊤ (le_affineUnitStab_top ⊤)))).2
  · have hT : TauCeti.affineTranslationSubgroup F ≤ affineSemidirectSubgroup ⊤ D hD := by
      rw [← affineSemidirectSubgroup_top_bot, affineSemidirectSubgroup_le_iff]
      exact ⟨le_rfl, bot_le⟩
    have hK₁ := eq_affineSemidirectSubgroup_top_of_translation_le (hT.trans (h12 ▸ inf_le_left))
    have hK₂ := eq_affineSemidirectSubgroup_top_of_translation_le (hT.trans (h12 ▸ inf_le_right))
    rw [hK₁, hK₂, affineSemidirectSubgroup_inf] at h12
    exact (hirr (affineSemidirectSubgroup_inj.mp h12).2).imp
      (fun h ↦ hK₁.trans (affineSemidirectSubgroup_inj.mpr ⟨rfl, h⟩))
      (fun h ↦ hK₂.trans (affineSemidirectSubgroup_inj.mpr ⟨rfl, h⟩))

end AffineField

/-! ### 4. Meet-Irreducible Subgroups of Finite Cyclic Groups -/

private lemma index_zpowers_pow_of_dvd {G : Type*} [Group G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) {d : ℕ} (hd : d ∣ Nat.card G) :
    (Subgroup.zpowers (g ^ d)).index = d := by
  have h : (Subgroup.zpowers (g ^ d)).index = d.gcd (Nat.card G) := by
    simpa [orderOf_eq_card_of_zpowers_eq_top hg] using Subgroup.index_zpowers_zpow hg (d : ℤ)
  exact h.trans (Nat.gcd_eq_left hd)

/-- In a finite cyclic group, a subgroup is meet-irreducible iff its index is a prime power. -/
theorem infIrred_iff_isPrimePow_index {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {H : Subgroup G} : InfIrred H ↔ IsPrimePow H.index := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have hdvd : H.index ∣ Nat.card G := ⟨Nat.card H, by rw [mul_comm, H.card_mul_index]⟩
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨fun hinf ↦ by_contra fun hnot ↦ ?_, fun hpp ↦ ?_⟩
  · have hne1 : H.index ≠ 1 := fun h1 ↦ not_infIrred_top
      (IsCyclic.subgroup_eq_iff_index_eq.mpr (h1.trans Subgroup.index_top.symm) ▸ hinf)
    let q := H.index; let p := q.minFac; have hp : p.Prime := Nat.minFac_prime hne1
    let v := q.factorization p; let u := ordCompl[p] q
    have hv : 0 < v := hp.factorization_pos_of_dvd hpos.ne' (Nat.minFac_dvd q)
    have hqu : p ^ v * u = H.index := Nat.ordProj_mul_ordCompl_eq_self q p
    have hu_gt : 1 < u := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(Nat.ordCompl_pos p hpos.ne').ne',
        fun hu1 ↦ hnot (by rw [← hqu, hu1, mul_one]; exact hp.isPrimePow.pow hv.ne')⟩
    have hcop : Nat.Coprime (p ^ v) u := (Nat.coprime_ordCompl hp hpos.ne').pow_left v
    let K₁ := Subgroup.zpowers (g ^ (p ^ v)); let K₂ := Subgroup.zpowers (g ^ u)
    have hK₁ : K₁.index = p ^ v := index_zpowers_pow_of_dvd hg (Dvd.dvd.trans ⟨u, hqu.symm⟩ hdvd)
    have hK₂ : K₂.index = u :=
      index_zpowers_pow_of_dvd hg (Dvd.dvd.trans ⟨p ^ v, by rw [mul_comm, hqu]⟩ hdvd)
    have hmeet : K₁ ⊓ K₂ = H := le_antisymm
      (IsCyclic.subgroup_le_iff_index_dvd.mpr (hqu ▸ hcop.mul_dvd_of_dvd_of_dvd
        (hK₁ ▸ IsCyclic.subgroup_le_iff_index_dvd.mp inf_le_left)
        (hK₂ ▸ IsCyclic.subgroup_le_iff_index_dvd.mp inf_le_right)))
      (le_inf (IsCyclic.subgroup_le_iff_index_dvd.mpr ⟨u, by rw [hK₁, hqu]⟩)
        (IsCyclic.subgroup_le_iff_index_dvd.mpr ⟨p ^ v, by rw [hK₂, mul_comm, hqu]⟩))
    rcases hinf.2 hmeet with h1 | h2
    · have := hqu.trans ((congrArg Subgroup.index h1).symm.trans hK₁)
      nlinarith [one_lt_pow₀ hp.one_lt hv.ne']
    · have := hqu.trans ((congrArg Subgroup.index h2).symm.trans hK₂)
      nlinarith [one_lt_pow₀ hp.one_lt hv.ne']
  · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let U := Subgroup.zpowers (g ^ (p ^ r))
    have hU : U.index = p ^ r :=
      index_zpowers_pow_of_dvd hg ((Nat.pow_dvd_pow p (Nat.le_succ r)).trans (hpk ▸ hdvd))
    have hlt : H < U := lt_of_le_of_ne (IsCyclic.subgroup_le_iff_index_dvd.mpr
        (by rw [hU, ← hpk]; exact Nat.pow_dvd_pow p (Nat.le_succ r))) fun heq ↦ by
      have := Nat.pow_right_injective hp.one_lt
        (hpk.trans ((congrArg Subgroup.index heq).trans hU))
      omega
    refine infIrred_of_lt_of_forall_gt_le hlt fun M hM ↦ IsCyclic.subgroup_le_iff_index_dvd.mpr ?_
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (hpk ▸ IsCyclic.subgroup_le_iff_index_dvd.mp hM.le)
    rw [hU, hj_eq]; exact Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp (lt_of_le_of_ne hj_le fun hjeq ↦
      hM.ne' (IsCyclic.subgroup_eq_iff_index_eq.mpr (by rw [hj_eq, hjeq, hpk]))))

/-- The number of meet-irreducible subgroups of a finite cyclic group `G` equals the sum of the
exponents in the prime factorization of `Nat.card G`. -/
theorem card_infIrred_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card {H : Subgroup G // InfIrred H} =
      ∑ q ∈ (Nat.card G).primeFactors, (Nat.card G).factorization q := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  let N := Nat.card G; have hN : 0 < N := Nat.card_pos
  let ι := Σ p : ↑N.primeFactors, Fin (N.factorization p.1)
  rw [← (by rw [Nat.card_sigma]; simp only [Nat.card_fin]; exact
    Finset.sum_coe_sort N.primeFactors N.factorization :
    Nat.card ι = ∑ q ∈ N.primeFactors, N.factorization q)]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun (x : ι) ↦ (⟨Subgroup.zpowers (g ^ (x.1.1 ^ (x.2.1 + 1))), ?_⟩ :
      {H : Subgroup G // InfIrred H})) ⟨?_, ?_⟩)).symm
  · rcases x with ⟨⟨p, hp_mem⟩, ⟨r, hr⟩⟩
    rw [infIrred_iff_isPrimePow_index,
      index_zpowers_pow_of_dvd hg ((Nat.pow_dvd_pow p hr).trans (Nat.ordProj_dvd N p))]
    exact (Nat.mem_primeFactors.mp hp_mem).1.isPrimePow.pow (Nat.succ_ne_zero r)
  · rintro ⟨⟨p₁, hp₁_mem⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨p₂, hp₂_mem⟩, ⟨r₂, hr₂⟩⟩ heq
    have hi := congrArg (fun x : {H : Subgroup G // InfIrred H} ↦ x.1.index) heq
    rw [index_zpowers_pow_of_dvd hg ((Nat.pow_dvd_pow p₁ hr₁).trans (Nat.ordProj_dvd N p₁)),
      index_zpowers_pow_of_dvd hg ((Nat.pow_dvd_pow p₂ hr₂).trans (Nat.ordProj_dvd N p₂))] at hi
    have hp₁ : p₁.Prime := (Nat.mem_primeFactors.mp hp₁_mem).1
    obtain rfl : p₁ = p₂ :=
      (Nat.prime_dvd_prime_iff_eq hp₁ (Nat.mem_primeFactors.mp hp₂_mem).1).mp
        (hp₁.dvd_of_dvd_pow (hi ▸ dvd_pow_self p₁ (Nat.succ_ne_zero _)))
    obtain rfl : r₁ = r₂ := by have := Nat.pow_right_injective hp₁.one_lt hi; omega
    rfl
  · rintro ⟨H, hH⟩
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp (infIrred_iff_isPrimePow_index.mp hH)
    have hpk_dvd : p ^ k ∣ N := hpk ▸ ⟨Nat.card H, by rw [mul_comm, H.card_mul_index]⟩
    have hp_mem : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk.ne').trans hpk_dvd, hN.ne'⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨⟨⟨p, hp_mem⟩, ⟨r, (hp.pow_dvd_iff_le_factorization hN.ne').mp hpk_dvd⟩⟩, Subtype.ext
      (IsCyclic.subgroup_eq_iff_index_eq.mpr
        (by dsimp only; rw [index_zpowers_pow_of_dvd hg hpk_dvd, hpk]))⟩

/-- Count of meet-irreducible subgroups of `Fˣ` over a finite field `F`. -/
theorem card_infIrred_units (F : Type*) [Field F] [Finite F] :
    Nat.card {D : Subgroup Fˣ // InfIrred D} =
      ∑ q ∈ (Nat.card F - 1).primeFactors, (Nat.card F - 1).factorization q := by
  rw [card_infIrred_of_isCyclic, Nat.card_units]

private lemma orbit_top_semidirect_inj {F : Type*} [Field F]
    {D₁ D₂ : {D : Subgroup Fˣ // InfIrred D}}
    (heq : MulAction.orbit (ConjAct (TauCeti.AffineGroup F))
        (affineSemidirectSubgroup ⊤ D₁.1 (le_affineUnitStab_top D₁.1)) =
      MulAction.orbit (ConjAct (TauCeti.AffineGroup F))
        (affineSemidirectSubgroup ⊤ D₂.1 (le_affineUnitStab_top D₂.1))) : D₁ = D₂ :=
  Subtype.ext (mem_orbit_affineSemidirectSubgroup_iff.mp (heq ▸ MulAction.mem_orbit_self _)).1

/-- Count of conjugacy orbits of meet-irreducible subgroups of `TauCeti.AffineGroup F` containing
`TauCeti.affineTranslationSubgroup F`. -/
theorem card_infIrred_orbits_translation_le (F : Type*) [Field F] [Finite F] :
    Nat.card ((fun H : Subgroup (TauCeti.AffineGroup F) ↦
        MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) H) ''
      {H | InfIrred H ∧ TauCeti.affineTranslationSubgroup F ≤ H}) =
      ∑ q ∈ (Nat.card F - 1).primeFactors, (Nat.card F - 1).factorization q := by
  rw [← card_infIrred_units F]
  refine natCard_image_orbit_eq _
    (fun D : {D : Subgroup Fˣ // InfIrred D} ↦
      affineSemidirectSubgroup ⊤ D.1 (le_affineUnitStab_top D.1))
    (fun D ↦ ⟨(infIrred_affineSemidirectSubgroup_top_iff D.1 _).mpr D.2, by
      rw [← affineSemidirectSubgroup_top_bot, affineSemidirectSubgroup_le_iff]
      exact ⟨le_rfl, bot_le⟩⟩)
    (fun H ⟨hH, hTH⟩ ↦ ?_) (fun _ _ heq ↦ orbit_top_semidirect_inj heq)
  have hHeq := eq_affineSemidirectSubgroup_top_of_translation_le hTH
  exact ⟨⟨H.map SemidirectProduct.rightHom,
    (infIrred_affineSemidirectSubgroup_top_iff _ _).mp (hHeq ▸ hH)⟩, congrArg _ hHeq.symm⟩

/-! ### 5. Prime-Field Frobenius Groups $F_p$ and Concrete Evaluations -/

/-- Prime-power sum of factorization exponents: `Ω(p ^ k) = k`. -/
theorem sum_factorization_prime_pow {p k : ℕ} (hp : p.Prime) :
    ∑ q ∈ (p ^ k).primeFactors, (p ^ k).factorization q = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.primeFactors_pow p hk, hp.primeFactors, Finset.sum_singleton, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

/-- Coprime additivity of prime-factorization exponent sums. -/
theorem sum_factorization_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : ∑ q ∈ (a * b).primeFactors, (a * b).factorization q =
      (∑ q ∈ a.primeFactors, a.factorization q) + ∑ q ∈ b.primeFactors, b.factorization q := by
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union hcop.disjoint_primeFactors]
  congr 1 <;> refine Finset.sum_congr rfl fun q hq ↦ ?_
  · have hb0 : b.factorization q = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization b ▸ Finset.disjoint_left.mp hcop.disjoint_primeFactors hq)
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, hb0, add_zero]
  · have ha0 : a.factorization q = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization a ▸ Finset.disjoint_right.mp hcop.disjoint_primeFactors hq)
    rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply, ha0, zero_add]

private lemma addSubgroup_eq_bot_or_top_of_prime_card {F : Type*} [Field F] [Finite F]
    (hp : (Nat.card F).Prime) (V : AddSubgroup F) : V = ⊥ ∨ V = ⊤ := by
  rcases hp.eq_one_or_self_of_dvd _
    (AddSubgroup.card_top (G := F) ▸ AddSubgroup.card_dvd_of_le (le_top : V ≤ ⊤)) with h1 | hpV
  exacts [Or.inl (AddSubgroup.card_eq_one.mp h1),
    Or.inr (AddSubgroup.eq_of_le_of_card_ge le_top (hpV.symm ▸ AddSubgroup.card_top.le))]

/-- Transfer width of `TauCeti.AffineGroup F` over any finite field `F` of prime cardinality. -/
theorem transferWidth_affineGroup_of_prime_card (F : Type*) [Field F] [Finite F]
    (hp : (Nat.card F).Prime) : transferWidth (TauCeti.AffineGroup F) =
      1 + ∑ q ∈ (Nat.card F - 1).primeFactors, (Nat.card F - 1).factorization q := by
  rw [transferWidth_eq_card_infIrred_orbits, ← card_infIrred_units F]
  let rep : Unit ⊕ {D : Subgroup Fˣ // InfIrred D} → Subgroup (TauCeti.AffineGroup F)
    | Sum.inl () => TauCeti.affineLinearSubgroup F
    | Sum.inr D => affineSemidirectSubgroup ⊤ D.1 (le_affineUnitStab_top D.1)
  rw [natCard_image_orbit_eq _ rep
    (fun | Sum.inl () => infIrred_affineLinearSubgroup
         | Sum.inr D => (infIrred_affineSemidirectSubgroup_top_iff D.1 _).mpr D.2)
    (fun H hH ↦ ?_) (fun i₁ i₂ heq ↦ ?_), Nat.card_sum, Nat.card_unique]
  · obtain ⟨c, hVD, hconj⟩ := exists_inl_conj_eq_affineSemidirectSubgroup H
    set V := affineTranslationPart H; set D := H.map SemidirectProduct.rightHom
    let g := ConjAct.toConjAct
      (SemidirectProduct.inl (Multiplicative.ofAdd c) : TauCeti.AffineGroup F)
    have horb : MulAction.orbit (ConjAct (TauCeti.AffineGroup F))
        (affineSemidirectSubgroup V D hVD) =
        MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) H := by
      rw [← hconj, MulAction.orbit_smul]
    have hinf' := hconj ▸ infIrred_conjAct_smul g hH
    rcases addSubgroup_eq_bot_or_top_of_prime_card hp V with hbot | htop
    · have hDtop : D = ⊤ := (eq_affineUnitStab_of_infIrred (hbot.trans_lt bot_lt_top) hinf').trans
        (by rw [hbot, affineUnitStab_bot])
      refine ⟨Sum.inl (), ?_⟩; rw [← horb,
        (affineSemidirectSubgroup_inj (h₂ := le_of_eq affineUnitStab_bot.symm)).mpr ⟨hbot, hDtop⟩,
        affineSemidirectSubgroup_bot_top]
    · have heqS : affineSemidirectSubgroup V D hVD =
          affineSemidirectSubgroup ⊤ D (le_affineUnitStab_top _) :=
        affineSemidirectSubgroup_inj.mpr ⟨htop, rfl⟩
      exact ⟨Sum.inr ⟨D, (infIrred_affineSemidirectSubgroup_top_iff _ _).mp (heqS ▸ hinf')⟩,
        horb ▸ congrArg _ heqS.symm⟩
  · have hdisj : ∀ D : {D : Subgroup Fˣ // InfIrred D},
        MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) (rep (Sum.inl ())) ≠
          MulAction.orbit (ConjAct (TauCeti.AffineGroup F)) (rep (Sum.inr D)) := fun D h ↦ by
      have hmem : affineSemidirectSubgroup ⊥ ⊤ (le_of_eq affineUnitStab_bot.symm) ∈
          MulAction.orbit (ConjAct (TauCeti.AffineGroup F))
            (affineSemidirectSubgroup ⊤ D.1 (le_affineUnitStab_top D.1)) := by
        rw [affineSemidirectSubgroup_bot_top]; exact h ▸ MulAction.mem_orbit_self _
      obtain ⟨_, _, hw⟩ := mem_orbit_affineSemidirectSubgroup_iff.mp hmem
      exact one_ne_zero (AddSubgroup.mem_bot.mp ((hw 1).mpr trivial))
    rcases i₁ with ⟨⟨⟩⟩ | D₁ <;> rcases i₂ with ⟨⟨⟩⟩ | D₂
    exacts [rfl, absurd heq (hdisj D₂), absurd heq.symm (hdisj D₁),
      congrArg Sum.inr (orbit_top_semidirect_inj heq)]

/-- **Transfer width of prime-field Frobenius groups**: for `p` prime, the transfer width of
`TauCeti.AffineGroup (ZMod p)` equals
`1 + ∑ q ∈ (p - 1).primeFactors, (p - 1).factorization q`. -/
theorem transferWidth_affineGroup_zmod_prime {p : ℕ} (hp : p.Prime) :
    transferWidth (TauCeti.AffineGroup (ZMod p)) =
      1 + ∑ q ∈ (p - 1).primeFactors, (p - 1).factorization q := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod] using
    transferWidth_affineGroup_of_prime_card (ZMod p) (by simpa [Nat.card_zmod] using hp)

/-- For `p` prime, `transferWidth (TauCeti.AffineGroup (ZMod p))` equals the sum of the
prime-factorization exponents of its order `p * (p - 1)`. -/
theorem transferWidth_affineGroup_zmod_prime_eq_sum_factorization {p : ℕ} (hp : p.Prime) :
    transferWidth (TauCeti.AffineGroup (ZMod p)) =
      ∑ q ∈ (p * (p - 1)).primeFactors, (p * (p - 1)).factorization q := by
  have hp2 : 2 ≤ p := hp.two_le
  have hcop : p.Coprime (p - 1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [transferWidth_affineGroup_zmod_prime hp,
    sum_factorization_mul_of_coprime hp.ne_zero (by omega) hcop,
    show ∑ q ∈ p.primeFactors, p.factorization q = 1 by
      simpa using sum_factorization_prime_pow (k := 1) hp]

private lemma sum_factorization_prime_pow_mul {p₁ k₁ p₂ k₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ∑ q ∈ (p₁ ^ k₁ * p₂ ^ k₂).primeFactors, (p₁ ^ k₁ * p₂ ^ k₂).factorization q = k₁ + k₂ := by
  rw [sum_factorization_mul_of_coprime (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero)
    ((hp₁.coprime_iff_not_dvd.mpr fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)).pow
      _ _), sum_factorization_prime_pow hp₁, sum_factorization_prime_pow hp₂]

private lemma card_affineGroup_zmod {p : ℕ} (hp : p.Prime) :
    Nat.card (TauCeti.AffineGroup (ZMod p)) = p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩; rw [TauCeti.card_affineGroup, Nat.card_zmod]

/-- The order of $F_5 = \mathrm{AffineGroup}(\mathrm{ZMod}\ 5)$ is $2^2 \cdot 5$. -/
theorem card_f5 : Nat.card (TauCeti.AffineGroup (ZMod 5)) = 2 ^ 2 * 5 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_5 = \mathrm{AffineGroup}(\mathrm{ZMod}\ 5)$ is `3`. -/
theorem transferWidth_f5 : transferWidth (TauCeti.AffineGroup (ZMod 5)) = 3 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (5 - 1 : ℕ) = 2 ^ 2 by rfl,
    sum_factorization_prime_pow (by decide)]
/-- The order of $F_7 = \mathrm{AffineGroup}(\mathrm{ZMod}\ 7)$ is $2 \cdot 3 \cdot 7$. -/
theorem card_f7 : Nat.card (TauCeti.AffineGroup (ZMod 7)) = 2 * 3 * 7 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_7 = \mathrm{AffineGroup}(\mathrm{ZMod}\ 7)$ is `3`. -/
theorem transferWidth_f7 : transferWidth (TauCeti.AffineGroup (ZMod 7)) = 3 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (7 - 1 : ℕ) = 2 ^ 1 * 3 ^ 1 by rfl,
    sum_factorization_prime_pow_mul (by decide) (by decide) (by decide)]
/-- The order of $F_{11} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 11)$ is $2 \cdot 5 \cdot 11$. -/
theorem card_f11 : Nat.card (TauCeti.AffineGroup (ZMod 11)) = 2 * 5 * 11 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_{11} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 11)$ is `3`. -/
theorem transferWidth_f11 : transferWidth (TauCeti.AffineGroup (ZMod 11)) = 3 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (11 - 1 : ℕ) = 2 ^ 1 * 5 ^ 1 by rfl,
    sum_factorization_prime_pow_mul (by decide) (by decide) (by decide)]
/-- The order of $F_{13} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 13)$ is $2^2 \cdot 3 \cdot 13$. -/
theorem card_f13 : Nat.card (TauCeti.AffineGroup (ZMod 13)) = 2 ^ 2 * 3 * 13 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_{13} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 13)$ is `4`. -/
theorem transferWidth_f13 : transferWidth (TauCeti.AffineGroup (ZMod 13)) = 4 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (13 - 1 : ℕ) = 2 ^ 2 * 3 ^ 1 by rfl,
    sum_factorization_prime_pow_mul (by decide) (by decide) (by decide)]
/-- The order of $F_{17} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 17)$ is $2^4 \cdot 17$. -/
theorem card_f17 : Nat.card (TauCeti.AffineGroup (ZMod 17)) = 2 ^ 4 * 17 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_{17} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 17)$ is `5`. -/
theorem transferWidth_f17 : transferWidth (TauCeti.AffineGroup (ZMod 17)) = 5 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (17 - 1 : ℕ) = 2 ^ 4 by rfl,
    sum_factorization_prime_pow (by decide)]
/-- The order of $F_{19} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 19)$ is $2 \cdot 3^2 \cdot 19$. -/
theorem card_f19 : Nat.card (TauCeti.AffineGroup (ZMod 19)) = 2 * 3 ^ 2 * 19 :=
  card_affineGroup_zmod (by decide)
/-- The transfer width of $F_{19} = \mathrm{AffineGroup}(\mathrm{ZMod}\ 19)$ is `4`. -/
theorem transferWidth_f19 : transferWidth (TauCeti.AffineGroup (ZMod 19)) = 4 := by
  rw [transferWidth_affineGroup_zmod_prime (by decide), show (19 - 1 : ℕ) = 2 ^ 1 * 3 ^ 2 by rfl,
    sum_factorization_prime_pow_mul (by decide) (by decide) (by decide)]

end Papers.arxiv_2511_13439
