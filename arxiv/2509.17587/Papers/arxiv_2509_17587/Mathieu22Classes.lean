module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Papers.arxiv_2509_17587.Mathieu22

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.Conj

/-!
# Conjugacy Classes and Sylow 2-Subgroup of `M22`

This module classifies the 10 conjugacy classes of `M22` (isomorphic to `M₁₁` acting on 22 points)
and establishes the commutator/fixed-point dichotomy in its Sylow 2-subgroup `S2Subgroup`:

* `eq_of_proj11_eq_four`: sharp 4-point rigidity on `Fin 11` via `proj11Hom`.
* `centralizer_g8Elem_sq_card_le` and `centralizer_g8Elem_eq_zpowers`: the centralizer of
  `g8Elem ^ 2` has order at most `8`, and the centralizer of `g8Elem` equals `⟨g8Elem⟩`.
* `rep2A`–`rep11B` and `exists_isConj_rep`: the 10 canonical conjugacy class representatives of
  `M22`, their exact element orders, centralizer upper bounds, non-conjugacy of `8A`/`8B` and
  `11A`/`11B`, and full partition of `M22` via the class equation.
* `yS2Elem`, `S2Subgroup`, `natCard_S2Subgroup`, and `s2_comm_dichotomy`: the order-16 Sylow
  2-subgroup `⟨g8Elem, yS2Elem⟩` and the fixed-point / odd-power dichotomy for commuting pairs.
-/

public section

namespace Papers.arxiv_2509_17587

/-! ### Private local evaluation tables bridging non-exposed definitions from `Mathieu22` -/

private def m3Local : Equiv.Perm (Fin 22) where
  toFun := ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]
  invFun := ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]
  left_inv := by decide
  right_inv := by decide

private def m4Local : Equiv.Perm (Fin 22) where
  toFun := ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]
  invFun := ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

private theorem coe_m3Elem_eq : (m3Elem : Equiv.Perm (Fin 22)) = m3Local := by
  ext i
  rw [coe_m3Elem, m3Perm_apply]
  rfl

private theorem coe_m4Elem_eq : (m4Elem : Equiv.Perm (Fin 22)) = m4Local := by
  ext i
  rw [coe_m4Elem, m4Perm_apply]
  rfl

private def localCharToPerm (c : Char) : Equiv.Perm (Fin 22) :=
  if c = 'a' then m3Local
  else if c = 'A' then m3Local⁻¹
  else if c = 'b' then m4Local
  else if c = 'B' then m4Local⁻¹
  else 1

private def localWordToPerm (w : String) : Equiv.Perm (Fin 22) :=
  (w.toList.map localCharToPerm).prod

private theorem coe_wordToM22 (w : String) :
    (wordToM22 w : Equiv.Perm (Fin 22)) = localWordToPerm w := by
  rw [wordToM22_def, localWordToPerm]
  induction w.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
    rw [ih]
    congr 1
    rcases eq_or_ne c 'a' with rfl | ha
    · dsimp only [localCharToPerm]; simp only [↓reduceIte, coe_m3Elem_eq]
    rcases eq_or_ne c 'A' with rfl | hA
    · dsimp only [localCharToPerm]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m3Elem_eq]
    rcases eq_or_ne c 'b' with rfl | hb
    · dsimp only [localCharToPerm]; simp only [Char.reduceEq, ↓reduceIte, coe_m4Elem_eq]
    rcases eq_or_ne c 'B' with rfl | hB
    · dsimp only [localCharToPerm]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m4Elem_eq]
    have hL : localCharToPerm c = 1 := by
      simp only [localCharToPerm, ha, hA, hb, hB, ↓reduceIte]
    rw [hL]
    split <;> simp_all

private theorem wordToM22_pow_coe (w : String) (n : ℕ) :
    ((wordToM22 w ^ n : M22) : Equiv.Perm (Fin 22)) = localWordToPerm w ^ n := by
  rw [Subgroup.coe_pow, coe_wordToM22]

private def perm22To11 (p : Equiv.Perm (Fin 22)) (k : Fin 11) : Fin 11 :=
  ⟨(p ⟨2 * k.1, by omega⟩).1 / 2, by omega⟩

private theorem proj11Hom_apply_eq (m : M22) (k : Fin 11) :
    proj11Hom m k = perm22To11 m.1 k :=
  proj11Hom_apply m k

private def localBSet (j : Fin 6) : Finset (Fin 22) :=
  match j.1 with
  | 0 => {2, 4, 7, 8, 10, 12, 14, 16, 19, 20}
  | 1 => {2, 5, 6, 8, 11, 12, 15, 17, 19, 21}
  | 2 => {2, 5, 7, 9, 10, 13, 14, 17, 18, 21}
  | 3 => {3, 4, 6, 9, 10, 13, 15, 17, 19, 20}
  | 4 => {3, 4, 7, 9, 11, 12, 15, 16, 18, 21}
  | _ => {3, 5, 6, 8, 11, 13, 14, 16, 18, 20}

private theorem BSet_eq_localBSet (j : Fin 6) : BSet j = localBSet j := by
  rw [BSet_def, localBSet]
  fin_cases j <;> simp [B0_def, B1_def, B2_def, B3_def, B4_def, B5_def]

private theorem localBSet_injective : Function.Injective localBSet := by
  decide +kernel

private theorem BSet_injective' : Function.Injective BSet := by
  intro j₁ j₂ h
  apply localBSet_injective
  rwa [← BSet_eq_localBSet j₁, ← BSet_eq_localBSet j₂]

/-! ### 1. Sharp 4-point rigidity helper -/

/-- Any two elements of `M22` agreeing on four distinct points of `Fin 11` under `proj11Hom`
are equal. -/
theorem eq_of_proj11_eq_four {p₀ p₁ p₂ p₃ : Fin 11}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {g h : M22}
    (e0 : proj11Hom g p₀ = proj11Hom h p₀)
    (e1 : proj11Hom g p₁ = proj11Hom h p₁)
    (e2 : proj11Hom g p₂ = proj11Hom h p₂)
    (e3 : proj11Hom g p₃ = proj11Hom h p₃) : g = h := by
  let t := lookupM11 p₀ p₁ p₂ p₃
  obtain ⟨ht0, ht3, ht1, ht8⟩ := proj11_lookupM11 h01 h02 h03 h12 h13 h23
  have hfix_pt (p : Fin 11) (hp : proj11Hom g p = proj11Hom h p) :
      proj11Hom (g⁻¹ * h) p = p := by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hp]
    exact (proj11Hom g).symm_apply_apply p
  have hconj_pt (k : Fin 11) (p : Fin 11) (htk : proj11Hom t k = p)
      (hp : proj11Hom (g⁻¹ * h) p = p) :
      proj11Hom (t⁻¹ * (g⁻¹ * h) * t) k = k := by
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, htk, hp, ← htk]
    exact (proj11Hom t).symm_apply_apply k
  have h1 : t⁻¹ * (g⁻¹ * h) * t = 1 :=
    eq_one_of_proj11_fix_base4
      (hconj_pt 0 p₀ ht0 (hfix_pt p₀ e0))
      (hconj_pt 3 p₁ ht3 (hfix_pt p₁ e1))
      (hconj_pt 1 p₂ ht1 (hfix_pt p₂ e2))
      (hconj_pt 8 p₃ ht8 (hfix_pt p₃ e3))
  have h2 : g⁻¹ * h = 1 := by
    calc
      g⁻¹ * h = t * (t⁻¹ * (g⁻¹ * h) * t) * t⁻¹ := by group
      _ = t * 1 * t⁻¹ := by rw [h1]
      _ = 1 := by group
  exact inv_mul_eq_one.mp h2

/-! ### 2. Centralizer of `g8Elem ^ 2` and `g8Elem` -/

private def p42Perm : Equiv.Perm (Fin 6) where
  toFun := ![5, 0, 1, 4, 3, 2]
  invFun := ![1, 2, 5, 4, 3, 0]
  left_inv := by decide
  right_inv := by decide

private theorem centralizer_p42_subset_zpowers {σ : Equiv.Perm (Fin 6)}
    (hσ_alt : σ ∈ alternatingGroup (Fin 6))
    (hcomm : σ * p42Perm = p42Perm * σ) :
    ∃ k : Fin 4, σ = p42Perm ^ k.1 := by
  have hcomm_apply : ∀ j : Fin 6, σ (p42Perm j) = p42Perm (σ j) := fun j ↦ by
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hcomm j
  have hsq : ∀ j : Fin 6, σ ((p42Perm ^ 2) j) = (p42Perm ^ 2) (σ j) := fun j ↦ by
    simp only [sq, Equiv.Perm.mul_apply, hcomm_apply]
  have h0_mem : σ 0 = 0 ∨ σ 0 = 5 ∨ σ 0 = 2 ∨ σ 0 = 1 := by
    have hnot : (p42Perm ^ 2) 0 ≠ 0 := by decide
    have hneq : (p42Perm ^ 2) (σ 0) ≠ σ 0 := by
      rw [← hsq 0]
      exact fun heq ↦ hnot (σ.injective heq)
    have hnot3 : σ 0 ≠ 3 := fun e ↦ by rw [e] at hneq; exact hneq (by decide)
    have hnot4 : σ 0 ≠ 4 := fun e ↦ by rw [e] at hneq; exact hneq (by decide)
    have hcases : ∀ y : Fin 6, y ≠ 3 → y ≠ 4 → y = 0 ∨ y = 5 ∨ y = 2 ∨ y = 1 := by decide
    exact hcases (σ 0) hnot3 hnot4
  have hk : ∃ k : Fin 4, (p42Perm ^ k.1) 0 = σ 0 := by
    rcases h0_mem with h | h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨2, by rw [h]; decide⟩
    · exact ⟨3, by rw [h]; decide⟩
  obtain ⟨k, hk0⟩ := hk
  refine ⟨k, ?_⟩
  let τ : Equiv.Perm (Fin 6) := (p42Perm ^ k.1)⁻¹ * σ
  have hp42_alt : p42Perm ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide +kernel
  have hτ_alt : τ ∈ alternatingGroup (Fin 6) :=
    mul_mem (inv_mem (pow_mem hp42_alt k.1)) hσ_alt
  have hτ_comm : ∀ j : Fin 6, τ (p42Perm j) = p42Perm (τ j) := by
    have hpow : (p42Perm ^ k.1)⁻¹ * p42Perm = p42Perm * (p42Perm ^ k.1)⁻¹ := by
      have : p42Perm ^ k.1 * p42Perm = p42Perm * p42Perm ^ k.1 := Commute.pow_self p42Perm k.1
      calc
        (p42Perm ^ k.1)⁻¹ * p42Perm =
            (p42Perm ^ k.1)⁻¹ * (p42Perm * p42Perm ^ k.1) * (p42Perm ^ k.1)⁻¹ := by group
        _ = (p42Perm ^ k.1)⁻¹ * (p42Perm ^ k.1 * p42Perm) * (p42Perm ^ k.1)⁻¹ := by rw [this]
        _ = p42Perm * (p42Perm ^ k.1)⁻¹ := by group
    intro j
    calc
      τ (p42Perm j) = (p42Perm ^ k.1)⁻¹ (σ (p42Perm j)) := rfl
      _ = (p42Perm ^ k.1)⁻¹ (p42Perm (σ j)) := by rw [hcomm_apply]
      _ = p42Perm ((p42Perm ^ k.1)⁻¹ (σ j)) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hpow (σ j)
      _ = p42Perm (τ j) := rfl
  have hτ0 : τ 0 = 0 := by
    change (p42Perm ^ k.1)⁻¹ (σ 0) = 0
    rw [← hk0]
    exact (p42Perm ^ k.1).symm_apply_apply 0
  have hτ5 : τ 5 = 5 := by
    have h : p42Perm 0 = 5 := by decide
    rw [← h, hτ_comm 0, hτ0, h]
  have hτ2 : τ 2 = 2 := by
    have h : p42Perm 5 = 2 := by decide
    rw [← h, hτ_comm 5, hτ5, h]
  have hτ1 : τ 1 = 1 := by
    have h : p42Perm 2 = 1 := by decide
    rw [← h, hτ_comm 2, hτ2, h]
  have hτ3 : τ 3 = 3 ∨ τ 3 = 4 := by
    have hne0 : τ 3 ≠ 0 := fun e ↦ (by decide : (3 : Fin 6) ≠ 0) (τ.injective (e.trans hτ0.symm))
    have hne1 : τ 3 ≠ 1 := fun e ↦ (by decide : (3 : Fin 6) ≠ 1) (τ.injective (e.trans hτ1.symm))
    have hne2 : τ 3 ≠ 2 := fun e ↦ (by decide : (3 : Fin 6) ≠ 2) (τ.injective (e.trans hτ2.symm))
    have hne5 : τ 3 ≠ 5 := fun e ↦ (by decide : (3 : Fin 6) ≠ 5) (τ.injective (e.trans hτ5.symm))
    have hcases : ∀ y : Fin 6, y ≠ 0 → y ≠ 1 → y ≠ 2 → y ≠ 5 → y = 3 ∨ y = 4 := by decide
    exact hcases (τ 3) hne0 hne1 hne2 hne5
  rcases hτ3 with hτ3 | hτ3
  · have hτ4 : τ 4 = 4 := by
      have h : p42Perm 3 = 4 := by decide
      rw [← h, hτ_comm 3, hτ3, h]
    have hτ1_eq : τ = 1 := by
      ext j
      fin_cases j <;> simp [hτ0, hτ1, hτ2, hτ3, hτ4, hτ5]
    exact (inv_mul_eq_one.mp hτ1_eq).symm
  · have hτ4 : τ 4 = 3 := by
      have h : p42Perm 3 = 4 := by decide
      have h' : p42Perm 4 = 3 := by decide
      rw [← h, hτ_comm 3, hτ3, h']
    have hτ_swap : τ = Equiv.swap 3 4 := by
      ext j
      fin_cases j <;> simp [hτ0, hτ1, hτ2, hτ3, hτ4, hτ5, Equiv.swap_apply_def]
    exfalso
    rw [Equiv.Perm.mem_alternatingGroup, hτ_swap, Equiv.Perm.sign_swap (by decide)] at hτ_alt
    revert hτ_alt
    decide

/-- The centralizer of `g8Elem ^ 2` in `M22` has cardinality at most `8`. -/
theorem centralizer_g8Elem_sq_card_le :
    Nat.card (Subgroup.centralizer {g8Elem ^ 2}) ≤ 8 := by
  let C : Subgroup M22 := Subgroup.centralizer {g8Elem ^ 2}
  let S : Subgroup M22 := MulAction.stabilizer M22 (0 : Fin 22)
  let CS : Subgroup M22 := C ⊓ S
  have hg8_mem : g8Elem ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (Commute.pow_self g8Elem 2).eq.symm
  have hg8sq_stab : g8Elem ^ 2 ∈ S := by
    change (g8Elem.1 ^ 2) 0 = 0
    exact (g8Elem_sq_fix_iff 0).mpr (Or.inl rfl)
  let f : C → CS × Bool := fun h ↦
    if h0 : h.1.1 0 = 0 then (⟨h.1, h.2, h0⟩, false)
    else (⟨g8Elem⁻¹ * h.1, C.mul_mem (inv_mem hg8_mem) h.2, by
      have hfix : (g8Elem.1 ^ 2) (h.1.1 0) = h.1.1 0 := by
        have hcomm : g8Elem ^ 2 * h.1 = h.1 * g8Elem ^ 2 :=
          Subgroup.mem_centralizer_iff.mp h.2 (g8Elem ^ 2) rfl
        have hev := DFunLike.congr_fun (congrArg Subtype.val hcomm) 0
        have h00 : (g8Elem.1 ^ 2) 0 = 0 := hg8sq_stab
        simpa [Subgroup.coe_mul, Subgroup.coe_pow, Equiv.Perm.mul_apply, h00] using hev
      have h01 : h.1.1 0 = 0 ∨ h.1.1 0 = 1 := (g8Elem_sq_fix_iff (h.1.1 0)).mp hfix
      have h1 : h.1.1 0 = 1 := h01.resolve_left h0
      change (g8Elem⁻¹ * h.1).1 0 = 0
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, h1, ← g8Elem_apply_zero,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩, true)
  have hf_inj : Function.Injective f := by
    intro h₁ h₂ heq
    dsimp only [f] at heq
    split_ifs at heq with h10 h20
    · exact Subtype.ext (congrArg (fun p : CS × Bool ↦ p.1.1) heq)
    · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at heq
    · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false] at heq
    · exact Subtype.ext (mul_left_cancel (congrArg (fun p : CS × Bool ↦ p.1.1) heq))
  have hC_le : Nat.card C ≤ Nat.card CS * 2 := by
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    calc
      Nat.card C ≤ Nat.card (CS × Bool) := Nat.card_le_card_of_injective f hf_inj
      _ = Nat.card CS * 2 := by rw [Nat.card_prod, hbool]
  let g₀ : S := ⟨g8Elem ^ 2, hg8sq_stab⟩
  have hpi₀ : (stab0ToA6Hom g₀).1 = p42Perm := by
    refine Equiv.Perm.ext fun j ↦ BSet_injective' ?_
    rw [← stab0ToA6Hom_image_BSet g₀ j, BSet_eq_localBSet, BSet_eq_localBSet]
    change (localBSet j).image ((g8Elem ^ 2 : M22) : Equiv.Perm (Fin 22)) = localBSet (p42Perm j)
    rw [g8Elem_def, wordToM22_pow_coe]
    revert j
    decide +kernel
  have hCS_ex (h : CS) : ∃ k : Fin 4, (stab0ToA6Hom ⟨h.1, h.2.2⟩).1 = p42Perm ^ k.1 :=
    centralizer_p42_subset_zpowers (stab0ToA6Hom ⟨h.1, h.2.2⟩).2 (by
      have hc : h.1 * g8Elem ^ 2 = g8Elem ^ 2 * h.1 :=
        (Subgroup.mem_centralizer_iff.mp h.2.1 (g8Elem ^ 2) rfl).symm
      have hcS : (⟨h.1, h.2.2⟩ : S) * g₀ = g₀ * ⟨h.1, h.2.2⟩ := Subtype.ext hc
      have hcP := congrArg (fun z ↦ z.1) (congrArg stab0ToA6Hom hcS)
      simpa [map_mul, hpi₀] using hcP)
  let idxCS : CS → Fin 4 := fun h ↦ Classical.choose (hCS_ex h)
  have hidxCS (h : CS) : (stab0ToA6Hom ⟨h.1, h.2.2⟩).1 = p42Perm ^ (idxCS h).1 :=
    Classical.choose_spec (hCS_ex h)
  have hCS_inj : Function.Injective idxCS := by
    intro h₁ h₂ hk
    have heqA : stab0ToA6Hom ⟨h₁.1, h₁.2.2⟩ = stab0ToA6Hom ⟨h₂.1, h₂.2.2⟩ := by
      apply Subtype.ext
      rw [hidxCS h₁, hidxCS h₂, hk]
    have heqS := stab0ToA6Hom_injective heqA
    exact Subtype.ext (congrArg (fun z : S ↦ z.1) heqS)
  have hCS_le : Nat.card CS ≤ 4 := by
    calc
      Nat.card CS ≤ Nat.card (Fin 4) := Nat.card_le_card_of_injective _ hCS_inj
      _ = 4 := Nat.card_fin 4
  change Nat.card C ≤ 8
  omega

/-- The centralizer of `g8Elem` in `M22` equals the cyclic subgroup `⟨g8Elem⟩`. -/
theorem centralizer_g8Elem_eq_zpowers :
    Subgroup.centralizer {g8Elem} = Subgroup.zpowers g8Elem := by
  have hle1 : Subgroup.zpowers g8Elem ≤ Subgroup.centralizer {g8Elem} := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rfl
  have hle2 : Subgroup.centralizer {g8Elem} ≤ Subgroup.centralizer {g8Elem ^ 2} := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hxg : g8Elem * x = x * g8Elem := hx g8Elem rfl
    rw [sq, mul_assoc, hxg, ← mul_assoc, hxg, mul_assoc]
  have hcard_le :
      Nat.card (Subgroup.centralizer {g8Elem}) ≤ Nat.card (Subgroup.zpowers g8Elem) := by
    rw [Nat.card_zpowers, orderOf_g8Elem]
    exact (Nat.card_le_card_of_injective (Subgroup.inclusion hle2)
      (Subgroup.inclusion_injective hle2)).trans centralizer_g8Elem_sq_card_le
  have hset : (Subgroup.centralizer {g8Elem} : Set M22) = (Subgroup.zpowers g8Elem : Set M22) :=
    (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle1 hcard_le).symm
  exact SetLike.coe_injective hset

/-! ### 3. The 10 canonical conjugacy class representatives -/

/-- Canonical representative of conjugacy class `2A` in `M22`. -/
def rep2A : M22 := wordToM22 "abaBAbaBAB"

/-- Canonical representative of conjugacy class `3A` in `M22`. -/
def rep3A : M22 := wordToM22 "BAbAbAA"

/-- Canonical representative of conjugacy class `4A` in `M22`. -/
def rep4A : M22 := g8Elem ^ 2

/-- Canonical representative of conjugacy class `5A` in `M22`. -/
def rep5A : M22 := wordToM22 "aBAABABB"

/-- Canonical representative of conjugacy class `6A` in `M22`. -/
def rep6A : M22 := wordToM22 "babaBabba"

/-- Canonical representative of conjugacy class `8A` in `M22`. -/
def rep8A : M22 := g8Elem

/-- Canonical representative of conjugacy class `8B` in `M22`. -/
def rep8B : M22 := g8Elem⁻¹

/-- Canonical representative of conjugacy class `11A` in `M22`. -/
def rep11A : M22 := paElem

/-- Canonical representative of conjugacy class `11B` in `M22`. -/
def rep11B : M22 := paElem⁻¹

theorem rep2A_def : rep2A = wordToM22 "abaBAbaBAB" := by rw [rep2A]
theorem rep3A_def : rep3A = wordToM22 "BAbAbAA" := by rw [rep3A]
theorem rep4A_def : rep4A = g8Elem ^ 2 := by rw [rep4A]
theorem rep5A_def : rep5A = wordToM22 "aBAABABB" := by rw [rep5A]
theorem rep6A_def : rep6A = wordToM22 "babaBabba" := by rw [rep6A]
theorem rep8A_def : rep8A = g8Elem := by rw [rep8A]
theorem rep8B_def : rep8B = g8Elem⁻¹ := by rw [rep8B]
theorem rep11A_def : rep11A = paElem := by rw [rep11A]
theorem rep11B_def : rep11B = paElem⁻¹ := by rw [rep11B]

private theorem wordToM22_pow_eq_one_iff (w : String) (n : ℕ) :
    wordToM22 w ^ n = 1 ↔ localWordToPerm w ^ n = 1 := by
  rw [← Subtype.coe_inj, Subgroup.coe_pow, Subgroup.coe_one, coe_wordToM22]

theorem orderOf_rep2A : orderOf rep2A = 2 := by
  rw [rep2A_def, orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [wordToM22_pow_eq_one_iff]; decide +kernel
  · rw [ne_eq, wordToM22_pow_eq_one_iff]; interval_cases m; decide +kernel

theorem orderOf_rep3A : orderOf rep3A = 3 := by
  rw [rep3A_def, orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [wordToM22_pow_eq_one_iff]; decide +kernel
  · rw [ne_eq, wordToM22_pow_eq_one_iff]; interval_cases m <;> decide +kernel

theorem orderOf_rep4A : orderOf rep4A = 4 := by
  rw [rep4A_def, orderOf_pow_of_dvd (by decide) (by rw [orderOf_g8Elem]; decide), orderOf_g8Elem]

theorem orderOf_rep5A : orderOf rep5A = 5 := by
  rw [rep5A_def, orderOf_eq_iff (by decide : 0 < 5)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [wordToM22_pow_eq_one_iff]; decide +kernel
  · rw [ne_eq, wordToM22_pow_eq_one_iff]; interval_cases m <;> decide +kernel

theorem orderOf_rep6A : orderOf rep6A = 6 := by
  rw [rep6A_def, orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [wordToM22_pow_eq_one_iff]; decide +kernel
  · rw [ne_eq, wordToM22_pow_eq_one_iff]; interval_cases m <;> decide +kernel

theorem orderOf_rep8A : orderOf rep8A = 8 := by
  rw [rep8A_def, orderOf_g8Elem]

theorem orderOf_rep8B : orderOf rep8B = 8 := by
  rw [rep8B_def, orderOf_inv, orderOf_g8Elem]

theorem orderOf_rep11A : orderOf rep11A = 11 := by
  rw [rep11A_def, paElem_eq_wordToM22, orderOf_eq_iff (by decide : 0 < 11)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · rw [wordToM22_pow_eq_one_iff]; decide +kernel
  · rw [ne_eq, wordToM22_pow_eq_one_iff]; interval_cases m <;> decide +kernel

theorem orderOf_rep11B : orderOf rep11B = 11 := by
  rw [rep11B_def, orderOf_inv, ← rep11A_def, orderOf_rep11A]

private theorem proj11_comm_of_mem_centralizer {r x : M22}
    (hx : x ∈ Subgroup.centralizer {r}) (k : Fin 11) :
    proj11Hom x (proj11Hom r k) = proj11Hom r (proj11Hom x k) := by
  have hc : r * x = x * r := Subgroup.mem_centralizer_iff.mp hx r rfl
  have hp := congrArg proj11Hom hc
  simpa [map_mul, Equiv.Perm.mul_apply] using (DFunLike.congr_fun hp k).symm

private theorem centralizer_singleton_inv (g : M22) :
    Subgroup.centralizer {g⁻¹} = Subgroup.centralizer {g} := by
  ext x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    calc
      g * x = g * (x * g⁻¹ * g) := by group
      _ = g * (g⁻¹ * x * g) := by rw [h]
      _ = x * g := by group
  · intro h
    calc
      g⁻¹ * x = g⁻¹ * (x * g * g⁻¹) := by group
      _ = g⁻¹ * (g * x * g⁻¹) := by rw [← h]
      _ = x * g⁻¹ := by group

private def fin3Triples : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private theorem card_fin3Triples : fin3Triples.card = 6 := by decide +kernel

private def idx2A (y : Fin 11) : Fin 3 :=
  match y.1 with
  | 6 => 0
  | 8 => 1
  | _ => 2

/-- Upper bound `≤ 48` on the centralizer of `rep2A` in `M22`. -/
theorem centralizer_rep2A_card_le :
    Nat.card (Subgroup.centralizer {rep2A}) ≤ 48 := by
  have hfix : ∀ y : Fin 11, proj11Hom rep2A y = y ↔ y = 6 ∨ y = 8 ∨ y = 9 := by
    intro y
    rw [rep2A_def, proj11Hom_apply_eq, coe_wordToM22]
    revert y; decide +kernel
  have hne68 : (6 : Fin 11) ≠ 8 := by decide
  have hne69 : (6 : Fin 11) ≠ 9 := by decide
  have hne60 : (6 : Fin 11) ≠ 0 := by decide
  have hne89 : (8 : Fin 11) ≠ 9 := by decide
  have hne80 : (8 : Fin 11) ≠ 0 := by decide
  have hne90 : (9 : Fin 11) ≠ 0 := by decide
  let S₀ : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 7, 10}
  have hS₀_card : S₀.card = 8 := by decide
  have hfix_pres (x : Subgroup.centralizer {rep2A}) (y : Fin 11)
      (hy : y = 6 ∨ y = 8 ∨ y = 9) :
      proj11Hom x.1 y = 6 ∨ proj11Hom x.1 y = 8 ∨ proj11Hom x.1 y = 9 := by
    rw [← hfix, ← proj11_comm_of_mem_centralizer x.2, (hfix y).mpr hy]
  have h0_mem (x : Subgroup.centralizer {rep2A}) : proj11Hom x.1 0 ∈ S₀ := by
    have hnot : proj11Hom rep2A 0 ≠ 0 := by rw [ne_eq, hfix]; decide
    have hnot' : proj11Hom rep2A (proj11Hom x.1 0) ≠ proj11Hom x.1 0 := by
      rw [← proj11_comm_of_mem_centralizer x.2]
      exact fun heq ↦ hnot ((proj11Hom x.1).injective heq)
    have hx0 := mt (hfix (proj11Hom x.1 0)).mpr hnot'
    have hcov : ∀ y : Fin 11, ¬(y = 6 ∨ y = 8 ∨ y = 9) → y ∈ S₀ := by decide
    exact hcov (proj11Hom x.1 0) hx0
  let f : Subgroup.centralizer {rep2A} → fin3Triples × S₀ := fun x ↦
    (⟨(idx2A (proj11Hom x.1 6), idx2A (proj11Hom x.1 8), idx2A (proj11Hom x.1 9)), by
      have h6 := hfix_pres x 6 (Or.inl rfl)
      have h8 := hfix_pres x 8 (Or.inr (Or.inl rfl))
      have h9 := hfix_pres x 9 (Or.inr (Or.inr rfl))
      have d68 : proj11Hom x.1 6 ≠ proj11Hom x.1 8 := (proj11Hom x.1).injective.ne hne68
      have d69 : proj11Hom x.1 6 ≠ proj11Hom x.1 9 := (proj11Hom x.1).injective.ne hne69
      have d89 : proj11Hom x.1 8 ≠ proj11Hom x.1 9 := (proj11Hom x.1).injective.ne hne89
      simp only [fin3Triples, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h6 with h6 | h6 | h6 <;> rcases h8 with h8 | h8 | h8 <;>
        rcases h9 with h9 | h9 | h9 <;> simp_all [idx2A]⟩,
     ⟨proj11Hom x.1 0, h0_mem x⟩)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have hf1 := congrArg (fun p ↦ p.1.1.1) heq
    have hf2 := congrArg (fun p ↦ p.1.1.2.1) heq
    have hf3 := congrArg (fun p ↦ p.1.1.2.2) heq
    have hf0 := congrArg (fun p ↦ p.2.1) heq
    have inj2A : ∀ a b : Fin 11,
        (a = 6 ∨ a = 8 ∨ a = 9) → (b = 6 ∨ b = 8 ∨ b = 9) → idx2A a = idx2A b → a = b := by
      decide +kernel
    apply Subtype.ext
    refine eq_of_proj11_eq_four hne68 hne69 hne60 hne89 hne80 hne90 ?_ ?_ ?_ hf0
    · exact inj2A _ _ (hfix_pres x₁ 6 (Or.inl rfl)) (hfix_pres x₂ 6 (Or.inl rfl)) hf1
    · exact inj2A _ _ (hfix_pres x₁ 8 (Or.inr (Or.inl rfl)))
        (hfix_pres x₂ 8 (Or.inr (Or.inl rfl))) hf2
    · exact inj2A _ _ (hfix_pres x₁ 9 (Or.inr (Or.inr rfl)))
        (hfix_pres x₂ 9 (Or.inr (Or.inr rfl))) hf3
  calc
    Nat.card (Subgroup.centralizer {rep2A}) ≤ Nat.card (fin3Triples × S₀) :=
      Nat.card_le_card_of_injective f hf_inj
    _ = 48 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Fintype.card_coe, card_fin3Triples, hS₀_card]

/-- Upper bound `≤ 18` on the centralizer of `rep3A` in `M22`. -/
theorem centralizer_rep3A_card_le :
    Nat.card (Subgroup.centralizer {rep3A}) ≤ 18 := by
  have hfix : ∀ y : Fin 11, proj11Hom rep3A y = y ↔ y = 4 ∨ y = 10 := by
    intro y
    rw [rep3A_def, proj11Hom_apply_eq, coe_wordToM22]
    revert y; decide +kernel
  have hr0 : proj11Hom rep3A 0 = 6 := by
    rw [rep3A_def, proj11Hom_apply_eq, coe_wordToM22]; decide +kernel
  let F₀ : Finset (Fin 11) := {4, 10}
  let S₀ : Finset (Fin 11) := {0, 1, 2, 3, 5, 6, 7, 8, 9}
  have hF₀_card : F₀.card = 2 := by decide
  have hS₀_card : S₀.card = 9 := by decide
  have h4_mem (x : Subgroup.centralizer {rep3A}) : proj11Hom x.1 4 ∈ F₀ := by
    have h4 : proj11Hom rep3A (proj11Hom x.1 4) = proj11Hom x.1 4 := by
      rw [← proj11_comm_of_mem_centralizer x.2, (hfix 4).mpr (Or.inl rfl)]
    rcases (hfix _).mp h4 with h | h <;> simp [F₀, h]
  have h10_mem (x : Subgroup.centralizer {rep3A}) : proj11Hom x.1 10 ∈ F₀ := by
    have h10 : proj11Hom rep3A (proj11Hom x.1 10) = proj11Hom x.1 10 := by
      rw [← proj11_comm_of_mem_centralizer x.2, (hfix 10).mpr (Or.inr rfl)]
    rcases (hfix _).mp h10 with h | h <;> simp [F₀, h]
  have h0_mem (x : Subgroup.centralizer {rep3A}) : proj11Hom x.1 0 ∈ S₀ := by
    have hnot : proj11Hom rep3A 0 ≠ 0 := by rw [hr0]; decide
    have hnot' : proj11Hom rep3A (proj11Hom x.1 0) ≠ proj11Hom x.1 0 := by
      rw [← proj11_comm_of_mem_centralizer x.2]
      exact fun heq ↦ hnot ((proj11Hom x.1).injective heq)
    have hx0 := mt (hfix (proj11Hom x.1 0)).mpr hnot'
    have hcov : ∀ y : Fin 11, ¬(y = 4 ∨ y = 10) → y ∈ S₀ := by decide
    exact hcov (proj11Hom x.1 0) hx0
  let f : Subgroup.centralizer {rep3A} → F₀ × S₀ := fun x ↦
    (⟨proj11Hom x.1 4, h4_mem x⟩, ⟨proj11Hom x.1 0, h0_mem x⟩)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have e4 : proj11Hom x₁.1 4 = proj11Hom x₂.1 4 := congrArg (fun p ↦ p.1.1) heq
    have e0 : proj11Hom x₁.1 0 = proj11Hom x₂.1 0 := congrArg (fun p ↦ p.2.1) heq
    have e10 : proj11Hom x₁.1 10 = proj11Hom x₂.1 10 := by
      have d1 : proj11Hom x₁.1 4 ≠ proj11Hom x₁.1 10 := (proj11Hom x₁.1).injective.ne (by decide)
      have d2 : proj11Hom x₂.1 4 ≠ proj11Hom x₂.1 10 := (proj11Hom x₂.1).injective.ne (by decide)
      have h1_4 := h4_mem x₁; have h1_10 := h10_mem x₁; have h2_10 := h10_mem x₂
      simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at h1_4 h1_10 h2_10
      rw [← e4] at d2
      rcases h1_4 with h | h <;> rcases h1_10 with h1 | h1 <;> rcases h2_10 with h2 | h2 <;>
        simp_all
    have e6 : proj11Hom x₁.1 6 = proj11Hom x₂.1 6 := by
      rw [← hr0, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e0]
    apply Subtype.ext
    exact eq_of_proj11_eq_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) e4 e10 e0 e6
  calc
    Nat.card (Subgroup.centralizer {rep3A}) ≤ Nat.card (F₀ × S₀) :=
      Nat.card_le_card_of_injective f hf_inj
    _ = 18 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Fintype.card_coe, hF₀_card, hS₀_card]

/-- Upper bound `≤ 8` on the centralizer of `rep4A` in `M22`. -/
theorem centralizer_rep4A_card_le :
    Nat.card (Subgroup.centralizer {rep4A}) ≤ 8 := by
  rw [rep4A_def]
  exact centralizer_g8Elem_sq_card_le

private def c5Local : Equiv.Perm (Fin 11) where
  toFun := ![8, 7, 3, 6, 4, 10, 1, 2, 9, 5, 0]
  invFun := ![10, 6, 7, 2, 4, 9, 3, 1, 0, 8, 5]
  left_inv := by decide
  right_inv := by decide

private theorem proj11Hom_rep5A_eq : proj11Hom rep5A = c5Local := by
  refine Equiv.Perm.ext fun k ↦ ?_
  rw [rep5A_def, proj11Hom_apply_eq, coe_wordToM22]
  revert k; decide +kernel

private def swapCycle5Fun (k : Fin 5) (y : Fin 11) : Fin 11 :=
  if y = 4 then 4
  else match (List.finRange 5).find? (fun i ↦ (c5Local ^ i.1) 0 == y) with
  | some i => (c5Local ^ (k.1 + i.1)) 1
  | none =>
    let j := ((List.finRange 5).find? (fun j ↦ (c5Local ^ j.1) 1 == y)).getD 0
    (c5Local ^ ((5 - k.1 + j.1) % 5)) 0

private def swapCycle5 (k : Fin 5) : Equiv.Perm (Fin 11) where
  toFun := swapCycle5Fun k
  invFun := swapCycle5Fun k
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

private theorem sign_swapCycle5 (k : Fin 5) :
    Equiv.Perm.sign (swapCycle5 k) = -1 := by
  revert k; decide +kernel

/-- Upper bound `≤ 5` on the centralizer of `rep5A` in `M22`. -/
theorem centralizer_rep5A_card_le :
    Nat.card (Subgroup.centralizer {rep5A}) ≤ 5 := by
  let C₁ : Finset (Fin 11) := {0, 8, 9, 5, 10}
  have hC₁_card : C₁.card = 5 := by decide
  have hpow5_mem (π : Equiv.Perm (Fin 11)) (hcomm : π * c5Local = c5Local * π) :
      π 4 = 4 ∧ (∀ n : ℕ, π ((c5Local ^ n) 0) = (c5Local ^ n) (π 0)) ∧
        (∀ n : ℕ, π ((c5Local ^ n) 1) = (c5Local ^ n) (π 1)) := by
    have hcomm_n : ∀ n : ℕ, π * c5Local ^ n = c5Local ^ n * π := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          π * c5Local ^ (n + 1) = (π * c5Local ^ n) * c5Local := by group
          _ = c5Local ^ n * (π * c5Local) := by rw [ih]; group
          _ = c5Local ^ (n + 1) * π := by rw [hcomm]; group
    have h4 : c5Local (π 4) = π 4 := by
      have h1 : c5Local 4 = 4 := by decide
      have hev := DFunLike.congr_fun hcomm 4
      simpa [Equiv.Perm.mul_apply, h1] using hev.symm
    have hfix4 : ∀ y : Fin 11, c5Local y = y → y = 4 := by decide +kernel
    refine ⟨hfix4 _ h4, fun n ↦ ?_, fun n ↦ ?_⟩
    · simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun (hcomm_n n) 0
    · simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun (hcomm_n n) 1
  have h0_in_C1 (x : Subgroup.centralizer {rep5A}) : proj11Hom x.1 0 ∈ C₁ := by
    by_contra hnot
    have hcomm : proj11Hom x.1 * c5Local = c5Local * proj11Hom x.1 := by
      refine Equiv.Perm.ext fun k ↦ ?_
      simp only [Equiv.Perm.mul_apply, ← proj11Hom_rep5A_eq]
      exact proj11_comm_of_mem_centralizer x.2 k
    obtain ⟨h4, h0p, h1p⟩ := hpow5_mem _ hcomm
    have hne4 : proj11Hom x.1 0 ≠ 4 := fun e ↦ by
      have := (proj11Hom x.1).injective (e.trans h4.symm)
      revert this; decide
    have hx0_C2 : ∃ k : Fin 5, proj11Hom x.1 0 = (c5Local ^ k.1) 1 := by
      have hcov : ∀ y : Fin 11, y ≠ 4 → y ∉ C₁ → ∃ k : Fin 5, y = (c5Local ^ k.1) 1 := by
        decide +kernel
      exact hcov _ hne4 hnot
    obtain ⟨k, hk⟩ := hx0_C2
    have h1_C1 : ∃ m : Fin 5, proj11Hom x.1 1 = (c5Local ^ m.1) 0 := by
      have hx1_not_C2 : ∀ j : Fin 5, proj11Hom x.1 1 ≠ (c5Local ^ j.1) 1 := by
        intro j heq
        let d := (j.1 + 5 - k.1) % 5
        have hc5_shift : ∀ (k j : Fin 5),
            (c5Local ^ ((j.1 + 5 - k.1) % 5)) ((c5Local ^ k.1) 1) = (c5Local ^ j.1) 1 := by
          decide +kernel
        have hmem_im : proj11Hom x.1 1 = proj11Hom x.1 ((c5Local ^ d) 0) := by
          rw [h0p d, hk, hc5_shift k j, heq]
        have heq_in := (proj11Hom x.1).injective hmem_im
        have hdisj : ∀ i : Fin 5, (1 : Fin 11) ≠ (c5Local ^ i.1) 0 := by decide +kernel
        exact hdisj ⟨d, Nat.mod_lt _ (by decide)⟩ heq_in
      have hcov2 : ∀ y : Fin 11, y ≠ 4 → (∀ j : Fin 5, y ≠ (c5Local ^ j.1) 1) →
          ∃ m : Fin 5, y = (c5Local ^ m.1) 0 := by
        decide +kernel
      have hne4' : proj11Hom x.1 1 ≠ 4 := fun e ↦ by
        have := (proj11Hom x.1).injective (e.trans h4.symm)
        revert this; decide
      exact hcov2 _ hne4' hx1_not_C2
    obtain ⟨m, hm⟩ := h1_C1
    let r : Fin 5 := ⟨(3 * (k.1 + m.1)) % 5, Nat.mod_lt _ (by decide)⟩
    let s : Fin 5 := ⟨(k.1 + 5 - r.1) % 5, Nat.mod_lt _ (by decide)⟩
    let y : M22 := x.1 * (rep5A⁻¹) ^ r.1
    have hc5_inv_pow : ∀ (a : Fin 5), c5Local⁻¹ ^ a.1 = c5Local ^ ((5 - a.1) % 5) := by
      decide +kernel
    have hy_eq : proj11Hom y = swapCycle5 s := by
      have hy_pi : proj11Hom y = proj11Hom x.1 * c5Local ^ ((5 - r.1) % 5) := by
        rw [map_mul, map_pow, map_inv, proj11Hom_rep5A_eq, hc5_inv_pow r]
      have hagree0 : ∀ i : Fin 5,
          proj11Hom y ((c5Local ^ i.1) 0) = swapCycle5 s ((c5Local ^ i.1) 0) := by
        intro i
        rw [hy_pi, Equiv.Perm.mul_apply]
        have hcombine : ∀ (a b : Fin 5),
            (c5Local ^ ((5 - a.1) % 5)) ((c5Local ^ b.1) 0) =
              (c5Local ^ (((5 - a.1) % 5 + b.1))) 0 := fun a b ↦ by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
        rw [hcombine r i, h0p, hk]
        have hcheck0 : ∀ (k m i : Fin 5),
            let r' := (3 * (k.1 + m.1)) % 5
            let s' : Fin 5 := ⟨(k.1 + 5 - r') % 5, Nat.mod_lt _ (by decide)⟩
            (c5Local ^ ((5 - r') % 5 + i.1)) ((c5Local ^ k.1) 1) =
              swapCycle5 s' ((c5Local ^ i.1) 0) := by
          decide +kernel
        exact hcheck0 k m i
      have hagree1 : ∀ j : Fin 5,
          proj11Hom y ((c5Local ^ j.1) 1) = swapCycle5 s ((c5Local ^ j.1) 1) := by
        intro j
        rw [hy_pi, Equiv.Perm.mul_apply]
        have hcombine : ∀ (a b : Fin 5),
            (c5Local ^ ((5 - a.1) % 5)) ((c5Local ^ b.1) 1) =
              (c5Local ^ (((5 - a.1) % 5 + b.1))) 1 := fun a b ↦ by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
        rw [hcombine r j, h1p, hm]
        have hcheck1 : ∀ (k m j : Fin 5),
            let r' := (3 * (k.1 + m.1)) % 5
            let s' : Fin 5 := ⟨(k.1 + 5 - r') % 5, Nat.mod_lt _ (by decide)⟩
            (c5Local ^ ((5 - r') % 5 + j.1)) ((c5Local ^ m.1) 0) =
              swapCycle5 s' ((c5Local ^ j.1) 1) := by
          decide +kernel
        exact hcheck1 k m j
      have hagree4 : proj11Hom y 4 = swapCycle5 s 4 := by
        rw [hy_pi, Equiv.Perm.mul_apply]
        have hf4 : ∀ a : Fin 5, (c5Local ^ ((5 - a.1) % 5)) 4 = 4 := by decide +kernel
        have hs4 : ∀ a : Fin 5, swapCycle5 a 4 = 4 := by decide +kernel
        rw [hf4 r, h4, hs4 s]
      have hcover11 : ∀ z : Fin 11,
          z = 4 ∨ (∃ i : Fin 5, z = (c5Local ^ i.1) 0) ∨
            (∃ j : Fin 5, z = (c5Local ^ j.1) 1) := by
        decide +kernel
      refine Equiv.Perm.ext fun z ↦ ?_
      rcases hcover11 z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hagree4
      · exact hagree0 i
      · exact hagree1 j
    have halt : proj11Hom y ∈ alternatingGroup (Fin 11) := proj11Hom_mem_alternatingGroup y
    rw [Equiv.Perm.mem_alternatingGroup, hy_eq, sign_swapCycle5 s] at halt
    revert halt; decide
  let f : Subgroup.centralizer {rep5A} → C₁ := fun x ↦ ⟨proj11Hom x.1 0, h0_in_C1 x⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have e0 : proj11Hom x₁.1 0 = proj11Hom x₂.1 0 := congrArg Subtype.val heq
    have e4 : proj11Hom x₁.1 4 = proj11Hom x₂.1 4 := by
      have hcomm1 : proj11Hom x₁.1 * c5Local = c5Local * proj11Hom x₁.1 := by
        refine Equiv.Perm.ext fun k ↦ ?_
        simp only [Equiv.Perm.mul_apply, ← proj11Hom_rep5A_eq]
        exact proj11_comm_of_mem_centralizer x₁.2 k
      have hcomm2 : proj11Hom x₂.1 * c5Local = c5Local * proj11Hom x₂.1 := by
        refine Equiv.Perm.ext fun k ↦ ?_
        simp only [Equiv.Perm.mul_apply, ← proj11Hom_rep5A_eq]
        exact proj11_comm_of_mem_centralizer x₂.2 k
      exact ((hpow5_mem _ hcomm1).1).trans ((hpow5_mem _ hcomm2).1).symm
    have h8 : proj11Hom rep5A 0 = 8 := by rw [proj11Hom_rep5A_eq]; decide
    have h9 : proj11Hom rep5A 8 = 9 := by rw [proj11Hom_rep5A_eq]; decide
    have e8 : proj11Hom x₁.1 8 = proj11Hom x₂.1 8 := by
      rw [← h8, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e0]
    have e9 : proj11Hom x₁.1 9 = proj11Hom x₂.1 9 := by
      rw [← h9, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e8]
    apply Subtype.ext
    exact eq_of_proj11_eq_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) e4 e0 e8 e9
  calc
    Nat.card (Subgroup.centralizer {rep5A}) ≤ Nat.card C₁ :=
      Nat.card_le_card_of_injective f hf_inj
    _ = 5 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hC₁_card]

private def c6Local : Equiv.Perm (Fin 11) where
  toFun := ![5, 3, 8, 7, 2, 0, 10, 1, 9, 6, 4]
  invFun := ![5, 7, 4, 1, 10, 0, 9, 3, 2, 8, 6]
  left_inv := by decide
  right_inv := by decide

private theorem proj11Hom_rep6A_eq : proj11Hom rep6A = c6Local := by
  refine Equiv.Perm.ext fun k ↦ ?_
  rw [rep6A_def, proj11Hom_apply_eq, coe_wordToM22]
  revert k; decide +kernel

/-- Upper bound `≤ 6` on the centralizer of `rep6A` in `M22`. -/
theorem centralizer_rep6A_card_le :
    Nat.card (Subgroup.centralizer {rep6A}) ≤ 6 := by
  let C₆ : Finset (Fin 11) := {2, 8, 9, 6, 10, 4}
  have hC₆_card : C₆.card = 6 := by decide
  have hc6_char : ∀ z : Fin 11, (c6Local ^ 2) z ≠ z ∧ (c6Local ^ 3) z ≠ z ↔ z ∈ C₆ := by
    decide +kernel
  have h2_mem (x : Subgroup.centralizer {rep6A}) : proj11Hom x.1 2 ∈ C₆ := by
    have hcomm : proj11Hom x.1 * c6Local = c6Local * proj11Hom x.1 := by
      refine Equiv.Perm.ext fun k ↦ ?_
      simp only [Equiv.Perm.mul_apply, ← proj11Hom_rep6A_eq]
      exact proj11_comm_of_mem_centralizer x.2 k
    have h1 : ∀ j, proj11Hom x.1 (c6Local j) = c6Local (proj11Hom x.1 j) := fun j ↦ by
      simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hcomm j
    have hcomm2 : ∀ k, proj11Hom x.1 ((c6Local ^ 2) k) = (c6Local ^ 2) (proj11Hom x.1 k) :=
      fun k ↦ by simp only [sq, Equiv.Perm.mul_apply, h1]
    have hcomm3 : ∀ k, proj11Hom x.1 ((c6Local ^ 3) k) = (c6Local ^ 3) (proj11Hom x.1 k) :=
      fun k ↦ by simp only [pow_three, Equiv.Perm.mul_apply, h1]
    have h2in : (c6Local ^ 2) 2 ≠ 2 ∧ (c6Local ^ 3) 2 ≠ 2 := (hc6_char 2).mpr (by decide)
    rw [← hc6_char]
    refine ⟨?_, ?_⟩
    · rw [← hcomm2]; exact fun heq ↦ h2in.1 ((proj11Hom x.1).injective heq)
    · rw [← hcomm3]; exact fun heq ↦ h2in.2 ((proj11Hom x.1).injective heq)
  let f : Subgroup.centralizer {rep6A} → C₆ := fun x ↦ ⟨proj11Hom x.1 2, h2_mem x⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have e2 : proj11Hom x₁.1 2 = proj11Hom x₂.1 2 := congrArg Subtype.val heq
    have h8 : proj11Hom rep6A 2 = 8 := by rw [proj11Hom_rep6A_eq]; decide
    have h9 : proj11Hom rep6A 8 = 9 := by rw [proj11Hom_rep6A_eq]; decide
    have h6 : proj11Hom rep6A 9 = 6 := by rw [proj11Hom_rep6A_eq]; decide
    have e8 : proj11Hom x₁.1 8 = proj11Hom x₂.1 8 := by
      rw [← h8, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e2]
    have e9 : proj11Hom x₁.1 9 = proj11Hom x₂.1 9 := by
      rw [← h9, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e8]
    have e6 : proj11Hom x₁.1 6 = proj11Hom x₂.1 6 := by
      rw [← h6, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e9]
    apply Subtype.ext
    exact eq_of_proj11_eq_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) e2 e8 e9 e6
  calc
    Nat.card (Subgroup.centralizer {rep6A}) ≤ Nat.card C₆ :=
      Nat.card_le_card_of_injective f hf_inj
    _ = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hC₆_card]

/-- Upper bound `≤ 8` on the centralizer of `rep8A` in `M22`. -/
theorem centralizer_rep8A_card_le :
    Nat.card (Subgroup.centralizer {rep8A}) ≤ 8 := by
  rw [rep8A_def, centralizer_g8Elem_eq_zpowers, Nat.card_zpowers, orderOf_g8Elem]

/-- Upper bound `≤ 8` on the centralizer of `rep8B` in `M22`. -/
theorem centralizer_rep8B_card_le :
    Nat.card (Subgroup.centralizer {rep8B}) ≤ 8 := by
  rw [rep8B_def, centralizer_singleton_inv, ← rep8A_def]
  exact centralizer_rep8A_card_le

private def c11Local : Equiv.Perm (Fin 11) where
  toFun := ![7, 6, 0, 1, 10, 9, 2, 5, 4, 8, 3]
  invFun := ![2, 3, 6, 10, 8, 7, 1, 0, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

private theorem proj11Hom_rep11A_eq : proj11Hom rep11A = c11Local := by
  refine Equiv.Perm.ext fun k ↦ ?_
  rw [rep11A_def, paElem_eq_wordToM22, proj11Hom_apply_eq, coe_wordToM22]
  revert k; decide +kernel

/-- Upper bound `≤ 11` on the centralizer of `rep11A` in `M22`. -/
theorem centralizer_rep11A_card_le :
    Nat.card (Subgroup.centralizer {rep11A}) ≤ 11 := by
  let f : Subgroup.centralizer {rep11A} → Fin 11 := fun x ↦ proj11Hom x.1 0
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have e0 : proj11Hom x₁.1 0 = proj11Hom x₂.1 0 := heq
    have h7 : proj11Hom rep11A 0 = 7 := by rw [proj11Hom_rep11A_eq]; decide
    have h5 : proj11Hom rep11A 7 = 5 := by rw [proj11Hom_rep11A_eq]; decide
    have h9 : proj11Hom rep11A 5 = 9 := by rw [proj11Hom_rep11A_eq]; decide
    have e7 : proj11Hom x₁.1 7 = proj11Hom x₂.1 7 := by
      rw [← h7, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e0]
    have e5 : proj11Hom x₁.1 5 = proj11Hom x₂.1 5 := by
      rw [← h5, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e7]
    have e9 : proj11Hom x₁.1 9 = proj11Hom x₂.1 9 := by
      rw [← h9, proj11_comm_of_mem_centralizer x₁.2, proj11_comm_of_mem_centralizer x₂.2, e5]
    apply Subtype.ext
    exact eq_of_proj11_eq_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) e0 e7 e5 e9
  calc
    Nat.card (Subgroup.centralizer {rep11A}) ≤ Nat.card (Fin 11) :=
      Nat.card_le_card_of_injective f hf_inj
    _ = 11 := Nat.card_fin 11

/-- Upper bound `≤ 11` on the centralizer of `rep11B` in `M22`. -/
theorem centralizer_rep11B_card_le :
    Nat.card (Subgroup.centralizer {rep11B}) ≤ 11 := by
  rw [rep11B_def, centralizer_singleton_inv, ← rep11A_def]
  exact centralizer_rep11A_card_le

private def c8Local : Equiv.Perm (Fin 11) where
  toFun := ![0, 8, 9, 5, 6, 3, 7, 10, 4, 1, 2]
  invFun := ![0, 9, 10, 5, 8, 3, 4, 6, 1, 2, 7]
  left_inv := by decide
  right_inv := by decide

private theorem proj11Hom_g8Elem_eq : proj11Hom g8Elem = c8Local := by
  refine Equiv.Perm.ext fun k ↦ ?_
  rw [proj11Hom_g8Elem]
  revert k; decide +kernel

private def localLayer1Word (y : Fin 11) : String :=
  match y.1 with
  | 1 => "aBabA" | 2 => "aBBAA" | 3 => "" | 4 => "ABaab" | 5 => "aaB"
  | 6 => "BABa" | 7 => "Abab" | 8 => "BBaB" | 9 => "AbbAB" | 10 => "aBAbA"
  | _ => ""

private def localLayer2Word (y : Fin 11) : String :=
  match y.1 with
  | 1 => "" | 2 => "Abbaa" | 4 => "BBA" | 5 => "ABABAB" | 6 => "aBAAbaB"
  | 7 => "abb" | 8 => "AABBaBBA" | 9 => "abbAbbaa" | 10 => "abbabb"
  | _ => ""

private def localLayer3Word (y : Fin 11) : String :=
  match y.1 with
  | 2 => "BBaaBBa" | 4 => "aBBAAbaBBa" | 5 => "baBABBabab" | 6 => "aaBaBaabA"
  | 7 => "ababbabaab" | 8 => "" | 9 => "AbbAAbb" | 10 => "aBAAbAbAA"
  | _ => ""

private def localLookup0Word (y₁ y₂ y₃ : Fin 11) : String :=
  let w₁ := localLayer1Word y₁
  let p₁ := localWordToPerm w₁
  let z₂ : Fin 11 :=
    ((List.finRange 11).find? (fun k ↦ perm22To11 p₁ k == y₂)).getD 0
  let w₂ := localLayer2Word z₂
  let p₁₂ := p₁ * localWordToPerm w₂
  let z₃ : Fin 11 :=
    ((List.finRange 11).find? (fun k ↦ perm22To11 p₁₂ k == y₃)).getD 0
  w₁ ++ w₂ ++ localLayer3Word z₃

private def qbVal (qb : Fin 2) : Fin 11 :=
  if qb = 0 then 3 else 5

private def candConj8Word (qb : Fin 2) (k : Fin 8) : String :=
  let z2 := (c8Local ^ k.1) 1
  localLookup0Word (qbVal qb) z2 (c8Local⁻¹ z2)

private theorem candConj8_proj11_spec :
    ∀ qb : Fin 2, ∀ k : Fin 8,
      perm22To11 (localWordToPerm (candConj8Word qb k)) 0 = 0 ∧
        perm22To11 (localWordToPerm (candConj8Word qb k)) 3 = qbVal qb ∧
        perm22To11 (localWordToPerm (candConj8Word qb k)) 1 = (c8Local ^ k.1) 1 ∧
        perm22To11 (localWordToPerm (candConj8Word qb k)) 8 = c8Local⁻¹ ((c8Local ^ k.1) 1) := by
  decide +kernel

private theorem candConj8_not_conj_g8 :
    ∀ qb : Fin 2, ∀ k : Fin 8,
      localWordToPerm (candConj8Word qb k) * localWordToPerm "aaB" ≠
        (localWordToPerm "aaB")⁻¹ * localWordToPerm (candConj8Word qb k) := by
  decide +kernel

/-- Conjugacy classes `8A` (`g8Elem`) and `8B` (`g8Elem⁻¹`) are distinct in `M22`. -/
theorem not_isConj_rep8A_rep8B : ¬ IsConj rep8A rep8B := by
  intro hconj
  rw [rep8A_def, rep8B_def, isConj_iff] at hconj
  obtain ⟨c, hc⟩ := hconj
  have hc_mul : c * g8Elem = g8Elem⁻¹ * c := by
    calc
      c * g8Elem = (c * g8Elem * c⁻¹) * c := by group
      _ = g8Elem⁻¹ * c := by rw [hc]
  have hc_sq : c * g8Elem ^ 2 * c⁻¹ = (g8Elem ^ 2)⁻¹ := by
    calc
      c * g8Elem ^ 2 * c⁻¹ = (c * g8Elem * c⁻¹) ^ 2 := by rw [conj_pow]
      _ = (g8Elem⁻¹) ^ 2 := by rw [hc]
      _ = (g8Elem ^ 2)⁻¹ := by rw [inv_pow]
  have hc0_fix : (g8Elem.1 ^ 2) (c.1 0) = c.1 0 := by
    have h00 : (g8Elem.1 ^ 2) 0 = 0 := (g8Elem_sq_fix_iff 0).mpr (Or.inl rfl)
    have hinv_fix : ((g8Elem ^ 2)⁻¹).1 (c.1 0) = c.1 0 := by
      rw [← hc_sq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [Equiv.Perm.mul_apply, Subgroup.coe_pow, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, h00]
    rw [Subgroup.coe_inv, Subgroup.coe_pow] at hinv_fix
    exact (Equiv.Perm.inv_eq_iff_eq.mp hinv_fix).symm
  have hc0 : c.1 0 = 0 ∨ c.1 0 = 1 := (g8Elem_sq_fix_iff (c.1 0)).mp hc0_fix
  let x : M22 := if c.1 0 = 0 then c else g8Elem * c
  have hx0 : x.1 0 = 0 := by
    rcases hc0 with h | h
    · simp [x, h]
    · simp only [x, h, one_ne_zero, ↓reduceIte, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      exact g8Elem_apply_one
  have hx_mul : x * g8Elem = g8Elem⁻¹ * x := by
    by_cases h : c.1 0 = 0
    · simpa [x, h] using hc_mul
    · simp only [x, h, ↓reduceIte]
      calc
        g8Elem * c * g8Elem = g8Elem * (c * g8Elem) := by group
        _ = g8Elem * (g8Elem⁻¹ * c) := by rw [hc_mul]
        _ = g8Elem⁻¹ * (g8Elem * c) := by group
  have hpi_conj : proj11Hom x * c8Local = c8Local⁻¹ * proj11Hom x := by
    rw [← proj11Hom_g8Elem_eq, ← map_inv, ← map_mul, ← map_mul, hx_mul]
  have hsq_comm : proj11Hom x * c8Local ^ 2 = (c8Local⁻¹) ^ 2 * proj11Hom x := by
    rw [sq, ← mul_assoc, hpi_conj, mul_assoc, hpi_conj, ← mul_assoc, ← sq]
  have hx_p0 : proj11Hom x 0 = 0 := by
    rw [proj11Hom_apply]; simp [hx0]
  have hx_p3 : ∃ qb : Fin 2, proj11Hom x 3 = qbVal qb := by
    have h3_sq : (c8Local ^ 2) 3 = 3 := by decide
    have h3_ne : c8Local 3 ≠ 3 := by decide
    have h3_fix_sq : (c8Local ^ 2) (proj11Hom x 3) = proj11Hom x 3 := by
      have hev := DFunLike.congr_fun hsq_comm 3
      simp only [Equiv.Perm.mul_apply, h3_sq, inv_pow] at hev
      exact (Equiv.Perm.inv_eq_iff_eq.mp hev.symm).symm
    have h3_ne' : c8Local (proj11Hom x 3) ≠ proj11Hom x 3 := by
      intro heq
      have hev := DFunLike.congr_fun hpi_conj 3
      simp only [Equiv.Perm.mul_apply] at hev
      have hinv : c8Local⁻¹ (proj11Hom x 3) = proj11Hom x 3 := Equiv.Perm.inv_eq_iff_eq.mpr heq.symm
      rw [hinv] at hev
      exact h3_ne ((proj11Hom x).injective hev)
    have h35 : ∀ z : Fin 11, (c8Local ^ 2) z = z → c8Local z ≠ z → z = 3 ∨ z = 5 := by
      decide +kernel
    rcases h35 _ h3_fix_sq h3_ne' with h | h
    · exact ⟨0, by simp [qbVal, h]⟩
    · exact ⟨1, by simp [qbVal, h]⟩
  obtain ⟨qb, hqb⟩ := hx_p3
  have hx_p1 : ∃ k : Fin 8, proj11Hom x 1 = (c8Local ^ k.1) 1 := by
    have h1_nsq : (c8Local ^ 2) 1 ≠ 1 := by decide
    have h1_nsq' : (c8Local ^ 2) (proj11Hom x 1) ≠ proj11Hom x 1 := by
      intro heq
      have hev := DFunLike.congr_fun hsq_comm 1
      simp only [Equiv.Perm.mul_apply, inv_pow] at hev
      have hinv : (c8Local ^ 2)⁻¹ (proj11Hom x 1) = proj11Hom x 1 :=
        Equiv.Perm.inv_eq_iff_eq.mpr heq.symm
      rw [hinv] at hev
      exact h1_nsq ((proj11Hom x).injective hev)
    have horb8 : ∀ z : Fin 11, (c8Local ^ 2) z ≠ z → ∃ k : Fin 8, z = (c8Local ^ k.1) 1 := by
      decide +kernel
    exact horb8 _ h1_nsq'
  obtain ⟨k, hk1⟩ := hx_p1
  have hx_p8 : proj11Hom x 8 = c8Local⁻¹ ((c8Local ^ k.1) 1) := by
    have hc1 : c8Local 1 = 8 := by decide
    have hev := DFunLike.congr_fun hpi_conj 1
    simp only [Equiv.Perm.mul_apply, hc1] at hev
    rw [hev, hk1]
  let w : M22 := wordToM22 (candConj8Word qb k)
  obtain ⟨hw0, hw3, hw1, hw8⟩ := candConj8_proj11_spec qb k
  have hxw : x = w := by
    refine eq_of_proj11_eq_four (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [hx_p0, proj11Hom_apply_eq, coe_wordToM22]; exact hw0.symm
    · rw [hqb, proj11Hom_apply_eq, coe_wordToM22]; exact hw3.symm
    · rw [hk1, proj11Hom_apply_eq, coe_wordToM22]; exact hw1.symm
    · rw [hx_p8, proj11Hom_apply_eq, coe_wordToM22]; exact hw8.symm
  rw [hxw] at hx_mul
  have hcoe := congrArg Subtype.val hx_mul
  simp only [w, Subgroup.coe_mul, Subgroup.coe_inv, coe_wordToM22, g8Elem_def] at hcoe
  exact candConj8_not_conj_g8 qb k hcoe

private def invConj11Fun (k y : Fin 11) : Fin 11 :=
  let i := ((List.finRange 11).find? (fun i ↦ (c11Local ^ i.1) 0 == y)).getD 0
  (c11Local⁻¹ ^ i.1) ((c11Local ^ k.1) 0)

private def invConj11 (k : Fin 11) : Equiv.Perm (Fin 11) where
  toFun := invConj11Fun k
  invFun := invConj11Fun k
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

private theorem sign_invConj11 (k : Fin 11) : Equiv.Perm.sign (invConj11 k) = -1 := by
  revert k; decide +kernel

/-- Conjugacy classes `11A` (`paElem`) and `11B` (`paElem⁻¹`) are distinct in `M22`. -/
theorem not_isConj_rep11A_rep11B : ¬ IsConj rep11A rep11B := by
  intro hconj
  rw [rep11A_def, rep11B_def, isConj_iff] at hconj
  obtain ⟨c, hc⟩ := hconj
  have hpi : proj11Hom c * c11Local = c11Local⁻¹ * proj11Hom c := by
    have hmul : c * paElem = paElem⁻¹ * c := by
      calc
        c * paElem = (c * paElem * c⁻¹) * c := by group
        _ = paElem⁻¹ * c := by rw [hc]
    have hp := congrArg proj11Hom hmul
    simpa [map_mul, map_inv, ← rep11A_def, proj11Hom_rep11A_eq] using hp
  have horb11 : ∀ y : Fin 11, ∃ k : Fin 11, y = (c11Local ^ k.1) 0 := by decide +kernel
  obtain ⟨k, hk⟩ := horb11 (proj11Hom c 0)
  have hpow : ∀ n : ℕ, proj11Hom c ((c11Local ^ n) 0) = (c11Local⁻¹ ^ n) (proj11Hom c 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      have h1 : proj11Hom c (c11Local ((c11Local ^ n) 0)) =
          c11Local⁻¹ (proj11Hom c ((c11Local ^ n) 0)) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hpi ((c11Local ^ n) 0)
      rw [h1, ih]
  have hinv_eval : ∀ k i : Fin 11,
      invConj11 k ((c11Local ^ i.1) 0) = (c11Local⁻¹ ^ i.1) ((c11Local ^ k.1) 0) := by
    decide +kernel
  have hpi_eq : proj11Hom c = invConj11 k := by
    ext y
    obtain ⟨i, rfl⟩ := horb11 y
    rw [hpow i.1, hk, hinv_eval k i]
  have halt := proj11Hom_mem_alternatingGroup c
  rw [Equiv.Perm.mem_alternatingGroup, hpi_eq, sign_invConj11 k] at halt
  revert halt; decide

private theorem isConj_orderOf_eq {a b : M22} (h : IsConj a b) : orderOf a = orderOf b := by
  rw [isConj_iff] at h
  obtain ⟨c, rfl⟩ := h
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [conj_pow]
  constructor
  · intro hn; rw [hn]; group
  · intro hn
    have : c * a ^ n * c⁻¹ = c * 1 * c⁻¹ := by rw [hn]; group
    exact conj_injective this

private theorem card_conjClass_ge {r : M22} {c q : ℕ}
    (hc : Nat.card (Subgroup.centralizer {r}) ≤ c) (hcpos : 0 < c) (hmul : c * q = 7920) :
    q ≤ Nat.card (ConjClasses.mk r).carrier := by
  have hidx := (Subgroup.centralizer {r}).card_mul_index
  rw [← ConjClasses.card_carrier_mk, natCard_M22] at hidx
  by_contra hlt
  push Not at hlt
  exact Nat.lt_irrefl 7920 <| calc
    7920 = Nat.card (Subgroup.centralizer {r}) * Nat.card (ConjClasses.mk r).carrier := hidx.symm
    _ ≤ c * Nat.card (ConjClasses.mk r).carrier := Nat.mul_le_mul_right _ hc
    _ < c * q := Nat.mul_lt_mul_of_pos_left hlt hcpos
    _ = 7920 := hmul

/-- The 10 canonical representatives `1, rep2A, ..., rep11B` cover every conjugacy class of
`M22`. -/
theorem exists_isConj_rep (m : M22) :
    m = 1 ∨ IsConj m rep2A ∨ IsConj m rep3A ∨ IsConj m rep4A ∨ IsConj m rep5A ∨
      IsConj m rep6A ∨ IsConj m rep8A ∨ IsConj m rep8B ∨ IsConj m rep11A ∨ IsConj m rep11B := by
  classical
  let reps : Fin 10 → M22 :=
    ![1, rep2A, rep3A, rep4A, rep5A, rep6A, rep8A, rep8B, rep11A, rep11B]
  let ords : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11]
  have hords : ∀ i : Fin 10, orderOf (reps i) = ords i := by
    intro i
    fin_cases i <;> simp [reps, ords, orderOf_rep2A, orderOf_rep3A, orderOf_rep4A,
      orderOf_rep5A, orderOf_rep6A, orderOf_rep8A, orderOf_rep8B, orderOf_rep11A, orderOf_rep11B]
  have hnot_conj : ∀ i j : Fin 10, i ≠ j → ¬ IsConj (reps i) (reps j) := by
    intro i j hne hc
    have heq_ord : ords i = ords j := by
      rw [← hords i, ← hords j]
      exact isConj_orderOf_eq hc
    have hcases : ∀ a b : Fin 10, a ≠ b → ords a = ords b →
        (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨ (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 8) := by
      decide
    rcases hcases i j hne heq_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_isConj_rep8A_rep8B hc
    · exact not_isConj_rep8A_rep8B hc.symm
    · exact not_isConj_rep11A_rep11B hc
    · exact not_isConj_rep11A_rep11B hc.symm
  let _ : Fintype M22 := Fintype.ofFinite M22
  let S (i : Fin 10) : Finset M22 := (ConjClasses.mk (reps i)).carrier.toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10)) S := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [S, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] at hxi hxj
    have hmk : ConjClasses.mk (reps i) = ConjClasses.mk (reps j) := hxi.symm.trans hxj
    exact hnot_conj i j hij (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
  let minSz : Fin 10 → ℕ := ![1, 165, 440, 990, 1584, 1320, 990, 990, 720, 720]
  have hmin : ∀ i : Fin 10, minSz i ≤ (S i).card := by
    intro i
    have hcard_eq : (S i).card = Nat.card (ConjClasses.mk (reps i)).carrier := by
      rw [← Nat.card_eq_card_toFinset]
    rw [hcard_eq]
    fin_cases i
    · exact card_conjClass_ge (c := 7920)
        (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective |>.trans
          (by rw [natCard_M22])) (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep2A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep3A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep4A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep5A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep6A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep8A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep8B_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep11A_card_le (by decide) (by decide)
    · exact card_conjClass_ge centralizer_rep11B_card_le (by decide) (by decide)
  let U : Finset M22 := Finset.univ.biUnion S
  have hU_card : 7920 ≤ U.card := by
    calc
      7920 = ∑ i : Fin 10, minSz i := by decide
      _ ≤ ∑ i : Fin 10, (S i).card := Finset.sum_le_sum fun i _ ↦ hmin i
      _ = U.card := (Finset.card_biUnion hdisj).symm
  have hU_le : U.card ≤ (Finset.univ : Finset M22).card := Finset.card_le_univ U
  have hUniv_card : (Finset.univ : Finset M22).card = 7920 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_M22]
  have hU_eq : U = Finset.univ :=
    Finset.eq_univ_of_card U (le_antisymm hU_le (hUniv_card.le.trans hU_card))
  have hmU : m ∈ U := by rw [hU_eq]; exact Finset.mem_univ m
  rw [Finset.mem_biUnion] at hmU
  obtain ⟨i, _, hmi⟩ := hmU
  simp only [S, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj] at hmi
  fin_cases i
  · exact Or.inl (isConj_one_left.mp hmi)
  · exact Or.inr (Or.inl hmi)
  · exact Or.inr (Or.inr (Or.inl hmi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hmi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmi))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmi)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmi))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmi)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmi))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmi))))))))

/-! ### 4. Sylow 2-subgroup `S2Subgroup` and commutator/fixed-point dichotomy -/

/-- Second generator of the Sylow 2-subgroup `S2Subgroup` of `M22`. -/
def yS2Elem : M22 := wordToM22 "aBaaBBabb"

theorem yS2Elem_def : yS2Elem = wordToM22 "aBaaBBabb" := by rw [yS2Elem]

/-- The Sylow 2-subgroup `⟨g8Elem, yS2Elem⟩` of `M22` (order `16`). -/
def S2Subgroup : Subgroup M22 := Subgroup.closure {g8Elem, yS2Elem}

theorem S2Subgroup_def : S2Subgroup = Subgroup.closure {g8Elem, yS2Elem} := by rw [S2Subgroup]

/-- `g8Elem` lies in `S2Subgroup`. -/
theorem g8Elem_mem_S2Subgroup : g8Elem ∈ S2Subgroup :=
  Subgroup.subset_closure (by simp)

/-- `yS2Elem` lies in `S2Subgroup`. -/
theorem yS2Elem_mem_S2Subgroup : yS2Elem ∈ S2Subgroup :=
  Subgroup.subset_closure (by simp)

private def s2TablePerm (p : Fin 8 × Fin 2) : Equiv.Perm (Fin 22) :=
  localWordToPerm "aaB" ^ p.1.1 * localWordToPerm "aBaaBBabb" ^ p.2.1

private def s2Table (p : Fin 8 × Fin 2) : M22 :=
  g8Elem ^ p.1.1 * yS2Elem ^ p.2.1

private theorem coe_s2Table (p : Fin 8 × Fin 2) :
    (s2Table p : Equiv.Perm (Fin 22)) = s2TablePerm p := by
  simp only [s2Table, s2TablePerm, Subgroup.coe_mul, Subgroup.coe_pow,
    g8Elem_def, yS2Elem_def, coe_wordToM22]

private theorem s2TablePerm_inj : Function.Injective s2TablePerm := by
  have h : ∀ p q : Fin 8 × Fin 2, s2TablePerm p = s2TablePerm q → p = q := by decide +kernel
  exact fun _ _ hpq ↦ h _ _ hpq

private theorem s2TablePerm_mul :
    ∀ p q : Fin 8 × Fin 2, ∃ r : Fin 8 × Fin 2, s2TablePerm p * s2TablePerm q = s2TablePerm r := by
  decide +kernel

private theorem s2TablePerm_inv :
    ∀ p : Fin 8 × Fin 2, ∃ r : Fin 8 × Fin 2, (s2TablePerm p)⁻¹ = s2TablePerm r := by
  decide +kernel

private theorem s2Table_inj : Function.Injective s2Table := by
  intro p q hpq
  apply s2TablePerm_inj
  rw [← coe_s2Table p, ← coe_s2Table q, hpq]

/-- Every element of `S2Subgroup` is uniquely of the form `g8Elem ^ i * yS2Elem ^ j`. -/
theorem mem_S2Subgroup_iff (m : M22) :
    m ∈ S2Subgroup ↔ ∃ i : Fin 8, ∃ j : Fin 2, m = g8Elem ^ i.1 * yS2Elem ^ j.1 := by
  let T : Subgroup M22 :=
    { carrier := Set.range s2Table
      one_mem' := ⟨(0, 0), by simp [s2Table]⟩
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        obtain ⟨r, hr⟩ := s2TablePerm_mul p q
        refine ⟨r, Subtype.ext ?_⟩
        rw [Subgroup.coe_mul, coe_s2Table, coe_s2Table, coe_s2Table, hr]
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        obtain ⟨r, hr⟩ := s2TablePerm_inv p
        refine ⟨r, Subtype.ext ?_⟩
        rw [Subgroup.coe_inv, coe_s2Table, coe_s2Table, hr] }
  have hS_le_T : S2Subgroup ≤ T := by
    rw [S2Subgroup_def, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨(1, 0), by simp [s2Table]⟩
    · exact ⟨(0, 1), by simp [s2Table]⟩
  have hT_le_S : T ≤ S2Subgroup := by
    rintro _ ⟨p, rfl⟩
    exact mul_mem (pow_mem g8Elem_mem_S2Subgroup p.1.1) (pow_mem yS2Elem_mem_S2Subgroup p.2.1)
  constructor
  · intro hm
    obtain ⟨⟨i, j⟩, hij⟩ := hS_le_T hm
    exact ⟨i, j, hij.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact hT_le_S ⟨(i, j), rfl⟩

/-- The Sylow 2-subgroup `S2Subgroup` has order `16`. -/
theorem natCard_S2Subgroup : Nat.card S2Subgroup = 16 := by
  let e : Fin 8 × Fin 2 → S2Subgroup := fun p ↦
    ⟨s2Table p, (mem_S2Subgroup_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
  have he_bij : Function.Bijective e := by
    refine ⟨fun p q h ↦ s2Table_inj (congrArg Subtype.val h), fun ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨i, j, rfl⟩ := (mem_S2Subgroup_iff m).mp hm
    exact ⟨(i, j), rfl⟩
  calc
    Nat.card S2Subgroup = Nat.card (Fin 8 × Fin 2) := (Nat.card_eq_of_bijective e he_bij).symm
    _ = 16 := by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem s2TablePerm_comm_dichotomy :
    ∀ p q : Fin 8 × Fin 2,
      s2TablePerm p * s2TablePerm q = s2TablePerm q * s2TablePerm p →
        (∃ i : Fin 22, s2TablePerm p i = i ∧ s2TablePerm q i = i) ∨
          (∃ k : Fin 4,
            s2TablePerm p = localWordToPerm "aaB" ^ (2 * k.1 + 1) ∨
            s2TablePerm q = localWordToPerm "aaB" ^ (2 * k.1 + 1)) := by
  decide +kernel

/-- Any two commuting elements of `S2Subgroup` either share a fixed point on `Fin 22` or one of
them is an odd power of `g8Elem`. -/
theorem s2_comm_dichotomy :
    ∀ a b : M22, a ∈ S2Subgroup → b ∈ S2Subgroup → Commute a b →
      (∃ i : Fin 22, a.1 i = i ∧ b.1 i = i) ∨
        (∃ k : Fin 4, a = g8Elem ^ (2 * k.1 + 1) ∨ b = g8Elem ^ (2 * k.1 + 1)) := by
  intro a b ha hb hcomm
  obtain ⟨ia, ja, ha_eq⟩ := (mem_S2Subgroup_iff a).mp ha
  change a = s2Table (ia, ja) at ha_eq
  subst ha_eq
  obtain ⟨ib, jb, hb_eq⟩ := (mem_S2Subgroup_iff b).mp hb
  change b = s2Table (ib, jb) at hb_eq
  subst hb_eq
  have hcomm_perm : s2TablePerm (ia, ja) * s2TablePerm (ib, jb) =
      s2TablePerm (ib, jb) * s2TablePerm (ia, ja) := by
    have h := congrArg Subtype.val hcomm.eq
    simpa only [Subgroup.coe_mul, coe_s2Table] using h
  rcases s2TablePerm_comm_dichotomy (ia, ja) (ib, jb) hcomm_perm with
    ⟨i, hi1, hi2⟩ | ⟨k, hk1 | hk2⟩
  · left
    refine ⟨i, ?_, ?_⟩
    · simpa only [coe_s2Table] using hi1
    · simpa only [coe_s2Table] using hi2
  · right
    refine ⟨k, Or.inl (Subtype.ext ?_)⟩
    rw [coe_s2Table, g8Elem_def, Subgroup.coe_pow, coe_wordToM22]
    exact hk1
  · right
    refine ⟨k, Or.inr (Subtype.ext ?_)⟩
    rw [coe_s2Table, g8Elem_def, Subgroup.coe_pow, coe_wordToM22]
    exact hk2

end Papers.arxiv_2509_17587
