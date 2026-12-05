module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic",
   arXiv:2512.17603 (v2), https://arxiv.org/abs/2512.17603v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17603.CharDecomp

import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries, Equivalence Invariance, and Lemma 2.2

This module formalizes the foundational helpers, equivalence invariance, reduction to `a = 1`,
and Lemma 2.2 from Section 2 of Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`, §2); Lemmas 2.3–2.8
and character-sum bounds are in `Papers.arxiv_2512_17603.CharacterSums`:

1. Shared arithmetic and quadratic-character helpers (`two_dvd_pow_sub_one`, `two_mul_half_add`,
   `two_mul_half_sub`, `|F| ≡ 3 (mod 4)`, `|F| ≡ 11 (mod 12)`, and `gcd(r, |F| - 1) ∣ 2`).
2. Equivalence invariance (`AffinelyEquivalent`, `LinearlyEquivalent`) and reduction of
   `differentialUniformity` / `boomerangUniformity` to `a = 1` (`\label{dupower_eqn}`, eq. 2).
3. Lemma 2.2 (`diffTableCount_fParamBinomial_eq`, `boomerangCount_fParamBinomial_eq`,
   `diffTableCount_fParamBinomial_neg_one_one`, `linearlyEquivalent_fParamBinomial_neg_one_one`).

## Main declarations

- `Papers.arxiv_2512_17603.AffinelyEquivalent.diffTableCount_eq`
- `Papers.arxiv_2512_17603.AffinelyEquivalent.diffUniformity_eq`
- `Papers.arxiv_2512_17603.AffinelyEquivalent.boomerangCount_eq`
- `Papers.arxiv_2512_17603.AffinelyEquivalent.boomerangUniformity_eq`
- `Papers.arxiv_2512_17603.LinearlyEquivalent.diffSpectrumCount_eq`
- `Papers.arxiv_2512_17603.LinearlyEquivalent.boomerangSpectrumCount_eq`
- `Papers.arxiv_2512_17603.diffUniformity_eq_sup_one`
- `Papers.arxiv_2512_17603.boomerangUniformity_eq_sup_one`
- `Papers.arxiv_2512_17603.diffTableCount_fParamBinomial_eq`
- `Papers.arxiv_2512_17603.boomerangCount_fParamBinomial_eq`
- `Papers.arxiv_2512_17603.diffTableCount_fParamBinomial_neg_one_one`
- `Papers.arxiv_2512_17603.linearlyEquivalent_fParamBinomial_neg_one_one`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Section 2, eq. (2), and
  Lemma 2.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section SharedHelpers

lemma two_dvd_pow_sub_one {p : ℕ} (hp : Odd p) (n : ℕ) : 2 ∣ p ^ n - 1 :=
  Even.two_dvd (Nat.Odd.sub_odd (n := 1) hp.pow odd_one)

lemma two_mul_half_add (m : ℕ) : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 :=
  Nat.mul_div_cancel' (Even.two_dvd ((Odd.pow (by decide : Odd 3)).add_odd odd_one))

lemma two_mul_half_sub (m : ℕ) : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 :=
  Nat.mul_div_cancel' (two_dvd_pow_sub_one (by decide : Odd 3) m)

lemma card_mod4_eq_three {F : Type*} [Fintype F] {n : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) : Fintype.card F % 4 = 3 := by
  rw [hcard]
  obtain ⟨m, rfl⟩ := hn
  have h9 : ∀ k : ℕ, 9 ^ k % 4 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k _ => omega
  rw [show 3 ^ (2 * m + 1) = 9 ^ m * 3 by rw [pow_add, pow_mul, pow_one]; norm_num]
  have := h9 m
  omega

lemma char_ne_two {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := by
  intro h2
  have hev := FiniteField.even_card_of_char_two h2
  omega

lemma chi_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) : quadraticChar F (-1 : F) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (mt FiniteField.isSquare_neg_one_iff.mp (by omega))

lemma chi_neg_of_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {a : F} (hchi : quadraticChar F a = -1) :
    quadraticChar F (-a) = 1 := by
  rw [show -a = -1 * a by ring, map_mul, chi_neg_one hq, hchi]
  ring

lemma chi_neg_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  rw [show -x = -1 * x by ring, map_mul, chi_neg_one hq]
  ring

lemma three_ne_zero_mod12 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 12 = 11) : (3 : F) ≠ 0 := by
  intro h3
  have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by exact_mod_cast h3)
  have hrc3 : ringChar F = 3 := by
    have := CharP.ringChar_ne_one (R := F)
    have := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : ringChar F <;> simp_all
  have : CharP F 3 := ringChar.of_eq hrc3
  obtain ⟨n, _⟩ := FiniteField.card F 3
  have : 3 ∣ 3 ^ (n : ℕ) := dvd_pow_self 3 (PNat.ne_zero n)
  omega

lemma sq_eq_sq_of_pow_eq_of_gcd_dvd_two {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpow : u ^ r = v ^ r) : u ^ 2 = v ^ 2 := by
  have hdiv_r : (u / v) ^ r = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero r hv)]
  have hdiv_q : (u / v) ^ (Fintype.card F - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one (u / v) (div_ne_zero hu hv)
  have hdiv_g : (u / v) ^ Nat.gcd r (Fintype.card F - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hdiv_r, hdiv_q⟩
  obtain ⟨k, hk⟩ := hgcd
  have hdiv_sq : (u / v) ^ 2 = 1 := by
    rw [hk, pow_mul, hdiv_g, one_pow]
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hv)] at hdiv_sq
  exact hdiv_sq

lemma eq_of_char_eq_one_of_pow_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    {u v : F} (hu : quadraticChar F u = 1) (hv : quadraticChar F v = 1)
    (hpow : u ^ r = v ^ r) : u = v := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hsq : u ^ 2 = v ^ 2 := sq_eq_sq_of_pow_eq_of_gcd_dvd_two hgcd hu0 hv0 hpow
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · exfalso
    rw [hneg, chi_neg_eq hq, hv] at hu
    norm_num at hu

lemma not_pow_eq_add_one_pow_of_mem_S00 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    {y : F} (hy : y ∈ charSet F 0 0) (hpow : y ^ r = (y + 1) ^ r) : False := by
  obtain ⟨hy0, hy1⟩ := mem_charSet_zero_zero.mp hy
  have heq : y = y + 1 := eq_of_char_eq_one_of_pow_eq hq hgcd hy0 hy1 hpow
  exact one_ne_zero (add_left_cancel (show y + 0 = y + 1 by rw [add_zero]; exact heq)).symm

end SharedHelpers

section Invariance

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : α, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  classical
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (hPQ x).mp (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    fun y hy ↦ ⟨e.symm y, mem_filter.mpr
      ⟨mem_univ _, by rw [hPQ, e.apply_symm_apply]; exact (mem_filter.mp hy).2⟩,
      e.apply_symm_apply y⟩

private lemma addEquiv_eq_iff {G : Type*} [AddGroup G] (L : G ≃+ G) (x y : G) :
    L x = y ↔ x = L.symm y :=
  ⟨fun h ↦ by rw [← h, L.symm_apply_apply], fun h ↦ by rw [h, L.apply_symm_apply]⟩

private lemma addEquiv_ne0 {G : Type*} [AddGroup G] (L : G ≃+ G) {x : G} (hx : x ≠ 0) :
    L x ≠ 0 := fun h0 ↦ hx (L.injective (h0.trans (map_zero L).symm))

section Invariance'

variable {F : Type*} [Field F] [Finite F]

/-- Differential count invariance under affine equivalence. -/
theorem AffinelyEquivalent.diffTableCount_eq {f f' : F → F} (h : AffinelyEquivalent f f') :
    ∃ L₁ L₂ : F ≃+ F, ∀ a b : F,
      Function.diffTableCount f' a b = Function.diffTableCount f (L₂ a) (L₁.symm b) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [affinelyEquivalent_iff] at h
  obtain ⟨L₁, L₂, _, c₂, hL⟩ := h
  refine ⟨L₁, L₂, fun a b ↦ ?_⟩
  rw [Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
  refine card_filter_equiv (L₂.toEquiv.trans (Equiv.addRight c₂)) _ _ fun x ↦ ?_
  simp only [Function.addDeriv_apply, Equiv.trans_apply, Equiv.coe_addRight, hL, map_add,
    add_sub_add_right_eq_sub, ← map_sub, add_right_comm _ (L₂ a) c₂, addEquiv_eq_iff]
  rfl

/-- Differential uniformity is invariant under affine equivalence. -/
theorem AffinelyEquivalent.diffUniformity_eq {f f' : F → F} (h : AffinelyEquivalent f f') :
    Function.differentialUniformity f' = Function.differentialUniformity f := by
  obtain ⟨L₁, L₂, hd⟩ := h.diffTableCount_eq
  refine le_antisymm ?_ ?_
  · refine Function.differentialUniformity_le fun a ha b ↦ ?_
    rw [hd a b]
    exact Function.le_differentialUniformity f (addEquiv_ne0 L₂ ha) _
  · refine Function.differentialUniformity_le fun a ha b ↦ ?_
    have h1 := Function.le_differentialUniformity f' (addEquiv_ne0 L₂.symm ha) (L₁ b)
    rwa [hd, L₂.apply_symm_apply, L₁.symm_apply_apply] at h1

/-- Boomerang count invariance under affine equivalence. -/
theorem AffinelyEquivalent.boomerangCount_eq {f f' : F → F} (h : AffinelyEquivalent f f') :
    ∃ L₁ L₂ : F ≃+ F, ∀ a b : F,
      boomerangCount f' a b = boomerangCount f (L₂ a) (L₁.symm b) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [affinelyEquivalent_iff] at h
  obtain ⟨L₁, L₂, _, c₂, hL⟩ := h
  refine ⟨L₁, L₂, fun a b ↦ ?_⟩
  rw [boomerangCount_eq_card_filter, boomerangCount_eq_card_filter]
  let e := L₂.toEquiv.trans (Equiv.addRight c₂)
  refine card_filter_equiv (e.prodCongr e) _ _ fun p ↦ ?_
  simp only [e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.trans_apply,
    Equiv.coe_addRight, hL, map_add, add_sub_add_right_eq_sub, ← map_sub,
    add_right_comm _ (L₂ a) c₂]
  exact and_congr (addEquiv_eq_iff L₁ _ _) (addEquiv_eq_iff L₁ _ _)

/-- Boomerang uniformity is invariant under affine equivalence. -/
theorem AffinelyEquivalent.boomerangUniformity_eq {f f' : F → F} (h : AffinelyEquivalent f f') :
    boomerangUniformity f' = boomerangUniformity f := by
  obtain ⟨L₁, L₂, hb⟩ := h.boomerangCount_eq
  refine le_antisymm ?_ ?_
  · refine boomerangUniformity_le_of_forall fun a ha b hb0 ↦ ?_
    rw [hb a b]
    exact boomerangCount_le_boomerangUniformity f (addEquiv_ne0 L₂ ha) (addEquiv_ne0 L₁.symm hb0)
  · refine boomerangUniformity_le_of_forall fun a ha b hb0 ↦ ?_
    have h1 := boomerangCount_le_boomerangUniformity f'
      (addEquiv_ne0 L₂.symm ha) (addEquiv_ne0 L₁ hb0)
    rwa [hb, L₂.apply_symm_apply, L₁.symm_apply_apply] at h1

/-- Differential spectrum invariance under `LinearlyEquivalent` with row-permutation invariance.
-/
theorem LinearlyEquivalent.diffSpectrumCount_eq {f f' : F → F} (h : LinearlyEquivalent f f')
    (hinv : ∀ a : F, a ≠ 0 →
      ∃ g : F ≃ F, ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b))
    (i : ℕ) : diffSpectrumCount f' i = diffSpectrumCount f i := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [linearlyEquivalent_iff] at h
  obtain ⟨L₁, L₂, hL⟩ := h
  obtain ⟨g, hg⟩ := hinv (L₂ 1) (addEquiv_ne0 L₂ one_ne_zero)
  rw [diffSpectrumCount_eq_card_filter, diffSpectrumCount_eq_card_filter]
  refine card_filter_equiv (L₁.symm.toEquiv.trans g) _ _ fun b ↦ ?_
  have hd : Function.diffTableCount f' 1 b = Function.diffTableCount f 1 (g (L₁.symm b)) := by
    rw [← hg, Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
    refine card_filter_equiv L₂.toEquiv _ _ fun x ↦ ?_
    simp only [Function.addDeriv_apply, hL, map_add, ← map_sub]
    exact addEquiv_eq_iff L₁ _ _
  simp only [Equiv.trans_apply, hd]
  rfl

/-- Boomerang spectrum invariance under `LinearlyEquivalent` with row-permutation invariance. -/
theorem LinearlyEquivalent.boomerangSpectrumCount_eq {f f' : F → F}
    (h : LinearlyEquivalent f f')
    (hinv : ∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
      g 0 = 0 ∧ ∀ b : F, boomerangCount f a b = boomerangCount f 1 (g b))
    (i : ℕ) : boomerangSpectrumCount f' i = boomerangSpectrumCount f i := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [linearlyEquivalent_iff] at h
  obtain ⟨L₁, L₂, hL⟩ := h
  obtain ⟨g, hg0, hg⟩ := hinv (L₂ 1) (addEquiv_ne0 L₂ one_ne_zero)
  rw [boomerangSpectrumCount_eq_card_filter, boomerangSpectrumCount_eq_card_filter]
  refine card_filter_equiv (L₁.symm.toEquiv.trans g) _ _ fun b ↦ ?_
  have hb' : boomerangCount f' 1 b = boomerangCount f 1 (g (L₁.symm b)) := by
    rw [← hg, boomerangCount_eq_card_filter, boomerangCount_eq_card_filter]
    refine card_filter_equiv (L₂.toEquiv.prodCongr L₂.toEquiv) _ _ fun p ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hL, map_add, ← map_sub]
    exact and_congr (addEquiv_eq_iff L₁ _ _) (addEquiv_eq_iff L₁ _ _)
  simp only [Equiv.trans_apply, hb']
  exact and_congr_left'
    ⟨fun hb h0 ↦ hb (L₁.symm.injective
        ((g.injective (h0.trans hg0.symm)).trans (map_zero L₁.symm).symm)),
      fun hb h0 ↦ hb (by simp [h0, hg0])⟩

end Invariance'

section SupReduction

variable {F : Type*} [Field F] [Fintype F]

/-- Reduction of `differentialUniformity` to `a = 1` under row-permutation invariance
(`\label{dupower_eqn}`, eq. 2). -/
theorem diffUniformity_eq_sup_one {f : F → F}
    (hinv : ∀ a : F, a ≠ 0 →
      ∃ g : F ≃ F, ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b)) :
    Function.differentialUniformity f = Finset.univ.sup fun b : F ↦ Function.diffTableCount f 1 b :=
  le_antisymm
    (Function.differentialUniformity_le fun a ha b ↦ by
      obtain ⟨g, hg⟩ := hinv a ha
      rw [hg b]
      exact Finset.le_sup (mem_univ (g b)))
    (Finset.sup_le fun b _ ↦ Function.le_differentialUniformity f one_ne_zero b)

/-- Reduction of `boomerangUniformity` to `a = 1` under row-permutation invariance. -/
theorem boomerangUniformity_eq_sup_one [DecidableEq F] {f : F → F}
    (hinv : ∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
      g 0 = 0 ∧ ∀ b : F, boomerangCount f a b = boomerangCount f 1 (g b)) :
    boomerangUniformity f = (Finset.univ.erase (0 : F)).sup fun b : F ↦ boomerangCount f 1 b :=
  le_antisymm
    (boomerangUniformity_le_of_forall fun a ha b hb ↦ by
      obtain ⟨g, hg0, hg⟩ := hinv a ha
      rw [hg b]
      exact Finset.le_sup
        (mem_erase.mpr ⟨fun h0 ↦ hb (g.injective (h0.trans hg0.symm)), mem_univ _⟩))
    (Finset.sup_le fun b hb ↦
      boomerangCount_le_boomerangUniformity f one_ne_zero (mem_erase.mp hb).1)

end SupReduction

end Invariance

section Lemma2_2

private def negInvShift {F : Type*} [Field F] {a : F} (ha : a ≠ 0) : F ≃ F :=
  ⟨fun x ↦ (-a)⁻¹ * (x + a), fun y ↦ -a * y - a,
    fun _ ↦ by field_simp; ring, fun _ ↦ by field_simp; ring⟩

private lemma negInvShift_add_one {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (z : F) :
    negInvShift ha z + 1 = (-a)⁻¹ * z := by
  dsimp only [negInvShift, Equiv.coe_fn_mk]
  field_simp
  ring

private lemma div_eq_iff_scale {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (x b : F) :
    c⁻¹ * x = b / c ↔ x = b := by
  rw [div_eq_inv_mul]
  exact ⟨fun h ↦ by simpa [hc] using congrArg (c * ·) h, fun h ↦ by rw [h]⟩

private lemma neg_one_pow_mul_ne_zero {F : Type*} [Field F] (m r : ℕ) {a : F} (ha : a ≠ 0) :
    (-1 : F) ^ m * a ^ r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero r ha)

private lemma exists_divRight {F : Type*} [Field F] (P : Prop) [Decidable P] (c₁ c₂ : F)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ g : F ≃ F, g 0 = 0 ∧ ∀ b : F, g b = if P then b / c₁ else b / c₂ := by
  let c := if P then c₁ else c₂
  have hc : c ≠ 0 := by
    dsimp [c]
    split_ifs <;> assumption
  refine ⟨Equiv.divRight₀ c hc, zero_div c, fun b ↦ ?_⟩
  dsimp [c, Equiv.divRight₀]
  split_ifs <;> rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma scale_sub (r : ℕ) (u : F) {c : F} (hc : c ≠ 0) (hchi : quadraticChar F c = 1)
    (z w : F) : fParamBinomial F r u (c⁻¹ * z) - fParamBinomial F r u (c⁻¹ * w) =
      (c ^ r)⁻¹ * (fParamBinomial F r u z - fParamBinomial F r u w) := by
  have h1 : fParamBinomial F r u (c * (c⁻¹ * z)) - fParamBinomial F r u (c * (c⁻¹ * w)) =
      c ^ r * (fParamBinomial F r u (c⁻¹ * z) - fParamBinomial F r u (c⁻¹ * w)) := by
    simp only [fParamBinomial_apply, map_mul, hchi, one_mul, mul_pow]
    ring
  rw [mul_inv_cancel_left₀ hc, mul_inv_cancel_left₀ hc] at h1
  rw [h1]
  field_simp

/-- **Lemma 2.2** (`\label{Fruproperty2_lemma}`, differential part). -/
theorem diffTableCount_fParamBinomial_eq (hq : Fintype.card F % 4 = 3) (r : ℕ) (u : F)
    {a : F} (ha : a ≠ 0) (b : F) :
    Function.diffTableCount (fParamBinomial F r u) a b =
      if quadraticChar F a = 1 then
        Function.diffTableCount (fParamBinomial F r u) 1 (b / a ^ r)
      else
        Function.diffTableCount (fParamBinomial F r u) 1 (b / ((-1 : F) ^ (r + 1) * a ^ r)) := by
  rw [Function.diffTableCount_eq_card_filter]
  rcases quadraticChar_dichotomy ha with hchi | hchi
  · simp only [hchi, ↓reduceIte, Function.diffTableCount_eq_card_filter]
    refine card_filter_equiv (Equiv.mulLeft₀ a ha).symm _ _ fun x ↦ ?_
    simp only [Function.addDeriv_apply, Equiv.mulLeft₀_symm_apply,
      show a⁻¹ * x + 1 = a⁻¹ * (x + a) by field_simp]
    rw [scale_sub r u ha hchi, div_eq_iff_scale (pow_ne_zero r ha)]
  · have hne : quadraticChar F a ≠ 1 := by rw [hchi]; decide
    have hc_inv : ((-a) ^ r)⁻¹ = -(((-1 : F) ^ (r + 1) * a ^ r)⁻¹) := by
      rw [show -a = -1 * a by ring, mul_pow, pow_succ']
      field_simp
    simp only [hne, ↓reduceIte, Function.diffTableCount_eq_card_filter]
    refine card_filter_equiv (negInvShift ha) _ _ fun x ↦ ?_
    simp only [Function.addDeriv_apply]
    rw [negInvShift_add_one, show negInvShift ha x = (-a)⁻¹ * (x + a) from rfl,
      scale_sub r u (neg_ne_zero.mpr ha) (chi_neg_of_neg_one hq hchi) x (x + a),
      show ((-a) ^ r)⁻¹ * (fParamBinomial F r u x - fParamBinomial F r u (x + a)) =
        ((-1 : F) ^ (r + 1) * a ^ r)⁻¹ * (fParamBinomial F r u (x + a) - fParamBinomial F r u x)
        by rw [hc_inv]; ring,
      div_eq_iff_scale (neg_one_pow_mul_ne_zero (r + 1) r ha)]

/-- **Lemma 2.2** (`\label{Fruproperty2_lemma}`, boomerang part). -/
theorem boomerangCount_fParamBinomial_eq (hq : Fintype.card F % 4 = 3) (r : ℕ) (u : F)
    {a : F} (ha : a ≠ 0) (b : F) : boomerangCount (fParamBinomial F r u) a b =
      if quadraticChar F a = 1 then boomerangCount (fParamBinomial F r u) 1 (b / a ^ r)
      else boomerangCount (fParamBinomial F r u) 1 (b / ((-1 : F) ^ r * a ^ r)) := by
  rw [boomerangCount_eq_card_filter]
  rcases quadraticChar_dichotomy ha with hchi | hchi
  · simp only [hchi, ↓reduceIte, boomerangCount_eq_card_filter]
    let e := (Equiv.mulLeft₀ a ha).symm
    refine card_filter_equiv (e.prodCongr e) _ _ fun p ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, e, Equiv.mulLeft₀_symm_apply,
      show ∀ z : F, a⁻¹ * z + 1 = a⁻¹ * (z + a) from fun z ↦ by field_simp,
      scale_sub r u ha hchi, div_eq_iff_scale (pow_ne_zero r ha)]
  · have hne : quadraticChar F a ≠ 1 := by rw [hchi]; decide
    have hneg := chi_neg_of_neg_one hq hchi
    have ha_pow : (-a) ^ r = (-1 : F) ^ r * a ^ r := by rw [show -a = -1 * a by ring, mul_pow]
    have hc' := neg_one_pow_mul_ne_zero r r ha
    simp only [hne, ↓reduceIte, boomerangCount_eq_card_filter]
    refine card_filter_equiv ((negInvShift ha).prodCongr (negInvShift ha)) _ _ fun p ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
    rw [negInvShift_add_one, negInvShift_add_one,
      show negInvShift ha p.1 = (-a)⁻¹ * (p.1 + a) from rfl,
      show negInvShift ha p.2 = (-a)⁻¹ * (p.2 + a) from rfl,
      scale_sub r u (neg_ne_zero.mpr ha) hneg (p.1 + a) (p.2 + a),
      scale_sub r u (neg_ne_zero.mpr ha) hneg p.1 p.2, ha_pow,
      div_eq_iff_scale hc', div_eq_iff_scale hc', and_comm]

/-- Differential table count equality between `F_{r,-1}` and `F_r` at `a = 1` when
`q ≡ 3 (mod 4)`. -/
theorem diffTableCount_fParamBinomial_neg_one_one (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (b : F) :
    Function.diffTableCount (fParamBinomial F r (-1)) 1 b =
      Function.diffTableCount (fBinomial F r) 1 ((-1 : F) ^ (r + 1) * b) := by
  have hsq : (-1 : F) ^ (r + 1) * (-1 : F) ^ (r + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let e : F ≃ F := ⟨fun x ↦ -x - 1, fun y ↦ -y - 1,
    fun x ↦ by dsimp; ring, fun y ↦ by dsimp; ring⟩
  rw [Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
  refine card_filter_equiv e _ _ fun x ↦ ?_
  have hL : ∀ z : F, fParamBinomial F r (-1) z = (-1 : F) ^ r * fBinomial F r (-z) := fun z ↦ by
    have hsq_r : (-1 : F) ^ (r * 2) = 1 := by
      rw [mul_comm, pow_mul]
      norm_num
    simp only [fParamBinomial_apply, fBinomial_apply, show -z = -1 * z by ring, map_mul,
      chi_neg_one hq, mul_pow]
    push_cast
    ring_nf
    rw [hsq_r]
    ring
  simp only [Function.addDeriv_apply, hL, e, Equiv.coe_fn_mk]
  rw [show -(x + 1) = -x - 1 by ring]
  have hrel :
      (-1 : F) ^ r * fBinomial F r (-x - 1) - (-1 : F) ^ r * fBinomial F r (-x) =
        (-1 : F) ^ (r + 1) * (fBinomial F r (-x - 1 + 1) - fBinomial F r (-x - 1)) := by
    rw [show (-x - 1 : F) + 1 = -x by ring, pow_succ]
    ring
  rw [hrel]
  constructor
  · intro h
    calc
      fBinomial F r (-x - 1 + 1) - fBinomial F r (-x - 1)
          = ((-1 : F) ^ (r + 1) * (-1 : F) ^ (r + 1)) *
              (fBinomial F r (-x - 1 + 1) - fBinomial F r (-x - 1)) := by rw [hsq, one_mul]
      _ = (-1 : F) ^ (r + 1) * b := by rw [mul_assoc, h]
  · intro h
    rw [h, ← mul_assoc, hsq, one_mul]

/-- Permutation invariance of `δ_{F_{r,u}}(a, ·)` for `a ≠ 0` when `q ≡ 3 (mod 4)`. -/
theorem diffTableCount_fParamBinomial_eq_one_of_ne_zero (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (u : F) {a : F} (ha : a ≠ 0) :
    ∃ g : F ≃ F, ∀ b : F,
      Function.diffTableCount (fParamBinomial F r u) a b =
        Function.diffTableCount (fParamBinomial F r u) 1 (g b) := by
  obtain ⟨g, _, hg⟩ := exists_divRight (quadraticChar F a = 1) (a ^ r)
    ((-1 : F) ^ (r + 1) * a ^ r) (pow_ne_zero r ha) (neg_one_pow_mul_ne_zero (r + 1) r ha)
  exact ⟨g, fun b ↦ by rw [diffTableCount_fParamBinomial_eq hq r u ha b, hg]; split_ifs <;> rfl⟩

/-- Permutation invariance of `β_{F_{r,u}}(a, ·)` for `a ≠ 0` when `q ≡ 3 (mod 4)`. -/
theorem boomerangCount_fParamBinomial_eq_one_of_ne_zero (hq : Fintype.card F % 4 = 3) (r : ℕ)
    (u : F) {a : F} (ha : a ≠ 0) :
    ∃ g : F ≃ F, g 0 = 0 ∧ ∀ b : F,
      boomerangCount (fParamBinomial F r u) a b =
        boomerangCount (fParamBinomial F r u) 1 (g b) := by
  obtain ⟨g, hg0, hg⟩ := exists_divRight (quadraticChar F a = 1) (a ^ r)
    ((-1 : F) ^ r * a ^ r) (pow_ne_zero r ha) (neg_one_pow_mul_ne_zero r r ha)
  exact ⟨g, hg0, fun b ↦ by
    rw [boomerangCount_fParamBinomial_eq hq r u ha b, hg]; split_ifs <;> rfl⟩

/-- Permutation invariance of `δ_{F_r}(a, ·)` for `a ≠ 0` when `q ≡ 3 (mod 4)`. -/
theorem diffTableCount_fBinomial_eq_one_of_ne_zero (hq : Fintype.card F % 4 = 3) (r : ℕ)
    {a : F} (ha : a ≠ 0) :
    ∃ g : F ≃ F, ∀ b : F,
      Function.diffTableCount (fBinomial F r) a b =
        Function.diffTableCount (fBinomial F r) 1 (g b) := by
  simpa only [← fBinomial_eq_fParamBinomial] using
    diffTableCount_fParamBinomial_eq_one_of_ne_zero hq r 1 ha

/-- Permutation invariance of `β_{F_r}(a, ·)` for `a ≠ 0` when `q ≡ 3 (mod 4)`. -/
theorem boomerangCount_fBinomial_eq_one_of_ne_zero (hq : Fintype.card F % 4 = 3) (r : ℕ)
    {a : F} (ha : a ≠ 0) :
    ∃ g : F ≃ F, g 0 = 0 ∧ ∀ b : F,
      boomerangCount (fBinomial F r) a b = boomerangCount (fBinomial F r) 1 (g b) := by
  simpa only [← fBinomial_eq_fParamBinomial] using
    boomerangCount_fParamBinomial_eq_one_of_ne_zero hq r 1 ha

/-- Linear equivalence between `F_{r,-1}` and `F_{r,1}` when `q ≡ 3 (mod 4)`. -/
theorem linearlyEquivalent_fParamBinomial_neg_one_one (hq : Fintype.card F % 4 = 3) (r : ℕ) :
    LinearlyEquivalent (fParamBinomial F r (-1)) (fParamBinomial F r 1) := by
  have hsq : (-1 : F) ^ r * (-1 : F) ^ r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let L₁ : F ≃+ F := ⟨⟨fun y ↦ (-1 : F) ^ r * y, fun y ↦ (-1 : F) ^ r * y,
    fun y ↦ by dsimp; rw [← mul_assoc, hsq, one_mul],
    fun y ↦ by dsimp; rw [← mul_assoc, hsq, one_mul]⟩, fun _ _ ↦ mul_add _ _ _⟩
  rw [linearlyEquivalent_iff]
  refine ⟨L₁, AddEquiv.neg F, fun x ↦ ?_⟩
  simp only [L₁, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddEquiv.neg_apply, fParamBinomial_apply,
    show -x = -1 * x by ring, map_mul, chi_neg_one hq, mul_pow]
  push_cast
  rw [← mul_assoc ((-1 : F) ^ r), ← mul_assoc ((-1 : F) ^ r), hsq]
  ring

/-- Affine equivalence between `F_{r,-1}` and `F_{r,1}` when `q ≡ 3 (mod 4)`. -/
theorem affinelyEquivalent_fParamBinomial_neg_one_one (hq : Fintype.card F % 4 = 3) (r : ℕ) :
    AffinelyEquivalent (fParamBinomial F r (-1)) (fParamBinomial F r 1) :=
  (linearlyEquivalent_fParamBinomial_neg_one_one hq r).affinelyEquivalent

end Lemma2_2

end Papers.arxiv_2512_17603
