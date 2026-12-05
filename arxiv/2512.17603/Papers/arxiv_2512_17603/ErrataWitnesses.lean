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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2512_17603.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17603.Preliminaries

/-!
# Intended-Domain Witnesses, Sharpness Examples, and Counterexamples

Finite-field non-vacuity witnesses, condition-sharpness examples, and compiled-TeX
counterexamples for Koo, Kwon, Ko, and Kim (`arXiv:2512.17603v2`, `Locally-APNBinomialsR.tex`):

1. Intended-domain non-vacuity witnesses (`zmod11_r3_nonvacuity` on `𝔽_{11}` with `r = 3`,
   `galoisField27_r2_nonvacuity` on `𝔽_{27}` with `r = 2`, `zmod7_r3_S00_nonvacuity` on `𝔽_7`
   with `r = 3` exercising the `q ≡ 7 (mod 12)` regime of Lemma 3.6, and
   `zmod23_r3_nonvacuity` on `𝔽_{23}` with `r = 3`, matching Table 4).
2. Sharpness witnesses for the `gcd(k, n) = 1` condition included in `arXiv:2512.17603v2`
   Table 1 Row 12 (`Locally-APNBinomialsR.tex:163`), Table 2 Row 7
   (`Locally-APNBinomialsR.tex:235`), and Table 3 Row 2 (`Locally-APNBinomialsR.tex:403`):
   `coulterMatthews_coprime_sharpness_gf27` and `coulterMatthews_coprime_sharpness_gf3pow9`.
3. Counterexamples to the two remaining statement discrepancies in `arXiv:2512.17603v2` (see
   `Papers/arxiv_2512_17603/README.md` `## Formalization Notes`):
   - `table2_row10_counterexample_gf27` (`Locally-APNBinomialsR.tex:238`),
   - `lemma36_counterexample_gf27` (`Locally-APNBinomialsR.tex:594-603`).

## Main declarations

- `Papers.arxiv_2512_17603.zmod11_r3_nonvacuity`
- `Papers.arxiv_2512_17603.galoisField27_r2_nonvacuity`
- `Papers.arxiv_2512_17603.zmod7_r3_S00_nonvacuity`
- `Papers.arxiv_2512_17603.zmod23_r3_nonvacuity`
- `Papers.arxiv_2512_17603.coulterMatthews_coprime_sharpness_gf27`
- `Papers.arxiv_2512_17603.coulterMatthews_coprime_sharpness_gf3pow9`
- `Papers.arxiv_2512_17603.table2_row10_counterexample_gf27`
- `Papers.arxiv_2512_17603.lemma36_counterexample_gf27`

## Source correspondence

- `Locally-APNBinomialsR.tex`: Table 1 Row 12 (`\label{table_DU_Fru}`, line 163), Table 2 Rows 7
  and 10 (`\label{table_BU_Fr}`, lines 235 and 238), Table 3 Row 2 (`\label{table_r}`, line 403),
  Lemma 3.6 (`\label{DU_lemma r=3 S00}`, lines 594–603), Table 4 (`\label{table_ds}`, lines
  750–751), and Sections 3–4 non-vacuity examples over `𝔽_7`, `𝔽_{11}`, `𝔽_{23}`, and `𝔽_{27}`.

## Formalization notes

- Sharpness of `gcd(k, n) = 1`: `arXiv:2512.17603v2` explicitly includes `gcd(k, n) = 1` for
  `r = (3 ^ k + 1) / 2` in Table 1 Row 12, Table 2 Row 7, and Table 3 Row 2
  (`Locally-APNBinomialsR.tex:163, 235, 403`). The witnesses
  `coulterMatthews_coprime_sharpness_gf27` and `coulterMatthews_coprime_sharpness_gf3pow9` confirm
  that this condition is sharp (see `README.md` `## Formalization Notes`).
- Table 2 Row 10 (`\label{table_BU_Fr}`, `Locally-APNBinomialsR.tex:238`): prints exponent
  `(3 ^ (n + 1) - 1) / 2` instead of `(3 ^ ((n + 1) / 2) - 1) / 2`; for `p = 3, n = 3`,
  `r = 40` satisfies `β_{F_{40}} > 2` (`table2_row10_counterexample_gf27`, `README.md`
  `## Formalization Notes`).
- Lemma 3.6 (`\label{DU_lemma r=3 S00}`, `Locally-APNBinomialsR.tex:594-603`): states the
  `D_{00}(b)` formula under `q ≡ 3 (mod 4)` without excluding `ringChar F = 3` (`p = 3`), where
  `3 = 0` in `𝔽_q` (`lemma36_counterexample_gf27`, `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

/-- Primality fact for `7`. -/
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Primality fact for `11`. -/
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Primality fact for `23`. -/
local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Finite type instance on `GaloisField 3 3`. -/
noncomputable local instance instFintypeGaloisField27 : Fintype (GaloisField 3 3) :=
  Fintype.ofFinite (GaloisField 3 3)

/-- Classical decidable equality on `GaloisField 3 3`. -/
noncomputable local instance instDecidableEqGaloisField27 : DecidableEq (GaloisField 3 3) :=
  Classical.decEq (GaloisField 3 3)

/-- Finite type instance on `GaloisField 3 9`. -/
noncomputable local instance instFintypeGaloisField3Pow9 : Fintype (GaloisField 3 9) :=
  Fintype.ofFinite (GaloisField 3 9)

/-- Classical decidable equality on `GaloisField 3 9`. -/
noncomputable local instance instDecidableEqGaloisField3Pow9 : DecidableEq (GaloisField 3 9) :=
  Classical.decEq (GaloisField 3 9)

section Helpers

private lemma quadraticChar_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (x : F) : quadraticChar F x =
      if x = 0 then 0 else if x ^ (Fintype.card F / 2) = 1 then 1 else -1 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hchar hx, hx]

private lemma fBinomial_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {r : ℕ} (hr : 0 < r) (x : F) :
    fBinomial F r x = if x ^ (Fintype.card F / 2) = 1 then 2 * x ^ r else 0 := by
  by_cases hx : x = 0
  · have hpos : 0 < Fintype.card F / 2 :=
      Nat.div_pos (Nat.succ_le_of_lt Fintype.one_lt_card) (by decide)
    simp [hx, zero_pow hr.ne', zero_pow hpos.ne']
  · rw [fBinomial_apply, quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hchar hx]
    split_ifs <;> [ring; norm_num]

private lemma diffSpectrumCount_eq_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (i : ℕ) : diffSpectrumCount f i = (Finset.univ.filter fun b : F ↦
      (Finset.univ.filter fun x : F ↦ f (x + 1) - f x = b).card = i).card :=
  diffSpectrumCount_eq_card_filter_of_iff f i fun b ↦ by
    rw [Function.diffTableCount_eq_card_filter]; simp_rw [Function.addDeriv_apply]; rfl

private lemma boomerangCount_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (a b : F) : boomerangCount f a b = ∑ x : F,
      (Finset.univ.filter fun y : F ↦ f x - f y = b ∧ f (x + a) - f (y + a) = b).card := by
  rw [boomerangCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm

private lemma boomerangSpectrumCount_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (i : ℕ) : boomerangSpectrumCount f i = (Finset.univ.filter fun b : F ↦
      b ≠ 0 ∧ (∑ x : F, (Finset.univ.filter fun y : F ↦
        f x - f y = b ∧ f (x + 1) - f (y + 1) = b).card) = i).card :=
  boomerangSpectrumCount_eq_card_filter_of_iff f i fun b ↦ by rw [boomerangCount_eq_sum]

private lemma card_filter_bij {α β : Type*} [Fintype α] [Fintype β]
    (toFun : α → β) (invFun : β → α) (left_inv : ∀ a, invFun (toFun a) = a)
    (right_inv : ∀ b, toFun (invFun b) = b) (P : α → Prop) [DecidablePred P]
    (Q : β → Prop) [DecidablePred Q] (hPQ : ∀ a, Q (toFun a) ↔ P a) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun b _ ↦ invFun b) ?_
    (fun b₁ _ b₂ _ h ↦ by rw [← right_inv b₁, ← right_inv b₂, h]) ?_
  · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; rwa [← hPQ, right_inv]
  · intro a ha; exact ⟨toFun a, by simpa [hPQ] using ha, left_inv a⟩

end Helpers

section RingEquivTransfer

private lemma ringEquiv_isSquare {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂) (x : R₁) :
    IsSquare (e x) ↔ IsSquare x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using congrArg e.symm hy⟩,
   fun ⟨z, hz⟩ ↦ ⟨e z, hz ▸ map_mul e z z⟩⟩

universe u v

private lemma ringEquiv_diffTableCount_of_map {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] [Finite F₁] [Finite F₂] {f₁ : F₁ → F₁} {f₂ : F₂ → F₂}
    (e : F₁ ≃+* F₂) (hf : ∀ x : F₁, f₂ (e x) = e (f₁ x)) (a b : F₁) :
    Function.diffTableCount f₂ (e a) (e b) = Function.diffTableCount f₁ a b := by
  classical
  have : Fintype F₁ := Fintype.ofFinite F₁; have : Fintype F₂ := Fintype.ofFinite F₂
  rw [Function.diffTableCount_eq_card_filter, Function.diffTableCount_eq_card_filter]
  refine card_filter_bij e e.symm e.symm_apply_apply e.apply_symm_apply _ _ fun y ↦ ?_
  simp only [Function.addDeriv_apply]; rw [← map_add e, hf, hf, ← map_sub e, e.injective.eq_iff]

private lemma ringEquiv_isLocallyAPN_imp_of_map {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Field F₂] [Finite F₁] [Finite F₂] {f₁ : F₁ → F₁} {f₂ : F₂ → F₂}
    (e : F₁ ≃+* F₂) (hf : ∀ x : F₁, f₂ (e x) = e (f₁ x)) (hA : IsLocallyAPN f₁) :
    IsLocallyAPN f₂ := by
  rw [isLocallyAPN_iff] at hA ⊢
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hA.1 (e.symm a) ((map_ne_zero_iff e.symm e.symm.injective).mpr ha)
    refine ⟨e.toEquiv.symm.trans (g.trans e.toEquiv), fun b ↦ ?_⟩
    have h1 := ringEquiv_diffTableCount_of_map e hf (e.symm a) (e.symm b)
    have h2 := ringEquiv_diffTableCount_of_map e hf 1 (g (e.symm b))
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [map_one e] at h2; rw [h1, hg (e.symm b), ← h2]; rfl
  · have h1 := hA.2 (e.symm b) fun ⟨n, hn⟩ ↦ hb ⟨n, by simpa using congrArg e hn⟩
    have h2 := ringEquiv_diffTableCount_of_map e hf 1 (e.symm b)
    rw [map_one e, e.apply_symm_apply] at h2; rwa [h2]

variable {F₁ : Type u} {F₂ : Type v} [Field F₁] [Fintype F₁] [DecidableEq F₁]
  [Field F₂] [Fintype F₂] [DecidableEq F₂]

private lemma ringEquiv_quadraticChar (e : F₁ ≃+* F₂) (x : F₁) :
    quadraticChar F₂ (e x) = quadraticChar F₁ x := by
  simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff e e.injective,
    ringEquiv_isSquare]

private lemma ringEquiv_fBinomial (e : F₁ ≃+* F₂) (r : ℕ) (x : F₁) :
    fBinomial F₂ r (e x) = e (fBinomial F₁ r x) := by
  rw [fBinomial_apply, fBinomial_apply, ringEquiv_quadraticChar]; simp

private lemma ringEquiv_fParamBinomial_neg_one (e : F₁ ≃+* F₂) (r : ℕ) (x : F₁) :
    fParamBinomial F₂ r (-1) (e x) = e (fParamBinomial F₁ r (-1) x) := by
  rw [fParamBinomial_apply, fParamBinomial_apply, ringEquiv_quadraticChar]; simp

private lemma ringEquiv_diffTableCount (e : F₁ ≃+* F₂) (r : ℕ) (a b : F₁) :
    Function.diffTableCount (fBinomial F₂ r) (e a) (e b) =
      Function.diffTableCount (fBinomial F₁ r) a b :=
  ringEquiv_diffTableCount_of_map e (ringEquiv_fBinomial e r) a b

private lemma ringEquiv_diffUniformity (e : F₁ ≃+* F₂) (r : ℕ) :
    Function.differentialUniformity (fBinomial F₂ r) =
      Function.differentialUniformity (fBinomial F₁ r) := by
  refine le_antisymm (Function.differentialUniformity_le fun a ha b ↦ ?_)
    (Function.differentialUniformity_le fun a ha b ↦ ?_)
  · simpa [← ringEquiv_diffTableCount e r (e.symm a) (e.symm b), e.apply_symm_apply] using
      Function.le_differentialUniformity (fBinomial F₁ r)
        ((map_ne_zero_iff e.symm e.symm.injective).mpr ha) (e.symm b)
  · simpa [ringEquiv_diffTableCount e r a b] using Function.le_differentialUniformity
      (fBinomial F₂ r) ((map_ne_zero_iff e e.injective).mpr ha) (e b)

private lemma ringEquiv_isLocallyAPN (e : F₁ ≃+* F₂) (r : ℕ) :
    IsLocallyAPN (fBinomial F₂ r) ↔ IsLocallyAPN (fBinomial F₁ r) :=
  ⟨ringEquiv_isLocallyAPN_imp_of_map e.symm (ringEquiv_fBinomial e.symm r),
   ringEquiv_isLocallyAPN_imp_of_map e (ringEquiv_fBinomial e r)⟩

private lemma ringEquiv_diffSpectrumCount (e : F₁ ≃+* F₂) (r i : ℕ) :
    diffSpectrumCount (fBinomial F₂ r) i = diffSpectrumCount (fBinomial F₁ r) i := by
  classical
  rw [diffSpectrumCount_eq_card_filter, diffSpectrumCount_eq_card_filter]
  refine card_filter_bij e e.symm e.symm_apply_apply e.apply_symm_apply _ _ fun y ↦ ?_
  have h := ringEquiv_diffTableCount e r 1 y; rw [map_one e] at h; rw [h]

private lemma ringEquiv_boomerangCount (e : F₁ ≃+* F₂) (r : ℕ) (a b : F₁) :
    boomerangCount (fBinomial F₂ r) (e a) (e b) = boomerangCount (fBinomial F₁ r) a b := by
  rw [boomerangCount_eq_card_filter, boomerangCount_eq_card_filter]
  refine card_filter_bij (fun q : F₁ × F₁ ↦ (e q.1, e q.2))
    (fun p : F₂ × F₂ ↦ (e.symm p.1, e.symm p.2))
    (fun q ↦ Prod.ext (e.symm_apply_apply q.1) (e.symm_apply_apply q.2))
    (fun p ↦ Prod.ext (e.apply_symm_apply p.1) (e.apply_symm_apply p.2)) _ _ fun q ↦ ?_
  rw [ringEquiv_fBinomial, ringEquiv_fBinomial, ← map_sub e, e.injective.eq_iff, ← map_add e,
    ← map_add e, ringEquiv_fBinomial, ringEquiv_fBinomial, ← map_sub e, e.injective.eq_iff]

private lemma ringEquiv_boomerangUniformity (e : F₁ ≃+* F₂) (r : ℕ) :
    boomerangUniformity (fBinomial F₂ r) = boomerangUniformity (fBinomial F₁ r) := by
  refine le_antisymm (boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_)
    (boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_)
  · simpa [← ringEquiv_boomerangCount e r (e.symm a) (e.symm b), e.apply_symm_apply] using
      boomerangCount_le_boomerangUniformity (fBinomial F₁ r)
        ((map_ne_zero_iff e.symm e.symm.injective).mpr ha)
        ((map_ne_zero_iff e.symm e.symm.injective).mpr hb)
  · simpa [ringEquiv_boomerangCount e r a b] using boomerangCount_le_boomerangUniformity
      (fBinomial F₂ r) ((map_ne_zero_iff e e.injective).mpr ha)
      ((map_ne_zero_iff e e.injective).mpr hb)

private lemma ringEquiv_boomerangSpectrumCount (e : F₁ ≃+* F₂) (r i : ℕ) :
    boomerangSpectrumCount (fBinomial F₂ r) i = boomerangSpectrumCount (fBinomial F₁ r) i := by
  rw [boomerangSpectrumCount_eq_sum, boomerangSpectrumCount_eq_sum]
  refine card_filter_bij e e.symm e.symm_apply_apply e.apply_symm_apply _ _ fun y ↦ ?_
  have h := ringEquiv_boomerangCount e r 1 y
  rw [map_one e, boomerangCount_eq_sum, boomerangCount_eq_sum] at h
  rw [map_ne_zero_iff e e.injective, h]

private lemma ringEquiv_diffCharCount (e : F₁ ≃+* F₂) (r i j : ℕ) (b : F₁) :
    diffCharCount F₂ r i j (e b) = diffCharCount F₁ r i j b := by
  rw [diffCharCount_def, diffCharCount_def, charSet_def, charSet_def,
    Finset.filter_filter, Finset.filter_filter]
  refine card_filter_bij e e.symm e.symm_apply_apply e.apply_symm_apply _ _ fun y ↦ ?_
  simp only [ringEquiv_quadraticChar, ← map_one e, ← map_add e, ringEquiv_fBinomial, ← map_sub e,
    e.injective.eq_iff]

private lemma ringEquiv_charSet_diffPow_card (e : F₁ ≃+* F₂) (r : ℕ) (b : F₁) :
    ((charSet F₂ 0 0).filter fun x ↦ (x + 1) ^ r - x ^ r = e b).card =
      ((charSet F₁ 0 0).filter fun x ↦ (x + 1) ^ r - x ^ r = b).card := by
  rw [charSet_def, charSet_def, Finset.filter_filter, Finset.filter_filter]
  refine card_filter_bij e e.symm e.symm_apply_apply e.apply_symm_apply _ _ fun y ↦ ?_
  simp only [ringEquiv_quadraticChar, ← map_one e, ← map_add e, ← map_pow e, ← map_sub e,
    e.injective.eq_iff]

end RingEquivTransfer

section GF27Model

/-- Explicit polynomial-basis representation of `𝔽_{27} ≅ 𝔽_3[α]/(α^3 - α + 1)`. -/
@[ext]
private structure GF27 where (c0 : ZMod 3) (c1 : ZMod 3) (c2 : ZMod 3)
deriving DecidableEq

private instance instFintypeGF27 : Fintype GF27 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, invFun := fun x ↦ ⟨x.c0, x.c1, x.c2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private instance instZeroGF27 : Zero GF27 := ⟨⟨0, 0, 0⟩⟩
private instance instOneGF27 : One GF27 := ⟨⟨1, 0, 0⟩⟩
private instance instAddGF27 : Add GF27 := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
private instance instNegGF27 : Neg GF27 := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2⟩⟩
private instance instSubGF27 : Sub GF27 := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
private instance instMulGF27 : Mul GF27 := ⟨fun a b ↦
  ⟨a.c0 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 + 2 * a.c2 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c2 * b.c2⟩⟩
private instance instSMulNatGF27 : SMul ℕ GF27 := ⟨fun n a ↦ ⟨n * a.c0, n * a.c1, n * a.c2⟩⟩
private instance instSMulIntGF27 : SMul ℤ GF27 := ⟨fun n a ↦ ⟨n * a.c0, n * a.c1, n * a.c2⟩⟩
private instance instNatCastGF27 : NatCast GF27 := ⟨fun n ↦ ⟨n, 0, 0⟩⟩
private instance instIntCastGF27 : IntCast GF27 := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp] private lemma gf27_zero : (0 : GF27) = ⟨0, 0, 0⟩ := rfl
@[simp] private lemma gf27_one : (1 : GF27) = ⟨1, 0, 0⟩ := rfl
@[simp] private lemma gf27_add (a b : GF27) : (a + b).c0 = a.c0 + b.c0 ∧
    (a + b).c1 = a.c1 + b.c1 ∧ (a + b).c2 = a.c2 + b.c2 := ⟨rfl, rfl, rfl⟩
@[simp] private lemma gf27_neg (a : GF27) : -a = ⟨-a.c0, -a.c1, -a.c2⟩ := rfl
@[simp] private lemma gf27_sub (a b : GF27) : (a - b).c0 = a.c0 - b.c0 ∧
    (a - b).c1 = a.c1 - b.c1 ∧ (a - b).c2 = a.c2 - b.c2 := ⟨rfl, rfl, rfl⟩
@[simp] private lemma gf27_mul (a b : GF27) :
    (a * b).c0 = a.c0 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1) ∧
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 + 2 * a.c2 * b.c2 ∧
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c2 * b.c2 := ⟨rfl, rfl, rfl⟩
private lemma gf27_nsmul (n : ℕ) (a : GF27) : n • a = ⟨n * a.c0, n * a.c1, n * a.c2⟩ := rfl
private lemma gf27_zsmul (n : ℤ) (a : GF27) : n • a = ⟨n * a.c0, n * a.c1, n * a.c2⟩ := rfl
@[simp] private lemma gf27_natCast (n : ℕ) : (n : GF27) = ⟨n, 0, 0⟩ := rfl
@[simp] private lemma gf27_intCast (n : ℤ) : (n : GF27) = ⟨n, 0, 0⟩ := rfl

private instance instCommRingGF27 : CommRing GF27 where
  toZero := instZeroGF27; toOne := instOneGF27; toAdd := instAddGF27
  toNeg := instNegGF27; toSub := instSubGF27; toMul := instMulGF27
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·); nsmul_zero a := by ext <;> exact zero_mul _
  nsmul_succ n a := by ext <;> simp [gf27_nsmul] <;> ring
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := (· • ·); zsmul_zero' a := by ext <;> exact zero_mul _
  zsmul_succ' n a := by ext <;> simp [gf27_zsmul] <;> ring
  zsmul_neg' n a := by ext <;> simp [gf27_zsmul] <;> ring
  add_comm a b := by ext <;> exact add_comm _ _
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
  natCast := Nat.cast; natCast_zero := rfl; natCast_succ n := by ext <;> simp
  intCast := Int.cast; intCast_ofNat _ := rfl; intCast_negSucc n := by ext <;> simp

private def gf27Pow25 (a : GF27) : GF27 :=
  let a2 := a * a; let a4 := a2 * a2; let a8 := a4 * a4; let a16 := a8 * a8; a16 * a8 * a
private def gf27Inv (a : GF27) : GF27 :=
  if a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0 then 0 else gf27Pow25 a
private lemma gf27_mul_inv_cancel (a : GF27) (ha : a ≠ 0) : a * gf27Inv a = 1 := by
  rcases a with ⟨c0, c1, c2⟩
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> first | exact absurd rfl ha | decide

private instance instFieldGF27 : Field GF27 where
  toCommRing := instCommRingGF27; inv := gf27Inv; mul_inv_cancel := gf27_mul_inv_cancel
  inv_zero := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnratCast q := (q.num : GF27) * gf27Inv (q.den : GF27); nnratCast_def _ := rfl
  nnqsmul q a := ((q.num : GF27) * gf27Inv (q.den : GF27)) * a; nnqsmul_def _ _ := rfl
  ratCast q := (q.num : GF27) * gf27Inv (q.den : GF27); ratCast_def _ := rfl
  qsmul q a := ((q.num : GF27) * gf27Inv (q.den : GF27)) * a; qsmul_def _ _ := rfl

private lemma gf27_ringChar_ne_two : ringChar GF27 ≠ 2 := by
  have hdvd : ringChar GF27 ∣ 3 := ringChar.dvd (by decide : (3 : GF27) = 0)
  intro h2; rw [h2] at hdvd; omega

private noncomputable def gf27EquivGaloisField : GF27 ≃+* GaloisField 3 3 :=
  FiniteField.ringEquivOfCardEq (by
    rw [show Fintype.card GF27 = 27 by decide, ← Nat.card_eq_fintype_card,
      GaloisField.card 3 3 (by decide)]; norm_num)

private lemma gf27_mem_range_natCast (b : GF27) :
    b ∈ Set.range (Nat.cast : ℕ → GF27) ↔ b.c1 = 0 ∧ b.c2 = 0 :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨by rw [← hn]; rfl, by rw [← hn]; rfl⟩,
   fun ⟨h1, h2⟩ ↦ ⟨b.c0.val, GF27.ext (ZMod.natCast_zmod_val b.c0) h1.symm h2.symm⟩⟩

end GF27Model

section GF3Pow9Model

open Polynomial

private noncomputable def polyOfList (cs : List (ZMod 3)) : Polynomial (ZMod 3) :=
  cs.foldr (fun c p ↦ C c + X * p) 0

private lemma polyOfList_nil : polyOfList [] = 0 := rfl
private lemma polyOfList_cons (c : ZMod 3) (cs : List (ZMod 3)) :
    polyOfList (c :: cs) = C c + X * polyOfList cs := rfl
private lemma C_two_eq_neg_one : C (2 : ZMod 3) = -1 := by
  rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]

private def polyScale (a : ZMod 3) (cs : List (ZMod 3)) : List (ZMod 3) := cs.map (a * ·)
private def polyAdd : List (ZMod 3) → List (ZMod 3) → List (ZMod 3)
  | [], bs => bs | as, [] => as | a :: as, b :: bs => (a + b) :: polyAdd as bs
private def polySub (as bs : List (ZMod 3)) : List (ZMod 3) := polyAdd as (polyScale 2 bs)
private def polyMul : List (ZMod 3) → List (ZMod 3) → List (ZMod 3)
  | [], _ => [] | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)
private def polyNorm : List (ZMod 3) → List (ZMod 3)
  | [] => [] | c :: cs => let r := polyNorm cs; if c = 0 ∧ r = [] then [] else c :: r

private lemma polyOfList_polyScale (a : ZMod 3) (cs : List (ZMod 3)) :
    polyOfList (polyScale a cs) = C a * polyOfList cs := by
  induction cs with
  | nil => simp [polyScale, polyOfList_nil]
  | cons c cs ih => rw [polyScale, List.map_cons, polyOfList_cons, ← polyScale, ih,
      polyOfList_cons, map_mul]; ring

private lemma polyOfList_polyAdd (as bs : List (ZMod 3)) :
    polyOfList (polyAdd as bs) = polyOfList as + polyOfList bs := by
  induction as generalizing bs with
  | nil => simp [polyAdd, polyOfList_nil]
  | cons a as ih => cases bs with
    | nil => simp [polyAdd, polyOfList_nil]
    | cons b bs =>
      rw [polyAdd, polyOfList_cons, ih, polyOfList_cons, polyOfList_cons, map_add]; ring

private lemma polyOfList_polySub (as bs : List (ZMod 3)) :
    polyOfList (polySub as bs) = polyOfList as - polyOfList bs := by
  rw [polySub, polyOfList_polyAdd, polyOfList_polyScale, C_two_eq_neg_one, neg_one_mul,
    sub_eq_add_neg]

private lemma polyOfList_polyMul (as bs : List (ZMod 3)) :
    polyOfList (polyMul as bs) = polyOfList as * polyOfList bs := by
  induction as with
  | nil => simp [polyMul, polyOfList_nil]
  | cons a as ih =>
    rw [polyMul, polyOfList_polyAdd, polyOfList_polyScale, polyOfList_cons, map_zero, zero_add,
      ih, polyOfList_cons]; ring

private lemma polyOfList_polyNorm (cs : List (ZMod 3)) :
    polyOfList (polyNorm cs) = polyOfList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [polyNorm]; split_ifs with h
    · rw [polyOfList_nil, polyOfList_cons, h.1, map_zero, zero_add, ← ih, h.2,
        polyOfList_nil, mul_zero]
    · rw [polyOfList_cons, ih, polyOfList_cons]

private lemma polyOfList_coeff (cs : List (ZMod 3)) (i : ℕ) :
    (polyOfList cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [polyOfList_nil]
  | cons c cs ih => cases i <;> simp [polyOfList_cons, ih]

private lemma polyOfList_degree_lt (cs : List (ZMod 3)) :
    (polyOfList cs).degree < (cs.length : ℕ) := by
  induction cs with
  | nil => simp [polyOfList_nil]
  | cons c cs ih =>
    rw [polyOfList_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.succ_pos _))) ((degree_mul_le _ _).trans_lt ?_))
    rw [degree_X, add_comm (1 : WithBot ℕ)]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot ih

private def gf3Pow9List : List (ZMod 3) := [1, 0, 0, 0, 0, 2, 0, 0, 0, 1]
private noncomputable def gf3Pow9Poly : Polynomial (ZMod 3) := X ^ 9 + (C 2 * X ^ 5 + 1)

private lemma gf3Pow9Poly_eq : polyOfList gf3Pow9List = gf3Pow9Poly := by
  simp only [gf3Pow9List, gf3Pow9Poly, polyOfList, List.foldr_cons, List.foldr_nil, map_zero,
    map_one, mul_zero, add_zero]; ring

private lemma gf3Pow9Poly_deg_tail :
    (C (2 : ZMod 3) * X ^ 5 + 1).degree < (X ^ 9 : (ZMod 3)[X]).degree := by
  rw [degree_X_pow]
  refine (degree_add_le _ _).trans_lt (max_lt ?_
    (degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))))
  rw [degree_C_mul_X_pow 5 (by decide)]; exact WithBot.coe_lt_coe.mpr (by decide)

private lemma gf3Pow9Poly_monic : gf3Pow9Poly.Monic :=
  (monic_X_pow 9).add_of_left gf3Pow9Poly_deg_tail

private lemma gf3Pow9Poly_natDegree : gf3Pow9Poly.natDegree = 9 := by
  have hlt : (C (2 : ZMod 3) * X ^ 5 + 1).natDegree < (X ^ 9 : (ZMod 3)[X]).natDegree := by
    rw [natDegree_X_pow]; have hdeg := gf3Pow9Poly_deg_tail; rw [degree_X_pow] at hdeg
    by_cases h0 : C (2 : ZMod 3) * X ^ 5 + 1 = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
  rw [gf3Pow9Poly, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma gf3Pow9Poly_degree : gf3Pow9Poly.degree = (9 : ℕ) := by
  rw [degree_eq_natDegree gf3Pow9Poly_monic.ne_zero, gf3Pow9Poly_natDegree]

private lemma pow_27_81_of_char3 {R : Type*} [CommRing R] [CharP R 3] {β : R}
    (hβ : β ^ 9 + 2 * β ^ 5 + 1 = 0) :
    β ^ 27 = β ^ 7 + 2 * β ^ 6 + 2 * β ^ 2 + 2 ∧
      β ^ 81 = β ^ 8 + β ^ 6 + 2 * β ^ 4 + β ^ 3 + β := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3; have := Nat.fact_prime_three
  have hβ9 : β ^ 9 = β ^ 5 + 2 := by linear_combination hβ - (β ^ 5 + 1) * h3
  have hf27 : (β ^ 9) ^ 3 - ((β ^ 5) ^ 3 + 2 ^ 3) = 0 :=
    sub_eq_zero.mpr (by rw [hβ9, add_pow_char _ _ 3])
  have h27 : β ^ 27 = β ^ 7 + 2 * β ^ 6 + 2 * β ^ 2 + 2 := by
    linear_combination hf27 + (β ^ 6 + β ^ 2) * sub_eq_zero.mpr hβ9 + 2 * h3
  have h18 : β ^ 18 = β ^ 6 + β ^ 5 + 2 * β + 1 := by
    linear_combination (β ^ 9 + β ^ 5 + 2 + β) * sub_eq_zero.mpr hβ9 + (β ^ 5 + 1) * h3
  have h21 : β ^ 21 = β ^ 8 + β ^ 5 + 2 * β ^ 4 + β ^ 3 + 2 := by
    linear_combination β ^ 3 * sub_eq_zero.mpr h18 + sub_eq_zero.mpr hβ9
  have hf81 : (β ^ 27) ^ 3 - ((β ^ 7) ^ 3 + (2 * β ^ 6) ^ 3 + (2 * β ^ 2) ^ 3 + 2 ^ 3) = 0 :=
    sub_eq_zero.mpr (by rw [h27, add_pow_char _ _ 3, add_pow_char _ _ 3, add_pow_char _ _ 3])
  refine ⟨h27, by linear_combination hf81 + sub_eq_zero.mpr h21 + 8 * sub_eq_zero.mpr h18 +
    (5 * β ^ 6 + 3 * β ^ 5 + 5 * β + 6) * h3⟩

private lemma aeval_bezout_absurd {q : (ZMod 3)[X]} [Fact (Irreducible q)] (β : AdjoinRoot q)
    (hP0 : aeval β gf3Pow9Poly = 0) (aL bL rL : List (ZMod 3))
    (hid : polyNorm (polyAdd (polyMul aL gf3Pow9List) (polyMul bL (polySub rL [0, 1]))) = [1])
    (hr : aeval β (polyOfList rL) = β) : False := by
  have hbez : polyOfList aL * gf3Pow9Poly + polyOfList bL * (polyOfList rL - X) = 1 := by
    have h1 := congrArg polyOfList hid
    rw [polyOfList_polyNorm, polyOfList_polyAdd, polyOfList_polyMul, polyOfList_polyMul,
      polyOfList_polySub, gf3Pow9Poly_eq] at h1
    simpa [polyOfList_cons, polyOfList_nil] using h1
  have h1 := congrArg (aeval β) hbez
  simp only [map_add, map_mul, map_sub, map_one, hP0, hr, aeval_X, sub_self, mul_zero,
    add_zero] at h1; exact zero_ne_one h1

private lemma gf3Pow9Poly_irreducible : Irreducible gf3Pow9Poly := by
  have hp1 : gf3Pow9Poly ≠ 1 := fun h1 ↦ by
    have hdeg := congrArg natDegree h1; rw [gf3Pow9Poly_natDegree, natDegree_one] at hdeg; omega
  rw [gf3Pow9Poly_monic.irreducible_iff_lt_natDegree_lt hp1]
  intro f hf_monic hdeg hfp
  rw [gf3Pow9Poly_natDegree] at hdeg
  obtain ⟨hf_pos, hf_le⟩ := Finset.mem_Ioc.mp hdeg
  obtain ⟨q, hq_irr, hqf⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf_pos
  have hqP : q ∣ gf3Pow9Poly := hqf.trans hfp; have hq_ne0 : q ≠ 0 := hq_irr.ne_zero
  have hq_le : q.natDegree ≤ 4 :=
    (Polynomial.natDegree_le_of_dvd hqf hf_monic.ne_zero).trans (by omega)
  have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    have hc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero h0
    hq_irr.not_isUnit (hc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      fun hcz ↦ hq_ne0 (by rw [hc, hcz, map_zero])))
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let pb := AdjoinRoot.powerBasis hq_ne0
  have : Module.Finite (ZMod 3) (AdjoinRoot q) := pb.finite
  have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 3)
  have : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  have : CharP (AdjoinRoot q) 3 := charP_of_injective_ringHom AdjoinRoot.coe_injective' 3
  have hcard : Fintype.card (AdjoinRoot q) = 3 ^ q.natDegree := by
    rw [← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := AdjoinRoot q), pb.finrank,
      AdjoinRoot.powerBasis_dim, Nat.card_eq_fintype_card, ZMod.card]
  let β : AdjoinRoot q := AdjoinRoot.root q
  have hP0 : aeval β gf3Pow9Poly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr hqP]
  have hβ : β ^ 9 + 2 * β ^ 5 + 1 = 0 := by
    simpa [gf3Pow9Poly, map_ofNat, add_assoc] using hP0
  obtain ⟨h27, h81⟩ := pow_27_81_of_char3 hβ
  have hpow : β ^ (3 ^ q.natDegree) = β := by simpa [hcard] using FiniteField.pow_card β
  rcases (by omega : q.natDegree = 3 ∨ q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 4) with
      hd3 | hd124
  · rw [hd3, show (3 ^ 3 : ℕ) = 27 by decide] at hpow
    refine aeval_bezout_absurd β hP0 [1, 2, 2, 0, 2, 1, 2] [0, 2, 0, 1, 1, 1, 1, 0, 1]
      [2, 0, 2, 0, 0, 0, 2, 1] (by decide) ?_
    rw [show polyOfList [2, 0, 2, 0, 0, 0, 2, 1] =
      X ^ 7 + C 2 * X ^ 6 + C 2 * X ^ 2 + C 2 by simp [polyOfList]; ring]
    simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]; rw [← h27, hpow]
  · refine aeval_bezout_absurd β hP0 [1, 0, 0, 2, 1, 1, 0, 1] [1, 0, 0, 2, 1, 2, 0, 0, 2]
      [0, 1, 0, 1, 2, 0, 1, 0, 1] (by decide) ?_
    rw [show polyOfList [0, 1, 0, 1, 2, 0, 1, 0, 1] =
      X ^ 8 + X ^ 6 + C 2 * X ^ 4 + X ^ 3 + X by simp [polyOfList]; ring]
    simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]; rw [← h81]
    rcases hd124 with hd1 | hd2 | hd4
    · rw [hd1, pow_one] at hpow
      have h9 : β ^ 9 = β := by rw [show β ^ 9 = (β ^ 3) ^ 3 by ring, hpow, hpow]
      rw [show β ^ 81 = (β ^ 9) ^ 9 by ring, h9, h9]
    · rw [hd2, show (3 ^ 2 : ℕ) = 9 by decide] at hpow
      rw [show β ^ 81 = (β ^ 9) ^ 9 by ring, hpow, hpow]
    · rw [hd4, show (3 ^ 4 : ℕ) = 81 by decide] at hpow; exact hpow

private def polyAddX (c : ZMod 3) (cs : List (ZMod 3)) : List (ZMod 3) :=
  match cs with
  | [a1, a2, a3, a4, a5, a6, a7, a8, a9] => [c + 2 * a9, a1, a2, a3, a4, a5 + a9, a6, a7, a8]
  | _ => c :: cs

private def polyModP (cs : List (ZMod 3)) : List (ZMod 3) := cs.foldr polyAddX []
private def polyMulModP (as bs : List (ZMod 3)) : List (ZMod 3) := polyModP (polyMul as bs)
private def polyPowModP (as : List (ZMod 3)) : ℕ → List (ZMod 3)
  | 0 => [1]
  | n + 1 => polyMulModP as (polyPowModP as n)

private lemma mk_polyOfList_polyAddX (c : ZMod 3) (cs : List (ZMod 3)) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList (polyAddX c cs)) =
      AdjoinRoot.mk gf3Pow9Poly (C c + X * polyOfList cs) := by
  dsimp only [polyAddX]; split
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9; symm; rw [AdjoinRoot.mk_eq_mk]; refine ⟨C a9, ?_⟩
    simp only [polyOfList_cons, polyOfList_nil, gf3Pow9Poly, map_add, map_mul]
    linear_combination -(C a9 * X ^ 5 + C a9) *
      (by rw [C_two_eq_neg_one, neg_add_cancel] : C (2 : ZMod 3) + 1 = 0)
  · rfl

private lemma mk_polyOfList_polyModP (cs : List (ZMod 3)) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList (polyModP cs)) =
      AdjoinRoot.mk gf3Pow9Poly (polyOfList cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [polyModP] at ih ⊢
    rw [List.foldr_cons, mk_polyOfList_polyAddX, map_add, map_mul, ih, ← map_mul, ← map_add,
      ← polyOfList_cons]

private lemma mk_polyOfList_polyMulModP (as bs : List (ZMod 3)) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList (polyMulModP as bs)) =
      AdjoinRoot.mk gf3Pow9Poly (polyOfList as) * AdjoinRoot.mk gf3Pow9Poly (polyOfList bs) := by
  rw [polyMulModP, mk_polyOfList_polyModP, polyOfList_polyMul, map_mul]

private lemma mk_polyOfList_polyPowModP (as : List (ZMod 3)) (n : ℕ) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList (polyPowModP as n)) =
      (AdjoinRoot.mk gf3Pow9Poly (polyOfList as)) ^ n := by
  induction n with
  | zero => simp [polyPowModP, polyOfList_cons, polyOfList_nil]
  | succ n ih => rw [polyPowModP, mk_polyOfList_polyMulModP, ih, pow_succ']

private lemma mk_polyOfList_eq_of_norm_left (a b : List (ZMod 3))
    (h : polyNorm (polyModP a) = polyNorm b) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList a) = AdjoinRoot.mk gf3Pow9Poly (polyOfList b) := by
  rw [← mk_polyOfList_polyModP a, ← polyOfList_polyNorm (polyModP a), h, polyOfList_polyNorm]

private lemma mk_polyOfList_ne {a b : List (ZMod 3)} (ha : a.length ≤ 9) (hb : b.length ≤ 9)
    (hne : ∃ i ∈ List.range 9, a.getD i 0 ≠ b.getD i 0) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList a) ≠ AdjoinRoot.mk gf3Pow9Poly (polyOfList b) := by
  intro heq; rw [AdjoinRoot.mk_eq_mk] at heq
  have hsub : polyOfList a - polyOfList b = 0 := by
    by_contra hne0
    have hdeg (cs : List (ZMod 3)) (hcs : cs.length ≤ 9) :
        (polyOfList cs).degree < gf3Pow9Poly.degree :=
      (polyOfList_degree_lt cs).trans_le
        (by rw [gf3Pow9Poly_degree]; exact WithBot.coe_le_coe.mpr hcs)
    have hlt := (degree_sub_le (polyOfList a) (polyOfList b)).trans_lt
      (max_lt (hdeg a ha) (hdeg b hb))
    rw [gf3Pow9Poly_degree, ← natDegree_lt_iff_degree_lt hne0] at hlt
    have hle := natDegree_le_of_dvd heq hne0; rw [gf3Pow9Poly_natDegree] at hle; omega
  obtain ⟨i, _, hi⟩ := hne
  exact hi (by rw [← polyOfList_coeff a i, ← polyOfList_coeff b i, sub_eq_zero.mp hsub])

private lemma mk_polyOfList_notMem_range_natCast {cs : List (ZMod 3)} (hcs : cs.length ≤ 9)
    (hc1 : cs.getD 1 0 ≠ 0) :
    AdjoinRoot.mk gf3Pow9Poly (polyOfList cs) ∉
      Set.range (Nat.cast : ℕ → AdjoinRoot gf3Pow9Poly) := by
  rintro ⟨n, hn⟩
  have hcast : (n : AdjoinRoot gf3Pow9Poly) =
      AdjoinRoot.mk gf3Pow9Poly (polyOfList [(n : ZMod 3)]) := by
    simp [polyOfList_cons, polyOfList_nil]
  exact mk_polyOfList_ne hcs (by simp : ([(n : ZMod 3)] : List (ZMod 3)).length ≤ 9)
    ⟨1, by decide, by simpa using hc1⟩ (hn.symm.trans hcast)

private local instance instFactIrredGF3Pow9 : Fact (Irreducible gf3Pow9Poly) :=
  ⟨gf3Pow9Poly_irreducible⟩

private noncomputable local instance instFintypeAdjoinGF3Pow9 :
    Fintype (AdjoinRoot gf3Pow9Poly) :=
  have : Module.Finite (ZMod 3) (AdjoinRoot gf3Pow9Poly) :=
    (AdjoinRoot.powerBasis gf3Pow9Poly_monic.ne_zero).finite
  have : Finite (AdjoinRoot gf3Pow9Poly) := Module.finite_of_finite (ZMod 3)
  Fintype.ofFinite _

private noncomputable local instance instDecidableEqAdjoinGF3Pow9 :
    DecidableEq (AdjoinRoot gf3Pow9Poly) := Classical.decEq _

private lemma adjoinGF3Pow9_card : Fintype.card (AdjoinRoot gf3Pow9Poly) = 3 ^ 9 := by
  let pb := AdjoinRoot.powerBasis gf3Pow9Poly_monic.ne_zero
  rw [← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := AdjoinRoot gf3Pow9Poly), pb.finrank,
    AdjoinRoot.powerBasis_dim, gf3Pow9Poly_natDegree, Nat.card_eq_fintype_card, ZMod.card]

private lemma gf3Pow9_witness_mem (xL uL vL bL : List (ZMod 3))
    (hw : (∃ i ∈ List.range 9, uL.getD i 0 ≠ ([] : List (ZMod 3)).getD i 0) ∧
      (∃ i ∈ List.range 9, vL.getD i 0 ≠ ([] : List (ZMod 3)).getD i 0) ∧
      uL.length ≤ 9 ∧ vL.length ≤ 9 ∧
      polyNorm (polyModP (polyMul uL uL)) = polyNorm xL ∧
      polyNorm (polyModP (polyMul vL vL)) = polyNorm (polyAdd xL [1]) ∧
      polyNorm (polyModP (polyScale 2 (polySub
        (polyPowModP (polyAdd xL [1]) 14) (polyPowModP xL 14)))) = polyNorm bL) :
    Function.addDeriv (fBinomial (AdjoinRoot gf3Pow9Poly) 14) 1
      (AdjoinRoot.mk gf3Pow9Poly (polyOfList xL)) =
        AdjoinRoot.mk gf3Pow9Poly (polyOfList bL) := by
  obtain ⟨hu0, hv0, hulen, hvlen, hux, hvx, hdiff⟩ := hw
  let K := AdjoinRoot gf3Pow9Poly
  let mkK : List (ZMod 3) → K := fun l ↦ AdjoinRoot.mk gf3Pow9Poly (polyOfList l)
  have hu_ne : mkK uL ≠ 0 := by
    have h := mk_polyOfList_ne hulen (by decide) hu0; rwa [polyOfList_nil, map_zero] at h
  have hv_ne : mkK vL ≠ 0 := by
    have h := mk_polyOfList_ne hvlen (by decide) hv0; rwa [polyOfList_nil, map_zero] at h
  have hu_sq : mkK uL ^ 2 = mkK xL := by
    have h := mk_polyOfList_eq_of_norm_left (polyMul uL uL) xL hux
    rwa [polyOfList_polyMul, map_mul, ← sq] at h
  have hv_sq : mkK vL ^ 2 = mkK xL + 1 := by
    have h := mk_polyOfList_eq_of_norm_left (polyMul vL vL) (polyAdd xL [1]) hvx
    rwa [polyOfList_polyMul, map_mul, ← sq, polyOfList_polyAdd, polyOfList_cons,
      polyOfList_nil, mul_zero, add_zero, map_one, map_add, map_one] at h
  have hx_chi : quadraticChar K (mkK xL) = 1 := hu_sq ▸ quadraticChar_sq_one' hu_ne
  have hx1_chi : quadraticChar K (mkK xL + 1) = 1 := hv_sq ▸ quadraticChar_sq_one' hv_ne
  have hdiffK : 2 * ((mkK xL + 1) ^ 14 - mkK xL ^ 14) = mkK bL := by
    have h := mk_polyOfList_eq_of_norm_left _ bL hdiff
    rwa [polyOfList_polyScale, map_mul, map_ofNat, map_ofNat, polyOfList_polySub, map_sub,
      mk_polyOfList_polyPowModP, mk_polyOfList_polyPowModP, polyOfList_polyAdd,
      polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one, map_add, map_one] at h
  rw [Function.addDeriv_apply, fBinomial_eq_two_mul_of_char_eq_one hx1_chi,
    fBinomial_eq_two_mul_of_char_eq_one hx_chi, ← mul_sub, hdiffK]

private lemma gf3Pow9_counterexample_aux (hcard_GF : Fintype.card (GaloisField 3 9) = 3 ^ 9) :
    ¬ IsLocallyAPN (fBinomial (GaloisField 3 9) 14) ∧
      ¬ IsLocallyAPN (fParamBinomial (GaloisField 3 9) 14 (-1)) := by
  let K := AdjoinRoot gf3Pow9Poly
  let mkK : List (ZMod 3) → K := fun l ↦ AdjoinRoot.mk gf3Pow9Poly (polyOfList l)
  let bL : List (ZMod 3) := [0, 2, 1, 1, 0, 2, 2]
  let negBL : List (ZMod 3) := [0, 1, 2, 2, 0, 1, 1]
  let x1L : List (ZMod 3) := [0, 0, 0, 2, 0, 0, 1]
  let u1L : List (ZMod 3) := [0, 0, 2, 1, 0, 0, 2, 1]; let v1L : List (ZMod 3) := [1, 0, 0, 1]
  let x2L : List (ZMod 3) := [0, 1, 2, 2, 0, 0, 0, 0, 1]
  let u2L : List (ZMod 3) := [0, 0, 0, 2, 2, 2, 1]
  let v2L : List (ZMod 3) := [1, 0, 1, 0, 1, 0, 1]
  let x3L : List (ZMod 3) := [1, 0, 1, 0, 1, 2, 1, 2]
  let u3L : List (ZMod 3) := [1, 2, 1, 0, 0, 1, 1]
  let v3L : List (ZMod 3) := [0, 2, 1, 1, 0, 0, 2, 1]
  have h1 := gf3Pow9_witness_mem x1L u1L v1L bL (by decide)
  have h2 := gf3Pow9_witness_mem x2L u2L v2L bL (by decide)
  have h3 := gf3Pow9_witness_mem x3L u3L v3L bL (by decide)
  have hx12 := mk_polyOfList_ne (a := x1L) (b := x2L) (by decide) (by decide) (by decide)
  have hx13 := mk_polyOfList_ne (a := x1L) (b := x3L) (by decide) (by decide) (by decide)
  have hx23 := mk_polyOfList_ne (a := x2L) (b := x3L) (by decide) (by decide) (by decide)
  let x1 := mkK x1L; let x2 := mkK x2L; let x3 := mkK x3L; let b := mkK bL; let negB := mkK negBL
  have hge3 : 3 ≤ Function.diffTableCount (fBinomial K 14) 1 b := by
    rw [Function.diffTableCount_eq_card_filter]
    have hcard3 : ({x1, x2, x3} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx12, hx13⟩),
        Finset.card_pair hx23]
    refine hcard3.symm.trans_le (Finset.card_le_card (s := {x1, x2, x3}) fun y hy ↦ ?_)
    simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hy ⊢
    rcases hy with rfl | rfl | rfl; exacts [h1, h2, h3]
  have hb_not : b ∉ Set.range (Nat.cast : ℕ → K) :=
    mk_polyOfList_notMem_range_natCast (by decide) (by decide)
  have hnegB_not : negB ∉ Set.range (Nat.cast : ℕ → K) :=
    mk_polyOfList_notMem_range_natCast (by decide) (by decide)
  have hqK : Fintype.card K % 4 = 3 := by rw [adjoinGF3Pow9_card]; decide
  have hge3_neg : 3 ≤ Function.diffTableCount (fParamBinomial K 14 (-1)) 1 negB := by
    have hnegB_eq : negB = -b := by
      have h := mk_polyOfList_eq_of_norm_left negBL (polyScale 2 bL) (by decide)
      rwa [polyOfList_polyScale, C_two_eq_neg_one, neg_one_mul, map_neg] at h
    rw [diffTableCount_fParamBinomial_neg_one_one hqK 14 negB, hnegB_eq,
      show (-1 : K) ^ (14 + 1) * (-b) = b by ring]; exact hge3
  let e : K ≃+* GaloisField 3 9 :=
    FiniteField.ringEquivOfCardEq (adjoinGF3Pow9_card.trans hcard_GF.symm)
  refine ⟨fun hloc ↦ Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hge3)
      (((isLocallyAPN_iff _).mp ((ringEquiv_isLocallyAPN e 14).mp hloc)).2 b hb_not),
    fun hloc ↦ Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hge3_neg)
      (((isLocallyAPN_iff _).mp (ringEquiv_isLocallyAPN_imp_of_map e.symm
        (ringEquiv_fParamBinomial_neg_one e.symm 14) hloc)).2 negB hnegB_not)⟩

end GF3Pow9Model

section WitnessesAndCounterexamples

/-- **Non-vacuity (`q = 11 ≡ 11 (mod 12)`, `r = 3`)**: `differentialUniformity = 3`,
`IsLocallyAPN`, `boomerangUniformity = 0 ≤ 2`, and differential spectrum
`ω_0 = 2, ω_1 = 8, ω_3 = 1`. -/
theorem zmod11_r3_nonvacuity :
    Function.differentialUniformity (fBinomial (ZMod 11) 3) = 3 ∧
      IsLocallyAPN (fBinomial (ZMod 11) 3) ∧
      boomerangUniformity (fBinomial (ZMod 11) 3) = 0 ∧
      diffSpectrumCount (fBinomial (ZMod 11) 3) 0 = 2 ∧
      diffSpectrumCount (fBinomial (ZMod 11) 3) 1 = 8 ∧
      diffSpectrumCount (fBinomial (ZMod 11) 3) 3 = 1 := by
  have hq : Fintype.card (ZMod 11) % 4 = 3 := by decide
  have hchar : ringChar (ZMod 11) ≠ 2 := char_ne_two hq
  have hloc : IsLocallyAPN (fBinomial (ZMod 11) 3) := (isLocallyAPN_iff _).mpr
    ⟨fun _ ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq 3 ha,
     fun b hb ↦ absurd ⟨b.val, ZMod.natCast_zmod_val b⟩ hb⟩
  have hdu : Function.differentialUniformity (fBinomial (ZMod 11) 3) = 3 := by
    refine le_antisymm (Function.differentialUniformity_le fun a ha b ↦ ?_) ?_
    · obtain ⟨g, hg⟩ := ((isLocallyAPN_iff _).mp hloc).1 a ha
      rw [hg b, Function.diffTableCount_eq_card_filter]
      simp_rw [Function.addDeriv_apply, fBinomial_eq_ite hchar (by decide : 0 < 3)]
      generalize g b = y; fin_cases y <;> decide
    · have h0 : Function.diffTableCount (fBinomial (ZMod 11) 3) 1 0 = 3 := by
        rw [Function.diffTableCount_eq_card_filter]
        simp_rw [Function.addDeriv_apply, fBinomial_eq_ite hchar (by decide : 0 < 3)]; decide
      exact h0.symm.trans_le
        (Function.le_differentialUniformity (fBinomial (ZMod 11) 3) one_ne_zero 0)
  have hbu : boomerangUniformity (fBinomial (ZMod 11) 3) = 0 := by
    refine Nat.eq_zero_of_le_zero (boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_)
    obtain ⟨g, hg0, hsc⟩ := boomerangCount_fBinomial_eq_one_of_ne_zero hq 3 ha
    have hy : g b ≠ 0 := fun h0 ↦ hb (g.injective (h0.trans hg0.symm))
    rw [hsc b, boomerangCount_eq_sum]
    simp_rw [fBinomial_eq_ite hchar (by decide : 0 < 3)]
    generalize g b = y at hy ⊢; fin_cases y <;> first | exact absurd rfl hy | decide
  refine ⟨hdu, hloc, hbu, ?_, ?_, ?_⟩ <;>
    (rw [diffSpectrumCount_eq_card]; simp_rw [fBinomial_eq_ite hchar (by decide : 0 < 3)]; decide)

/-- **Non-vacuity (`p = 3, n = 3, q = 27`, `r = 2`)**: `differentialUniformity = 7`,
`IsLocallyAPN`, `boomerangUniformity = 1`, `ω = (12, 8, 6, 1)`, and `ν = (14, 12)`. -/
theorem galoisField27_r2_nonvacuity :
    Function.differentialUniformity (fBinomial (GaloisField 3 3) 2) = 7 ∧
      IsLocallyAPN (fBinomial (GaloisField 3 3) 2) ∧
      boomerangUniformity (fBinomial (GaloisField 3 3) 2) = 1 ∧
      diffSpectrumCount (fBinomial (GaloisField 3 3) 2) 0 = 12 ∧
      diffSpectrumCount (fBinomial (GaloisField 3 3) 2) 1 = 8 ∧
      diffSpectrumCount (fBinomial (GaloisField 3 3) 2) 2 = 6 ∧
      diffSpectrumCount (fBinomial (GaloisField 3 3) 2) 7 = 1 ∧
      boomerangSpectrumCount (fBinomial (GaloisField 3 3) 2) 0 = 14 ∧
      boomerangSpectrumCount (fBinomial (GaloisField 3 3) 2) 1 = 12 := by
  let e := gf27EquivGaloisField; simp only [ringEquiv_diffUniformity (F₁ := GF27) e,
    ringEquiv_isLocallyAPN (F₁ := GF27) e, ringEquiv_boomerangUniformity (F₁ := GF27) e,
    ringEquiv_diffSpectrumCount (F₁ := GF27) e, ringEquiv_boomerangSpectrumCount (F₁ := GF27) e]
  have hq : Fintype.card GF27 % 4 = 3 := by decide
  have hf2 := fBinomial_eq_ite gf27_ringChar_ne_two (by decide : 0 < 2)
  have hloc : IsLocallyAPN (fBinomial GF27 2) := by
    refine (isLocallyAPN_iff _).mpr
      ⟨fun _ ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq 2 ha, fun b hb ↦ ?_⟩
    rw [gf27_mem_range_natCast] at hb; rw [Function.diffTableCount_eq_card_filter]
    simp_rw [Function.addDeriv_apply, hf2]; revert b hb; decide
  have hdu : Function.differentialUniformity (fBinomial GF27 2) = 7 := by
    refine le_antisymm (Function.differentialUniformity_le fun a ha b ↦ ?_) ?_
    · obtain ⟨g, hg⟩ := ((isLocallyAPN_iff _).mp hloc).1 a ha
      rw [hg b, Function.diffTableCount_eq_card_filter]
      simp_rw [Function.addDeriv_apply, hf2]; generalize g b = y; revert y; decide
    · have h0 : Function.diffTableCount (fBinomial GF27 2) 1 0 = 7 := by
        rw [Function.diffTableCount_eq_card_filter]; simp_rw [Function.addDeriv_apply, hf2]; decide
      exact h0.symm.trans_le
        (Function.le_differentialUniformity (fBinomial GF27 2) (a := (1 : GF27)) (by decide) 0)
  have hbu : boomerangUniformity (fBinomial GF27 2) = 1 := by
    refine le_antisymm (boomerangUniformity_le_of_forall fun a ha b hb ↦ ?_) ?_
    · obtain ⟨g, hg0, hsc⟩ := boomerangCount_fBinomial_eq_one_of_ne_zero hq 2 ha
      have hy : g b ≠ 0 := fun h0 ↦ hb (g.injective (h0.trans hg0.symm))
      rw [hsc b, boomerangCount_eq_sum]; simp_rw [hf2]; generalize g b = y at hy ⊢
      revert y hy; decide
    · have h1 : boomerangCount (fBinomial GF27 2) 1 ⟨0, 0, 1⟩ = 1 := by
        rw [boomerangCount_eq_sum]; simp_rw [hf2]; decide
      exact h1.symm.trans_le (boomerangCount_le_boomerangUniformity (fBinomial GF27 2)
        (a := (1 : GF27)) (b := (⟨0, 0, 1⟩ : GF27)) (by decide) (by decide))
  refine ⟨hdu, hloc, hbu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [diffSpectrumCount_eq_card]; simp_rw [hf2]; decide)
    | (rw [boomerangSpectrumCount_eq_sum]; simp_rw [hf2]; decide)

/-- **Non-vacuity (`q = 7 ≡ 7 (mod 12)`, `r = 3`, `b = 0`)**: `ringChar (ZMod 7) = 7 ≠ 3`,
`diffCharCount (ZMod 7) 3 0 0 0 = 1`, and the Lemma 3.6 indicator equals `1`, exercising the
`q ≡ 7 (mod 12)` regime (`3 ∣ q - 1`) of `diffCharCount_three_zero_zero_eq`. -/
theorem zmod7_r3_S00_nonvacuity :
    Fintype.card (ZMod 7) % 12 = 7 ∧ ringChar (ZMod 7) ≠ 3 ∧
      diffCharCount (ZMod 7) 3 0 0 0 = 1 ∧
      (if quadraticChar (ZMod 7) (2 * (0 : ZMod 7) - 1) = quadraticChar (ZMod 7) 3 ∧
          quadraticChar (ZMod 7) (2 * ((0 : ZMod 7) - 2)) = quadraticChar (ZMod 7) 3
        then (1 : ℕ) else 0) = 1 := by
  have hchar : ringChar (ZMod 7) ≠ 2 := char_ne_two (by decide : Fintype.card (ZMod 7) % 4 = 3)
  have hrc : ringChar (ZMod 7) = 7 := ringChar.eq_iff.mpr inferInstance
  refine ⟨by decide, by rw [hrc]; decide, ?_, ?_⟩
  · rw [diffCharCount_def, charSet_def]
    simp_rw [quadraticChar_eq_ite hchar, fBinomial_eq_ite hchar (by decide : 0 < 3)]
    decide
  · simp_rw [quadraticChar_eq_ite hchar]
    decide

/-- **Non-vacuity (`q = 23 ≡ 11 (mod 12)`, `q > 11`, `r = 3`)**: matches Table 4 row `q = 23`
(`Locally-APNBinomialsR.tex:751`), with `differentialUniformity = 6`, `IsLocallyAPN`, and
differential spectrum `ω_0 = 9, ω_1 = 9, ω_2 = 4, ω_6 = 1`. -/
theorem zmod23_r3_nonvacuity :
    Function.differentialUniformity (fBinomial (ZMod 23) 3) = 6 ∧
      IsLocallyAPN (fBinomial (ZMod 23) 3) ∧
      diffSpectrumCount (fBinomial (ZMod 23) 3) 0 = 9 ∧
      diffSpectrumCount (fBinomial (ZMod 23) 3) 1 = 9 ∧
      diffSpectrumCount (fBinomial (ZMod 23) 3) 2 = 4 ∧
      diffSpectrumCount (fBinomial (ZMod 23) 3) 6 = 1 := by
  have hq : Fintype.card (ZMod 23) % 4 = 3 := by decide
  have hchar : ringChar (ZMod 23) ≠ 2 := char_ne_two hq
  have hloc : IsLocallyAPN (fBinomial (ZMod 23) 3) := (isLocallyAPN_iff _).mpr
    ⟨fun _ ha ↦ diffTableCount_fBinomial_eq_one_of_ne_zero hq 3 ha,
     fun b hb ↦ absurd ⟨b.val, ZMod.natCast_zmod_val b⟩ hb⟩
  have hdu : Function.differentialUniformity (fBinomial (ZMod 23) 3) = 6 := by
    refine le_antisymm (Function.differentialUniformity_le fun a ha b ↦ ?_) ?_
    · obtain ⟨g, hg⟩ := ((isLocallyAPN_iff _).mp hloc).1 a ha
      rw [hg b, Function.diffTableCount_eq_card_filter]
      simp_rw [Function.addDeriv_apply, fBinomial_eq_ite hchar (by decide : 0 < 3)]
      generalize g b = y; revert y; decide
    · have h0 : Function.diffTableCount (fBinomial (ZMod 23) 3) 1 0 = 6 := by
        rw [Function.diffTableCount_eq_card_filter]
        simp_rw [Function.addDeriv_apply, fBinomial_eq_ite hchar (by decide : 0 < 3)]; decide
      exact h0.symm.trans_le
        (Function.le_differentialUniformity (fBinomial (ZMod 23) 3) one_ne_zero 0)
  refine ⟨hdu, hloc, ?_, ?_, ?_, ?_⟩ <;>
    (rw [diffSpectrumCount_eq_card]; simp_rw [fBinomial_eq_ite hchar (by decide : 0 < 3)]; decide)

private lemma gf27_boomerangCount_14_one_one : boomerangCount (fBinomial GF27 14) 1 1 = 3 := by
  rw [boomerangCount_eq_sum]; simp_rw [fBinomial_eq_ite gf27_ringChar_ne_two (by decide : 0 < 14)]
  decide

private lemma gf27_diffTableCount_14_one_two :
    Function.diffTableCount (fBinomial GF27 14) 1 2 = 7 := by
  rw [Function.diffTableCount_eq_card_filter]
  simp_rw [Function.addDeriv_apply, fBinomial_eq_ite gf27_ringChar_ne_two (by decide : 0 < 14)]
  decide

/-- **Sharpness of `gcd(k, n) = 1` over `𝔽_{27}`** (Table 1 Row 12
`Locally-APNBinomialsR.tex:163`, Table 2 Row 7 `Locally-APNBinomialsR.tex:235`, and Table 3
Row 2 `\label{table_r}`, `Locally-APNBinomialsR.tex:403`): for `p = 3, n = 3` odd and `k = 3`
(`Nat.gcd 3 3 = 3 ≠ 1`, `r = 14`), `6 > 1` solutions in `S_{00}`, `β_{F_{14}} > 2`, and
`δ_{F_{14}}(1, 2) = 7 > 2` with `2 ≠ 0`, confirming sharpness of the `gcd(k, n) = 1` condition
in `arXiv:2512.17603v2`. -/
theorem coulterMatthews_coprime_sharpness_gf27 :
    Odd 3 ∧ Nat.gcd 3 3 ≠ 1 ∧ (3 ^ 3 + 1) / 2 = 14 ∧
      ((charSet (GaloisField 3 3) 0 0).filter fun x ↦ (x + 1) ^ 14 - x ^ 14 = 1).card = 6 ∧
      2 < boomerangUniformity (fBinomial (GaloisField 3 3) 14) ∧
      (2 : GaloisField 3 3) ≠ 0 ∧
      Function.diffTableCount (fBinomial (GaloisField 3 3) 14) 1 2 = 7 := by
  let e := gf27EquivGaloisField
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · have h1 := ringEquiv_charSet_diffPow_card (F₁ := GF27) (F₂ := GaloisField 3 3) e 14 1
    rw [map_one e] at h1; rw [h1, charSet_def]
    simp_rw [quadraticChar_eq_ite gf27_ringChar_ne_two]; decide
  · rw [ringEquiv_boomerangUniformity (F₁ := GF27) (F₂ := GaloisField 3 3) e 14]
    have hle := boomerangCount_le_boomerangUniformity (fBinomial GF27 14)
      (a := (1 : GF27)) (b := (1 : GF27)) (by decide) (by decide)
    rw [gf27_boomerangCount_14_one_one] at hle; omega
  · have h2 := (map_ne_zero_iff e e.injective).mpr (by decide : (2 : GF27) ≠ 0)
    rwa [map_ofNat] at h2
  · have hd := ringEquiv_diffTableCount (F₁ := GF27) (F₂ := GaloisField 3 3) e 14 1 2
    rwa [map_one e, map_ofNat e, gf27_diffTableCount_14_one_two] at hd

/-- **Sharpness of `gcd(k, n) = 1` over `𝔽_{3^9}`** (Table 1 Row 12 `\label{table_DU_Fru}`,
`Locally-APNBinomialsR.tex:163`): for `p = 3`, `n = 9` odd, `k = 3` (`Nat.gcd 3 9 = 3 ≠ 1`),
and `r = (3 ^ 3 + 1) / 2 = 14`, both `F_{14, 1} = F_{14}` and `F_{14, -1}` fail `IsLocallyAPN`
over `𝔽_{3^9}`, confirming sharpness of the `gcd(k, n) = 1` condition in `arXiv:2512.17603v2`. -/
theorem coulterMatthews_coprime_sharpness_gf3pow9 :
    ringChar (GaloisField 3 9) = 3 ∧ Fintype.card (GaloisField 3 9) = 3 ^ 9 ∧
      Odd 9 ∧ Nat.gcd 3 9 ≠ 1 ∧ (3 ^ 3 + 1) / 2 = 14 ∧
      ¬ IsLocallyAPN (fBinomial (GaloisField 3 9) 14) ∧
      ¬ IsLocallyAPN (fParamBinomial (GaloisField 3 9) 14 (-1)) := by
  have hcard_GF : Fintype.card (GaloisField 3 9) = 3 ^ 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 9 (by decide)]
  obtain ⟨h1, h2⟩ := gf3Pow9_counterexample_aux hcard_GF
  exact ⟨ringChar.eq_iff.mpr inferInstance, hcard_GF, by decide, by decide, by decide, h1, h2⟩

/-- **Counterexample to Table 2 Row 10 (`\label{table_BU_Fr}`,
`Locally-APNBinomialsR.tex:238`)**: in `arXiv:2512.17603v2`, Table 2 Row 10 prints the
exponent `(3 ^ (n + 1) - 1) / 2` instead of `(3 ^ ((n + 1) / 2) - 1) / 2`; for `p = 3` and
`n = 3` odd, `r = 40` violates `β_{F_r} ≤ 2` over `𝔽_{27}` (`β_{F_{40}} ≥ 3 > 2`, since
`x ^ 40 = x ^ 14` on `𝔽_{27}`). -/
theorem table2_row10_counterexample_gf27 :
    ringChar (GaloisField 3 3) = 3 ∧ Fintype.card (GaloisField 3 3) = 3 ^ 3 ∧
      Odd 3 ∧ (3 ^ (3 + 1) - 1) / 2 = 40 ∧
      2 < boomerangUniformity (fBinomial (GaloisField 3 3) 40) := by
  refine ⟨ringChar.eq_iff.mpr inferInstance, ?_, by decide, by decide, ?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
  · rw [ringEquiv_boomerangUniformity (F₁ := GF27) (F₂ := GaloisField 3 3) gf27EquivGaloisField 40]
    have h40 : fBinomial GF27 40 = fBinomial GF27 14 := funext fun x ↦ by
      rw [show (40 : ℕ) = 27 + Fintype.card GF27 / 2 by decide,
        fBinomial_add_half_card gf27_ringChar_ne_two (by decide : 0 < 27),
        show (27 : ℕ) = 14 + Fintype.card GF27 / 2 by decide,
        fBinomial_add_half_card gf27_ringChar_ne_two (by decide : 0 < 14)]
    have hle := boomerangCount_le_boomerangUniformity (fBinomial GF27 14)
      (a := (1 : GF27)) (b := (1 : GF27)) (by decide) (by decide)
    rw [gf27_boomerangCount_14_one_one] at hle; rw [h40]; omega

/-- **Counterexample to Lemma 3.6 (`Locally-APNBinomialsR.tex:594-603`)**: in
`arXiv:2512.17603v2`, Lemma 3.6 states `q ≡ 3 (mod 4)` without excluding `ringChar F = 3`; for
`q = 27 ≡ 3 (mod 4)` (`p = 3`), `r = 3`, and `b = 2`, `diffCharCount = 6` vs stated indicator
`1`. -/
theorem lemma36_counterexample_gf27 :
    Fintype.card (GaloisField 3 3) % 4 = 3 ∧ diffCharCount (GaloisField 3 3) 3 0 0 2 = 6 ∧
      (if quadraticChar (GaloisField 3 3) (2 * (2 : GaloisField 3 3) - 1) =
            quadraticChar (GaloisField 3 3) (2 * ((2 : GaloisField 3 3) - 2)) ∧
          quadraticChar (GaloisField 3 3) (2 * ((2 : GaloisField 3 3) - 2)) =
            quadraticChar (GaloisField 3 3) 3 then (1 : ℕ) else 0) = 1 := by
  let e := gf27EquivGaloisField
  have hq : Fintype.card (GaloisField 3 3) % 4 = 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]; decide
  have hcnt : diffCharCount (GaloisField 3 3) 3 0 0 2 = 6 := by
    have h1 := ringEquiv_diffCharCount (F₁ := GF27) (F₂ := GaloisField 3 3) e 3 0 0 2
    rw [map_ofNat e] at h1; rw [h1, diffCharCount_def, charSet_def]
    simp_rw [quadraticChar_eq_ite gf27_ringChar_ne_two,
      fBinomial_eq_ite gf27_ringChar_ne_two (by decide : 0 < 3)]; decide
  refine ⟨hq, hcnt, ?_⟩
  have hc1 := ringEquiv_quadraticChar (F₁ := GF27) (F₂ := GaloisField 3 3) e (2 * 2 - 1)
  have hc2 := ringEquiv_quadraticChar (F₁ := GF27) (F₂ := GaloisField 3 3) e (2 * (2 - 2))
  have hc3 := ringEquiv_quadraticChar (F₁ := GF27) (F₂ := GaloisField 3 3) e 3
  rw [map_sub e, map_mul e, map_ofNat e, map_one e] at hc1
  rw [map_mul e, map_sub e, map_ofNat e] at hc2; rw [map_ofNat e] at hc3
  rw [hc1, hc2, hc3]; simp_rw [quadraticChar_eq_ite gf27_ringChar_ne_two]; decide

end WitnessesAndCounterexamples

end Papers.arxiv_2512_17603
