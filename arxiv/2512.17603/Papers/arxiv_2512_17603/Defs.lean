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

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Locally-APN Binomials in Odd Characteristic

This module formalizes the foundational definitions from Sections 1–4 of Koo, Kwon, Ko, and Kim
(`arXiv:2512.17603v2`), reusing `Function.addDeriv`, `Function.diffTableCount`, and
`Function.differentialUniformity` from `PaperLib.FieldTheory.Finite.DifferentialUniformity`:

1. **Parameterized binomials**: `fParamBinomial F r u x = x ^ r * (1 + u * χ(x))`,
   `fBinomial F r x = x ^ r * (1 + χ(x))`, `fBinomial_eq_add_pow`, and `fBinomial_add_half_card`.
2. **Differential properties and equivalence**: `IsLocallyAPN`, `diffSpectrumCount` (`ω_i`),
   `LinearlyEquivalent`, and `AffinelyEquivalent`.
3. **Boomerang uniformity and spectrum**: `boomerangCount` (`β_f(a, b)`),
   `boomerangUniformity` (`β_f`), and `boomerangSpectrumCount` (`ν_i`).
4. **Character partition sets and restricted counts**: `charSet F i j` (`S_{ij}`),
   `diffCharCount F r i j b` (`D_{ij}(b)`), and `boomerangCharCount F r i j k l b`
   (`B_{ijkl}(b)`).

## Main declarations

- `Papers.arxiv_2512_17603.fParamBinomial`
- `Papers.arxiv_2512_17603.fBinomial`
- `Papers.arxiv_2512_17603.fBinomial_eq_add_pow`
- `Papers.arxiv_2512_17603.fBinomial_add_half_card`
- `Papers.arxiv_2512_17603.IsLocallyAPN`
- `Papers.arxiv_2512_17603.diffSpectrumCount`
- `Papers.arxiv_2512_17603.boomerangCount`
- `Papers.arxiv_2512_17603.boomerangUniformity`
- `Papers.arxiv_2512_17603.boomerangSpectrumCount`
- `Papers.arxiv_2512_17603.LinearlyEquivalent`
- `Papers.arxiv_2512_17603.AffinelyEquivalent`
- `Papers.arxiv_2512_17603.charSet`
- `Papers.arxiv_2512_17603.diffCharCount`
- `Papers.arxiv_2512_17603.boomerangCharCount`

## Source correspondence

- `Locally-APNBinomialsR.tex`: eq. (1) (`F_{r,u}`), Definition 1.1 (`\delta_F`),
  Definition 1.2 (`\beta_F`), Section 1 (`F_r`), Definition 2.1,
  `F_{r+(q-1)/2} = F_r` (`Locally-APNBinomialsR.tex:391-392`), `S_{ij}`, `D_{ij}(b)`,
  `B_{ijkl}(b)`, `DS_F`, `BS_F`, and linear/affine equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17603

open Finset

section Functions

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The parameterized binomial `F_{r,u}(x) = x ^ r * (1 + u * χ(x))` over a finite field `F`,
where `χ = quadraticChar F` is the quadratic character. -/
def fParamBinomial (r : ℕ) (u : F) (x : F) : F :=
  x ^ r * (1 + u * (quadraticChar F x : F))

lemma fParamBinomial_def (r : ℕ) (u : F) (x : F) :
    fParamBinomial F r u x = x ^ r * (1 + u * (quadraticChar F x : F)) := by
  rw [fParamBinomial]

@[simp]
lemma fParamBinomial_apply (r : ℕ) (u : F) (x : F) :
    fParamBinomial F r u x = x ^ r * (1 + u * (quadraticChar F x : F)) := by
  rw [fParamBinomial]

/-- The binomial `F_r(x) = x ^ r * (1 + χ(x))` over a finite field `F` (`u = 1`). -/
def fBinomial (r : ℕ) (x : F) : F :=
  fParamBinomial F r 1 x

lemma fBinomial_eq_fParamBinomial (r : ℕ) :
    fBinomial F r = fParamBinomial F r 1 := by
  funext x
  rw [fBinomial]

lemma fBinomial_def (r : ℕ) (x : F) :
    fBinomial F r x = x ^ r * (1 + (quadraticChar F x : F)) := by
  simp [fBinomial, fParamBinomial]

@[simp]
lemma fBinomial_apply (r : ℕ) (x : F) :
    fBinomial F r x = x ^ r * (1 + (quadraticChar F x : F)) := by
  simp [fBinomial, fParamBinomial]

variable {F}

lemma fParamBinomial_zero {r : ℕ} (hr : 0 < r) (u : F) :
    fParamBinomial F r u 0 = 0 := by
  simp [fParamBinomial, hr.ne']

lemma fBinomial_zero {r : ℕ} (hr : 0 < r) :
    fBinomial F r 0 = 0 :=
  fParamBinomial_zero hr 1

/-- In odd characteristic, `F_r(x) = x ^ r + x ^ (r + |F| / 2)`. -/
theorem fBinomial_eq_add_pow (hchar : ringChar F ≠ 2) (r : ℕ) (x : F) :
    fBinomial F r x = x ^ r + x ^ (r + Fintype.card F / 2) := by
  rw [fBinomial_apply, quadraticChar_eq_pow_of_char_ne_two' hchar x, mul_add, mul_one, pow_add]

/-- In odd characteristic, `F_{r + |F| / 2}(x) = F_r(x)` for all `r > 0` and `x ∈ F`
(`Locally-APNBinomialsR.tex:391-392`). -/
theorem fBinomial_add_half_card (hchar : ringChar F ≠ 2) {r : ℕ} (hr : 0 < r) (x : F) :
    fBinomial F (r + Fintype.card F / 2) x = fBinomial F r x := by
  by_cases hx : x = 0
  · rw [hx, fBinomial_zero (Nat.add_pos_left hr _), fBinomial_zero hr]
  · rw [fBinomial_apply, pow_add, ← quadraticChar_eq_pow_of_char_ne_two' hchar x, fBinomial_apply]
    rcases quadraticChar_dichotomy hx with h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; norm_num

/-- When `χ(x) = 1`, `F_r(x) = 2 * x ^ r`. -/
lemma fBinomial_eq_two_mul_of_char_eq_one {r : ℕ} {x : F} (hx : quadraticChar F x = 1) :
    fBinomial F r x = 2 * x ^ r := by
  rw [fBinomial_apply, hx]
  norm_num
  ring

/-- When `χ(x) = -1`, `F_r(x) = 0`. -/
lemma fBinomial_eq_zero_of_char_eq_neg_one {r : ℕ} {x : F} (hx : quadraticChar F x = -1) :
    fBinomial F r x = 0 := by
  rw [fBinomial_apply, hx]
  norm_num

end Functions

section DifferentialAndBoomerang

variable {F : Type*} [Field F]

/-- A function `f : F → F` over a finite field `F` is locally-APN (`Definition 2.1`) if:
1. For every `a ≠ 0`, there exists a permutation `g_a : F ≃ F` such that
   `δ_f(a, b) = δ_f(1, g_a(b))` for all `b ∈ F`; and
2. `δ_f(1, b) ≤ 2` for every `b` outside the prime subfield `𝔽_p = Set.range (Nat.cast : ℕ → F)`. -/
def IsLocallyAPN (f : F → F) : Prop :=
  (∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
    ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b)) ∧
    ∀ b : F, b ∉ Set.range (Nat.cast : ℕ → F) → Function.diffTableCount f 1 b ≤ 2

lemma isLocallyAPN_def (f : F → F) :
    IsLocallyAPN f =
      ((∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
        ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b)) ∧
        ∀ b : F, b ∉ Set.range (Nat.cast : ℕ → F) → Function.diffTableCount f 1 b ≤ 2) := by
  rw [IsLocallyAPN]

lemma isLocallyAPN_iff (f : F → F) :
    IsLocallyAPN f ↔
      (∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
        ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b)) ∧
        ∀ b : F, b ∉ Set.range (Nat.cast : ℕ → F) → Function.diffTableCount f 1 b ≤ 2 := by
  rw [isLocallyAPN_def]

/-- Convenient sufficient criterion for `IsLocallyAPN`: if `δ_f(a, b) = δ_f(1, g_a(b))` holds for
all `a ≠ 0` and `δ_f(1, b) ≤ 2` holds for all `b ≠ 0`, then `f` is locally-APN. -/
theorem isLocallyAPN_of_diffTableCount_one_le_two {f : F → F}
    (hinv : ∀ a : F, a ≠ 0 → ∃ g : F ≃ F,
      ∀ b : F, Function.diffTableCount f a b = Function.diffTableCount f 1 (g b))
    (hle : ∀ b : F, b ≠ 0 → Function.diffTableCount f 1 b ≤ 2) :
    IsLocallyAPN f := by
  refine ⟨hinv, fun b hb ↦ hle b ?_⟩
  rintro rfl
  exact hb ⟨0, Nat.cast_zero⟩

/-- The differential spectrum multiplicity `ω_i = #{b ∈ F | δ_f(1, b) = i}`. -/
noncomputable def diffSpectrumCount (f : F → F) (i : ℕ) : ℕ :=
  Nat.card {b : F // Function.diffTableCount f 1 b = i}

lemma diffSpectrumCount_def (f : F → F) (i : ℕ) :
    diffSpectrumCount f i = Nat.card {b : F // Function.diffTableCount f 1 b = i} := by
  rw [diffSpectrumCount]

lemma diffSpectrumCount_eq_card_filter [Fintype F] (f : F → F) (i : ℕ) :
    diffSpectrumCount f i = by
      classical
      exact (Finset.univ.filter fun b : F ↦ Function.diffTableCount f 1 b = i).card := by
  classical
  rw [diffSpectrumCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma diffSpectrumCount_eq_card_filter_of_iff [Fintype F] (f : F → F) (i : ℕ)
    {P : F → Prop} [DecidablePred P]
    (hP : ∀ b : F, Function.diffTableCount f 1 b = i ↔ P b) :
    diffSpectrumCount f i = (Finset.univ.filter P).card := by
  rw [diffSpectrumCount_def, Nat.card_congr (Equiv.subtypeEquivRight hP),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The Boomerang Connectivity Table (BCT) entry
`β_f(a, b) = #{(x, y) ∈ F × F | f(x) - f(y) = b ∧ f(x + a) - f(y + a) = b}`. -/
noncomputable def boomerangCount (f : F → F) (a b : F) : ℕ :=
  Nat.card {p : F × F // f p.1 - f p.2 = b ∧ f (p.1 + a) - f (p.2 + a) = b}

lemma boomerangCount_def (f : F → F) (a b : F) :
    boomerangCount f a b =
      Nat.card {p : F × F // f p.1 - f p.2 = b ∧ f (p.1 + a) - f (p.2 + a) = b} := by
  rw [boomerangCount]

lemma boomerangCount_eq_card_filter [Fintype F] [DecidableEq F] (f : F → F) (a b : F) :
    boomerangCount f a b =
      (Finset.univ.filter fun p : F × F ↦
        f p.1 - f p.2 = b ∧ f (p.1 + a) - f (p.2 + a) = b).card := by
  rw [boomerangCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma boomerangCount_le_card [Finite F] (f : F → F) (a b : F) :
    boomerangCount f a b ≤ Nat.card (F × F) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The boomerang uniformity `β_f = sup_{a, b ∈ Fˣ} β_f(a, b)`. -/
noncomputable def boomerangUniformity (f : F → F) : ℕ :=
  sSup {k : ℕ | ∃ a ≠ (0 : F), ∃ b ≠ (0 : F), boomerangCount f a b = k}

lemma boomerangUniformity_def (f : F → F) :
    boomerangUniformity f =
      sSup {k : ℕ | ∃ a ≠ (0 : F), ∃ b ≠ (0 : F), boomerangCount f a b = k} := by
  rw [boomerangUniformity]

lemma boomerangCount_le_boomerangUniformity [Finite F] (f : F → F) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    boomerangCount f a b ≤ boomerangUniformity f :=
  le_csSup ⟨Nat.card (F × F), fun _ ⟨a', _, b', _, hk⟩ ↦ hk ▸ boomerangCount_le_card f a' b'⟩
    ⟨a, ha, b, hb, rfl⟩

lemma boomerangUniformity_le_of_forall {f : F → F} {k : ℕ}
    (hk : ∀ a : F, a ≠ 0 → ∀ b : F, b ≠ 0 → boomerangCount f a b ≤ k) :
    boomerangUniformity f ≤ k :=
  csSup_le' fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ hk a ha b hb

/-- The boomerang spectrum multiplicity `ν_i = #{b ∈ Fˣ | β_f(1, b) = i}`. -/
noncomputable def boomerangSpectrumCount (f : F → F) (i : ℕ) : ℕ :=
  Nat.card {b : F // b ≠ 0 ∧ boomerangCount f 1 b = i}

lemma boomerangSpectrumCount_def (f : F → F) (i : ℕ) :
    boomerangSpectrumCount f i = Nat.card {b : F // b ≠ 0 ∧ boomerangCount f 1 b = i} := by
  rw [boomerangSpectrumCount]

lemma boomerangSpectrumCount_eq_card_filter [Fintype F] (f : F → F) (i : ℕ) :
    boomerangSpectrumCount f i = by
      classical
      exact (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ boomerangCount f 1 b = i).card := by
  classical
  rw [boomerangSpectrumCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma boomerangSpectrumCount_eq_card_filter_of_iff [Fintype F] (f : F → F) (i : ℕ)
    {P : F → Prop} [DecidablePred P]
    (hP : ∀ b : F, (b ≠ 0 ∧ boomerangCount f 1 b = i) ↔ P b) :
    boomerangSpectrumCount f i = (Finset.univ.filter P).card := by
  rw [boomerangSpectrumCount_def, Nat.card_congr (Equiv.subtypeEquivRight hP),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Linear equivalence of functions `f, f' : F → F` over the prime field `𝔽_p`: there exist
additive automorphisms `L₁, L₂ : F ≃+ F` (which are automatically `𝔽_p`-linear) such that
`f'(x) = L₁(f(L₂(x)))` for all `x ∈ F`. -/
def LinearlyEquivalent (f f' : F → F) : Prop :=
  ∃ L₁ L₂ : F ≃+ F, ∀ x : F, f' x = L₁ (f (L₂ x))

lemma linearlyEquivalent_def (f f' : F → F) :
    LinearlyEquivalent f f' = (∃ L₁ L₂ : F ≃+ F, ∀ x : F, f' x = L₁ (f (L₂ x))) := by
  rw [LinearlyEquivalent]

lemma linearlyEquivalent_iff (f f' : F → F) :
    LinearlyEquivalent f f' ↔ ∃ L₁ L₂ : F ≃+ F, ∀ x : F, f' x = L₁ (f (L₂ x)) := by
  rw [linearlyEquivalent_def]

/-- Affine equivalence of functions `f, f' : F → F`: there exist additive automorphisms
`L₁, L₂ : F ≃+ F` and constants `c₁, c₂ : F` such that `f'(x) = L₁(f(L₂(x) + c₂)) + c₁`
for all `x ∈ F`. -/
def AffinelyEquivalent (f f' : F → F) : Prop :=
  ∃ (L₁ L₂ : F ≃+ F) (c₁ c₂ : F), ∀ x : F, f' x = L₁ (f (L₂ x + c₂)) + c₁

lemma affinelyEquivalent_def (f f' : F → F) :
    AffinelyEquivalent f f' =
      (∃ (L₁ L₂ : F ≃+ F) (c₁ c₂ : F), ∀ x : F, f' x = L₁ (f (L₂ x + c₂)) + c₁) := by
  rw [AffinelyEquivalent]

lemma affinelyEquivalent_iff (f f' : F → F) :
    AffinelyEquivalent f f' ↔
      ∃ (L₁ L₂ : F ≃+ F) (c₁ c₂ : F), ∀ x : F, f' x = L₁ (f (L₂ x + c₂)) + c₁ := by
  rw [affinelyEquivalent_def]

theorem LinearlyEquivalent.affinelyEquivalent {f f' : F → F} (h : LinearlyEquivalent f f') :
    AffinelyEquivalent f f' := by
  obtain ⟨L₁, L₂, hL⟩ := h
  exact ⟨L₁, L₂, 0, 0, fun x ↦ by simp [hL x]⟩

end DifferentialAndBoomerang

section CharacterSets

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character partition set
`S_{ij} = {x ∈ F | χ(x) = (-1)^i ∧ χ(x + 1) = (-1)^j}` for `i, j ∈ {0, 1}`. -/
def charSet (i j : ℕ) : Finset F :=
  Finset.univ.filter fun x : F ↦
    quadraticChar F x = (-1 : ℤ) ^ i ∧ quadraticChar F (x + 1) = (-1 : ℤ) ^ j

lemma charSet_def (i j : ℕ) :
    charSet F i j =
      Finset.univ.filter fun x : F ↦
        quadraticChar F x = (-1 : ℤ) ^ i ∧ quadraticChar F (x + 1) = (-1 : ℤ) ^ j := by
  rw [charSet]

variable {F}

@[simp]
lemma mem_charSet {i j : ℕ} {x : F} :
    x ∈ charSet F i j ↔
      quadraticChar F x = (-1 : ℤ) ^ i ∧ quadraticChar F (x + 1) = (-1 : ℤ) ^ j := by
  simp [charSet]

lemma mem_charSet_zero_zero {x : F} :
    x ∈ charSet F 0 0 ↔ quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = 1 := by
  simp

lemma mem_charSet_zero_one {x : F} :
    x ∈ charSet F 0 1 ↔ quadraticChar F x = 1 ∧ quadraticChar F (x + 1) = -1 := by
  simp

lemma mem_charSet_one_zero {x : F} :
    x ∈ charSet F 1 0 ↔ quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = 1 := by
  simp

lemma mem_charSet_one_one {x : F} :
    x ∈ charSet F 1 1 ↔ quadraticChar F x = -1 ∧ quadraticChar F (x + 1) = -1 := by
  simp

variable (F) in
/-- The restricted differential count `D_{ij}(b) = #{x ∈ S_{ij} | F_r(x + 1) - F_r(x) = b}`. -/
def diffCharCount (r i j : ℕ) (b : F) : ℕ :=
  ((charSet F i j).filter fun x : F ↦ fBinomial F r (x + 1) - fBinomial F r x = b).card

variable (F) in
lemma diffCharCount_def (r i j : ℕ) (b : F) :
    diffCharCount F r i j b =
      ((charSet F i j).filter fun x : F ↦ fBinomial F r (x + 1) - fBinomial F r x = b).card := by
  rw [diffCharCount]

variable (F) in
/-- The restricted boomerang count
`B_{ijkl}(b) = #{(x, y) ∈ S_{ij} × S_{kl} | F_r(x) - F_r(y) = b ∧ F_r(x + 1) - F_r(y + 1) = b}`.
-/
def boomerangCharCount (r i j k l : ℕ) (b : F) : ℕ :=
  (((charSet F i j) ×ˢ (charSet F k l)).filter fun p : F × F ↦
    fBinomial F r p.1 - fBinomial F r p.2 = b ∧
      fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b).card

variable (F) in
lemma boomerangCharCount_def (r i j k l : ℕ) (b : F) :
    boomerangCharCount F r i j k l b =
      (((charSet F i j) ×ˢ (charSet F k l)).filter fun p : F × F ↦
        fBinomial F r p.1 - fBinomial F r p.2 = b ∧
          fBinomial F r (p.1 + 1) - fBinomial F r (p.2 + 1) = b).card := by
  rw [boomerangCharCount]

end CharacterSets

end Papers.arxiv_2512_17603
