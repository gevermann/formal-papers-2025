module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Folded Antipodal Circle Coordinates and Box-Column Bijections

Formalizes the folded antipodal circle-and-box counting machinery for deletions and restrictions of
classical Shi arrangements over `ZMod q` from Akihiro Higashitani, Masato Konoike, Norihiro
Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of
type C and type D* (`arXiv:2509.02043v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.circleVal`, `circleEquiv`, `halfMod`: folded antipodal coordinate
  bijection `Fin ((q - 1) / 2) × Bool ≃ {z : ZMod q // 2 * z ≠ 0}` and mod-`q` adjacency criteria.
- `Papers.arxiv_2509_02043.IsValidColConfig`, `colBefore`, `boxEquiv`: master bijection between
  box placements and valid antipodal column configurations, with boundary and adjacency lemmas.
- `Papers.arxiv_2509_02043.expandCol`, `shiftAntipodalBoxEquiv`, `adjDiffBoxEquiv`: blank-column
  insertion bijections for the pair restrictions `x_i + x_j = 1` and `x_i - x_j = 1`.

## Source correspondence

- `main_ver2.tex` lines 368–458: folded antipodal circle coordinates and master box-column
  bijection.
- `main_ver2.tex` lines 703–769:
  adjacent-difference restriction `x_i - x_j = 1`.
- `main_ver2.tex` lines 884–1059:
  shifted-antipodal restriction `x_i + x_j = 1`.
-/

public section

namespace Papers.arxiv_2509_02043

/-! ### 1. Folded antipodal circle coordinates in `ZMod q` -/

/-- Folded antipodal coordinate map sending `(c, true)` to `c + 1` (upper semicircle) and
`(c, false)` to `-(c + 1)` (lower semicircle) in `ZMod q`. -/
def circleVal (q : ℕ) (p : Fin ((q - 1) / 2) × Bool) : ZMod q :=
  if p.2 then ((p.1.1 + 1 : ℕ) : ZMod q) else -((p.1.1 + 1 : ℕ) : ZMod q)

/-- Unfolding lemma for `circleVal`. -/
theorem circleVal_def (q : ℕ) (p : Fin ((q - 1) / 2) × Bool) :
    circleVal q p =
      if p.2 then ((p.1.1 + 1 : ℕ) : ZMod q) else -((p.1.1 + 1 : ℕ) : ZMod q) := by rfl

/-- The half-period residue `(q / 2 : ZMod q)` associated with an even modulus `q`. -/
def halfMod (q : ℕ) : ZMod q := ((q / 2 : ℕ) : ZMod q)

/-- Unfolding lemma for `halfMod`. -/
theorem halfMod_def (q : ℕ) : halfMod q = ((q / 2 : ℕ) : ZMod q) := by rfl

private lemma zmod_val_natCast_of_lt {q n : ℕ} (hn : n < q) : (n : ZMod q).val = n := by
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

private lemma val_circleVal_true {q : ℕ} (c : Fin ((q - 1) / 2)) :
    (circleVal q (c, true)).val = c.1 + 1 := by
  have := c.2; rw [circleVal_def]; exact zmod_val_natCast_of_lt (by omega)

private lemma val_circleVal_false {q : ℕ} (c : Fin ((q - 1) / 2)) :
    (circleVal q (c, false)).val = q - (c.1 + 1) := by
  have := c.2; have : NeZero q := ⟨by omega⟩
  have hne : ((c.1 + 1 : ℕ) : ZMod q) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [zmod_val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  rw [circleVal_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  have : NeZero ((c.1 + 1 : ℕ) : ZMod q) := ⟨hne⟩
  rw [ZMod.val_neg_of_ne_zero, zmod_val_natCast_of_lt (by omega)]

private lemma two_mul_zmod_eq_zero_iff_val {q : ℕ} (hq : 0 < q) (z : ZMod q) :
    2 * z = 0 ↔ z.val = 0 ∨ (Even q ∧ z.val = q / 2) := by
  have : NeZero q := ⟨hq.ne'⟩; have hzlt := z.val_lt
  have hval : (2 * z).val = (2 * z.val) % q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [show (2 : ZMod q) * (z.val : ZMod q) = ((2 * z.val : ℕ) : ZMod q) by push_cast; rfl,
      ZMod.val_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdvd : q ∣ 2 * z.val := Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hval, h, ZMod.val_zero])
    rcases hdvd with ⟨k, hk⟩
    rcases k with _ | _ | k
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨z.val, by omega⟩, by omega⟩
    · exfalso
      have hk2 : q * 2 ≤ q * (k + 1 + 1) := Nat.mul_le_mul_left q (by omega)
      omega
  · rcases h with h0 | ⟨⟨k, hk⟩, hq2⟩
    · have hz0 : z = 0 := ZMod.val_injective q (by rw [h0, ZMod.val_zero])
      simp [hz0]
    · exact ZMod.val_injective q
        (by rw [hval, ZMod.val_zero, show 2 * z.val = q by omega, Nat.mod_self])

/-- For positive modulus `q`, every folded circle coordinate satisfies `2 * circleVal q p ≠ 0`. -/
theorem two_mul_circleVal_ne_zero {q : ℕ} (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool) :
    2 * circleVal q p ≠ 0 := by
  intro h; rw [two_mul_zmod_eq_zero_iff_val hq] at h
  rcases p with ⟨c, (_ | _)⟩ <;> have := c.2
  · rw [val_circleVal_false] at h; rcases h with h | ⟨⟨_, _⟩, _⟩ <;> omega
  · rw [val_circleVal_true] at h; rcases h with h | ⟨⟨_, _⟩, _⟩ <;> omega

private lemma inv_col_lt {q : ℕ} (hq : 0 < q) (z : {z : ZMod q // 2 * z ≠ 0})
    (h : ¬ z.1.val ≤ (q - 1) / 2) : q - z.1.val - 1 < (q - 1) / 2 := by
  have : NeZero q := ⟨hq.ne'⟩; have hlt := z.1.val_lt
  have hhalf : ¬ (Even q ∧ z.1.val = q / 2) :=
    fun h' ↦ z.2 ((two_mul_zmod_eq_zero_iff_val hq z.1).mpr (Or.inr h'))
  by_cases he : Even q
  · have : z.1.val ≠ q / 2 := fun h' ↦ hhalf ⟨he, h'⟩
    rcases he with ⟨k, rfl⟩; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨k, rfl⟩; omega

/-- Bijection between folded `(column, side)` coordinates and `{z : ZMod q // 2 * z ≠ 0}`
(`0 < q`). -/
noncomputable def circleEquiv (q : ℕ) (hq : 0 < q) :
    (Fin ((q - 1) / 2) × Bool) ≃ {z : ZMod q // 2 * z ≠ 0} where
  toFun p := ⟨circleVal q p, two_mul_circleVal_ne_zero hq p⟩
  invFun z :=
    if h : z.1.val ≤ (q - 1) / 2 then
      (⟨z.1.val - 1, by
        have : z.1.val ≠ 0 := fun h0 ↦ z.2 ((two_mul_zmod_eq_zero_iff_val hq z.1).mpr (Or.inl h0))
        omega⟩, true)
    else (⟨q - z.1.val - 1, inv_col_lt hq z h⟩, false)
  left_inv p := by
    rcases p with ⟨c, (_ | _)⟩ <;> have hc := c.2 <;> dsimp only <;> split_ifs with h
    · have hvf : (circleVal q (c, false)).val = q - (c.1 + 1) := val_circleVal_false c
      omega
    · exact Prod.ext (Fin.ext (by dsimp only; rw [val_circleVal_false c]; omega)) rfl
    · exact Prod.ext (Fin.ext (by dsimp only; rw [val_circleVal_true c]; omega)) rfl
    · have hvt : (circleVal q (c, true)).val = c.1 + 1 := val_circleVal_true c
      omega
  right_inv z := by
    have : NeZero q := ⟨hq.ne'⟩; have hlt := z.1.val_lt
    have h0 : z.1.val ≠ 0 := fun h0 ↦ z.2 ((two_mul_zmod_eq_zero_iff_val hq z.1).mpr (Or.inl h0))
    apply Subtype.ext; dsimp only; split_ifs with h
    · apply ZMod.val_injective q; rw [val_circleVal_true]; dsimp only; omega
    · apply ZMod.val_injective q; rw [val_circleVal_false]; dsimp only; omega

/-- Underlying `ZMod q` value of `circleEquiv q hq p`. -/
@[simp] theorem circleEquiv_apply (q : ℕ) (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool) :
    (circleEquiv q hq p : ZMod q) = circleVal q p := by rfl

/-- Injectivity of `circleVal q` for positive modulus `q`. -/
theorem circleVal_inj {q : ℕ} (hq : 0 < q) : Function.Injective (circleVal q) :=
  fun _ _ h ↦ (circleEquiv q hq).injective (Subtype.ext h)

/-- Equality criterion for `circleVal q` under `0 < q`. -/
@[simp] theorem circleVal_eq_iff {q : ℕ} (hq : 0 < q) {p₁ p₂ : Fin ((q - 1) / 2) × Bool} :
    circleVal q p₁ = circleVal q p₂ ↔ p₁ = p₂ := (circleVal_inj hq).eq_iff

private lemma circleVal_neg_side (q : ℕ) (p : Fin ((q - 1) / 2) × Bool) :
    -circleVal q p = circleVal q (p.1, !p.2) := by
  rcases p with ⟨c, (_ | _)⟩ <;> simp [circleVal_def]

/-- Two folded circle coordinates sum to `0` iff they share a column on opposite sides. -/
theorem circleVal_add_eq_zero_iff {q : ℕ} (hq : 0 < q) {p₁ p₂ : Fin ((q - 1) / 2) × Bool} :
    circleVal q p₁ + circleVal q p₂ = 0 ↔ p₁.1 = p₂.1 ∧ p₁.2 = !p₂.2 := by
  rw [add_eq_zero_iff_eq_neg, circleVal_neg_side, circleVal_eq_iff hq, Prod.ext_iff]

/-- Two folded circle coordinates are neither equal nor opposite iff they occupy distinct
columns. -/
theorem circleVal_ne_and_add_ne_zero_iff {q : ℕ} (hq : 0 < q)
    {p₁ p₂ : Fin ((q - 1) / 2) × Bool} :
    (circleVal q p₁ ≠ circleVal q p₂ ∧ circleVal q p₁ + circleVal q p₂ ≠ 0) ↔ p₁.1 ≠ p₂.1 := by
  rw [ne_eq, circleVal_eq_iff hq, ne_eq, circleVal_add_eq_zero_iff hq, Prod.ext_iff]
  cases p₁.2 <;> cases p₂.2 <;> simp

private lemma zmod_add_eq_one_iff_val {q : ℕ} (hq0 : 0 < q) (hq3 : 3 ≤ q) (x y : ZMod q) :
    x + y = 1 ↔ x.val + y.val = 1 ∨ x.val + y.val = q + 1 := by
  have : NeZero q := ⟨hq0.ne'⟩; have := x.val_lt; have := y.val_lt
  rw [← (ZMod.val_injective q).eq_iff, ZMod.val_add,
    show (1 : ZMod q).val = 1 by simpa using zmod_val_natCast_of_lt (show 1 < q by omega)]
  by_cases hlt : x.val + y.val < q
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]; omega

/-- Characterization of `2 * circleVal q p = 1` in `ZMod q` (`0 < q`). -/
theorem two_mul_circleVal_eq_one_iff {q : ℕ} (hq : 0 < q) {p : Fin ((q - 1) / 2) × Bool} :
    2 * circleVal q p = 1 ↔ Odd q ∧ p.1.1 + 1 = (q - 1) / 2 ∧ p.2 = false := by
  rcases p with ⟨c, (_ | _)⟩ <;> have := c.2 <;>
    rw [two_mul, zmod_add_eq_one_iff_val hq (by omega)] <;> dsimp only
  · rw [val_circleVal_false, Nat.odd_iff]; simp only [and_true]; omega
  · rw [val_circleVal_true]; simp only [Bool.true_eq_false, and_false, iff_false]; omega

/-- Characterization of `circleVal q p₁ + circleVal q p₂ = 1` for distinct columns (`2 ≤ q`). -/
theorem circleVal_add_eq_one_iff_of_col_ne {q : ℕ} (hq : 2 ≤ q)
    {p₁ p₂ : Fin ((q - 1) / 2) × Bool} (hne : p₁.1 ≠ p₂.1) :
    circleVal q p₁ + circleVal q p₂ = 1 ↔
      (p₁.2 = false ∧ p₂.2 = true ∧ p₂.1.1 = p₁.1.1 + 1) ∨
      (p₂.2 = false ∧ p₁.2 = true ∧ p₁.1.1 = p₂.1.1 + 1) := by
  rcases p₁ with ⟨c₁, b₁⟩; rcases p₂ with ⟨c₂, b₂⟩
  have hc₁ : c₁.1 < (q - 1) / 2 := c₁.2
  have hc₂ : c₂.1 < (q - 1) / 2 := c₂.2
  have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Fin.ext h)
  have hbound : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
  dsimp only
  rw [zmod_add_eq_one_iff_val (by omega) (by omega)]
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, Bool.true_eq_false, true_and,
    false_and, and_false, or_false, false_or, iff_false, not_or]
  · rw [val_circleVal_false c₁, val_circleVal_false c₂]; omega
  · rw [val_circleVal_false c₁, val_circleVal_true c₂]; omega
  · rw [val_circleVal_true c₁, val_circleVal_false c₂]; omega
  · rw [val_circleVal_true c₁, val_circleVal_true c₂]; omega

/-- Characterization of `circleVal q p₁ - circleVal q p₂ = 1` for distinct columns (`2 ≤ q`). -/
theorem circleVal_sub_eq_one_iff_of_col_ne {q : ℕ} (hq : 2 ≤ q)
    {p₁ p₂ : Fin ((q - 1) / 2) × Bool} (hne : p₁.1 ≠ p₂.1) :
    circleVal q p₁ - circleVal q p₂ = 1 ↔
      (p₁.2 = true ∧ p₂.2 = true ∧ p₁.1.1 = p₂.1.1 + 1) ∨
      (p₁.2 = false ∧ p₂.2 = false ∧ p₂.1.1 = p₁.1.1 + 1) := by
  rw [sub_eq_add_neg, circleVal_neg_side,
    circleVal_add_eq_one_iff_of_col_ne hq (p₂ := (p₂.1, !p₂.2)) hne]
  cases p₁.2 <;> cases p₂.2 <;> simp

/-- Boundary characterization of `circleVal q p = 1` (`3 ≤ q`). -/
theorem circleVal_eq_one_iff {q : ℕ} (hq : 3 ≤ q) {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p = 1 ↔ p.1.1 = 0 ∧ p.2 = true := by
  rw [show (1 : ZMod q) = circleVal q (⟨0, by omega⟩, true) by simp [circleVal_def],
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]

/-- Boundary characterization of `circleVal q p = -1` (`3 ≤ q`). -/
theorem circleVal_eq_neg_one_iff {q : ℕ} (hq : 3 ≤ q) {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p = -1 ↔ p.1.1 = 0 ∧ p.2 = false := by
  rw [show (-1 : ZMod q) = circleVal q (⟨0, by omega⟩, false) by simp [circleVal_def],
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]

/-- Boundary characterization of `circleVal q p = 2` (`5 ≤ q`). -/
theorem circleVal_eq_two_iff {q : ℕ} (hq : 5 ≤ q) {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p = 2 ↔ p.1.1 = 1 ∧ p.2 = true := by
  rw [show (2 : ZMod q) = circleVal q (⟨1, by omega⟩, true) by simp [circleVal_def],
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]

/-- For even `q ≥ 2`, `2 * z = 0` in `ZMod q` iff `z = 0` or `z = q / 2`. -/
theorem two_mul_eq_zero_iff_even {q : ℕ} (he : Even q) (hq : 2 ≤ q) {z : ZMod q} :
    2 * z = 0 ↔ z = 0 ∨ z = ((q / 2 : ℕ) : ZMod q) := by
  have : NeZero q := ⟨by omega⟩; rw [two_mul_zmod_eq_zero_iff_val (by omega)]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (ZMod.val_injective q (by simpa using h0)))
      (fun ⟨_, h2⟩ ↦ Or.inr (ZMod.val_injective q (by rw [h2, zmod_val_natCast_of_lt (by omega)]))),
    fun h ↦ h.elim (fun h0 ↦ Or.inl (by simp [h0]))
      (fun h2 ↦ Or.inr ⟨he, by rw [h2, zmod_val_natCast_of_lt (by omega)]⟩)⟩

/-- For odd `q`, `2 * z = 0` in `ZMod q` iff `z = 0`. -/
theorem two_mul_eq_zero_iff_odd {q : ℕ} (ho : Odd q) {z : ZMod q} : 2 * z = 0 ↔ z = 0 := by
  have hq : 0 < q := by rcases ho with ⟨k, rfl⟩; omega
  have : NeZero q := ⟨hq.ne'⟩; rw [two_mul_zmod_eq_zero_iff_val hq]
  simp only [Nat.not_even_iff_odd.mpr ho, false_and, or_false]
  exact ⟨fun h ↦ ZMod.val_injective q (by simpa using h), fun h ↦ by simp [h]⟩

/-- For even `q`, the equation `2 * z = 1` has no solution in `ZMod q`. -/
theorem two_mul_ne_one_of_even {q : ℕ} (he : Even q) (z : ZMod q) : 2 * z ≠ 1 := fun h ↦ by
  have h2 := congrArg (ZMod.castHom (even_iff_two_dvd.mp he) (ZMod 2)) h
  simp only [map_mul, map_ofNat, map_one, show (2 : ZMod 2) = 0 from rfl, zero_mul,
    zero_ne_one] at h2

/-- For even `q ≥ 4`, `(q / 2 : ZMod q) - circleVal q p = 1` iff `p` is the rightmost upper box. -/
theorem halfMod_sub_circleVal_eq_one_iff {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} :
    ((q / 2 : ℕ) : ZMod q) - circleVal q p = 1 ↔ p.1.1 + 1 = (q - 1) / 2 ∧ p.2 = true := by
  rcases he with ⟨k, rfl⟩; rcases p with ⟨c, b⟩; have := c.2
  have htarget : ((k : ℕ) : ZMod (k + k)) - 1 = circleVal (k + k) (⟨k - 2, by omega⟩, true) := by
    rw [circleVal_def]; simp only [↓reduceIte, show k - 2 + 1 = k - 1 by omega]
    have hk1 : ((k - 1 : ℕ) : ZMod (k + k)) + 1 = (k : ZMod (k + k)) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (k + k)) (show k - 1 + 1 = k by omega)
    rw [← hk1]; ring
  rw [show (k + k) / 2 = k by omega, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', htarget, eq_comm,
    circleVal_eq_iff (by omega), Prod.ext_iff, Fin.ext_iff]
  dsimp only; exact and_congr_left fun _ ↦ by omega

/-- For even `q ≥ 4`, `(q / 2 : ZMod q) + circleVal q p = 1` iff `p` is the rightmost lower box. -/
theorem halfMod_add_circleVal_eq_one_iff {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} :
    ((q / 2 : ℕ) : ZMod q) + circleVal q p = 1 ↔ p.1.1 + 1 = (q - 1) / 2 ∧ p.2 = false := by
  rw [show ((q / 2 : ℕ) : ZMod q) + circleVal q p =
      ((q / 2 : ℕ) : ZMod q) - circleVal q (p.1, !p.2) by
    rw [sub_eq_add_neg, circleVal_neg_side]; simp, halfMod_sub_circleVal_eq_one_iff he hq]
  cases p.2 <;> simp

/-- For even `q ≥ 4`, `circleVal q p - (q / 2 : ZMod q) = 1` iff `p` is the rightmost lower box. -/
theorem circleVal_sub_halfMod_eq_one_iff {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p - ((q / 2 : ℕ) : ZMod q) = 1 ↔ p.1.1 + 1 = (q - 1) / 2 ∧ p.2 = false := by
  have h2 : ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
    rw [← two_mul]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
  rw [sub_eq_add_neg, eq_neg_of_add_eq_zero_left h2, neg_neg, add_comm,
    halfMod_add_circleVal_eq_one_iff he hq]

/-! ### 2. Master column-to-box equivalence -/

section ColOrder

variable {α : Type*} [LinearOrder α]

/-- Admissibility predicate for an antipodal column configuration `f : α → Fin M × Bool`. -/
def IsValidColConfig (M : ℕ) (f : α → Fin M × Bool) : Prop :=
  (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
  (∀ a b, (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
  (∀ a b, a < b → (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
  (∀ a b, a < b → (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1)

/-- Unfolding lemma for `IsValidColConfig`. -/
theorem isValidColConfig_def (M : ℕ) (f : α → Fin M × Bool) :
    IsValidColConfig M f ↔
      (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
      (∀ a b, (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
      (∀ a b, a < b → (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
      (∀ a b, a < b → (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1) := by rfl

/-- Equivalence between `IsValidColConfig ((q - 1) / 2) f` and the pairwise Shi non-incidence
conditions on `x a = circleVal q (f a)` (`2 ≤ q`). -/
theorem isValidColConfig_iff_circleVal {q : ℕ} (hq : 2 ≤ q)
    (f : α → Fin ((q - 1) / 2) × Bool) :
    IsValidColConfig ((q - 1) / 2) f ↔
      (∀ a b, a ≠ b → circleVal q (f a) ≠ circleVal q (f b) ∧
        circleVal q (f a) + circleVal q (f b) ≠ 0 ∧
        circleVal q (f a) + circleVal q (f b) ≠ 1) ∧
      (∀ a b, a < b → circleVal q (f a) - circleVal q (f b) ≠ 1) := by
  have hq0 : 0 < q := by omega
  rw [isValidColConfig_def]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, fun ⟨hpair, hlt⟩ ↦ ?_⟩
  · obtain ⟨hne, h0⟩ := (circleVal_ne_and_add_ne_zero_iff hq0).mpr (h1 a b hab)
    refine ⟨hne, h0, ?_⟩; rw [ne_eq, circleVal_add_eq_one_iff_of_col_ne hq (h1 a b hab)]
    rintro (⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
    · exact h2 a b ha hb h
    · exact h2 b a hb ha h
  · rw [ne_eq, circleVal_sub_eq_one_iff_of_col_ne hq (h1 a b hab.ne)]
    exact fun h ↦ h.elim (fun ⟨ha, hb, e⟩ ↦ h3 a b hab ha hb e) fun ⟨ha, hb, e⟩ ↦ h4 a b hab ha hb e
  · have h1 : ∀ a b, a ≠ b → (f a).1 ≠ (f b).1 := fun a b hab ↦
      (circleVal_ne_and_add_ne_zero_iff hq0).mp ⟨(hpair a b hab).1, (hpair a b hab).2.1⟩
    refine ⟨h1, fun a b ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_⟩
    · have hab : a ≠ b := fun h ↦ by subst h; nomatch ha.symm.trans hb
      exact (hpair a b hab).2.2
        ((circleVal_add_eq_one_iff_of_col_ne hq (h1 a b hab)).mpr (Or.inl ⟨ha, hb, heq⟩))
    · exact hlt a b hab
        ((circleVal_sub_eq_one_iff_of_col_ne hq (h1 a b hab.ne)).mpr (Or.inl ⟨ha, hb, heq⟩))
    · exact hlt a b hab
        ((circleVal_sub_eq_one_iff_of_col_ne hq (h1 a b hab.ne)).mpr (Or.inr ⟨ha, hb, heq⟩))

/-- Strict total order on labels induced by `box : α → Fin K × Bool`: block index ascending, upper
(`true`) before lower (`false`), ascending on upper labels, and descending on lower labels. -/
def colBefore {K : ℕ} (box : α → Fin K × Bool) (a' a : α) : Prop :=
  (box a').1 < (box a).1 ∨ ((box a').1 = (box a).1 ∧
    (((box a').2 = true ∧ (box a).2 = false) ∨ ((box a').2 = true ∧ (box a).2 = true ∧ a' < a) ∨
     ((box a').2 = false ∧ (box a).2 = false ∧ a < a')))

/-- Unfolding lemma for `colBefore`. -/
theorem colBefore_def {K : ℕ} (box : α → Fin K × Bool) (a' a : α) :
    colBefore box a' a ↔
      (box a').1 < (box a).1 ∨ ((box a').1 = (box a).1 ∧
        (((box a').2 = true ∧ (box a).2 = false) ∨ ((box a').2 = true ∧ (box a).2 = true ∧ a' < a) ∨
         ((box a').2 = false ∧ (box a).2 = false ∧ a < a'))) := by rfl

/-- Computable decidability of `colBefore box` inherited from `[LinearOrder α]`. -/
private instance instDecidableRelColBefore {K : ℕ} (box : α → Fin K × Bool) :
    DecidableRel (colBefore box) := fun a' a ↦
  decidable_of_iff _ (colBefore_def box a' a).symm

/-- `colBefore box` is irreflexive. -/
theorem colBefore_irrefl {K : ℕ} (box : α → Fin K × Bool) (a : α) : ¬ colBefore box a a := by
  simp [colBefore_def]

/-- `colBefore box` is asymmetric. -/
theorem colBefore_asymm {K : ℕ} (box : α → Fin K × Bool) {a b : α}
    (h : colBefore box a b) : ¬ colBefore box b a := by
  rintro (h' | ⟨heq', h'⟩)
  · exact h.elim (fun h1 ↦ lt_asymm h1 h') fun ⟨heq, _⟩ ↦ lt_irrefl _ (heq ▸ h')
  · rcases h with h1 | ⟨_, h2⟩
    · exact lt_irrefl _ (heq' ▸ h1)
    · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩ <;>
        rcases h' with ⟨hb', ha'⟩ | ⟨hb', ha', hlt'⟩ | ⟨hb', ha', hlt'⟩ <;>
        first | exact lt_asymm hlt hlt' | simp_all

/-- `colBefore box` is transitive. -/
theorem colBefore_trans {K : ℕ} (box : α → Fin K × Bool) {a b c : α}
    (hab : colBefore box a b) (hbc : colBefore box b c) : colBefore box a c := by
  rcases hab with h1 | ⟨heq1, h1⟩
  · exact Or.inl (hbc.elim (lt_trans h1) fun ⟨heq2, _⟩ ↦ heq2 ▸ h1)
  · rcases hbc with h2 | ⟨heq2, h2⟩
    · exact Or.inl (heq1 ▸ h2)
    · refine Or.inr ⟨heq1.trans heq2, ?_⟩
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb, hlt1⟩ | ⟨ha, hb, hlt1⟩ <;>
        rcases h2 with ⟨hb', hc⟩ | ⟨hb', hc, hlt2⟩ | ⟨hb', hc, hlt2⟩ <;>
        first | exact Or.inl ⟨ha, hc⟩ | exact Or.inr (Or.inl ⟨ha, hc, lt_trans hlt1 hlt2⟩)
              | exact Or.inr (Or.inr ⟨ha, hc, lt_trans hlt2 hlt1⟩) | simp_all

/-- `colBefore box` is trichotomous on distinct labels. -/
theorem colBefore_trichotomous {K : ℕ} (box : α → Fin K × Bool) {a b : α} (hab : a ≠ b) :
    colBefore box a b ∨ colBefore box b a := by
  rcases lt_trichotomy (box a).1 (box b).1 with h | h | h
  · exact Or.inl (Or.inl h)
  · cases ha : (box a).2 <;> cases hb : (box b).2 <;> rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact Or.inr (Or.inr ⟨h.symm, Or.inr (Or.inr ⟨hb, ha, hlt⟩)⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr (Or.inr ⟨ha, hb, hlt⟩)⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl ⟨hb, ha⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl ⟨hb, ha⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl ⟨ha, hb⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl ⟨ha, hb⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr (Or.inl ⟨ha, hb, hlt⟩)⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inr (Or.inl ⟨hb, ha, hlt⟩)⟩)
  · exact Or.inr (Or.inl h)

private lemma colBefore_le_block {K : ℕ} {box : α → Fin K × Bool} {a b : α}
    (h : colBefore box a b) : (box a).1.1 ≤ (box b).1.1 :=
  h.elim le_of_lt fun ⟨he, _⟩ ↦ le_of_eq (congrArg Fin.val he)

private lemma same_block_not_after_iff {K : ℕ} (box : α → Fin K × Bool) (a : α) :
    (∀ r, (box r).1 = (box a).1 → ¬ colBefore box a r) ↔
      if (box a).2 = true then
        (∀ r, box r ≠ ((box a).1, false)) ∧ (∀ r, box r = ((box a).1, true) → r ≤ a)
      else ∀ r, box r = ((box a).1, false) → a ≤ r := by
  cases ha : (box a).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h r hr ↦ not_lt.mp fun hlt ↦
        h r (Prod.ext_iff.mp hr).1 ?_, fun h r hr hcb ↦ ?_⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1.symm,
        Or.inr (Or.inr ⟨ha, (Prod.ext_iff.mp hr).2, hlt⟩)⟩
    · rcases hcb with hlt | ⟨_, h2⟩
      · exact lt_irrefl _ (hr ▸ hlt)
      · rcases h2 with ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨_, hr2, hlt⟩
        · exact Bool.noConfusion (ha.symm.trans ha')
        · exact Bool.noConfusion (ha.symm.trans ha')
        · exact not_le_of_gt hlt (h r (Prod.ext hr hr2))
  · simp only [↓reduceIte]
    refine ⟨fun h ↦ ⟨fun r hr ↦ h r (Prod.ext_iff.mp hr).1 ?_,
        fun r hr ↦ not_lt.mp fun hlt ↦
          h r (Prod.ext_iff.mp hr).1 ?_⟩, fun ⟨h1, h2⟩ r hr hcb ↦ ?_⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1.symm,
        Or.inl ⟨ha, (Prod.ext_iff.mp hr).2⟩⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1.symm,
        Or.inr (Or.inl ⟨ha, (Prod.ext_iff.mp hr).2, hlt⟩)⟩
    · rcases hcb with hlt | ⟨_, hcb⟩
      · exact lt_irrefl _ (hr ▸ hlt)
      · rcases hcb with ⟨_, hrf⟩ | ⟨_, hrt, hlt⟩ | ⟨haf, _⟩
        · exact h1 r (Prod.ext hr hrf)
        · exact not_le_of_gt hlt (h2 r (Prod.ext hr hrt))
        · exact Bool.noConfusion (ha.symm.trans haf)

private lemma same_block_not_before_iff {K : ℕ} (box : α → Fin K × Bool) (b : α) :
    (∀ r, (box r).1 = (box b).1 → ¬ colBefore box r b) ↔
      if (box b).2 = true then ∀ r, box r = ((box b).1, true) → b ≤ r
      else (∀ r, box r ≠ ((box b).1, true)) ∧ (∀ r, box r = ((box b).1, false) → r ≤ b) := by
  cases hb : (box b).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h ↦ ⟨fun r hr ↦ h r (Prod.ext_iff.mp hr).1 ?_,
        fun r hr ↦ not_lt.mp fun hlt ↦
          h r (Prod.ext_iff.mp hr).1 ?_⟩, fun ⟨h1, h2⟩ r hr hcb ↦ ?_⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1,
        Or.inl ⟨(Prod.ext_iff.mp hr).2, hb⟩⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1,
        Or.inr (Or.inr ⟨(Prod.ext_iff.mp hr).2, hb, hlt⟩)⟩
    · rcases hcb with hlt | ⟨_, hcb⟩
      · exact lt_irrefl _ (hr ▸ hlt)
      · rcases hcb with ⟨hrt, _⟩ | ⟨_, hbt, _⟩ | ⟨hrf, _, hlt⟩
        · exact h1 r (Prod.ext hr hrt)
        · exact Bool.noConfusion (hb.symm.trans hbt)
        · exact not_le_of_gt hlt (h2 r (Prod.ext hr hrf))
  · simp only [↓reduceIte]
    refine ⟨fun h r hr ↦ not_lt.mp fun hlt ↦
        h r (Prod.ext_iff.mp hr).1 ?_, fun h r hr hcb ↦ ?_⟩
    · exact Or.inr ⟨(Prod.ext_iff.mp hr).1,
        Or.inr (Or.inl ⟨(Prod.ext_iff.mp hr).2, hb, hlt⟩)⟩
    · rcases hcb with hlt | ⟨_, hcb⟩
      · exact lt_irrefl _ (hr ▸ hlt)
      · rcases hcb with ⟨_, hbf⟩ | ⟨hrt, _, hlt⟩ | ⟨_, hbf, _⟩
        · exact Bool.noConfusion (hb.symm.trans hbf)
        · exact not_le_of_gt hlt (h r (Prod.ext hr hrt))
        · exact Bool.noConfusion (hb.symm.trans hbf)

private lemma succ_block_no_between_iff {K : ℕ} {box : α → Fin K × Bool} {a b : α}
    (hblk : (box b).1.1 = (box a).1.1 + 1) :
    (∀ r, ¬ (colBefore box a r ∧ colBefore box r b)) ↔
      (∀ r, (box r).1 = (box a).1 → ¬ colBefore box a r) ∧
      (∀ r, (box r).1 = (box b).1 → ¬ colBefore box r b) := by
  refine ⟨fun h ↦ ⟨fun r hr har ↦ h r ⟨har, Or.inl (by rw [Fin.lt_def, hr]; omega)⟩,
    fun r hr hrb ↦ h r ⟨Or.inl (by rw [Fin.lt_def, hr]; omega), hrb⟩⟩,
    fun ⟨ha, hb⟩ r ⟨har, hrb⟩ ↦ ?_⟩
  have := colBefore_le_block har; have := colBefore_le_block hrb
  exact (show (box r).1.1 = (box a).1.1 ∨ (box r).1.1 = (box b).1.1 by omega).elim
    (fun h ↦ ha r (Fin.ext h) har) (fun h ↦ hb r (Fin.ext h) hrb)

end ColOrder

section BoxEquiv

variable {α : Type*} [Fintype α] [LinearOrder α]

private lemma card_colBefore_lt_card {K : ℕ} (box : α → Fin K × Bool) (a : α) :
    (Finset.univ.filter fun a' ↦ colBefore box a' a).card < Fintype.card α := by
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  have hmem : a ∈ Finset.univ.filter fun a' ↦ colBefore box a' a := by
    rw [heq]; exact Finset.mem_univ a
  exact colBefore_irrefl box a (Finset.mem_filter.mp hmem).2

/-- Forward map from box placements `α → Fin (M - |α| + 1) × Bool` to antipodal column placements
`α → Fin M × Bool`. -/
def boxToCol {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) : Fin M × Bool :=
  (⟨(box a).1.1 + (Finset.univ.filter fun a' ↦ colBefore box a' a).card, by
    have := (box a).1.2; have := card_colBefore_lt_card box a; omega⟩, (box a).2)

/-- Unfolding lemma for `boxToCol`. -/
theorem boxToCol_def {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) :
    boxToCol hL box a =
      (⟨(box a).1.1 +
          (@Finset.filter _ (fun a' ↦ colBefore box a' a)
            (Classical.decPred _) Finset.univ).card, by
        have := (box a).1.2
        have hlt : (@Finset.filter _ (fun a' ↦ colBefore box a' a)
            (Classical.decPred _) Finset.univ).card < Fintype.card α :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨@Finset.filter_subset _ (fun a' ↦ colBefore box a' a)
                (Classical.decPred _) Finset.univ,
              fun h ↦ colBefore_irrefl box a
                ((@Finset.mem_filter _ (fun a' ↦ colBefore box a' a)
                  (Classical.decPred _) Finset.univ a).mp
                  (Finset.eq_univ_iff_forall.mp h a)).2⟩)
        omega⟩, (box a).2) := by
  dsimp only [boxToCol]
  refine Prod.ext (Fin.ext ?_) rfl
  dsimp only
  congr 1
  exact congrArg Finset.card (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])

private lemma filter_colBefore_ssubset {K : ℕ} (box : α → Fin K × Bool) {a b : α}
    (hab : colBefore box a b) :
    (Finset.univ.filter fun x ↦ colBefore box x a) ⊂
      (Finset.univ.filter fun x ↦ colBefore box x b) := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        colBefore_trans box (Finset.mem_filter.mp hx).2 hab⟩, fun heq ↦ ?_⟩
  have hmem : a ∈ Finset.univ.filter fun x ↦ colBefore box x a := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  exact colBefore_irrefl box a (Finset.mem_filter.mp hmem).2

private lemma boxToCol_col_lt_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a' a : α) :
    (boxToCol hL box a').1 < (boxToCol hL box a).1 ↔ colBefore box a' a := by
  have hfwd : ∀ x y, colBefore box x y → (boxToCol hL box x).1 < (boxToCol hL box y).1 := by
    intro x y hxy; rw [Fin.lt_def]; dsimp only [boxToCol]
    have := colBefore_le_block hxy
    have := Finset.card_lt_card (filter_colBefore_ssubset box hxy); omega
  exact ⟨fun hlt ↦ (colBefore_trichotomous box fun h ↦ lt_irrefl _ (h ▸ hlt)).elim id
    fun h ↦ absurd hlt (lt_asymm (hfwd a a' h)), hfwd a' a⟩

private lemma boxToCol_isValid {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) :
    IsValidColConfig M (boxToCol hL box) := by
  have hsucc : ∀ x y, (boxToCol hL box y).1.1 = (boxToCol hL box x).1.1 + 1 →
      (box x).1 = (box y).1 ∧ colBefore box x y := fun x y heq ↦ by
    have hcb := (boxToCol_col_lt_iff hL box x y).mp (by rw [Fin.lt_def]; omega)
    have := colBefore_le_block hcb; have := Finset.card_lt_card (filter_colBefore_ssubset box hcb)
    dsimp only [boxToCol] at heq; exact ⟨Fin.ext (by omega), hcb⟩
  rw [isValidColConfig_def]
  refine ⟨fun a b hab ↦ (colBefore_trichotomous box hab).elim
      (fun h ↦ ((boxToCol_col_lt_iff hL box a b).mpr h).ne)
      (fun h ↦ ((boxToCol_col_lt_iff hL box b a).mpr h).ne'),
    fun a b ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_⟩
  · obtain ⟨hblk, hlt | ⟨_, h⟩⟩ := hsucc a b heq
    · exact lt_irrefl _ (hblk ▸ hlt)
    · dsimp only [boxToCol] at ha hb; simp [ha, hb] at h
  · obtain ⟨hblk, hlt | ⟨_, h⟩⟩ := hsucc b a heq
    · exact lt_irrefl _ (hblk ▸ hlt)
    · dsimp only [boxToCol] at ha hb; simp [ha, hb, asymm hab] at h
  · obtain ⟨hblk, hlt | ⟨_, h⟩⟩ := hsucc a b heq
    · exact lt_irrefl _ (hblk ▸ hlt)
    · dsimp only [boxToCol] at ha hb; simp [ha, hb, asymm hab] at h

omit [LinearOrder α] in
private lemma card_lt_col_le_col {M : ℕ} (f : α → Fin M × Bool)
    (hinj : ∀ a b, a ≠ b → (f a).1 ≠ (f b).1) (a : α) :
    (Finset.univ.filter fun a' ↦ (f a').1 < (f a).1).card ≤ (f a).1.1 := by
  set S := Finset.univ.filter fun a' ↦ (f a').1 < (f a).1
  have hsub : S.image (fun a' ↦ (f a').1.1) ⊆ Finset.range (f a).1.1 := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨a', ha', rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha').2
  rw [← Finset.card_image_of_injOn fun x _ y _ hxy ↦
    by_contra fun hne ↦ hinj x y hne (Fin.ext hxy)]
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

omit [LinearOrder α] in
private lemma col_sub_card_lt {M : ℕ} (hL : Fintype.card α ≤ M)
    (f : α → Fin M × Bool) (hinj : ∀ a b, a ≠ b → (f a).1 ≠ (f b).1) (a : α) :
    (f a).1.1 - (Finset.univ.filter fun a' ↦ (f a').1 < (f a).1).card <
      M - Fintype.card α + 1 := by
  have hpart := (Finset.univ : Finset α).card_filter_add_card_filter_not
    (fun a' ↦ (f a').1 < (f a).1)
  set Sge := Finset.univ.filter fun a' ↦ ¬ (f a').1 < (f a).1
  have hge_le : Sge.card ≤ M - (f a).1.1 := by
    have hsub : Sge.image (fun a' ↦ (f a').1.1) ⊆ Finset.Ico (f a).1.1 M := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a', ha', rfl⟩
      exact Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp ha').2, (f a').1.2⟩
    rw [← Finset.card_image_of_injOn fun x _ y _ hxy ↦
      by_contra fun hne ↦ hinj x y hne (Fin.ext hxy)]
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
  rw [Finset.card_univ] at hpart
  have := card_lt_col_le_col f hinj a; have := (f a).1.2; omega

/-- Inverse map from valid antipodal column configurations to box placements
`α → Fin (M - |α| + 1) × Bool`. -/
def colToBox {M : ℕ} (hL : Fintype.card α ≤ M)
    (f : {f : α → Fin M × Bool // IsValidColConfig M f}) (a : α) :
    Fin (M - Fintype.card α + 1) × Bool :=
  (⟨(f.1 a).1.1 - (Finset.univ.filter fun a' ↦ (f.1 a').1 < (f.1 a).1).card,
    col_sub_card_lt hL f.1 f.2.1 a⟩, (f.1 a).2)

/-- Unfolding lemma for `colToBox` coordinate and side. -/
theorem colToBox_def {M : ℕ} (hL : Fintype.card α ≤ M)
    (f : {f : α → Fin M × Bool // IsValidColConfig M f}) (a : α) :
    (colToBox hL f a).1.1 =
      (f.1 a).1.1 - (Finset.univ.filter fun a' ↦ (f.1 a').1 < (f.1 a).1).card ∧
      (colToBox hL f a).2 = (f.1 a).2 := ⟨rfl, rfl⟩

private lemma colToBox_colBefore_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (f : {f : α → Fin M × Bool // IsValidColConfig M f}) (a' a : α) :
    colBefore (colToBox hL f) a' a ↔ (f.1 a').1 < (f.1 a).1 := by
  have hmono : ∀ x y, (f.1 x).1 < (f.1 y).1 → colBefore (colToBox hL f) x y := by
    intro x y hxy
    set Sx := Finset.univ.filter fun z ↦ (f.1 z).1 < (f.1 x).1
    set Sy := Finset.univ.filter fun z ↦ (f.1 z).1 < (f.1 y).1
    have hsub : Sx ⊆ Sy := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩
    have hsd : (Sy \ Sx).card + Sx.card = Sy.card := Finset.card_sdiff_add_card_eq_card hsub
    have himg : (Sy \ Sx).image (fun z ↦ (f.1 z).1.1) ⊆ Finset.Ico (f.1 x).1.1 (f.1 y).1.1 := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hz
      exact Finset.mem_Ico.mpr ⟨not_lt.mp fun h ↦ hz.2 ⟨Finset.mem_univ _, h⟩, hz.1.2⟩
    have hci : ((Sy \ Sx).image fun z ↦ (f.1 z).1.1).card = (Sy \ Sx).card :=
      Finset.card_image_of_injOn fun u _ v _ huv ↦ by_contra fun hne ↦ f.2.1 u v hne (Fin.ext huv)
    have hub : (Sy \ Sx).card ≤ (f.1 y).1.1 - (f.1 x).1.1 := by
      rw [← hci]; exact (Finset.card_le_card himg).trans (by rw [Nat.card_Ico])
    have hcx := card_lt_col_le_col f.1 f.2.1 x
    have hcy := card_lt_col_le_col f.1 f.2.1 y
    change (f.1 x).1.1 < (f.1 y).1.1 at hxy
    have hx_le : Sx.card ≤ (f.1 x).1.1 := hcx
    have hy_le : Sy.card ≤ (f.1 y).1.1 := hcy
    have hble : (colToBox hL f x).1.1 ≤ (colToBox hL f y).1.1 := by
      change (f.1 x).1.1 - Sx.card ≤ (f.1 y).1.1 - Sy.card; omega
    rcases lt_or_eq_of_le hble with hblt | hbeq
    · exact Or.inl hblt
    · change (f.1 x).1.1 - Sx.card = (f.1 y).1.1 - Sy.card at hbeq
      have heq_sub : (f.1 y).1.1 - (f.1 x).1.1 = (Sy \ Sx).card := by omega
      have hcov : ∀ k, (f.1 x).1.1 ≤ k → k < (f.1 y).1.1 → ∃ z : α, (f.1 z).1.1 = k := by
        intro k hkx hky
        have heq := Finset.eq_of_subset_of_card_le himg
          (by rw [hci, Nat.card_Ico, heq_sub])
        rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_Ico.mpr ⟨hkx, hky⟩) with ⟨z, _, hz⟩
        exact ⟨z, hz⟩
      have hstep : ∀ u v : α, (f.1 v).1.1 = (f.1 u).1.1 + 1 →
          ((f.1 u).2 = true ∧ (f.1 v).2 = false) ∨ ((f.1 u).2 = true ∧ (f.1 v).2 = true ∧ u < v) ∨
          ((f.1 u).2 = false ∧ (f.1 v).2 = false ∧ v < u) := fun u v huv ↦ by
        have hne : u ≠ v := fun h ↦ by subst h; omega
        cases hu : (f.1 u).2 <;> cases hv : (f.1 v).2
        · exact (lt_or_gt_of_ne hne).elim (fun h ↦ absurd huv (f.2.2.2.2 u v h hu hv))
            fun h ↦ Or.inr (Or.inr ⟨rfl, rfl, h⟩)
        · exact absurd huv (f.2.2.1 u v hu hv)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr (Or.inl ⟨rfl, rfl, h⟩))
            fun h ↦ absurd huv (f.2.2.2.1 v u h hv hu)
      have hchain : ∀ d : ℕ, ∀ z : α, (f.1 z).1.1 = (f.1 x).1.1 + d + 1 →
          (f.1 z).1.1 ≤ (f.1 y).1.1 → ((f.1 x).2 = true ∧ (f.1 z).2 = false) ∨
          ((f.1 x).2 = true ∧ (f.1 z).2 = true ∧ x < z) ∨
          ((f.1 x).2 = false ∧ (f.1 z).2 = false ∧ z < x) := by
        intro d; induction d with
        | zero => intro z hz _; exact hstep x z hz
        | succ d ih =>
          intro z hz hzy; obtain ⟨w, hw⟩ := hcov ((f.1 x).1.1 + d + 1) (by omega) (by omega)
          rcases ih w hw (by omega) with ⟨h1, h2⟩ | ⟨h1, h2, hlt1⟩ | ⟨h1, h2, hlt1⟩ <;>
            rcases hstep w z (by omega) with ⟨h3, h4⟩ | ⟨h3, h4, hlt2⟩ | ⟨h3, h4, hlt2⟩ <;>
            first | exact Or.inl ⟨h1, h4⟩ | exact Or.inr (Or.inl ⟨h1, h4, lt_trans hlt1 hlt2⟩)
                  | exact Or.inr (Or.inr ⟨h1, h4, lt_trans hlt2 hlt1⟩) | simp_all
      exact Or.inr ⟨Fin.ext hbeq, hchain ((f.1 y).1.1 - (f.1 x).1.1 - 1) y
        (by omega) le_rfl⟩
  exact ⟨fun hcb ↦ (lt_or_gt_of_ne (f.2.1 a' a fun h ↦ colBefore_irrefl _ _ (h ▸ hcb))).elim id
    fun hgt ↦ absurd (hmono a a' hgt) (colBefore_asymm _ hcb), hmono a' a⟩

/-- Master bijection between box placements `α → Fin (M - |α| + 1) × Bool` and valid antipodal
column configurations `{f : α → Fin M × Bool // IsValidColConfig M f}` when `|α| ≤ M`. -/
noncomputable def boxEquiv {M : ℕ} (hL : Fintype.card α ≤ M) :
    (α → Fin (M - Fintype.card α + 1) × Bool) ≃
      {f : α → Fin M × Bool // IsValidColConfig M f} where
  toFun box := ⟨boxToCol hL box, boxToCol_isValid hL box⟩
  invFun f := colToBox hL f
  left_inv box := by
    funext a; refine Prod.ext (Fin.ext ?_) rfl
    have hflt : (Finset.univ.filter fun a' ↦ (boxToCol hL box a').1 < (boxToCol hL box a).1) =
        (Finset.univ.filter fun a' ↦ colBefore box a' a) := by
      ext; simp [boxToCol_col_lt_iff]
    dsimp only [colToBox]; rw [hflt]; dsimp only [boxToCol]
    exact Nat.add_sub_cancel _ _
  right_inv f := by
    apply Subtype.ext; funext a; refine Prod.ext (Fin.ext ?_) rfl
    have hflt : (Finset.univ.filter fun a' ↦ colBefore (colToBox hL f) a' a) =
        (Finset.univ.filter fun a' ↦ (f.1 a').1 < (f.1 a).1) := by
      ext; simp [colToBox_colBefore_iff]
    dsimp only [boxToCol]; rw [hflt]; dsimp only [colToBox]
    exact Nat.sub_add_cancel (card_lt_col_le_col f.1 f.2.1 a)

/-- `boxEquiv` preserves the upper/lower side flag of every label. -/
@[simp] theorem boxEquiv_side {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) :
    ((boxEquiv hL box).1 a).2 = (box a).2 := by rfl

/-- Column order under `boxEquiv` coincides with `colBefore`. -/
theorem boxEquiv_col_lt_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a' a : α) :
    ((boxEquiv hL box).1 a').1 < ((boxEquiv hL box).1 a).1 ↔ colBefore box a' a :=
  boxToCol_col_lt_iff hL box a' a

/-- A label occupies column `0` under `boxEquiv` iff it lies in block `0` and is minimal for
`colBefore box`. -/
theorem boxEquiv_col_eq_zero_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) :
    ((boxEquiv hL box).1 a).1.1 = 0 ↔ (box a).1.1 = 0 ∧ ∀ a', ¬ colBefore box a' a := by
  change (box a).1.1 + (Finset.univ.filter fun a' ↦ colBefore box a' a).card = 0 ↔ _
  refine ⟨fun h ↦ ⟨by omega, fun a' ha' ↦ ?_⟩, fun ⟨hb, hmin⟩ ↦ ?_⟩
  · have hmem : a' ∈ Finset.univ.filter fun a' ↦ colBefore box a' a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩
    have := Finset.card_pos.mpr ⟨a', hmem⟩; omega
  · rw [hb, Finset.filter_eq_empty_iff.mpr fun x _ ↦ hmin x, Finset.card_empty]

omit [Fintype α] in
private lemma zero_block_no_before_iff {K : ℕ} {box : α → Fin K × Bool} {a : α}
    (hb0 : (box a).1.1 = 0) :
    (∀ a', ¬ colBefore box a' a) ↔ ∀ a', (box a').1 = (box a).1 → ¬ colBefore box a' a :=
  ⟨fun h a' _ ↦ h a', fun h a' hcb ↦ h a' (Fin.ext (by have := colBefore_le_block hcb; omega)) hcb⟩

/-- Some label occupies `(0, true)` iff some label sits in box `(0, true)`. -/
theorem exists_boxEquiv_col_zero_true_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) :
    (∃ a, ((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true) ↔
      ∃ a, box a = (⟨0, by omega⟩, true) := by
  refine ⟨fun ⟨a, h0, ht⟩ ↦ ⟨a, Prod.ext (Fin.ext ((boxEquiv_col_eq_zero_iff hL box a).mp h0).1)
    ht⟩, fun ⟨a₀, ha₀⟩ ↦ ?_⟩
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun a ↦ box a = (⟨0, by omega⟩, true)) id
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  have hm : box m = (⟨0, by omega⟩, true) := (Finset.mem_filter.mp hmS).2
  have hb0 : (box m).1.1 = 0 := by simp [hm]
  refine ⟨m, (boxEquiv_col_eq_zero_iff hL box m).mpr ⟨hb0, (zero_block_no_before_iff hb0).mpr ?_⟩,
    by simp [hm]⟩
  rw [same_block_not_before_iff]; simp only [hm, ↓reduceIte]
  exact fun r hr ↦ hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)

/-- When box `(0, true)` is empty, a label occupies `(0, false)` iff it is the largest label in box
`(0, false)`. -/
theorem boxEquiv_col_zero_false_iff_of_no_zero_true {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool)
    (hno : ∀ a, box a ≠ (⟨0, by omega⟩, true)) (a : α) :
    (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = false) ↔
      (box a = (⟨0, by omega⟩, false) ∧ ∀ a', box a' = (⟨0, by omega⟩, false) → a' ≤ a) := by
  rw [boxEquiv_col_eq_zero_iff, boxEquiv_side]
  refine ⟨fun ⟨⟨hb0, hmin⟩, hf⟩ ↦ ?_, fun ⟨ha, hmax⟩ ↦ ?_⟩
  · have ha : box a = (⟨0, by omega⟩, false) := Prod.ext (Fin.ext hb0) hf
    have hsb := (same_block_not_before_iff box a).mp ((zero_block_no_before_iff hb0).mp hmin)
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at hsb; exact ⟨ha, hsb.2⟩
  · have hb0 : (box a).1.1 = 0 := by simp [ha]
    refine ⟨⟨hb0, (zero_block_no_before_iff hb0).mpr ?_⟩, by simp [ha]⟩
    rw [same_block_not_before_iff]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hno, hmax⟩

private lemma card_colBefore_eq_card_sub_one_iff {K : ℕ} (box : α → Fin K × Bool) (a : α) :
    (Finset.univ.filter fun x ↦ colBefore box x a).card = Fintype.card α - 1 ↔
      ∀ a', ¬ colBefore box a a' := by
  have hsub : (Finset.univ.filter fun x ↦ colBefore box x a) ⊆ Finset.univ.erase a := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ colBefore_irrefl box a (h ▸ (Finset.mem_filter.mp hx).2),
      Finset.mem_univ _⟩
  have herase : (Finset.univ.erase a).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  refine ⟨fun heq a' ha' ↦ ?_, fun hmax ↦ ?_⟩
  · have hmem : a' ∈ Finset.univ.filter fun x ↦ colBefore box x a := by
      rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
      exact Finset.mem_erase.mpr ⟨fun h ↦ colBefore_irrefl box a (h ▸ ha'), Finset.mem_univ _⟩
    exact colBefore_asymm box ha' (Finset.mem_filter.mp hmem).2
  · rw [show (Finset.univ.filter fun x ↦ colBefore box x a) = Finset.univ.erase a by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun hx h ↦ colBefore_irrefl box a (h ▸ hx), fun hne ↦
        (colBefore_trichotomous box hne).elim id fun h ↦ absurd h (hmax x)⟩, herase]

/-- A label occupies column `M - 1` (`0 < M`) iff it sits in block `M - |α|` and is maximal for
`colBefore box`. -/
theorem boxEquiv_col_eq_last_iff {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) :
    ((boxEquiv hL box).1 a).1.1 = M - 1 ↔
      (box a).1.1 = M - Fintype.card α ∧ ∀ a', ¬ colBefore box a a' := by
  change (box a).1.1 + (Finset.univ.filter fun a' ↦ colBefore box a' a).card = M - 1 ↔ _
  rw [← card_colBefore_eq_card_sub_one_iff]
  have := (box a).1.2; have := card_colBefore_lt_card box a
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩; omega

omit [Fintype α] in
private lemma last_block_no_after_iff {K : ℕ} {box : α → Fin (K + 1) × Bool} {a : α}
    (hbl : (box a).1.1 = K) :
    (∀ a', ¬ colBefore box a a') ↔ ∀ a', (box a').1 = (box a).1 → ¬ colBefore box a a' :=
  ⟨fun h a' _ ↦ h a', fun h a' hcb ↦ h a'
    (Fin.ext (by have := colBefore_le_block hcb; have := (box a').1.2; omega)) hcb⟩

/-- A label occupies `(M - 1, false)` (`0 < M`) iff it is the smallest label in the last lower
box. -/
theorem boxEquiv_col_last_false_iff {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a : α) :
    (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false) ↔
      (box a = (Fin.last (M - Fintype.card α), false) ∧
        ∀ a', box a' = (Fin.last (M - Fintype.card α), false) → a ≤ a') := by
  rw [boxEquiv_col_eq_last_iff hL hM, boxEquiv_side]
  refine ⟨fun ⟨⟨hbl, hmax⟩, hf⟩ ↦ ?_, fun ⟨ha, hmin⟩ ↦ ?_⟩
  · have ha : box a = (Fin.last (M - Fintype.card α), false) :=
      Prod.ext (Fin.ext (by simpa [Fin.val_last] using hbl)) hf
    have hsa := (same_block_not_after_iff box a).mp ((last_block_no_after_iff hbl).mp hmax)
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at hsa; exact ⟨ha, hsa⟩
  · have hbl : (box a).1.1 = M - Fintype.card α := by simp [ha, Fin.val_last]
    refine ⟨⟨hbl, (last_block_no_after_iff hbl).mpr ?_⟩, by simp [ha]⟩
    rw [same_block_not_after_iff]; simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact hmin

/-- Some label occupies `(M - 1, false)` (`0 < M`) iff some label sits in the last lower box. -/
theorem exists_boxEquiv_col_last_false_iff {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) :
    (∃ a, ((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false) ↔
      ∃ a, box a = (Fin.last (M - Fintype.card α), false) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ((boxEquiv_col_last_false_iff hL hM box a).mp ha).1⟩,
    fun ⟨a₀, ha₀⟩ ↦ ?_⟩
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun a ↦ box a = (Fin.last (M - Fintype.card α), false)) id
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  exact ⟨m, (boxEquiv_col_last_false_iff hL hM box m).mpr ⟨(Finset.mem_filter.mp hmS).2,
    fun a' ha' ↦ hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)⟩⟩

/-- When the last lower box is empty, a label occupies `(M - 1, true)` (`0 < M`) iff it is the
largest label in the last upper box. -/
theorem boxEquiv_col_last_true_iff_of_no_last_false {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool)
    (hno : ∀ a, box a ≠ (Fin.last (M - Fintype.card α), false)) (a : α) :
    (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = true) ↔
      (box a = (Fin.last (M - Fintype.card α), true) ∧
        ∀ a', box a' = (Fin.last (M - Fintype.card α), true) → a' ≤ a) := by
  rw [boxEquiv_col_eq_last_iff hL hM, boxEquiv_side]
  refine ⟨fun ⟨⟨hbl, hmax⟩, ht⟩ ↦ ?_, fun ⟨ha, hmax⟩ ↦ ?_⟩
  · have ha : box a = (Fin.last (M - Fintype.card α), true) :=
      Prod.ext (Fin.ext (by simpa [Fin.val_last] using hbl)) ht
    have hsa := (same_block_not_after_iff box a).mp ((last_block_no_after_iff hbl).mp hmax)
    simp only [ha, ↓reduceIte] at hsa; exact ⟨ha, hsa.2⟩
  · have hbl : (box a).1.1 = M - Fintype.card α := by simp [ha, Fin.val_last]
    refine ⟨⟨hbl, (last_block_no_after_iff hbl).mpr ?_⟩, by simp [ha]⟩
    rw [same_block_not_after_iff]; simp only [ha, ↓reduceIte]; exact ⟨hno, hmax⟩

private lemma filter_colBefore_card_succ {K : ℕ} {box : α → Fin K × Bool} {a b : α}
    (hab : colBefore box a b) (hcov : ∀ r, ¬ (colBefore box a r ∧ colBefore box r b)) :
    (Finset.univ.filter fun x ↦ colBefore box x b).card =
      (Finset.univ.filter fun x ↦ colBefore box x a).card + 1 := by
  rw [show (Finset.univ.filter fun x ↦ colBefore box x b) =
      insert a (Finset.univ.filter fun x ↦ colBefore box x a) by
    ext x; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxb ↦ if h : x = a then Or.inl h else
        (colBefore_trichotomous box h).elim Or.inr fun h' ↦ (hcov x ⟨h', hxb⟩).elim,
      fun h ↦ h.elim (fun h' ↦ h' ▸ hab) fun hxa ↦ colBefore_trans box hxa hab⟩,
    Finset.card_insert_of_notMem (by simp [colBefore_irrefl])]

/-- Two labels occupy consecutive columns `col(b) = col(a) + 1` under `boxEquiv` iff they sit in
the same block and `b` immediately succeeds `a` in `colBefore box`. -/
theorem boxEquiv_col_succ_iff {M : ℕ} (hL : Fintype.card α ≤ M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (a b : α) :
    ((boxEquiv hL box).1 b).1.1 = ((boxEquiv hL box).1 a).1.1 + 1 ↔
      (box a).1 = (box b).1 ∧ colBefore box a b ∧
        ∀ c, ¬ (colBefore box a c ∧ colBefore box c b) := by
  change (boxToCol hL box b).1.1 = (boxToCol hL box a).1.1 + 1 ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨hblk, hab, hcov⟩ ↦ ?_⟩
  · have hab : colBefore box a b := (boxToCol_col_lt_iff hL box a b).mp (by rw [Fin.lt_def]; omega)
    dsimp only [boxToCol] at heq; have := colBefore_le_block hab
    have := Finset.card_lt_card (filter_colBefore_ssubset box hab)
    refine ⟨Fin.ext (by omega), hab, fun c ⟨hac, hcb⟩ ↦ ?_⟩
    have := Finset.card_lt_card (filter_colBefore_ssubset box hac)
    have := Finset.card_lt_card (filter_colBefore_ssubset box hcb); omega
  · dsimp only [boxToCol]; rw [filter_colBefore_card_succ hab hcov, hblk]; omega

end BoxEquiv

/-! ### 3. Blank-column insertion for pair restrictions `x_i + x_j = 1` and `x_i - x_j = 1` -/

/-- Inserts an empty column immediately after `c₀`, fixing columns `≤ c₀` and shifting `> c₀`. -/
def expandCol {M : ℕ} (c₀ c : Fin M) : Fin (M + 1) :=
  if c.1 ≤ c₀.1 then c.castSucc else c.succ

/-- Unfolding lemma for `expandCol`. -/
theorem expandCol_def {M : ℕ} (c₀ c : Fin M) :
    expandCol c₀ c = if c.1 ≤ c₀.1 then c.castSucc else c.succ := by rfl

private lemma expandCol_val_le {M : ℕ} {c₀ c : Fin M} (h : c.1 ≤ c₀.1) :
    (expandCol c₀ c).1 = c.1 := by simp [expandCol_def, h]

private lemma expandCol_val_gt {M : ℕ} {c₀ c : Fin M} (h : c₀.1 < c.1) :
    (expandCol c₀ c).1 = c.1 + 1 := by simp [expandCol_def, not_le.mpr h]

private lemma expandCol_strictMono {M : ℕ} (c₀ : Fin M) : StrictMono (expandCol c₀) :=
  fun a b h ↦ by
  rw [Fin.lt_def]; by_cases ha : a.1 ≤ c₀.1 <;> by_cases hb : b.1 ≤ c₀.1
  · rw [expandCol_val_le ha, expandCol_val_le hb]; exact h
  · rw [expandCol_val_le ha, expandCol_val_gt (lt_of_not_ge hb)]; omega
  · exact absurd (lt_of_lt_of_le h hb) (not_lt.mpr (le_of_not_ge ha))
  · rw [expandCol_val_gt (lt_of_not_ge ha), expandCol_val_gt (lt_of_not_ge hb)]; omega

private lemma expandCol_ne_succ {M : ℕ} (c₀ c : Fin M) : (expandCol c₀ c).1 ≠ c₀.1 + 1 := by
  by_cases h : c.1 ≤ c₀.1
  · rw [expandCol_val_le h]; omega
  · rw [expandCol_val_gt (lt_of_not_ge h)]; omega

private lemma expandCol_succ_iff {M : ℕ} (c₀ a b : Fin M) :
    (expandCol c₀ b).1 = (expandCol c₀ a).1 + 1 ↔ b.1 = a.1 + 1 ∧ a.1 ≠ c₀.1 := by
  by_cases ha : a.1 ≤ c₀.1 <;> by_cases hb : b.1 ≤ c₀.1
  · rw [expandCol_val_le ha, expandCol_val_le hb]; omega
  · rw [expandCol_val_le ha, expandCol_val_gt (lt_of_not_ge hb)]; omega
  · rw [expandCol_val_gt (lt_of_not_ge ha), expandCol_val_le hb]; omega
  · rw [expandCol_val_gt (lt_of_not_ge ha), expandCol_val_gt (lt_of_not_ge hb)]; omega

private def contractCol {M : ℕ} (k : ℕ) (c : Fin (M + 1)) (hk : k < M) : Fin M :=
  if h : c.1 ≤ k then ⟨c.1, by omega⟩ else ⟨c.1 - 1, by have := c.2; omega⟩

private lemma expandCol_contractCol {M : ℕ} {k : ℕ} (hk : k < M) (c : Fin (M + 1))
    (hne : c.1 ≠ k + 1) : expandCol ⟨k, hk⟩ (contractCol k c hk) = c := by
  apply Fin.ext; unfold contractCol; split_ifs with h
  · exact expandCol_val_le (c₀ := ⟨k, hk⟩) (c := ⟨c.1, _⟩) h
  · rw [expandCol_val_gt (c₀ := ⟨k, hk⟩) (c := ⟨c.1 - 1, _⟩) (by dsimp only; omega)]
    dsimp only; omega

private noncomputable def boxEquivSucc {m M : ℕ} (hm : m ≤ M) :
    (Fin m → Fin (M - m + 2) × Bool) ≃
      {g : Fin m → Fin (M + 1) × Bool // IsValidColConfig (M + 1) g} :=
  (Equiv.arrowCongr (Equiv.refl _)
    (Equiv.prodCongr (finCongr (by simp; omega)).symm (Equiv.refl _))).trans
    (boxEquiv (α := Fin m) (M := M + 1) (by simp; omega))

private lemma boxEquivSucc_col_lt_iff {m M : ℕ} (hm : m ≤ M)
    (box : Fin m → Fin (M - m + 2) × Bool) (u v : Fin m) :
    ((boxEquivSucc hm box).1 u).1 < ((boxEquivSucc hm box).1 v).1 ↔ colBefore box u v := by
  refine (boxEquiv_col_lt_iff (M := M + 1) (by simp; omega) _ u v).trans ?_
  simp only [colBefore_def, Fin.lt_def, Fin.ext_iff]; rfl

private lemma boxEquivSucc_gap_two_iff {m M : ℕ} (hm : m ≤ M)
    (box : Fin m → Fin (M - m + 2) × Bool) (a b : Fin m) :
    ((boxEquivSucc hm box).1 b).1.1 = ((boxEquivSucc hm box).1 a).1.1 + 2 ∧
      (∀ r, ((boxEquivSucc hm box).1 r).1.1 ≠ ((boxEquivSucc hm box).1 a).1.1 + 1) ↔
      (box b).1.1 = (box a).1.1 + 1 ∧ ∀ r, ¬ (colBefore box a r ∧ colBefore box r b) := by
  set hL : Fintype.card (Fin m) ≤ M + 1 := by simp; omega
  set b' : Fin m → Fin (M + 1 - Fintype.card (Fin m) + 1) × Bool := fun r ↦
    ((finCongr (by simp; omega)).symm (box r).1, (box r).2)
  have hcb : ∀ u v, colBefore b' u v ↔ colBefore box u v := fun _ _ ↦ by
    simp only [colBefore_def, Fin.lt_def, Fin.ext_iff, b']; rfl
  refine ⟨fun ⟨h2, hno⟩ ↦ ?_, fun ⟨hblk, hcov⟩ ↦ ?_⟩
  · have hab := (boxEquivSucc_col_lt_iff hm box a b).mp (by rw [Fin.lt_def]; omega)
    have hcov : ∀ r, ¬ (colBefore box a r ∧ colBefore box r b) := fun r ⟨har, hrb⟩ ↦ by
      have h1 : ((boxEquivSucc hm box).1 a).1 < ((boxEquivSucc hm box).1 r).1 :=
        (boxEquivSucc_col_lt_iff hm box a r).mpr har
      have h3 : ((boxEquivSucc hm box).1 r).1 < ((boxEquivSucc hm box).1 b).1 :=
        (boxEquivSucc_col_lt_iff hm box r b).mpr hrb
      rw [Fin.lt_def] at h1 h3; exact hno r (by omega)
    have hcard := filter_colBefore_card_succ ((hcb a b).mpr hab)
      fun r ⟨h1, h2⟩ ↦ hcov r ⟨(hcb a r).mp h1, (hcb r b).mp h2⟩
    have h2' : (boxToCol hL b' b).1.1 = (boxToCol hL b' a).1.1 + 2 := h2
    dsimp only [boxToCol] at h2'
    have hba_eq : (b' a).1.1 = (box a).1.1 := by simp [b']
    have hbb_eq : (b' b).1.1 = (box b).1.1 := by simp [b']
    have hcard_eq : (Finset.univ.filter fun x ↦ colBefore b' x b).card =
        (Finset.univ.filter fun x ↦ colBefore b' x a).card + 1 := hcard
    have := h2'
    rw [hcard_eq, hba_eq, hbb_eq] at this
    exact ⟨by omega, hcov⟩
  · have hcard := filter_colBefore_card_succ (box := b')
      (Or.inl (by simp [Fin.lt_def, b', hblk]))
      fun r ⟨h1, h2⟩ ↦ hcov r ⟨(hcb a r).mp h1, (hcb r b).mp h2⟩
    have h2 : ((boxEquivSucc hm box).1 b).1.1 = ((boxEquivSucc hm box).1 a).1.1 + 2 := by
      change (boxToCol hL b' b).1.1 = (boxToCol hL b' a).1.1 + 2
      dsimp only [boxToCol]
      have hba_eq : (b' a).1.1 = (box a).1.1 := by simp [b']
      have hbb_eq : (b' b).1.1 = (box b).1.1 := by simp [b']
      omega
    exact ⟨h2, fun r hr ↦ hcov r
      ⟨(boxEquivSucc_col_lt_iff hm box a r).mp (by rw [Fin.lt_def]; omega),
        (boxEquivSucc_col_lt_iff hm box r b).mp (by rw [Fin.lt_def]; omega)⟩⟩

private def PreExpandCol (M : ℕ) {m : ℕ} (S : (Fin m → Bool) → Prop)
    (pick : (Fin m → Bool) → Fin m × Fin m) (f : Fin m → Fin M × Bool) : Prop :=
  S (fun r ↦ (f r).2) ∧
  (f (pick fun r ↦ (f r).2).2).1.1 = (f (pick fun r ↦ (f r).2).1).1.1 + 1 ∧
  IsValidColConfig (M + 1)
    (fun r ↦ (expandCol (f (pick fun t ↦ (f t).2).1).1 (f r).1, (f r).2))

private def PreExpandBox {m K : ℕ} (S : (Fin m → Bool) → Prop)
    (pick : (Fin m → Bool) → Fin m × Fin m) (box : Fin m → Fin K × Bool) : Prop :=
  S (fun r ↦ (box r).2) ∧
  (box (pick fun r ↦ (box r).2).2).1.1 = (box (pick fun r ↦ (box r).2).1).1.1 + 1 ∧
  ∀ r, ¬ (colBefore box (pick fun t ↦ (box t).2).1 r ∧ colBefore box r (pick fun t ↦ (box t).2).2)

private noncomputable def preExpandBoxEquiv {m M : ℕ} (hm : m ≤ M)
    (S : (Fin m → Bool) → Prop) (pick : (Fin m → Bool) → Fin m × Fin m) :
    {f : Fin m → Fin M × Bool // PreExpandCol M S pick f} ≃
      {box : Fin m → Fin (M - m + 2) × Bool // PreExpandBox S pick box} :=
  let ValidGap (g : {g : Fin m → Fin (M + 1) × Bool // IsValidColConfig (M + 1) g}) : Prop :=
    S (fun r ↦ (g.1 r).2) ∧
    (g.1 (pick fun r ↦ (g.1 r).2).2).1.1 = (g.1 (pick fun r ↦ (g.1 r).2).1).1.1 + 2 ∧
    ∀ r, (g.1 r).1.1 ≠ (g.1 (pick fun t ↦ (g.1 t).2).1).1.1 + 1
  have step1 : {f : Fin m → Fin M × Bool // PreExpandCol M S pick f} ≃
      {g : {g : Fin m → Fin (M + 1) × Bool // IsValidColConfig (M + 1) g} // ValidGap g} :=
    { toFun := fun f ↦
        ⟨⟨fun r ↦ (expandCol (f.1 (pick fun t ↦ (f.1 t).2).1).1 (f.1 r).1, (f.1 r).2), f.2.2.2⟩,
          f.2.1, by
            dsimp only
            rw [expandCol_val_le le_rfl, expandCol_val_gt (by have := f.2.2.1; omega), f.2.2.1],
          fun r ↦ by dsimp only; rw [expandCol_val_le le_rfl]; exact expandCol_ne_succ _ _⟩
      invFun := fun ⟨g, hs, h2, hno⟩ ↦
        have hk : (g.1 (pick fun t ↦ (g.1 t).2).1).1.1 < M := by
          have := (g.1 (pick fun t ↦ (g.1 t).2).2).1.2; omega
        let f' (r : Fin m) : Fin M × Bool :=
          (contractCol (g.1 (pick fun t ↦ (g.1 t).2).1).1.1 (g.1 r).1 hk, (g.1 r).2)
        have hside : (fun t ↦ (f' t).2) = (fun t ↦ (g.1 t).2) := rfl
        have hp1 : (f' (pick fun t ↦ (g.1 t).2).1).1 =
            ⟨(g.1 (pick fun t ↦ (g.1 t).2).1).1.1, hk⟩ := by
          apply Fin.ext; dsimp only [f', contractCol]
          split_ifs with h
          · rfl
          · exact absurd (le_refl _) h
        have hexp : ∀ r, expandCol (f' (pick fun t ↦ (g.1 t).2).1).1 (f' r).1 = (g.1 r).1 :=
          fun r ↦ by rw [hp1]; exact expandCol_contractCol hk (g.1 r).1 (hno r)
        ⟨f', hs, by
          have hv := congrArg Fin.val (hexp (pick fun t ↦ (g.1 t).2).2)
          have hv1 := congrArg Fin.val hp1; dsimp only at hv1
          change (f' (pick fun r ↦ (g.1 r).2).2).1.1 =
            (f' (pick fun r ↦ (g.1 r).2).1).1.1 + 1
          by_cases hle : (f' (pick fun t ↦ (g.1 t).2).2).1.1 ≤ (f' (pick fun t ↦ (g.1 t).2).1).1.1
          · rw [expandCol_val_le hle] at hv; omega
          · rw [expandCol_val_gt (lt_of_not_ge hle)] at hv; omega,
          by
            have heq : (fun r ↦ (expandCol (f' (pick fun t ↦ (f' t).2).1).1 (f' r).1, (f' r).2)) =
                g.1 := funext fun r ↦ Prod.ext (by rw [hside]; exact hexp r) rfl
            rw [heq]; exact g.2⟩
      left_inv := fun f ↦ by
        apply Subtype.ext; funext r; refine Prod.ext ?_ rfl; dsimp only
        set c₀ := (f.1 (pick fun t ↦ (f.1 t).2).1).1
        have hk : (expandCol c₀ c₀).1 < M := by
          have := f.2.2.1; have := (f.1 (pick fun t ↦ (f.1 t).2).2).1.2
          rw [expandCol_val_le le_rfl]; omega
        have hcc : contractCol (expandCol c₀ c₀).1 (expandCol c₀ (f.1 r).1) hk = (f.1 r).1 := by
          apply (expandCol_strictMono c₀).injective
          have h1 : (expandCol c₀ c₀).1 = c₀.1 := expandCol_val_le le_rfl
          have hk' : c₀.1 < M := h1 ▸ hk
          have hcongr : ∀ k₁ k₂ (hk₁ : k₁ < M) (hk₂ : k₂ < M) (e : k₁ = k₂) x,
              contractCol k₁ x hk₁ = contractCol k₂ x hk₂ := by
            rintro k₁ k₂ hk₁ hk₂ rfl x; rfl
          rw [hcongr _ _ hk hk' h1 _]
          exact expandCol_contractCol hk' (expandCol c₀ (f.1 r).1)
            (expandCol_ne_succ c₀ (f.1 r).1)
        exact hcc
      right_inv := fun ⟨g, hs, h2, hno⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; funext r; refine Prod.ext ?_ rfl; dsimp only
        have hk : (g.1 (pick fun t ↦ (g.1 t).2).1).1.1 < M := by
          have := (g.1 (pick fun t ↦ (g.1 t).2).2).1.2; omega
        have hp1 : contractCol (g.1 (pick fun t ↦ (g.1 t).2).1).1.1
            (g.1 (pick fun t ↦ (g.1 t).2).1).1 hk = ⟨(g.1 (pick fun t ↦ (g.1 t).2).1).1.1, hk⟩ := by
          apply Fin.ext; dsimp only [contractCol]
          split_ifs with h
          · rfl
          · exact absurd (le_refl _) h
        rw [hp1]; exact expandCol_contractCol hk (g.1 r).1 (hno r) }
  step1.trans ((boxEquivSucc hm).symm.subtypeEquiv fun g ↦ by
    have hgb : boxEquivSucc hm ((boxEquivSucc hm).symm g) = g :=
      (boxEquivSucc hm).apply_symm_apply g
    have hside : (fun r ↦ (g.1 r).2) = (fun r ↦ ((boxEquivSucc hm).symm g r).2) := rfl
    dsimp only [ValidGap, PreExpandBox]
    rw [hside]; refine and_congr_right fun _ ↦ ?_
    conv_lhs => rw [← hgb]
    exact boxEquivSucc_gap_two_iff hm ((boxEquivSucc hm).symm g) _ _)

private lemma preExpandBoxEquiv_boundary {m M : ℕ} (hm : m ≤ M)
    (S : (Fin m → Bool) → Prop) (pick : (Fin m → Bool) → Fin m × Fin m)
    (f : {f : Fin m → Fin M × Bool // PreExpandCol M S pick f}) (r : Fin m) :
    ((f.1 r).1.1 = 0 ↔ ((preExpandBoxEquiv hm S pick f).1 r).1.1 = 0 ∧
      ∀ r', ¬ colBefore (preExpandBoxEquiv hm S pick f).1 r' r) ∧
    ((f.1 r).1.1 = M - 1 ↔ ((preExpandBoxEquiv hm S pick f).1 r).1.1 = M - m + 1 ∧
      ∀ r', ¬ colBefore (preExpandBoxEquiv hm S pick f).1 r r') := by
  set box := (preExpandBoxEquiv hm S pick f).1
  set c₀ := (f.1 (pick fun t ↦ (f.1 t).2).1).1
  have hc₀lt : c₀.1 + 1 < M := by
    have := f.2.2.1; have := (f.1 (pick fun t ↦ (f.1 t).2).2).1.2; omega
  set g : {g : Fin m → Fin (M + 1) × Bool // IsValidColConfig (M + 1) g} :=
    ⟨fun s ↦ (expandCol c₀ (f.1 s).1, (f.1 s).2), f.2.2.2⟩
  have hgb : (boxEquivSucc hm box).1 = g.1 :=
    congrArg Subtype.val ((boxEquivSucc hm).apply_symm_apply g)
  set hL : Fintype.card (Fin m) ≤ M + 1 := by simp; omega
  set b' : Fin m → Fin (M + 1 - Fintype.card (Fin m) + 1) × Bool := fun s ↦
    ((finCongr (by simp; omega)).symm (box s).1, (box s).2)
  have hcb : ∀ u v, colBefore b' u v ↔ colBefore box u v := fun _ _ ↦ by
    simp only [colBefore_def, Fin.lt_def, Fin.ext_iff, b']; rfl
  have hval : (b' r).1.1 = (box r).1.1 := by simp [b']
  refine ⟨?_, ?_⟩
  · have h0 : (f.1 r).1.1 = 0 ↔ ((boxEquiv hL b').1 r).1.1 = 0 := by
      change (f.1 r).1.1 = 0 ↔ ((boxEquivSucc hm box).1 r).1.1 = 0; rw [hgb]; dsimp only [g]
      by_cases hle : (f.1 r).1.1 ≤ c₀.1
      · rw [expandCol_val_le hle]
      · rw [expandCol_val_gt (lt_of_not_ge hle)]; omega
    rw [h0, boxEquiv_col_eq_zero_iff]; simp only [hval, hcb]
  · have hlast : (f.1 r).1.1 = M - 1 ↔ ((boxEquiv hL b').1 r).1.1 = (M + 1) - 1 := by
      change (f.1 r).1.1 = M - 1 ↔ ((boxEquivSucc hm box).1 r).1.1 = (M + 1) - 1
      rw [hgb]; dsimp only [g]
      by_cases hle : (f.1 r).1.1 ≤ c₀.1
      · rw [expandCol_val_le hle]; omega
      · rw [expandCol_val_gt (lt_of_not_ge hle)]; omega
    rw [hlast, boxEquiv_col_eq_last_iff hL (by omega)]
    have hsub : M + 1 - Fintype.card (Fin m) = M - m + 1 := by simp; omega
    simp only [hval, hcb, hsub]

/-! #### 3a. Shifted-antipodal restriction (`x_i + x_j = 1`) -/

/-- Admissibility predicate for column configurations satisfying `x_i + x_j = 1` while avoiding all
other Shi hyperplanes. -/
def IsShiftAntipodalColConfig (M : ℕ) {m : ℕ} (i j : Fin m) (f : Fin m → Fin M × Bool) : Prop :=
  (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
  (((f i).2 = false ∧ (f j).2 = true ∧ (f j).1.1 = (f i).1.1 + 1) ∨
   ((f j).2 = false ∧ (f i).2 = true ∧ (f i).1.1 = (f j).1.1 + 1)) ∧
  (∀ a b, ({a, b} : Finset (Fin m)) ≠ {i, j} →
    (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
  (∀ a b, a < b → (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
  (∀ a b, a < b → (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1)

/-- Unfolding lemma for `IsShiftAntipodalColConfig`. -/
theorem isShiftAntipodalColConfig_def (M : ℕ) {m : ℕ} (i j : Fin m) (f : Fin m → Fin M × Bool) :
    IsShiftAntipodalColConfig M i j f ↔
      (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
      (((f i).2 = false ∧ (f j).2 = true ∧ (f j).1.1 = (f i).1.1 + 1) ∨
       ((f j).2 = false ∧ (f i).2 = true ∧ (f i).1.1 = (f j).1.1 + 1)) ∧
      (∀ a b, ({a, b} : Finset (Fin m)) ≠ {i, j} →
        (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
      (∀ a b, a < b → (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
      (∀ a b, a < b → (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1) := by rfl

/-- Box-placement image predicate for `shiftAntipodalBoxEquiv`: `i` and `j` sit on opposite sides
in consecutive blocks and are minimal in their respective boxes. -/
def IsShiftAntipodalBox {m K : ℕ} (i j : Fin m) (box : Fin m → Fin K × Bool) : Prop :=
  (box i).2 ≠ (box j).2 ∧
  let p := if (box i).2 = false then (i, j) else (j, i)
  (box p.2).1.1 = (box p.1).1.1 + 1 ∧
  (∀ r, box r = ((box p.1).1, false) → p.1 ≤ r) ∧ (∀ r, box r = ((box p.2).1, true) → p.2 ≤ r)

/-- Unfolding lemma for `IsShiftAntipodalBox`. -/
theorem isShiftAntipodalBox_def {m K : ℕ} (i j : Fin m) (box : Fin m → Fin K × Bool) :
    IsShiftAntipodalBox i j box ↔
      (box i).2 ≠ (box j).2 ∧
      let p := if (box i).2 = false then (i, j) else (j, i)
      (box p.2).1.1 = (box p.1).1.1 + 1 ∧
      (∀ r, box r = ((box p.1).1, false) → p.1 ≤ r) ∧
      (∀ r, box r = ((box p.2).1, true) → p.2 ≤ r) := by rfl

private lemma isShiftAntipodalColConfig_iff_preExpand {m M : ℕ} (i j : Fin m) (hij : i < j)
    (f : Fin m → Fin M × Bool) :
    IsShiftAntipodalColConfig M i j f ↔
      PreExpandCol M (fun s ↦ s i ≠ s j) (fun s ↦ if s i = false then (i, j) else (j, i)) f := by
  rw [isShiftAntipodalColConfig_def]; dsimp only [PreExpandCol]; rw [isValidColConfig_def]
  set p := if (f i).2 = false then (i, j) else (j, i)
  refine ⟨fun ⟨h1, hpair, h2, h3, h4⟩ ↦ ?_, fun ⟨hne, hsucc, h1', h2', h3', h4'⟩ ↦ ?_⟩
  · refine ⟨by rcases hpair with ⟨hi, hj, _⟩ | ⟨hj, hi, _⟩ <;> simp [hi, hj],
      by rcases hpair with ⟨hi, _, heq⟩ | ⟨_, hi, heq⟩ <;> simp [p, hi, heq],
      fun a b hab heq ↦ h1 a b hab ((expandCol_strictMono _).injective heq),
      fun a b ha hb heq ↦ ?_,
      fun a b hab ha hb heq ↦ h3 a b hab ha hb ((expandCol_succ_iff _ _ _).mp heq).1,
      fun a b hab ha hb heq ↦ h4 a b hab ha hb ((expandCol_succ_iff _ _ _).mp heq).1⟩
    dsimp only at ha hb; rw [expandCol_succ_iff] at heq
    refine h2 a b (fun hs ↦ ?_) ha hb heq.1
    have hab : a ≠ b := fun h ↦ by subst h; nomatch ha.symm.trans hb
    have ha' : a = i ∨ a = j := by
      simpa using (hs ▸ Finset.mem_insert_self a {b} : a ∈ ({i, j} : Finset _))
    have hb' : b = i ∨ b = j := by simpa using (hs ▸ by simp : b ∈ ({i, j} : Finset _))
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact hab rfl
    · simp only [p, ha, ↓reduceIte] at heq; exact heq.2 rfl
    · rcases hpair with ⟨hi, _, _⟩ | ⟨_, hi, _⟩
      · nomatch hb.symm.trans hi
      · simp only [p, hi, Bool.true_eq_false, ↓reduceIte] at heq; exact heq.2 rfl
    · exact hab rfl
  · have h1 : ∀ a b, a ≠ b → (f a).1 ≠ (f b).1 := fun a b hab heq ↦
      h1' a b hab (by dsimp only; rw [heq])
    refine ⟨h1, ?_, fun a b hset ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_,
      fun a b hab ha hb heq ↦ ?_⟩
    · cases hi : (f i).2 <;> cases hj : (f j).2 <;> simp_all [p]
    · by_cases hac : (f a).1.1 = (f p.1).1.1
      · have ha1 : a = p.1 := by_contra fun h ↦ h1 a p.1 h (Fin.ext hac)
        have hb2 : b = p.2 := by_contra fun h ↦ h1 b p.2 h (Fin.ext (by omega))
        apply hset; subst ha1; subst hb2; dsimp only [p]; split_ifs
        · rfl
        · exact Finset.pair_comm j i
      · exact h2' a b ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, hac⟩)
    · refine h3' a b hab ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, fun hbc ↦ ?_⟩)
      have hb1 : b = p.1 := by_contra fun h ↦ h1 b p.1 h (Fin.ext hbc)
      have hp1f : (f p.1).2 = false := by
        dsimp only [p]; cases hi : (f i).2 <;> cases hj : (f j).2 <;> simp_all
      subst hb1; nomatch hb.symm.trans hp1f
    · refine h4' a b hab ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, fun hac ↦ ?_⟩)
      have hb2 : b = p.2 := by_contra fun h ↦ h1 b p.2 h (Fin.ext (by omega))
      have hp2t : (f p.2).2 = true := by
        dsimp only [p]; cases hi : (f i).2 <;> cases hj : (f j).2 <;> simp_all
      subst hb2; nomatch hb.symm.trans hp2t

private lemma preExpandBox_iff_isShiftAntipodalBox {m K : ℕ} (i j : Fin m)
    (box : Fin m → Fin K × Bool) :
    PreExpandBox (fun s ↦ s i ≠ s j) (fun s ↦ if s i = false then (i, j) else (j, i)) box ↔
      IsShiftAntipodalBox i j box := by
  dsimp only [PreExpandBox, IsShiftAntipodalBox]
  refine and_congr_right fun hne ↦ and_congr_right fun hblk ↦ ?_
  set p := if (box i).2 = false then (i, j) else (j, i)
  have hp1 : (box p.1).2 = false := by
    dsimp only [p]; cases hi : (box i).2 <;> cases hj : (box j).2 <;> simp_all
  have hp2 : (box p.2).2 = true := by
    dsimp only [p]; cases hi : (box i).2 <;> cases hj : (box j).2 <;> simp_all
  rw [succ_block_no_between_iff hblk, same_block_not_after_iff, same_block_not_before_iff]
  simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]

/-- Bijection between shifted-antipodal column configurations (`x_i + x_j = 1`) in `M` columns and
box placements satisfying `IsShiftAntipodalBox i j` in `M - m + 2` blocks. -/
noncomputable def shiftAntipodalBoxEquiv {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M) :
    {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f} ≃
      {box : Fin m → Fin (M - m + 2) × Bool // IsShiftAntipodalBox i j box} :=
  ((Equiv.refl _).subtypeEquiv (isShiftAntipodalColConfig_iff_preExpand i j hij)).trans
    ((preExpandBoxEquiv hm (fun s ↦ s i ≠ s j)
      (fun s ↦ if s i = false then (i, j) else (j, i))).trans
      ((Equiv.refl _).subtypeEquiv (preExpandBox_iff_isShiftAntipodalBox i j)))

/-- Side preservation under `shiftAntipodalBoxEquiv`. -/
@[simp] theorem shiftAntipodalBoxEquiv_side {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f}) (r : Fin m) :
    ((shiftAntipodalBoxEquiv i j hij hm f).1 r).2 = (f.1 r).2 := by rfl

/-- Column-`0` boundary transport under `shiftAntipodalBoxEquiv`. -/
theorem shiftAntipodalBoxEquiv_col_eq_zero_iff {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f}) (r : Fin m) :
    (f.1 r).1.1 = 0 ↔ ((shiftAntipodalBoxEquiv i j hij hm f).1 r).1.1 = 0 ∧
      ∀ r', ¬ colBefore (shiftAntipodalBoxEquiv i j hij hm f).1 r' r :=
  (preExpandBoxEquiv_boundary hm _ _
    ⟨f.1, (isShiftAntipodalColConfig_iff_preExpand i j hij f.1).mp f.2⟩ r).1

/-- Rightmost-column (`M - 1`) boundary transport under `shiftAntipodalBoxEquiv`. -/
theorem shiftAntipodalBoxEquiv_col_eq_last_iff {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f}) (r : Fin m) :
    (f.1 r).1.1 = M - 1 ↔ ((shiftAntipodalBoxEquiv i j hij hm f).1 r).1.1 = M - m + 1 ∧
      ∀ r', ¬ colBefore (shiftAntipodalBoxEquiv i j hij hm f).1 r r' :=
  (preExpandBoxEquiv_boundary hm _ _
    ⟨f.1, (isShiftAntipodalColConfig_iff_preExpand i j hij f.1).mp f.2⟩ r).2

/-! #### 3b. Adjacent-difference restriction (`x_i - x_j = 1`) -/

/-- Admissibility predicate for column configurations satisfying `x_i - x_j = 1` (`i < j`) while
avoiding all other Shi hyperplanes. -/
def IsAdjDiffColConfig (M : ℕ) {m : ℕ} (i j : Fin m) (f : Fin m → Fin M × Bool) : Prop :=
  (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
  (((f i).2 = true ∧ (f j).2 = true ∧ (f i).1.1 = (f j).1.1 + 1) ∨
   ((f i).2 = false ∧ (f j).2 = false ∧ (f j).1.1 = (f i).1.1 + 1)) ∧
  (∀ a b, (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
  (∀ a b, a < b → (a, b) ≠ (i, j) →
    (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
  (∀ a b, a < b → (a, b) ≠ (i, j) →
    (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1)

/-- Unfolding lemma for `IsAdjDiffColConfig`. -/
theorem isAdjDiffColConfig_def (M : ℕ) {m : ℕ} (i j : Fin m) (f : Fin m → Fin M × Bool) :
    IsAdjDiffColConfig M i j f ↔
      (∀ a b, a ≠ b → (f a).1 ≠ (f b).1) ∧
      (((f i).2 = true ∧ (f j).2 = true ∧ (f i).1.1 = (f j).1.1 + 1) ∨
       ((f i).2 = false ∧ (f j).2 = false ∧ (f j).1.1 = (f i).1.1 + 1)) ∧
      (∀ a b, (f a).2 = false → (f b).2 = true → (f b).1.1 ≠ (f a).1.1 + 1) ∧
      (∀ a b, a < b → (a, b) ≠ (i, j) →
        (f a).2 = true → (f b).2 = true → (f a).1.1 ≠ (f b).1.1 + 1) ∧
      (∀ a b, a < b → (a, b) ≠ (i, j) →
        (f a).2 = false → (f b).2 = false → (f b).1.1 ≠ (f a).1.1 + 1) := by rfl

/-- Box-placement image predicate for `adjDiffBoxEquiv`: `i` and `j` sit on the same side in
adjacent blocks with no intermediate labels in `colBefore`. -/
def IsAdjDiffBox {m K : ℕ} (i j : Fin m) (box : Fin m → Fin K × Bool) : Prop :=
  (box i).2 = (box j).2 ∧
  if (box j).2 = true then
    (box i).1.1 = (box j).1.1 + 1 ∧ (∀ r, box r ≠ ((box j).1, false)) ∧
    (∀ r, box r = ((box j).1, true) → r ≤ j) ∧ (∀ r, box r = ((box i).1, true) → i ≤ r)
  else
    (box j).1.1 = (box i).1.1 + 1 ∧ (∀ r, box r ≠ ((box j).1, true)) ∧
    (∀ r, box r = ((box i).1, false) → i ≤ r) ∧ (∀ r, box r = ((box j).1, false) → r ≤ j)

/-- Unfolding lemma for `IsAdjDiffBox`. -/
theorem isAdjDiffBox_def {m K : ℕ} (i j : Fin m) (box : Fin m → Fin K × Bool) :
    IsAdjDiffBox i j box ↔
      (box i).2 = (box j).2 ∧
      if (box j).2 = true then
        (box i).1.1 = (box j).1.1 + 1 ∧ (∀ r, box r ≠ ((box j).1, false)) ∧
        (∀ r, box r = ((box j).1, true) → r ≤ j) ∧ (∀ r, box r = ((box i).1, true) → i ≤ r)
      else
        (box j).1.1 = (box i).1.1 + 1 ∧ (∀ r, box r ≠ ((box j).1, true)) ∧
        (∀ r, box r = ((box i).1, false) → i ≤ r) ∧
        (∀ r, box r = ((box j).1, false) → r ≤ j) := by rfl

private lemma isAdjDiffColConfig_iff_preExpand {m M : ℕ} (i j : Fin m) (hij : i < j)
    (f : Fin m → Fin M × Bool) :
    IsAdjDiffColConfig M i j f ↔
      PreExpandCol M (fun s ↦ s i = s j) (fun s ↦ if s j = true then (j, i) else (i, j)) f := by
  rw [isAdjDiffColConfig_def]; dsimp only [PreExpandCol]; rw [isValidColConfig_def]
  set p := if (f j).2 = true then (j, i) else (i, j)
  refine ⟨fun ⟨h1, hpair, h2, h3, h4⟩ ↦ ?_, fun ⟨heq_s, hsucc, h1', h2', h3', h4'⟩ ↦ ?_⟩
  · refine ⟨by rcases hpair with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ <;> simp [hi, hj],
      by rcases hpair with ⟨_, hj, heq⟩ | ⟨_, hj, heq⟩ <;> simp [p, hj, heq],
      fun a b hab heq ↦ h1 a b hab ((expandCol_strictMono _).injective heq),
      fun a b ha hb heq ↦ h2 a b ha hb ((expandCol_succ_iff _ _ _).mp heq).1,
      fun a b hab ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_⟩
    · dsimp only at ha hb; rw [expandCol_succ_iff] at heq
      refine h3 a b hab (fun h ↦ ?_) ha hb heq.1
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp only [p, hb, ↓reduceIte] at heq; exact heq.2 rfl
    · dsimp only at ha hb; rw [expandCol_succ_iff] at heq
      refine h4 a b hab (fun h ↦ ?_) ha hb heq.1
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [p, hb, Bool.false_eq_true, ↓reduceIte] at heq; exact heq.2 rfl
  · have h1 : ∀ a b, a ≠ b → (f a).1 ≠ (f b).1 := fun a b hab heq ↦
      h1' a b hab (by dsimp only; rw [heq])
    refine ⟨h1, ?_, fun a b ha hb heq ↦ ?_, fun a b hab hne ha hb heq ↦ ?_,
      fun a b hab hne ha hb heq ↦ ?_⟩
    · cases hj : (f j).2 <;> simp_all [p]
    · refine h2' a b ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, fun hac ↦ ?_⟩)
      have ha1 : a = p.1 := by_contra fun h ↦ h1 a p.1 h (Fin.ext hac)
      have hb2 : b = p.2 := by_contra fun h ↦ h1 b p.2 h (Fin.ext (by omega))
      have hsame : (f p.1).2 = (f p.2).2 := by
        dsimp only [p]; split_ifs <;> simp [heq_s]
      subst ha1; subst hb2; nomatch ha.symm.trans (hsame.trans hb)
    · refine h3' a b hab ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, fun hbc ↦ ?_⟩)
      have hb1 : b = p.1 := by_contra fun h ↦ h1 b p.1 h (Fin.ext hbc)
      have ha2 : a = p.2 := by_contra fun h ↦ h1 a p.2 h (Fin.ext (by omega))
      cases hj : (f j).2
      · subst hb1; subst ha2; simp only [p, hj, Bool.false_eq_true, ↓reduceIte] at hab
        exact lt_asymm hij hab
      · exact hne (Prod.ext (by simpa [p, hj] using ha2) (by simpa [p, hj] using hb1))
    · refine h4' a b hab ha hb ((expandCol_succ_iff _ _ _).mpr ⟨heq, fun hac ↦ ?_⟩)
      have ha1 : a = p.1 := by_contra fun h ↦ h1 a p.1 h (Fin.ext hac)
      have hb2 : b = p.2 := by_contra fun h ↦ h1 b p.2 h (Fin.ext (by omega))
      cases hj : (f j).2
      · exact hne (Prod.ext (by simpa [p, hj] using ha1) (by simpa [p, hj] using hb2))
      · subst ha1; subst hb2; simp only [p, hj, ↓reduceIte] at hab; exact lt_asymm hij hab

private lemma preExpandBox_iff_isAdjDiffBox {m K : ℕ} (i j : Fin m)
    (box : Fin m → Fin K × Bool) :
    PreExpandBox (fun s ↦ s i = s j) (fun s ↦ if s j = true then (j, i) else (i, j)) box ↔
      IsAdjDiffBox i j box := by
  dsimp only [PreExpandBox, IsAdjDiffBox]
  refine and_congr_right fun hside ↦ ?_
  by_cases hj : (box j).2 = true
  · have hi : (box i).2 = true := hside.trans hj
    simp only [hj, ↓reduceIte]
    refine and_congr_right fun hblk ↦ ?_
    rw [succ_block_no_between_iff hblk, same_block_not_after_iff, same_block_not_before_iff]
    simp only [hj, hi, ↓reduceIte]; tauto
  · have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
    have hif : (box i).2 = false := hside.trans hjf
    simp only [hjf, Bool.false_eq_true, ↓reduceIte]
    refine and_congr_right fun hblk ↦ ?_
    rw [succ_block_no_between_iff hblk, same_block_not_after_iff, same_block_not_before_iff]
    simp only [hjf, hif, Bool.false_eq_true, ↓reduceIte]; tauto

/-- Bijection between adjacent-difference column configurations (`x_i - x_j = 1`, `i < j`) in `M`
columns and box placements satisfying `IsAdjDiffBox i j` in `M - m + 2` blocks. -/
noncomputable def adjDiffBoxEquiv {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M) :
    {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f} ≃
      {box : Fin m → Fin (M - m + 2) × Bool // IsAdjDiffBox i j box} :=
  ((Equiv.refl _).subtypeEquiv (isAdjDiffColConfig_iff_preExpand i j hij)).trans
    ((preExpandBoxEquiv hm (fun s ↦ s i = s j)
      (fun s ↦ if s j = true then (j, i) else (i, j))).trans
      ((Equiv.refl _).subtypeEquiv (preExpandBox_iff_isAdjDiffBox i j)))

/-- Side preservation under `adjDiffBoxEquiv`. -/
@[simp] theorem adjDiffBoxEquiv_side {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f}) (r : Fin m) :
    ((adjDiffBoxEquiv i j hij hm f).1 r).2 = (f.1 r).2 := by rfl

/-- Column-`0` boundary transport under `adjDiffBoxEquiv`. -/
theorem adjDiffBoxEquiv_col_eq_zero_iff {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f}) (r : Fin m) :
    (f.1 r).1.1 = 0 ↔ ((adjDiffBoxEquiv i j hij hm f).1 r).1.1 = 0 ∧
      ∀ r', ¬ colBefore (adjDiffBoxEquiv i j hij hm f).1 r' r :=
  (preExpandBoxEquiv_boundary hm _ _
    ⟨f.1, (isAdjDiffColConfig_iff_preExpand i j hij f.1).mp f.2⟩ r).1

/-- Rightmost-column (`M - 1`) boundary transport under `adjDiffBoxEquiv`. -/
theorem adjDiffBoxEquiv_col_eq_last_iff {m M : ℕ} (i j : Fin m) (hij : i < j) (hm : m ≤ M)
    (f : {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f}) (r : Fin m) :
    (f.1 r).1.1 = M - 1 ↔ ((adjDiffBoxEquiv i j hij hm f).1 r).1.1 = M - m + 1 ∧
      ∀ r', ¬ colBefore (adjDiffBoxEquiv i j hij hm f).1 r r' :=
  (preExpandBoxEquiv_boundary hm _ _
    ⟨f.1, (isAdjDiffColConfig_iff_preExpand i j hij f.1).mp f.2⟩ r).2

end Papers.arxiv_2509_02043
