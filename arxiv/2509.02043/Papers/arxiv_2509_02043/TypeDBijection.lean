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

public import Papers.arxiv_2509_02043.ShiArrangement

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Bijections Between Type D and Type B Mod-`q` Shi Complements and Restrictions

Formalizes the coordinate maps `φ` and `ψ` and the resulting bijections between mod-`q` complements
and hyperplane restrictions of `shiTypeD m` and mod-`(q + 2)` complements and hyperplane
restrictions of `shiTypeB m` (and `shiTypeB m ∪ {{x_j = -1}}`), together with the two-step
deletion-restriction reductions and codimension-`2` flat-restriction coordinate characterizations
from Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi Ono, *Characteristic
quasi-polynomials of deletions of Shi arrangements of type C and type D* (`arXiv:2509.02043`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.shiPhiCoord`, `shiPsiCoord`, `shiPhi`, `shiPsi`,
  `shiPhi_eq_piecewise`, `shiPsi_eq_piecewise`, `shiTypeDComplementEquiv`,
  `charQuasiPoly_shiTypeD_eq_shiTypeB_add_two`.
- `Papers.arxiv_2509_02043.shiTypeDRestSumZeroEquiv`, `shiTypeDRestDiffOneEquiv`,
  `shiTypeDRestDiffZeroEquiv`, `shiTypeDRestSumOneEquiv`,
  `resCharQuasiPoly_shiTypeD_diffHyp_zero_add_flatRes`,
  `resCharQuasiPoly_shiTypeD_sumHyp_one_add_flatRes`,
  `mem_modRestrictionSet_shiDiffZeroNegOneFlat_iff`,
  `mem_modRestrictionSet_shiSumOneNegOneFlat_iff`.

## Source correspondence

- `main.tex` lines 1048–1347 and lines 1470–1517.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Coordinate and vector maps `φ` and `ψ` -/

/-- Forward coordinate map `ZMod q → ZMod (q + 2)` sending `0` to `q + 1` (i.e. `-1`) and every
nonzero residue with canonical representative `z.val ∈ {1, …, q - 1}` to `z.val + 1`. -/
def shiPhiCoord (q : ℕ) (z : ZMod q) : ZMod (q + 2) :=
  if z = 0 then ((q + 1 : ℕ) : ZMod (q + 2)) else ((z.val + 1 : ℕ) : ZMod (q + 2))

/-- Inverse coordinate map `ZMod (q + 2) → ZMod q` sending the residue with canonical
representative `q + 1` to `0` and any other residue `w` to `w.val - 1` modulo `q`. -/
def shiPsiCoord (q : ℕ) (w : ZMod (q + 2)) : ZMod q :=
  if w.val = q + 1 then 0 else ((w.val - 1 : ℕ) : ZMod q)

/-- Coordinate-wise forward map `φ : (ZMod q)^m → (ZMod (q + 2))^m`. -/
def shiPhi {m q : ℕ} (x : Fin m → ZMod q) : Fin m → ZMod (q + 2) := fun r ↦ shiPhiCoord q (x r)

/-- Coordinate-wise inverse map `ψ : (ZMod (q + 2))^m → (ZMod q)^m`. -/
def shiPsi {m q : ℕ} (y : Fin m → ZMod (q + 2)) : Fin m → ZMod q := fun r ↦ shiPsiCoord q (y r)

/-- Unfolding lemma for `shiPhiCoord`. -/
theorem shiPhiCoord_def (q : ℕ) (z : ZMod q) : shiPhiCoord q z =
    if z = 0 then ((q + 1 : ℕ) : ZMod (q + 2)) else ((z.val + 1 : ℕ) : ZMod (q + 2)) := by rfl

/-- Unfolding lemma for `shiPsiCoord`. -/
theorem shiPsiCoord_def (q : ℕ) (w : ZMod (q + 2)) :
    shiPsiCoord q w = if w.val = q + 1 then 0 else ((w.val - 1 : ℕ) : ZMod q) := by rfl

/-- Unfolding lemma for `shiPhi`. -/
theorem shiPhi_def {m q : ℕ} (x : Fin m → ZMod q) : shiPhi x = fun r ↦ shiPhiCoord q (x r) := by rfl

/-- Unfolding lemma for `shiPsi`. -/
theorem shiPsi_def {m q : ℕ} (y : Fin m → ZMod (q + 2)) :
    shiPsi y = fun r ↦ shiPsiCoord q (y r) := by rfl

/-- Coordinate evaluation of `shiPhi`. -/
@[simp] theorem shiPhi_apply {m q : ℕ} (x : Fin m → ZMod q) (r : Fin m) :
    shiPhi x r = shiPhiCoord q (x r) := by rfl

/-- Coordinate evaluation of `shiPsi`. -/
@[simp] theorem shiPsi_apply {m q : ℕ} (y : Fin m → ZMod (q + 2)) (r : Fin m) :
    shiPsi y r = shiPsiCoord q (y r) := by rfl

private lemma natCast_pred_last_zmod (q : ℕ) : ((q + 1 : ℕ) : ZMod (q + 2)) = -1 := by
  have h : (((q + 1 : ℕ) : ZMod (q + 2)) + 1) = ((q + 2 : ℕ) : ZMod (q + 2)) := by push_cast; ring
  rw [ZMod.natCast_self] at h; exact eq_neg_of_add_eq_zero_left h
private lemma val_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  rw [← Nat.cast_one]; exact ZMod.val_natCast_of_lt hn

private lemma val_shiPhiCoord {q : ℕ} (hq : 0 < q) (z : ZMod q) :
    (shiPhiCoord q z).val = if z.val = 0 then q + 1 else z.val + 1 := by
  have : NeZero q := ⟨hq.ne'⟩; have hlt : z.val < q := ZMod.val_lt z; rw [shiPhiCoord_def]
  by_cases hz : z = 0
  · simp only [hz, ZMod.val_zero, ↓reduceIte]; exact ZMod.val_natCast_of_lt (by omega)
  · simp only [hz, (ZMod.val_ne_zero z).mpr hz, ↓reduceIte]; exact ZMod.val_natCast_of_lt (by omega)

private lemma val_ge_two_of_ne_zero_ne_one {q : ℕ} {w : ZMod (q + 2)}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) : 2 ≤ w.val := by
  have h1 : 1 ≤ w.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero w).mpr hw0)
  by_contra hlt
  exact hw1 (by simpa using congrArg (Nat.cast : ℕ → ZMod (q + 2)) (by omega : w.val = 1))

/-- For `q > 0`, `shiPhiCoord q z` never takes the value `0` in `ZMod (q + 2)`. -/
theorem shiPhiCoord_ne_zero {q : ℕ} (hq : 0 < q) (z : ZMod q) : shiPhiCoord q z ≠ 0 := by
  intro h; have hv : (shiPhiCoord q z).val = 0 := by rw [h, ZMod.val_zero]
  rw [val_shiPhiCoord hq] at hv; split_ifs at hv

/-- For `q > 0`, `shiPhiCoord q z` never takes the value `1` in `ZMod (q + 2)`. -/
theorem shiPhiCoord_ne_one {q : ℕ} (hq : 0 < q) (z : ZMod q) : shiPhiCoord q z ≠ 1 := by
  rw [ne_eq, ← (ZMod.val_injective (q + 2)).eq_iff, val_shiPhiCoord hq,
    val_one_of_two_le (by omega)]; split_ifs <;> omega

/-- Left inverse law `shiPsiCoord q (shiPhiCoord q z) = z` for `q > 0`. -/
@[simp] theorem shiPsiCoord_shiPhiCoord {q : ℕ} (hq : 0 < q) (z : ZMod q) :
    shiPsiCoord q (shiPhiCoord q z) = z := by
  have : NeZero q := ⟨hq.ne'⟩; have hlt : z.val < q := ZMod.val_lt z
  rw [shiPsiCoord_def, val_shiPhiCoord hq]
  by_cases hz0 : z.val = 0
  · simp [(ZMod.val_eq_zero z).mp hz0]
  · simp [hz0, hlt.ne]

/-- Right inverse law `shiPhiCoord q (shiPsiCoord q w) = w` for `q > 0` and
`w ∈ ZMod (q + 2) \ {0, 1}`. -/
theorem shiPhiCoord_shiPsiCoord {q : ℕ} (hq : 0 < q) {w : ZMod (q + 2)}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) : shiPhiCoord q (shiPsiCoord q w) = w := by
  have : NeZero q := ⟨hq.ne'⟩; have hwge := val_ge_two_of_ne_zero_ne_one hw0 hw1
  have hwlt : w.val < q + 2 := ZMod.val_lt w
  rw [← (ZMod.val_injective (q + 2)).eq_iff, val_shiPhiCoord hq, shiPsiCoord_def]
  by_cases hlast : w.val = q + 1
  · simp [hlast]
  · simp only [hlast, ↓reduceIte, ZMod.val_natCast_of_lt (by omega : w.val - 1 < q)]
    split_ifs <;> omega

/-- Characterization of the preimage of `-1 ∈ ZMod (q + 2)` under `shiPhiCoord q` (`q > 0`). -/
theorem shiPhiCoord_eq_neg_one_iff {q : ℕ} (hq : 0 < q) (z : ZMod q) :
    shiPhiCoord q z = (-1 : ZMod (q + 2)) ↔ z = 0 := by
  have : NeZero q := ⟨hq.ne'⟩; have hlt : z.val < q := ZMod.val_lt z
  rw [← natCast_pred_last_zmod q, ← (ZMod.val_injective (q + 2)).eq_iff, val_shiPhiCoord hq,
    ZMod.val_natCast_of_lt (by omega), ← ZMod.val_eq_zero]
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- Vector left-inverse law `shiPsi (shiPhi x) = x` for `q > 0`. -/
@[simp] theorem shiPsi_shiPhi {m q : ℕ} (hq : 0 < q) (x : Fin m → ZMod q) :
    shiPsi (shiPhi x) = x :=
  funext fun r ↦ shiPsiCoord_shiPhiCoord hq (x r)

/-- Vector right-inverse law `shiPhi (shiPsi y) = y` when every coordinate of `y` avoids `0` and
`1`. -/
theorem shiPhi_shiPsi {m q : ℕ} (hq : 0 < q) {y : Fin m → ZMod (q + 2)}
    (hy : ∀ r : Fin m, y r ≠ 0 ∧ y r ≠ 1) : shiPhi (shiPsi y) = y :=
  funext fun r ↦ shiPhiCoord_shiPsiCoord hq (hy r).1 (hy r).2

/-- Piecewise vector formula for `shiPhi x` when `x` has at most one zero coordinate: if `x u = 0`
then `shiPhi x = x + 1 + q e_u` in `(ZMod (q + 2))^m`, and if `x` has no zero coordinate then
`shiPhi x = x + 1`. -/
theorem shiPhi_eq_piecewise {m q : ℕ} (x : Fin m → ZMod q)
    (huniq : ∀ u v : Fin m, x u = 0 → x v = 0 → u = v) :
    (∀ u : Fin m, x u = 0 →
      shiPhi x = fun r ↦ (((x r).val : ZMod (q + 2)) + 1 +
        if r = u then (q : ZMod (q + 2)) else 0)) ∧
    ((∀ u : Fin m, x u ≠ 0) →
      shiPhi x = fun r ↦ (((x r).val : ZMod (q + 2)) + 1)) := by
  refine ⟨fun u hxu ↦ funext fun r ↦ ?_, fun hnz ↦ funext fun r ↦ ?_⟩
  · by_cases hru : r = u
    · subst hru; rw [shiPhi_apply, shiPhiCoord_def, hxu, ZMod.val_zero]
      simp only [↓reduceIte]; push_cast; ring
    · have hxr : x r ≠ 0 := fun h0 ↦ hru (huniq r u h0 hxu)
      rw [shiPhi_apply, shiPhiCoord_def]; simp only [hxr, hru, ↓reduceIte]; push_cast; ring
  · rw [shiPhi_apply, shiPhiCoord_def]; simp only [hnz r, ↓reduceIte]; push_cast; ring

/-- Piecewise vector and canonical-representative formula for `shiPsi y` when `q > 0`, every
coordinate of `y` avoids `0` and `1`, and `y` has at most one coordinate equal to `q + 1`: if
`y u = q + 1` then `(shiPsi y r).val = (y r).val - 1 - q δ_{r, u}` in `ℤ` (and hence
`shiPsi y = y - 1 - q e_u` in `(ZMod q)^m`), and otherwise `(shiPsi y r).val = (y r).val - 1`
(so `shiPsi y = y - 1`). -/
theorem shiPsi_eq_piecewise {m q : ℕ} (hq : 0 < q) (y : Fin m → ZMod (q + 2))
    (hy : ∀ r : Fin m, y r ≠ 0 ∧ y r ≠ 1)
    (huniq : ∀ u v : Fin m, y u = ((q + 1 : ℕ) : ZMod (q + 2)) →
      y v = ((q + 1 : ℕ) : ZMod (q + 2)) → u = v) :
    (∀ u : Fin m, y u = ((q + 1 : ℕ) : ZMod (q + 2)) →
      (∀ r : Fin m, ((shiPsi y r).val : ℤ) =
        ((y r).val : ℤ) - 1 - if r = u then (q : ℤ) else 0) ∧
      shiPsi y = fun r ↦ (((y r).val : ZMod q) - 1 - if r = u then (q : ZMod q) else 0)) ∧
    ((∀ u : Fin m, y u ≠ ((q + 1 : ℕ) : ZMod (q + 2))) →
      (∀ r : Fin m, ((shiPsi y r).val : ℤ) = ((y r).val : ℤ) - 1) ∧
      shiPsi y = fun r ↦ (((y r).val : ZMod q) - 1)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlast_iff : ∀ r : Fin m, (y r).val = q + 1 ↔ y r = ((q + 1 : ℕ) : ZMod (q + 2)) :=
    fun r ↦ by rw [← (ZMod.val_injective (q + 2)).eq_iff, ZMod.val_natCast_of_lt (by omega)]
  have hv_ne : ∀ r : Fin m, y r ≠ ((q + 1 : ℕ) : ZMod (q + 2)) →
      ((shiPsi y r).val : ℤ) = ((y r).val : ℤ) - 1 := fun r hyr ↦ by
    have hge := val_ge_two_of_ne_zero_ne_one (hy r).1 (hy r).2; have hlt := ZMod.val_lt (y r)
    have hvr : (y r).val ≠ q + 1 := fun h ↦ hyr ((hlast_iff r).mp h)
    rw [shiPsi_apply, shiPsiCoord_def]
    simp only [hvr, ↓reduceIte, ZMod.val_natCast_of_lt (by omega : (y r).val - 1 < q)]; omega
  have hmod : ∀ (r : Fin m) (z : ℤ), ((shiPsi y r).val : ℤ) = z → shiPsi y r = (z : ZMod q) := by
    intro r z hz; have hc := congrArg (Int.cast : ℤ → ZMod q) hz
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hc
  refine ⟨fun u hyu ↦ ?_, fun hne ↦ ⟨fun r ↦ hv_ne r (hne r),
    funext fun r ↦ by rw [hmod r _ (hv_ne r (hne r))]; push_cast; ring⟩⟩
  have hv : ∀ r : Fin m,
      ((shiPsi y r).val : ℤ) = ((y r).val : ℤ) - 1 - if r = u then (q : ℤ) else 0 := fun r ↦ by
    by_cases hru : r = u
    · subst hru; rw [shiPsi_apply, shiPsiCoord_def]
      simp only [(hlast_iff r).mpr hyu, ↓reduceIte, ZMod.val_zero]; omega
    · simp only [hru, ↓reduceIte, sub_zero]; exact hv_ne r fun h ↦ hru (huniq r u h hyu)
  exact ⟨hv, funext fun r ↦ by rw [hmod r _ (hv r)]; split_ifs <;> push_cast <;> ring⟩

/-! ### 2. Two-coordinate algebraic preservation lemmas -/

/-- For `q > 0`, `shiPhiCoord q` preserves coordinate equality (`a' - b' = 0 ↔ a - b = 0`). -/
theorem shiPhiCoord_sub_eq_zero_iff {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    shiPhiCoord q a - shiPhiCoord q b = 0 ↔ a - b = 0 := by
  rw [sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by simpa [shiPsiCoord_shiPhiCoord hq] using congrArg (shiPsiCoord q) h, (· ▸ rfl)⟩

private lemma val_add_eq_ite {n : ℕ} [NeZero n] (u v : ZMod n) :
    (u + v).val = if u.val + v.val < n then u.val + v.val else u.val + v.val - n := by
  have hu := ZMod.val_lt u; have hv := ZMod.val_lt v; rw [ZMod.val_add]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show u.val + v.val = n + (u.val + v.val - n) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- For `q > 0`, `shiPhiCoord q a + shiPhiCoord q b = 0` holds iff `a + b = 0` and at least one of
`a, b` is nonzero. -/
theorem shiPhiCoord_add_eq_zero_iff {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    shiPhiCoord q a + shiPhiCoord q b = 0 ↔ a + b = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
  have : NeZero q := ⟨hq.ne'⟩; have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
  simp only [ne_eq, ← ZMod.val_eq_zero, val_add_eq_ite, val_shiPhiCoord hq]
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- For `q > 0`, `shiPhiCoord q a - shiPhiCoord q b = 1` holds iff `a - b = 1` and `b ≠ 0`. -/
theorem shiPhiCoord_sub_eq_one_iff {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    shiPhiCoord q a - shiPhiCoord q b = 1 ↔ a - b = 1 ∧ b ≠ 0 := by
  by_cases hq1 : q = 1
  · subst hq1; cases Subsingleton.elim a 0; cases Subsingleton.elim b 0
    exact iff_of_false (by decide) (by simp)
  · have hq2 : 2 ≤ q := by omega
    have : NeZero q := ⟨hq.ne'⟩; have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, ← (ZMod.val_injective (q + 2)).eq_iff,
      ← (ZMod.val_injective q).eq_iff, ne_eq, ← ZMod.val_eq_zero, val_add_eq_ite, val_add_eq_ite,
      val_shiPhiCoord hq, val_shiPhiCoord hq, val_one_of_two_le (by omega), val_one_of_two_le hq2]
    constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- For `q > 0`, `shiPhiCoord q` preserves the sum-equals-one condition
(`shiPhiCoord q a + shiPhiCoord q b = 1 ↔ a + b = 1`). -/
theorem shiPhiCoord_add_eq_one_iff {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    shiPhiCoord q a + shiPhiCoord q b = 1 ↔ a + b = 1 := by
  by_cases hq1 : q = 1
  · subst hq1; cases Subsingleton.elim a 0; cases Subsingleton.elim b 0
    exact iff_of_true (by decide) (Subsingleton.elim _ _)
  · have hq2 : 2 ≤ q := by omega
    have : NeZero q := ⟨hq.ne'⟩; have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    rw [← (ZMod.val_injective (q + 2)).eq_iff, ← (ZMod.val_injective q).eq_iff, val_add_eq_ite,
      val_add_eq_ite, val_shiPhiCoord hq, val_shiPhiCoord hq, val_one_of_two_le (by omega),
      val_one_of_two_le hq2]
    constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

private lemma shiPhi_mem_modComplementSet_shiTypeB_iff {m q : ℕ} (hq : 0 < q)
    (x : Fin m → ZMod q) :
    shiPhi x ∈ modComplementSet (shiTypeB m) (q + 2) ↔ x ∈ modComplementSet (shiTypeD m) q := by
  rw [mem_modComplementSet_shiTypeB_iff, mem_modComplementSet_shiTypeD_iff,
    mem_modComplementSet_shiTypeD_iff]
  refine ⟨fun ⟨_, hx⟩ s t hst ↦ ?_, fun hx ↦ ⟨fun r ↦ ⟨shiPhiCoord_ne_zero hq _,
    shiPhiCoord_ne_one hq _⟩, fun s t hst ↦ ?_⟩⟩
  · obtain ⟨hd0, hd1, hs0, hs1⟩ := hx s t hst
    simp only [shiPhi_apply, ne_eq, shiPhiCoord_sub_eq_zero_iff hq, shiPhiCoord_sub_eq_one_iff hq,
      shiPhiCoord_add_eq_zero_iff hq, shiPhiCoord_add_eq_one_iff hq] at hd0 hd1 hs0 hs1
    have hnz : x s ≠ 0 ∨ x t ≠ 0 := by by_contra h0; push Not at h0; exact hd0 (by simp [h0])
    refine ⟨hd0, fun h ↦ hd1 ⟨h, fun h0 ↦ hs1 ?_⟩, fun h ↦ hs0 ⟨h, hnz⟩, hs1⟩
    rw [h0, sub_zero] at h; rw [h, h0, add_zero]
  · obtain ⟨hd0, hd1, hs0, hs1⟩ := hx s t hst
    simp only [shiPhi_apply, ne_eq, shiPhiCoord_sub_eq_zero_iff hq, shiPhiCoord_sub_eq_one_iff hq,
      shiPhiCoord_add_eq_zero_iff hq, shiPhiCoord_add_eq_one_iff hq]
    exact ⟨hd0, fun h ↦ hd1 h.1, fun h ↦ hs0 h.1, hs1⟩

/-! ### 3. Complement and hyperplane-restriction bijections -/

/-- Explicit bijection `M((D_m)_q) ≃ M((B_m)_{q+2})` for `q > 0`, given by `shiPhi` in the forward
direction and `shiPsi` in the inverse direction. -/
def shiTypeDComplementEquiv (m : ℕ) {q : ℕ} (hq : 0 < q) :
    modComplementSet (shiTypeD m) q ≃ modComplementSet (shiTypeB m) (q + 2) where
  toFun x := ⟨shiPhi x.1, (shiPhi_mem_modComplementSet_shiTypeB_iff hq x.1).mpr x.2⟩
  invFun y := ⟨shiPsi y.1, (shiPhi_mem_modComplementSet_shiTypeB_iff hq (shiPsi y.1)).mp <| by
    rw [shiPhi_shiPsi hq (mem_modComplementSet_shiTypeB_iff.mp y.2).1]; exact y.2⟩
  left_inv x := Subtype.ext (shiPsi_shiPhi hq x.1)
  right_inv y := Subtype.ext (shiPhi_shiPsi hq (mem_modComplementSet_shiTypeB_iff.mp y.2).1)

/-- Underlying vector of `shiTypeDComplementEquiv m hq x`. -/
@[simp] theorem shiTypeDComplementEquiv_apply_coe {m q : ℕ} (hq : 0 < q) (x) :
    (shiTypeDComplementEquiv m hq x).1 = shiPhi x.1 := by rfl

/-- Underlying vector of `(shiTypeDComplementEquiv m hq).symm y`. -/
@[simp] theorem shiTypeDComplementEquiv_symm_apply_coe {m q : ℕ} (hq : 0 < q) (y) :
    ((shiTypeDComplementEquiv m hq).symm y).1 = shiPsi y.1 := by rfl

/-- For every `m : ℕ` and `q > 0`, the mod-`q` complement cardinality of the type D Shi arrangement
equals the mod-`(q + 2)` complement cardinality of the type B Shi arrangement:
`|M((D_m)_q)| = |M((B_m)_{q+2})|`. -/
theorem charQuasiPoly_shiTypeD_eq_shiTypeB_add_two (m : ℕ) {q : ℕ} (hq : 0 < q) :
    charQuasiPoly (shiTypeD m) q = charQuasiPoly (shiTypeB m) (q + 2) := by
  rw [charQuasiPoly_def, charQuasiPoly_def]; exact Nat.card_congr (shiTypeDComplementEquiv m hq)

private lemma mem_shiTypeD_diff0 {m : ℕ} {i j : Fin m} (h : i < j) : diffHyp i j 0 ∈ shiTypeD m :=
  mem_shiTypeD_iff.mpr ⟨i, j, h, Or.inl rfl⟩
private lemma mem_shiTypeD_diff1 {m : ℕ} {i j : Fin m} (h : i < j) : diffHyp i j 1 ∈ shiTypeD m :=
  mem_shiTypeD_iff.mpr ⟨i, j, h, Or.inr (Or.inl rfl)⟩
private lemma mem_shiTypeD_sum0 {m : ℕ} {i j : Fin m} (h : i < j) : sumHyp i j 0 ∈ shiTypeD m :=
  mem_shiTypeD_iff.mpr ⟨i, j, h, Or.inr (Or.inr (Or.inl rfl))⟩
private lemma mem_shiTypeD_sum1 {m : ℕ} {i j : Fin m} (h : i < j) : sumHyp i j 1 ∈ shiTypeD m :=
  mem_shiTypeD_iff.mpr ⟨i, j, h, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma shiPhi_notMem_of_mem_shiTypeD {m q : ℕ} (hq : 0 < q) {H' : IntegralHyperplane m}
    (hH' : H' ∈ shiTypeD m) {x : Fin m → ZMod q} (hx : x ∉ modHyperplaneSet H' q) :
    shiPhi x ∉ modHyperplaneSet H' (q + 2) := by
  obtain ⟨s, t, _, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH'
  · simpa [shiPhiCoord_sub_eq_zero_iff hq] using hx
  · rw [mem_modHyperplaneSet_diffHyp, Int.cast_one] at hx ⊢
    exact fun h ↦ hx ((shiPhiCoord_sub_eq_one_iff hq _ _).mp h).1
  · rw [mem_modHyperplaneSet_sumHyp, Int.cast_zero] at hx ⊢
    exact fun h ↦ hx ((shiPhiCoord_add_eq_zero_iff hq _ _).mp h).1
  · simpa [shiPhiCoord_add_eq_one_iff hq] using hx
private lemma coordHyp_ne_of_shiTypeD {m : ℕ} (k : Fin m) (c : ℤ) {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) : coordHyp k c ≠ H := by
  obtain ⟨s, t, _, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH <;>
    simp only [ne_eq, coordHyp_def, diffHyp_def, sumHyp_def, mkHyperplane_eq_iff] <;>
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (have hv := LinearMap.congr_fun h (fun _ ↦ 1); simp at hv)
private lemma diffHyp_ne_sumHyp {m : ℕ} (s t i j : Fin m) (c₁ c₂ : ℤ) :
    diffHyp s t c₁ ≠ sumHyp i j c₂ := by
  rw [ne_eq, diffHyp_def, sumHyp_def, mkHyperplane_eq_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (have hv := LinearMap.congr_fun h (fun _ ↦ 1); simp at hv)
private lemma diffHyp_zero_ne_one {m : ℕ} (s t i j : Fin m) : diffHyp s t 0 ≠ diffHyp i j 1 := by
  rw [ne_eq, diffHyp_def, diffHyp_def, mkHyperplane_eq_iff]; rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> omega
private lemma sumHyp_zero_ne_one {m : ℕ} (s t i j : Fin m) : sumHyp s t 0 ≠ sumHyp i j 1 := by
  rw [ne_eq, sumHyp_def, sumHyp_def, mkHyperplane_eq_iff]; rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> omega
private lemma diffHyp_zero_inj {m : ℕ} {s t i j : Fin m} (hst : s < t) (hij : i < j)
    (heq : diffHyp s t 0 = diffHyp i j 0) : s = i ∧ t = j := by
  rw [diffHyp_def, diffHyp_def, mkHyperplane_eq_iff] at heq
  rcases heq with ⟨hα, _⟩ | ⟨hα, _⟩ <;>
    (have hs := LinearMap.congr_fun hα (Pi.single s 1)
     have ht := LinearMap.congr_fun hα (Pi.single t 1)
     simp only [HyperplaneArrangement.braidForm_apply, LinearMap.neg_apply, Pi.single_apply,
       hst.ne, hst.ne', ↓reduceIte] at hs ht; split_ifs at hs ht <;> omega)
private lemma sumHyp_one_inj {m : ℕ} {s t i j : Fin m} (hst : s < t) (hij : i < j)
    (heq : sumHyp s t 1 = sumHyp i j 1) : s = i ∧ t = j := by
  rw [sumHyp_def, sumHyp_def, mkHyperplane_eq_iff] at heq
  rcases heq with ⟨hα, _⟩ | ⟨_, hb⟩
  · have hs := LinearMap.congr_fun hα (Pi.single s 1)
    have ht := LinearMap.congr_fun hα (Pi.single t 1)
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Pi.single_apply, hst.ne, hst.ne',
      ↓reduceIte] at hs ht; split_ifs at hs ht <;> omega
  · omega

/-- The type B Shi arrangement augmented by `{x_j = -1}`: `B_m ∪ {{x_j = -1}}`. -/
noncomputable def shiTypeBInsertNegOne {m : ℕ} (j : Fin m) : Finset (IntegralHyperplane m) := by
  classical exact insert (coordHyp j (-1)) (shiTypeB m)

/-- Membership criterion for `shiTypeBInsertNegOne j`. -/
@[simp] theorem mem_shiTypeBInsertNegOne_iff {m : ℕ} {j : Fin m} {H : IntegralHyperplane m} :
    H ∈ shiTypeBInsertNegOne j ↔ H = coordHyp j (-1) ∨ H ∈ shiTypeB m := by
  classical simp [shiTypeBInsertNegOne]

/-- The codimension-`2` flat-defining pair `{x_i - x_j = 0, x_j = -1}`. -/
noncomputable def shiDiffZeroNegOneFlat {m : ℕ} (i j : Fin m) : Finset (IntegralHyperplane m) := by
  classical exact {diffHyp i j 0, coordHyp j (-1)}

/-- Membership criterion for `shiDiffZeroNegOneFlat i j`. -/
@[simp] theorem mem_shiDiffZeroNegOneFlat_iff {m : ℕ} {i j : Fin m} {H : IntegralHyperplane m} :
    H ∈ shiDiffZeroNegOneFlat i j ↔ H = diffHyp i j 0 ∨ H = coordHyp j (-1) := by
  classical simp [shiDiffZeroNegOneFlat]

/-- The codimension-`2` flat-defining pair `{x_i + x_j = 1, x_j = -1}`. -/
noncomputable def shiSumOneNegOneFlat {m : ℕ} (i j : Fin m) : Finset (IntegralHyperplane m) := by
  classical exact {sumHyp i j 1, coordHyp j (-1)}

/-- Membership criterion for `shiSumOneNegOneFlat i j`. -/
@[simp] theorem mem_shiSumOneNegOneFlat_iff {m : ℕ} {i j : Fin m} {H : IntegralHyperplane m} :
    H ∈ shiSumOneNegOneFlat i j ↔ H = sumHyp i j 1 ∨ H = coordHyp j (-1) := by
  classical simp [shiSumOneNegOneFlat]

private lemma coords_ne_of_avoid_shiTypeB {m q : ℕ} {H₀ : IntegralHyperplane m}
    (hHD : H₀ ∈ shiTypeD m) {x : Fin m → ZMod q}
    (havB : ∀ G ∈ shiTypeB m, G ≠ H₀ → x ∉ modHyperplaneSet G q) (r : Fin m) :
    x r ≠ 0 ∧ x r ≠ 1 :=
  ⟨by simpa using havB (coordHyp r 0) (mem_shiTypeB_iff.mpr (Or.inl ⟨r, Or.inl rfl⟩))
        (coordHyp_ne_of_shiTypeD r 0 hHD),
   by simpa using havB (coordHyp r 1) (mem_shiTypeB_iff.mpr (Or.inl ⟨r, Or.inr rfl⟩))
        (coordHyp_ne_of_shiTypeD r 1 hHD)⟩
private lemma coords_ne_of_shiTypeB_rest {m q : ℕ} {H : IntegralHyperplane m}
    (hHD : H ∈ shiTypeD m) {y : Fin m → ZMod q}
    (hy : y ∈ modHypRestrictionSet (shiTypeB m) H q) : ∀ r : Fin m, y r ≠ 0 ∧ y r ≠ 1 :=
  coords_ne_of_avoid_shiTypeB hHD ((mem_modHypRestrictionSet_iff_of_irred (fun _ hH' ↦
    not_ratHyperplane_subset_of_mem_shiTypeB (shiTypeD_subset_shiTypeB m hHD) hH')).mp hy).2
private lemma coords_ne_of_shiTypeBInsert_rest {m q : ℕ} {j : Fin m} {H : IntegralHyperplane m}
    (hHD : H ∈ shiTypeD m) {y : Fin m → ZMod q}
    (hy : y ∈ modHypRestrictionSet (shiTypeBInsertNegOne j) H q) :
    ∀ r : Fin m, y r ≠ 0 ∧ y r ≠ 1 :=
  coords_ne_of_avoid_shiTypeB hHD (fun G hG ↦ ((mem_modHypRestrictionSet_iff_of_irred (fun _ hH' ↦
    not_ratHyperplane_subset_of_mem_shiTypeB_union_negOne j
      (Or.inr (shiTypeD_subset_shiTypeB m hHD))
      (mem_shiTypeBInsertNegOne_iff.mp hH'))).mp hy).2 G
    (mem_shiTypeBInsertNegOne_iff.mpr (Or.inr hG)))
private lemma shiPhi_notMem_of_mem_shiTypeB {m q : ℕ} (hq : 0 < q) {H' : IntegralHyperplane m}
    (hH' : H' ∈ shiTypeB m) {x : Fin m → ZMod q}
    (hx : H' ∈ shiTypeD m → x ∉ modHyperplaneSet H' q) :
    shiPhi x ∉ modHyperplaneSet H' (q + 2) := by
  rcases mem_shiTypeB_iff.mp hH' with ⟨r, rfl | rfl⟩ | hH'D
  · simpa using shiPhiCoord_ne_zero hq (x r)
  · simpa using shiPhiCoord_ne_one hq (x r)
  · exact shiPhi_notMem_of_mem_shiTypeD hq hH'D (hx hH'D)

private lemma notMem_shiTypeD_of_avoid_shiTypeB {m q : ℕ} (hq : 0 < q) {H : IntegralHyperplane m}
    {x : Fin m → ZMod q}
    (havB : ∀ G ∈ shiTypeB m, G ≠ H → shiPhi x ∉ modHyperplaneSet G (q + 2))
    (hsum1 : ∀ s t, s < t → sumHyp s t 1 = H → x t ≠ 0)
    (hdiff0 : ∀ s t, s < t → diffHyp s t 0 = H → x t ≠ 0)
    (H' : IntegralHyperplane m) (hH' : H' ∈ shiTypeD m) (hne : H' ≠ H) :
    x ∉ modHyperplaneSet H' q := by
  have hy := havB H' (shiTypeD_subset_shiTypeB m hH') hne
  obtain ⟨s, t, hst, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH'
  · simpa [shiPhiCoord_sub_eq_zero_iff hq] using hy
  · rw [mem_modHyperplaneSet_diffHyp, Int.cast_one] at hy ⊢
    refine fun h1 ↦ hy ((shiPhiCoord_sub_eq_one_iff hq _ _).mpr ⟨h1, ?_⟩)
    by_cases heq : sumHyp s t 1 = H
    · exact hsum1 s t hst heq
    · have hs1 : shiPhiCoord q (x s) + shiPhiCoord q (x t) ≠ 1 := by
        simpa using havB _ (shiTypeD_subset_shiTypeB m (mem_shiTypeD_sum1 hst)) heq
      intro h0; rw [h0, sub_zero] at h1
      exact (mt (shiPhiCoord_add_eq_one_iff hq _ _).mpr hs1) (by rw [h1, h0, add_zero])
  · rw [mem_modHyperplaneSet_sumHyp, Int.cast_zero] at hy ⊢
    refine fun hs0 ↦ hy ((shiPhiCoord_add_eq_zero_iff hq _ _).mpr ⟨hs0, ?_⟩)
    by_cases heq : diffHyp s t 0 = H
    · exact Or.inr (hdiff0 s t hst heq)
    · have hd0 : shiPhiCoord q (x s) - shiPhiCoord q (x t) ≠ 0 := by
        simpa using havB _ (shiTypeD_subset_shiTypeB m (mem_shiTypeD_diff0 hst)) heq
      by_contra h0; push Not at h0
      exact (mt (shiPhiCoord_sub_eq_zero_iff hq _ _).mpr hd0) (by simp [h0.1, h0.2])
  · simpa [shiPhiCoord_add_eq_one_iff hq] using hy
private lemma shiPsi_mem_of_iff {m q : ℕ} (hq : 0 < q) {S₁ : Set (Fin m → ZMod q)}
    {S₂ : Set (Fin m → ZMod (q + 2))} (hiff : ∀ x, shiPhi x ∈ S₂ ↔ x ∈ S₁)
    {y : Fin m → ZMod (q + 2)} (hc : ∀ r, y r ≠ 0 ∧ y r ≠ 1) (hy : y ∈ S₂) : shiPsi y ∈ S₁ := by
  rw [← hiff, shiPhi_shiPsi hq hc]; exact hy

private lemma shiPhi_mem_shiTypeB_rest_iff {m q : ℕ} (hq : 0 < q) {H : IntegralHyperplane m}
    (hHD : H ∈ shiTypeD m) (hsum1_ne : ∀ s t : Fin m, sumHyp s t 1 ≠ H)
    (hdiff0_ne : ∀ s t : Fin m, diffHyp s t 0 ≠ H)
    (hH_mp : ∀ x, shiPhi x ∈ modHyperplaneSet H (q + 2) → x ∈ modHyperplaneSet H q)
    (hH_mpr : ∀ x, x ∈ modHyperplaneSet H q →
      (∀ H' ∈ shiTypeD m, H' ≠ H → x ∉ modHyperplaneSet H' q) →
      shiPhi x ∈ modHyperplaneSet H (q + 2)) (x : Fin m → ZMod q) :
    shiPhi x ∈ modHypRestrictionSet (shiTypeB m) H (q + 2) ↔
      x ∈ modHypRestrictionSet (shiTypeD m) H q := by
  rw [mem_modHypRestrictionSet_iff_of_irred (fun _ hH' ↦
      not_ratHyperplane_subset_of_mem_shiTypeB (shiTypeD_subset_shiTypeB m hHD) hH'),
    mem_modHypRestrictionSet_iff_of_irred (fun _ ↦ not_ratHyperplane_subset_of_mem_shiTypeD hHD)]
  exact ⟨fun ⟨hH, hav⟩ ↦ ⟨hH_mp x hH, notMem_shiTypeD_of_avoid_shiTypeB hq hav
      (fun s t _ heq ↦ (hsum1_ne s t heq).elim) (fun s t _ heq ↦ (hdiff0_ne s t heq).elim)⟩,
    fun ⟨hH, hav⟩ ↦ ⟨hH_mpr x hH hav, fun H' hH' hne ↦
      shiPhi_notMem_of_mem_shiTypeB hq hH' fun hD ↦ hav H' hD hne⟩⟩
private lemma shiPhi_mem_shiTypeBInsert_rest_iff {m q : ℕ} (hq : 0 < q) {j : Fin m}
    {H : IntegralHyperplane m} (hHD : H ∈ shiTypeD m)
    (hsum1_eq : ∀ s t : Fin m, s < t → sumHyp s t 1 = H → t = j)
    (hdiff0_eq : ∀ s t : Fin m, s < t → diffHyp s t 0 = H → t = j)
    (hH_mp : ∀ x, shiPhi x ∈ modHyperplaneSet H (q + 2) → x ∈ modHyperplaneSet H q)
    (hH_mpr : ∀ x, x ∈ modHyperplaneSet H q →
      (∀ H' ∈ shiTypeD m, H' ≠ H → x ∉ modHyperplaneSet H' q) →
      shiPhi x ∈ modHyperplaneSet H (q + 2) ∧ x j ≠ 0) (x : Fin m → ZMod q) :
    shiPhi x ∈ modHypRestrictionSet (shiTypeBInsertNegOne j) H (q + 2) ↔
      x ∈ modHypRestrictionSet (shiTypeD m) H q := by
  have hHB : H ∈ shiTypeB m := shiTypeD_subset_shiTypeB m hHD
  rw [mem_modHypRestrictionSet_iff_of_irred (fun _ hH' ↦
      not_ratHyperplane_subset_of_mem_shiTypeB_union_negOne j (Or.inr hHB)
        (mem_shiTypeBInsertNegOne_iff.mp hH')),
    mem_modHypRestrictionSet_iff_of_irred (fun _ ↦ not_ratHyperplane_subset_of_mem_shiTypeD hHD)]
  constructor
  · rintro ⟨hH, hav⟩
    have hxj : x j ≠ 0 := mt (shiPhiCoord_eq_neg_one_iff hq _).mpr <| by
      simpa using hav (coordHyp j (-1)) (mem_shiTypeBInsertNegOne_iff.mpr (Or.inl rfl))
        (coordHyp_ne_of_shiTypeD j (-1) hHD)
    exact ⟨hH_mp x hH, notMem_shiTypeD_of_avoid_shiTypeB hq
      (fun G hG ↦ hav G (mem_shiTypeBInsertNegOne_iff.mpr (Or.inr hG)))
      (fun s t hst heq ↦ hsum1_eq s t hst heq ▸ hxj)
      (fun s t hst heq ↦ hdiff0_eq s t hst heq ▸ hxj)⟩
  · rintro ⟨hH, hav⟩
    obtain ⟨hH', hxj⟩ := hH_mpr x hH hav
    refine ⟨hH', fun H' hH' hne ↦ (mem_shiTypeBInsertNegOne_iff.mp hH').elim
      (fun e ↦ by simpa [e, shiPhiCoord_eq_neg_one_iff hq] using hxj)
      (fun hB ↦ shiPhi_notMem_of_mem_shiTypeB hq hB fun hD ↦ hav H' hD hne)⟩

/-- Explicit bijection `M(((D_m)^{x_i + x_j = 0})_q) ≃ M(((B_m)^{x_i + x_j = 0})_{q+2})` (`i < j`,
`q > 0`). -/
def shiTypeDRestSumZeroEquiv {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ} (hq : 0 < q) :
    modHypRestrictionSet (shiTypeD m) (sumHyp i j 0) q ≃
      modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) (q + 2) :=
  have hiff := shiPhi_mem_shiTypeB_rest_iff hq (mem_shiTypeD_sum0 hij)
    (fun s t ↦ (sumHyp_zero_ne_one i j s t).symm) (fun s t ↦ diffHyp_ne_sumHyp s t i j 0 0)
    (fun _ hH ↦ by simpa using ((shiPhiCoord_add_eq_zero_iff hq _ _).mp (by simpa using hH)).1)
    (fun x hH hav ↦ by
      rw [mem_modHyperplaneSet_sumHyp, Int.cast_zero] at hH ⊢
      have hd := hav _ (mem_shiTypeD_diff0 hij) (diffHyp_ne_sumHyp i j i j 0 0)
      refine (shiPhiCoord_add_eq_zero_iff hq _ _).mpr ⟨hH, ?_⟩
      by_contra h0; push Not at h0; exact hd (by simp [h0.1, h0.2]))
  { toFun := fun x ↦ ⟨shiPhi x.1, (hiff x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨shiPsi y.1, shiPsi_mem_of_iff hq hiff
      (coords_ne_of_shiTypeB_rest (mem_shiTypeD_sum0 hij) y.2) y.2⟩
    left_inv := fun x ↦ Subtype.ext (shiPsi_shiPhi hq x.1)
    right_inv := fun y ↦ Subtype.ext (shiPhi_shiPsi hq
      (coords_ne_of_shiTypeB_rest (mem_shiTypeD_sum0 hij) y.2)) }

/-- Underlying vector of `shiTypeDRestSumZeroEquiv hij hq x`. -/
@[simp] theorem shiTypeDRestSumZeroEquiv_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (x) : (shiTypeDRestSumZeroEquiv hij hq x).1 = shiPhi x.1 := by rfl

/-- Underlying vector of `(shiTypeDRestSumZeroEquiv hij hq).symm y`. -/
@[simp] theorem shiTypeDRestSumZeroEquiv_symm_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (y) : ((shiTypeDRestSumZeroEquiv hij hq).symm y).1 = shiPsi y.1 := by rfl

/-- Equality of restricted characteristic quasi-polynomial values on `{x_i + x_j = 0}` (`i < j`,
`q > 0`): `|M(((D_m)^{x_i + x_j = 0})_q)| = |M(((B_m)^{x_i + x_j = 0})_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_sumHyp_zero_eq {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) : resCharQuasiPoly (shiTypeD m) (sumHyp i j 0) q =
      resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) (q + 2) := by
  simp only [resCharQuasiPoly_def]; exact Nat.card_congr (shiTypeDRestSumZeroEquiv hij hq)

/-- Explicit bijection `M(((D_m)^{x_i - x_j = 1})_q) ≃ M(((B_m)^{x_i - x_j = 1})_{q+2})` (`i < j`,
`q > 0`). -/
def shiTypeDRestDiffOneEquiv {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ} (hq : 0 < q) :
    modHypRestrictionSet (shiTypeD m) (diffHyp i j 1) q ≃
      modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) (q + 2) :=
  have hiff := shiPhi_mem_shiTypeB_rest_iff hq (mem_shiTypeD_diff1 hij)
    (fun s t ↦ (diffHyp_ne_sumHyp i j s t 1 1).symm) (fun s t ↦ diffHyp_zero_ne_one s t i j)
    (fun _ hH ↦ by simpa using ((shiPhiCoord_sub_eq_one_iff hq _ _).mp (by simpa using hH)).1)
    (fun x hH hav ↦ by
      rw [mem_modHyperplaneSet_diffHyp, Int.cast_one] at hH ⊢
      have hs := hav _ (mem_shiTypeD_sum1 hij) (diffHyp_ne_sumHyp i j i j 1 1).symm
      exact (shiPhiCoord_sub_eq_one_iff hq _ _).mpr
        ⟨hH, fun h0 ↦ hs (by simp [show x i = 1 by simpa [h0] using hH, h0])⟩)
  { toFun := fun x ↦ ⟨shiPhi x.1, (hiff x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨shiPsi y.1, shiPsi_mem_of_iff hq hiff
      (coords_ne_of_shiTypeB_rest (mem_shiTypeD_diff1 hij) y.2) y.2⟩
    left_inv := fun x ↦ Subtype.ext (shiPsi_shiPhi hq x.1)
    right_inv := fun y ↦ Subtype.ext (shiPhi_shiPsi hq
      (coords_ne_of_shiTypeB_rest (mem_shiTypeD_diff1 hij) y.2)) }

/-- Underlying vector of `shiTypeDRestDiffOneEquiv hij hq x`. -/
@[simp] theorem shiTypeDRestDiffOneEquiv_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (x) : (shiTypeDRestDiffOneEquiv hij hq x).1 = shiPhi x.1 := by rfl

/-- Underlying vector of `(shiTypeDRestDiffOneEquiv hij hq).symm y`. -/
@[simp] theorem shiTypeDRestDiffOneEquiv_symm_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (y) : ((shiTypeDRestDiffOneEquiv hij hq).symm y).1 = shiPsi y.1 := by rfl

/-- Equality of restricted characteristic quasi-polynomial values on `{x_i - x_j = 1}` (`i < j`,
`q > 0`): `|M(((D_m)^{x_i - x_j = 1})_q)| = |M(((B_m)^{x_i - x_j = 1})_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_diffHyp_one_eq {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) : resCharQuasiPoly (shiTypeD m) (diffHyp i j 1) q =
      resCharQuasiPoly (shiTypeB m) (diffHyp i j 1) (q + 2) := by
  simp only [resCharQuasiPoly_def]; exact Nat.card_congr (shiTypeDRestDiffOneEquiv hij hq)

/-- Explicit bijection `M(((D_m)^{x_i - x_j = 0})_q) ≃
M((((B_m ∪ {x_j = -1})^{x_i - x_j = 0}))_{q+2})` (`i < j`, `q > 0`). -/
def shiTypeDRestDiffZeroEquiv {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ} (hq : 0 < q) :
    modHypRestrictionSet (shiTypeD m) (diffHyp i j 0) q ≃
      modHypRestrictionSet (shiTypeBInsertNegOne j) (diffHyp i j 0) (q + 2) :=
  have hiff := shiPhi_mem_shiTypeBInsert_rest_iff hq (mem_shiTypeD_diff0 hij)
    (fun s t _ heq ↦ (diffHyp_ne_sumHyp i j s t 0 1 heq.symm).elim)
    (fun _ _ hst heq ↦ (diffHyp_zero_inj hst hij heq).2)
    (fun _ hH ↦ by simpa [shiPhiCoord_sub_eq_zero_iff hq] using hH)
    (fun x hH hav ↦ by
      rw [mem_modHyperplaneSet_diffHyp, Int.cast_zero] at hH ⊢
      have hs := hav _ (mem_shiTypeD_sum0 hij) (diffHyp_ne_sumHyp i j i j 0 0).symm
      exact ⟨(shiPhiCoord_sub_eq_zero_iff hq _ _).mpr hH,
        fun h0 ↦ hs (by simp [show x i = 0 by simpa [h0] using hH, h0])⟩)
  { toFun := fun x ↦ ⟨shiPhi x.1, (hiff x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨shiPsi y.1, shiPsi_mem_of_iff hq hiff
      (coords_ne_of_shiTypeBInsert_rest (mem_shiTypeD_diff0 hij) y.2) y.2⟩
    left_inv := fun x ↦ Subtype.ext (shiPsi_shiPhi hq x.1)
    right_inv := fun y ↦ Subtype.ext (shiPhi_shiPsi hq
      (coords_ne_of_shiTypeBInsert_rest (mem_shiTypeD_diff0 hij) y.2)) }

/-- Underlying vector of `shiTypeDRestDiffZeroEquiv hij hq x`. -/
@[simp] theorem shiTypeDRestDiffZeroEquiv_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (x) : (shiTypeDRestDiffZeroEquiv hij hq x).1 = shiPhi x.1 := by rfl

/-- Underlying vector of `(shiTypeDRestDiffZeroEquiv hij hq).symm y`. -/
@[simp] theorem shiTypeDRestDiffZeroEquiv_symm_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 0 < q) (y) : ((shiTypeDRestDiffZeroEquiv hij hq).symm y).1 = shiPsi y.1 := by rfl

/-- Equality of restricted characteristic quasi-polynomial values on `{x_i - x_j = 0}` (`i < j`,
`q > 0`): `|M(((D_m)^{x_i - x_j = 0})_q)| = |M((((B_m ∪ {x_j = -1})^{x_i - x_j = 0}))_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_diffHyp_zero_eq {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) : resCharQuasiPoly (shiTypeD m) (diffHyp i j 0) q =
      resCharQuasiPoly (shiTypeBInsertNegOne j) (diffHyp i j 0) (q + 2) := by
  simp only [resCharQuasiPoly_def]; exact Nat.card_congr (shiTypeDRestDiffZeroEquiv hij hq)

private lemma insert_add_flatRes_aux {m : ℕ} {j : Fin m} {H₀ : IntegralHyperplane m}
    (hHD : H₀ ∈ shiTypeD m) {S : Finset (IntegralHyperplane m)}
    (hS : ∀ G, G ∈ S ↔ G = H₀ ∨ G = coordHyp j (-1))
    (hirr : ∀ G ∈ shiTypeB m, G ≠ H₀ →
      ¬ (H₀.ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane ⊆ G.ratHyperplane)) (q : ℕ) :
    resCharQuasiPoly (shiTypeBInsertNegOne j) H₀ (q + 2) +
      flatResCharQuasiPoly (shiTypeBInsertNegOne j) S (q + 2) =
      resCharQuasiPoly (shiTypeB m) H₀ (q + 2) := by
  classical
  have hHB : H₀ ∈ shiTypeB m := shiTypeD_subset_shiTypeB m hHD
  have hins : shiTypeBInsertNegOne j = insert (coordHyp j (-1)) (shiTypeB m) := by ext G; simp
  have hflat : S = {H₀, coordHyp j (-1)} := by ext G; simp [hS]
  rw [hins, hflat]
  exact (resCharQuasiPoly_eq_insert_add_flatRes hHB (coordHyp_negOne_notMem_shiTypeB j)
    (fun G hG ↦ not_ratHyperplane_subset_of_mem_shiTypeB_union_negOne j
      (Or.inr hHB) (Finset.mem_insert.mp hG)) hirr (by omega)).symm

/-- Deletion-restriction reduction for `{x_i - x_j = 0}` (`i < j`, `q > 0`):
`|M(((D_m)^{x_i - x_j = 0})_q)| + |M((((B_m ∪ {x_j = -1})^{x_i - x_j = 0, x_j = -1}))_{q+2})|`
`= |M(((B_m)^{x_i - x_j = 0})_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_diffHyp_zero_add_flatRes {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 0 < q) :
    resCharQuasiPoly (shiTypeD m) (diffHyp i j 0) q +
      flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiDiffZeroNegOneFlat i j) (q + 2) =
      resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) (q + 2) := by
  rw [resCharQuasiPoly_shiTypeD_diffHyp_zero_eq hij hq]
  exact insert_add_flatRes_aux (mem_shiTypeD_diff0 hij) (fun _ ↦ mem_shiDiffZeroNegOneFlat_iff)
    (fun _ ↦ not_ratHyperplane_inter_subset_shiTypeB_diffHyp hij) q

/-- Explicit bijection `M(((D_m)^{x_i + x_j = 1})_q) ≃
M((((B_m ∪ {x_j = -1})^{x_i + x_j = 1}))_{q+2})` (`i < j`, `q > 0`). -/
def shiTypeDRestSumOneEquiv {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ} (hq : 0 < q) :
    modHypRestrictionSet (shiTypeD m) (sumHyp i j 1) q ≃
      modHypRestrictionSet (shiTypeBInsertNegOne j) (sumHyp i j 1) (q + 2) :=
  have hiff := shiPhi_mem_shiTypeBInsert_rest_iff hq (mem_shiTypeD_sum1 hij)
    (fun _ _ hst heq ↦ (sumHyp_one_inj hst hij heq).2)
    (fun s t _ heq ↦ (diffHyp_ne_sumHyp s t i j 0 1 heq).elim)
    (fun _ hH ↦ by simpa [shiPhiCoord_add_eq_one_iff hq] using hH)
    (fun x hH hav ↦ by
      rw [mem_modHyperplaneSet_sumHyp, Int.cast_one] at hH ⊢
      have hd := hav _ (mem_shiTypeD_diff1 hij) (diffHyp_ne_sumHyp i j i j 1 1)
      exact ⟨(shiPhiCoord_add_eq_one_iff hq _ _).mpr hH,
        fun h0 ↦ hd (by simp [show x i = 1 by simpa [h0] using hH, h0])⟩)
  { toFun := fun x ↦ ⟨shiPhi x.1, (hiff x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨shiPsi y.1, shiPsi_mem_of_iff hq hiff
      (coords_ne_of_shiTypeBInsert_rest (mem_shiTypeD_sum1 hij) y.2) y.2⟩
    left_inv := fun x ↦ Subtype.ext (shiPsi_shiPhi hq x.1)
    right_inv := fun y ↦ Subtype.ext (shiPhi_shiPsi hq
      (coords_ne_of_shiTypeBInsert_rest (mem_shiTypeD_sum1 hij) y.2)) }

/-- Underlying vector of `shiTypeDRestSumOneEquiv hij hq x`. -/
@[simp] theorem shiTypeDRestSumOneEquiv_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (x) : (shiTypeDRestSumOneEquiv hij hq x).1 = shiPhi x.1 := by rfl

/-- Underlying vector of `(shiTypeDRestSumOneEquiv hij hq).symm y`. -/
@[simp] theorem shiTypeDRestSumOneEquiv_symm_apply_coe {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) (y) : ((shiTypeDRestSumOneEquiv hij hq).symm y).1 = shiPsi y.1 := by rfl

/-- Equality of restricted characteristic quasi-polynomial values on `{x_i + x_j = 1}` (`i < j`,
`q > 0`): `|M(((D_m)^{x_i + x_j = 1})_q)| = |M((((B_m ∪ {x_j = -1})^{x_i + x_j = 1}))_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_sumHyp_one_eq {m : ℕ} {i j : Fin m} (hij : i < j) {q : ℕ}
    (hq : 0 < q) : resCharQuasiPoly (shiTypeD m) (sumHyp i j 1) q =
      resCharQuasiPoly (shiTypeBInsertNegOne j) (sumHyp i j 1) (q + 2) := by
  simp only [resCharQuasiPoly_def]; exact Nat.card_congr (shiTypeDRestSumOneEquiv hij hq)

/-- Deletion-restriction reduction for `{x_i + x_j = 1}` (`i < j`, `q > 0`):
`|M(((D_m)^{x_i + x_j = 1})_q)| + |M((((B_m ∪ {x_j = -1})^{x_i + x_j = 1, x_j = -1}))_{q+2})|`
`= |M(((B_m)^{x_i + x_j = 1})_{q+2})|`. -/
theorem resCharQuasiPoly_shiTypeD_sumHyp_one_add_flatRes {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 0 < q) :
    resCharQuasiPoly (shiTypeD m) (sumHyp i j 1) q +
      flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiSumOneNegOneFlat i j) (q + 2) =
      resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) (q + 2) := by
  rw [resCharQuasiPoly_shiTypeD_sumHyp_one_eq hij hq]
  exact insert_add_flatRes_aux (mem_shiTypeD_sum1 hij) (fun _ ↦ mem_shiSumOneNegOneFlat_iff)
    (fun _ ↦ not_ratHyperplane_inter_subset_shiTypeB_sumHyp hij) q

/-! ### 4. Coordinate characterizations of the codimension-`2` flat restrictions -/

private lemma mem_modRestrictionSet_shiTypeBInsert_pair_iff {m : ℕ} {j : Fin m}
    {S : Finset (IntegralHyperplane m)} {H₀ : IntegralHyperplane m} (hHD : H₀ ∈ shiTypeD m)
    (hS : ∀ H, H ∈ S ↔ H = H₀ ∨ H = coordHyp j (-1))
    (hirr : ∀ G ∈ shiTypeB m, G ≠ H₀ →
      ¬ (H₀.ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane ⊆ G.ratHyperplane))
    {q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modRestrictionSet (shiTypeBInsertNegOne j) S q ↔
      x ∈ modHyperplaneSet H₀ q ∧ x j = -1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ s t : Fin m, s < t →
        (diffHyp s t 0 ≠ H₀ → x s - x t ≠ 0) ∧ (diffHyp s t 1 ≠ H₀ → x s - x t ≠ 1) ∧
        (sumHyp s t 0 ≠ H₀ → x s + x t ≠ 0) ∧ (sumHyp s t 1 ≠ H₀ → x s + x t ≠ 1)) := by
  have hbi : (⋂ H ∈ S, H.ratHyperplane) = H₀.ratHyperplane ∩ (coordHyp j (-1)).ratHyperplane := by
    ext v; simp only [Set.mem_iInter, Set.mem_inter_iff, hS]
    exact ⟨fun h ↦ ⟨h H₀ (Or.inl rfl), h _ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ H hH ↦ hH.elim (· ▸ h1) (· ▸ h2)⟩
  rw [mem_modRestrictionSet_iff, hbi]; constructor
  · rintro ⟨hflat, havoid⟩
    have havB : ∀ G ∈ shiTypeB m, G ≠ H₀ → x ∉ modHyperplaneSet G q :=
      fun G hG hne ↦ havoid G (mem_shiTypeBInsertNegOne_iff.mpr (Or.inr hG)) (hirr G hG hne)
    have havD : ∀ G ∈ shiTypeD m, G ≠ H₀ → x ∉ modHyperplaneSet G q :=
      fun G hG ↦ havB G (shiTypeD_subset_shiTypeB m hG)
    refine ⟨hflat H₀ ((hS H₀).mpr (Or.inl rfl)),
      by simpa using hflat (coordHyp j (-1)) ((hS _).mpr (Or.inr rfl)),
      coords_ne_of_avoid_shiTypeB hHD havB, fun s t hst ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · intro hne; simpa using havD _ (mem_shiTypeD_diff0 hst) hne
    · intro hne; simpa using havD _ (mem_shiTypeD_diff1 hst) hne
    · intro hne; simpa using havD _ (mem_shiTypeD_sum0 hst) hne
    · intro hne; simpa using havD _ (mem_shiTypeD_sum1 hst) hne
  · rintro ⟨hH₀, hxj, hc, hpair⟩
    refine ⟨fun H hH ↦ ((hS H).mp hH).elim (· ▸ hH₀) (fun e ↦ by simpa [e] using hxj),
      fun H' hH' hnsub ↦ ?_⟩
    rcases mem_shiTypeBInsertNegOne_iff.mp hH' with rfl | hH'B
    · exact (hnsub Set.inter_subset_right).elim
    · by_cases heq : H' = H₀
      · exact (hnsub (heq ▸ Set.inter_subset_left)).elim
      · rcases mem_shiTypeB_iff.mp hH'B with ⟨s, rfl | rfl⟩ | hH'D
        · simpa using (hc s).1
        · simpa using (hc s).2
        · obtain ⟨s, t, hst, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH'D
          · simpa using (hpair s t hst).1 heq
          · simpa using (hpair s t hst).2.1 heq
          · simpa using (hpair s t hst).2.2.1 heq
          · simpa using (hpair s t hst).2.2.2 heq

/-- Coordinate-level characterization of the mod-`q` complement of the codimension-`2` flat
restriction `(B_m ∪ {x_j = -1})^{\{x_i - x_j = 0, x_j = -1\}}` (`i < j`). -/
theorem mem_modRestrictionSet_shiDiffZeroNegOneFlat_iff {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modRestrictionSet (shiTypeBInsertNegOne j) (shiDiffZeroNegOneFlat i j) q ↔
      x i = -1 ∧ x j = -1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ s t : Fin m, s < t → (s, t) ≠ (i, j) → x s - x t ≠ 0 ∧ x s - x t ≠ 1) ∧
      (∀ s t : Fin m, s < t → x s + x t ≠ 0 ∧ x s + x t ≠ 1) := by
  rw [mem_modRestrictionSet_shiTypeBInsert_pair_iff (mem_shiTypeD_diff0 hij)
      (fun _ ↦ mem_shiDiffZeroNegOneFlat_iff)
      (fun _ ↦ not_ratHyperplane_inter_subset_shiTypeB_diffHyp hij),
    mem_modHyperplaneSet_diffHyp, Int.cast_zero, sub_eq_zero]
  constructor
  · rintro ⟨hxij, hxj, hc, hp⟩
    refine ⟨hxij.trans hxj, hxj, hc, fun s t hst hne ↦
      ⟨(hp s t hst).1 fun e ↦ hne (Prod.ext_iff.mpr (diffHyp_zero_inj hst hij e)),
       (hp s t hst).2.1 (diffHyp_zero_ne_one i j s t).symm⟩,
      fun s t hst ↦ ⟨(hp s t hst).2.2.1 (diffHyp_ne_sumHyp i j s t 0 0).symm,
        (hp s t hst).2.2.2 (diffHyp_ne_sumHyp i j s t 0 1).symm⟩⟩
  · rintro ⟨hxi, hxj, hc, hdiff, hsum⟩
    refine ⟨hxi.trans hxj.symm, hxj, hc, fun s t hst ↦ ⟨fun hne ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ (hsum s t hst).1, fun _ ↦ (hsum s t hst).2⟩⟩
    · exact (hdiff s t hst fun e ↦ hne (by cases e; rfl)).1
    · by_cases he : (s, t) = (i, j)
      · cases he; rw [hxi, hxj, sub_self]; exact fun h01 ↦ (hc i).1 (by rw [hxi, ← h01, neg_zero])
      · exact (hdiff s t hst he).2

/-- Coordinate-level characterization of the mod-`q` complement of the codimension-`2` flat
restriction `(B_m ∪ {x_j = -1})^{\{x_i + x_j = 1, x_j = -1\}}` (`i < j`). -/
theorem mem_modRestrictionSet_shiSumOneNegOneFlat_iff {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modRestrictionSet (shiTypeBInsertNegOne j) (shiSumOneNegOneFlat i j) q ↔
      x i = 2 ∧ x j = -1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ s t : Fin m, s < t → x s - x t ≠ 0 ∧ x s - x t ≠ 1) ∧
      (∀ s t : Fin m, s < t → (s, t) ≠ (i, j) → x s + x t ≠ 0 ∧ x s + x t ≠ 1) := by
  rw [mem_modRestrictionSet_shiTypeBInsert_pair_iff (mem_shiTypeD_sum1 hij)
      (fun _ ↦ mem_shiSumOneNegOneFlat_iff)
      (fun _ ↦ not_ratHyperplane_inter_subset_shiTypeB_sumHyp hij),
    mem_modHyperplaneSet_sumHyp, Int.cast_one]
  constructor
  · rintro ⟨hs1, hxj, hc, hp⟩
    have hxi : x i = 2 := by rw [show x i = x i + x j - x j by ring, hs1, hxj]; ring
    refine ⟨hxi, hxj, hc, fun s t hst ↦ ⟨(hp s t hst).1 (diffHyp_ne_sumHyp s t i j 0 1),
      (hp s t hst).2.1 (diffHyp_ne_sumHyp s t i j 1 1)⟩, fun s t hst hne ↦
      ⟨(hp s t hst).2.2.1 (sumHyp_zero_ne_one s t i j),
       (hp s t hst).2.2.2 fun e ↦ hne (Prod.ext_iff.mpr (sumHyp_one_inj hst hij e))⟩⟩
  · rintro ⟨hxi, hxj, hc, hdiff, hsum⟩
    refine ⟨by rw [hxi, hxj]; ring, hxj, hc, fun s t hst ↦
      ⟨fun _ ↦ (hdiff s t hst).1, fun _ ↦ (hdiff s t hst).2, fun _ ↦ ?_, fun hne ↦ ?_⟩⟩
    · by_cases he : (s, t) = (i, j)
      · cases he; rw [hxi, hxj, show (2 : ZMod q) + (-1) = 1 by ring]
        exact fun h10 ↦ (hc j).1 (by rw [hxj, h10, neg_zero])
      · exact (hsum s t hst he).1
    · exact (hsum s t hst fun e ↦ hne (by cases e; rfl)).2

end Papers.arxiv_2509_02043
