module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Mitrea, Alef E. Sterk, "Singular
   functions obtained via random function iteration", arXiv:2508.16327 (v1),
   https://arxiv.org/abs/2508.16327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16327.EscapeProbability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Minkowski's Question Mark Function via Random Function Iteration

This module formalizes Section 3.3 of Mitrea and Sterk (`arXiv:2508.16327v1`): the piecewise
Möbius/linear random function iteration pair
$$f_0(x) = \begin{cases} x / (1 - x) & \text{if } 0 \le x \le 1/2, \\ 2x & \text{otherwise},
\end{cases} \qquad f_1(x) = 1 - f_0(1 - x)$$
(Equation (7), `eq:f-example3`), verification of hypotheses `(A1)–(A4)` with $a = b = 1/2$ and
$s = 2$, the functional equations of the symmetric escape probability $F_{1/2}$, an independent
construction of Minkowski's question mark function $? : \mathbb{R} \to \mathbb{R}$ via the
Stern–Brocot / Farey binary tree, and the identification $F_{1/2} = {?}$.

## Main definitions

* `Papers.arxiv_2508_16327.minkowskiMapZero`, `Papers.arxiv_2508_16327.minkowskiMapOne`:
  the piecewise Möbius/linear iteration pair $(f_0, f_1)$ (Equation (7)).
* `Papers.arxiv_2508_16327.sternBrocotRat`, `Papers.arxiv_2508_16327.dyadicRat`: rational
  mediant and dyadic midpoint enumerations along the Stern–Brocot binary tree.
* `Papers.arxiv_2508_16327.minkowskiQuestionMark`: Minkowski's question mark function
  $? : \mathbb{R} \to \mathbb{R}$ defined independently via the Stern–Brocot tree.

## Main results

* `Papers.arxiv_2508_16327.isRfiPair_minkowski`,
  `Papers.arxiv_2508_16327.isSymmetricRfiPair_minkowski`: verification of `(A1)–(A4)` for
  $(f_0, f_1)$ with $a = 1/2$, $b = 1/2$, and $s = 2$.
* `Papers.arxiv_2508_16327.escapeProb_minkowski_half_one_sub`,
  `Papers.arxiv_2508_16327.escapeProb_minkowski_half_div_add_one`: functional equations
  $F_{1/2}(1 - x) = 1 - F_{1/2}(x)$ and $F_{1/2}(x / (x + 1)) = F_{1/2}(x) / 2$.
* `Papers.arxiv_2508_16327.monotone_minkowskiQuestionMark`,
  `Papers.arxiv_2508_16327.strictMonoOn_minkowskiQuestionMark`,
  `Papers.arxiv_2508_16327.minkowskiQuestionMark_div_add_one`,
  `Papers.arxiv_2508_16327.minkowskiQuestionMark_one_sub`,
  `Papers.arxiv_2508_16327.minkowskiQuestionMark_sternBrocotRat`,
  `Papers.arxiv_2508_16327.continuous_minkowskiQuestionMark`: classical properties of
  Minkowski's question mark function.
* `Papers.arxiv_2508_16327.escapeProb_minkowski_half_eq_questionMark`: identification
  $F_{1/2}(x) = {?}(x)$ for all $x \in \mathbb{R}$.

## Source correspondence

* Section 3.3 and Equation (7) (`eq:f-example3`) of `singular-functions-arXiv-v1.tex`
  (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_16327

/-! ### Piecewise Möbius/linear RFI pair (Equation (7)) -/

/-- Left map $f_0$ of the Minkowski question mark random function iteration pair
(Equation (7) of Mitrea–Sterk). -/
noncomputable def minkowskiMapZero (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 / 2 then x / (1 - x) else 2 * x

/-- Right map $f_1(x) = 1 - f_0(1 - x)$ of the Minkowski question mark random function iteration
pair (Equation (7) of Mitrea–Sterk). -/
noncomputable def minkowskiMapOne (x : ℝ) : ℝ :=
  1 - minkowskiMapZero (1 - x)

lemma minkowskiMapZero_def (x : ℝ) :
    minkowskiMapZero x = if 0 ≤ x ∧ x ≤ 1 / 2 then x / (1 - x) else 2 * x := by
  unfold minkowskiMapZero; rfl

lemma minkowskiMapOne_def (x : ℝ) :
    minkowskiMapOne x = 1 - minkowskiMapZero (1 - x) := by
  unfold minkowskiMapOne; rfl

lemma minkowskiMapZero_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    minkowskiMapZero x = x / (1 - x) := by
  rw [minkowskiMapZero_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hx0, hx1⟩))]

lemma minkowskiMapZero_of_not_mem_Icc {x : ℝ} (hx : ¬(0 ≤ x ∧ x ≤ 1 / 2)) :
    minkowskiMapZero x = 2 * x := by
  rw [minkowskiMapZero_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

@[simp]
lemma minkowskiMapZero_zero : minkowskiMapZero 0 = 0 := by
  rw [minkowskiMapZero_of_mem_Icc (le_refl 0) (by norm_num)]; norm_num

lemma minkowskiMapZero_half : minkowskiMapZero (1 / 2) = 1 := by
  rw [minkowskiMapZero_of_mem_Icc (by norm_num) (le_refl (1 / 2))]; norm_num

lemma minkowskiMapOne_half : minkowskiMapOne (1 / 2) = 0 := by
  rw [minkowskiMapOne_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, minkowskiMapZero_half]
  norm_num

@[simp]
lemma minkowskiMapOne_one : minkowskiMapOne 1 = 1 := by
  rw [minkowskiMapOne_def]; norm_num

private lemma minkowskiMapZero_eq_nested_ite (x : ℝ) :
    minkowskiMapZero x =
      if x ≤ 0 then 2 * x else if x ≤ 1 / 2 then x / (1 - x) else 2 * x := by
  rw [minkowskiMapZero_def]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx0))]
    rcases lt_or_eq_of_le hx0 with hlt | rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨le_refl 0, by norm_num⟩))]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx0 h))]
    by_cases hx1 : x ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨by linarith, hx1⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h.2)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h))]

private lemma continuous_minkowskiMapZero : Continuous minkowskiMapZero := by
  have heq : minkowskiMapZero =
      fun x : ℝ ↦ if x ≤ 0 then 2 * x else if x ≤ 1 / 2 then x / (1 - x) else 2 * x :=
    funext minkowskiMapZero_eq_nested_ite
  rw [heq]
  have hright : Continuous (fun x : ℝ ↦ if x ≤ 1 / 2 then x / (1 - x) else 2 * x) := by
    refine continuous_if_le continuous_id continuous_const ?_
      (continuous_const.mul continuous_id).continuousOn fun x hx ↦ ?_
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      refine continuous_id.subtype_val.div (continuous_const.sub continuous_id.subtype_val) ?_
      rintro ⟨x, hx⟩; dsimp at hx; linarith
    · rw [hx]; norm_num
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.mul continuous_id).continuousOn hright.continuousOn fun x hx ↦ ?_
  rw [hx]; norm_num

private lemma strictMono_minkowskiMapZero : StrictMono minkowskiMapZero := by
  intro x y hxy
  rw [minkowskiMapZero_eq_nested_ite, minkowskiMapZero_eq_nested_ite]
  by_cases hy0 : y ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy0))]
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy0 h))]
    by_cases hx0 : x ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx0))]
      by_cases hy1 : y ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy1))]
        have hpos : 0 < y / (1 - y) := div_pos (by linarith) (by linarith)
        linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy1 h))]; linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx0 h))]
      by_cases hy1 : y ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy1)),
          div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy1 h))]
        by_cases hx1 : x ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1))]
          have hle1 : x / (1 - x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h))]; linarith

/-- The piecewise Möbius/linear pair `(minkowskiMapZero, minkowskiMapOne)` satisfies assumptions
`(A1)–(A3)` with $a = 1/2$, $b = 1/2$, and $s = 2$ (Section 3.3 of Mitrea–Sterk). -/
theorem isRfiPair_minkowski : IsRfiPair minkowskiMapZero minkowskiMapOne where
  continuous_zero := continuous_minkowskiMapZero
  continuous_one := by
    rw [show minkowskiMapOne = fun x : ℝ ↦ 1 - minkowskiMapZero (1 - x) from
      funext minkowskiMapOne_def]
    exact continuous_const.sub
      (continuous_minkowskiMapZero.comp (continuous_const.sub continuous_id))
  strictMono_zero := strictMono_minkowskiMapZero
  strictMono_one := fun x y hxy ↦ by
    rw [minkowskiMapOne_def, minkowskiMapOne_def]
    linarith [strictMono_minkowskiMapZero (show 1 - y < 1 - x by linarith)]
  exists_params := by
    refine ⟨1 / 2, 1 / 2, 2, by norm_num, le_refl _, by norm_num, by norm_num,
      minkowskiMapZero_zero, minkowskiMapZero_half, minkowskiMapOne_half, minkowskiMapOne_one,
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [minkowskiMapZero_eq_nested_ite, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]
    · intro x hx
      rw [minkowskiMapZero_eq_nested_ite, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
      by_cases hx1 : x ≤ 1 / 2
      · rw [le_antisymm hx1 hx, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_refl _)))]; norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h))]; linarith
    · intro x hx
      rw [minkowskiMapOne_def, minkowskiMapZero_eq_nested_ite,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
      by_cases hx1 : 1 - x ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1)),
          show (1 - x) / (1 - (1 - x)) = (1 - x) / x by ring]
        have h2 : 1 ≤ (1 - x) / x := (one_le_div (by linarith)).mpr (by linarith)
        linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h))]; linarith
    · intro x hx
      rw [minkowskiMapOne_def, minkowskiMapZero_eq_nested_ite,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith))]
      linarith

/-- Reflection symmetry condition `(A4)` $f_0(1 - x) + f_1(x) = 1$ for the piecewise
Möbius/linear pair `(minkowskiMapZero, minkowskiMapOne)` (Section 3.3 of Mitrea–Sterk). -/
theorem isSymmetricRfiPair_minkowski : IsSymmetricRfiPair minkowskiMapZero minkowskiMapOne := by
  intro x
  rw [minkowskiMapOne_def]
  ring

/-- Functional equation $F_{1/2}(1 - x) = 1 - F_{1/2}(x)$ for the symmetric Minkowski RFI pair
(Section 3.3 of Mitrea–Sterk). -/
theorem escapeProb_minkowski_half_one_sub (x : ℝ) :
    escapeProb minkowskiMapZero minkowskiMapOne (1 / 2) (1 - x) =
      1 - escapeProb minkowskiMapZero minkowskiMapOne (1 / 2) x := by
  have h := isRfiPair_minkowski.escapeProb_one_sub (p := 1 / 2) isSymmetricRfiPair_minkowski
    (by norm_num) (by norm_num) x
  norm_num at h
  exact h

/-- Functional equation $F_{1/2}(x / (x + 1)) = F_{1/2}(x) / 2$ on $[0, 1]$ for the symmetric
Minkowski RFI pair (Section 3.3 of Mitrea–Sterk). -/
theorem escapeProb_minkowski_half_div_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    escapeProb minkowskiMapZero minkowskiMapOne (1 / 2) (x / (x + 1)) =
      escapeProb minkowskiMapZero minkowskiMapOne (1 / 2) x / 2 := by
  rcases isRfiPair_minkowski.exists_params with
    ⟨a, b, s, ha0, hab, hb1, hs, hf00, hf0a, hf1b, hf11, hf0_le, hf0_ge, hf1_le, hf1_ge⟩
  have ha_eq : a = 1 / 2 :=
    isRfiPair_minkowski.strictMono_zero.injective (hf0a.trans minkowskiMapZero_half.symm)
  subst ha_eq
  have hy0 : 0 ≤ x / (x + 1) := div_nonneg hx0 (by linarith)
  have hy1 : x / (x + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hfy : minkowskiMapZero (x / (x + 1)) = x := by
    rw [minkowskiMapZero_of_mem_Icc hy0 hy1]
    have hx1' : x + 1 ≠ 0 := by linarith
    field_simp; ring
  have heq := isRfiPair_minkowski.escapeProb_eq_mul_of_map_zero (p := 1 / 2)
    (by norm_num) (by norm_num)
    ⟨ha0, hab, hb1, hs, hf00, hf0a, hf1b, hf11, hf0_le, hf0_ge, hf1_le, hf1_ge⟩
    ⟨hy0, hy1⟩ hfy
  linarith

/-! ### Stern–Brocot / Farey binary tree and Minkowski's question mark function -/

private def sternBrocotStep : (ℕ × ℕ) × (ℕ × ℕ) → List Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | I, [] => I
  | ((p, q), (r, s)), false :: l => sternBrocotStep ((p, q), (p + r, q + s)) l
  | ((p, q), (r, s)), true :: l => sternBrocotStep ((p + r, q + s), (r, s)) l

private def dyadicStep : ℚ × ℚ → List Bool → ℚ × ℚ
  | I, [] => I
  | (u, v), false :: l => dyadicStep (u, (u + v) / 2) l
  | (u, v), true :: l => dyadicStep ((u + v) / 2, v) l

/-- Stern–Brocot / Farey rational mediant associated with a binary path `l : List Bool` starting
from $[0/1, 1/1]$, branching left to $[p/q, (p+r)/(q+s)]$ on `false` and right to
$[(p+r)/(q+s), r/s]$ on `true`. -/
def sternBrocotRat (l : List Bool) : ℚ :=
  let ((p, q), (r, s)) := sternBrocotStep ((0, 1), (1, 1)) l
  ((p + r : ℕ) : ℚ) / ((q + s : ℕ) : ℚ)

/-- Dyadic rational midpoint associated with a binary path `l : List Bool` starting from $[0, 1]$,
branching left to $[u, (u+v)/2]$ on `false` and right to $[(u+v)/2, v]$ on `true`. -/
def dyadicRat (l : List Bool) : ℚ :=
  let (u, v) := dyadicStep (0, 1) l
  (u + v) / 2

@[simp]
lemma sternBrocotRat_nil : sternBrocotRat [] = 1 / 2 := by
  unfold sternBrocotRat sternBrocotStep; norm_num

@[simp]
lemma dyadicRat_nil : dyadicRat [] = 1 / 2 := by
  unfold dyadicRat dyadicStep; norm_num

private def sternBrocotLeft (l : List Bool) : ℚ :=
  let ((p, q), _) := sternBrocotStep ((0, 1), (1, 1)) l
  (p : ℚ) / (q : ℚ)

private def sternBrocotRight (l : List Bool) : ℚ :=
  let (_, (r, s)) := sternBrocotStep ((0, 1), (1, 1)) l
  (r : ℚ) / (s : ℚ)

private def dyadicLeft (l : List Bool) : ℚ := (dyadicStep (0, 1) l).1
private def dyadicRight (l : List Bool) : ℚ := (dyadicStep (0, 1) l).2

private def FareyValid : (ℕ × ℕ) × (ℕ × ℕ) → Prop
  | ((p, q), (r, s)) => p * s + 1 = q * r ∧ 0 < q ∧ 0 < s ∧ p ≤ q ∧ r ≤ s

private lemma fareyValid_root : FareyValid ((0, 1), (1, 1)) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma fareyValid_left {p q r s : ℕ} (h : FareyValid ((p, q), (r, s))) :
    FareyValid ((p, q), (p + r, q + s)) := by
  rcases h with ⟨hdet, hq, hs, hpq, hrs⟩
  refine ⟨?_, hq, by omega, hpq, by omega⟩
  calc p * (q + s) + 1 = p * q + (p * s + 1) := by ring
    _ = p * q + q * r := by rw [hdet]
    _ = q * (p + r) := by ring

private lemma fareyValid_right {p q r s : ℕ} (h : FareyValid ((p, q), (r, s))) :
    FareyValid ((p + r, q + s), (r, s)) := by
  rcases h with ⟨hdet, hq, hs, hpq, hrs⟩
  refine ⟨?_, by omega, hs, by omega, hrs⟩
  calc (p + r) * s + 1 = (p * s + 1) + r * s := by ring
    _ = q * r + r * s := by rw [hdet]
    _ = (q + s) * r := by ring

private lemma fareyValid_sternBrocotStep :
    ∀ (l : List Bool) (I : (ℕ × ℕ) × (ℕ × ℕ)),
      FareyValid I → FareyValid (sternBrocotStep I l)
  | [], _, h => h
  | false :: l, ((_, _), (_, _)), h => fareyValid_sternBrocotStep l _ (fareyValid_left h)
  | true :: l, ((_, _), (_, _)), h => fareyValid_sternBrocotStep l _ (fareyValid_right h)

private lemma sternBrocotStep_denom_lower :
    ∀ (l : List Bool) (I : (ℕ × ℕ) × (ℕ × ℕ)),
      0 < I.1.2 → 0 < I.2.2 →
      I.1.2 + I.2.2 + l.length ≤ (sternBrocotStep I l).1.2 + (sternBrocotStep I l).2.2
  | [], _, _, _ => by simp [sternBrocotStep]
  | false :: l, ((p, q), (r, s)), hq, hs => by
      dsimp at hq hs
      have h := sternBrocotStep_denom_lower l ((p, q), (p + r, q + s)) hq (Nat.add_pos_left hq s)
      dsimp [sternBrocotStep] at h ⊢; omega
  | true :: l, ((p, q), (r, s)), hq, hs => by
      dsimp at hq hs
      have h := sternBrocotStep_denom_lower l ((p + r, q + s), (r, s)) (Nat.add_pos_right q hs) hs
      dsimp [sternBrocotStep] at h ⊢; omega

private lemma sternBrocot_bounds (l : List Bool) :
    0 ≤ sternBrocotLeft l ∧ sternBrocotLeft l < sternBrocotRat l ∧
    sternBrocotRat l < sternBrocotRight l ∧ sternBrocotRight l ≤ 1 ∧
    sternBrocotRight l - sternBrocotLeft l ≤ 1 / ((l.length : ℚ) + 1) := by
  have hv := fareyValid_sternBrocotStep l ((0, 1), (1, 1)) fareyValid_root
  have hden := sternBrocotStep_denom_lower l ((0, 1), (1, 1)) (by norm_num) (by norm_num)
  unfold sternBrocotLeft sternBrocotRat sternBrocotRight
  rcases hstep : sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨p, q⟩, ⟨r, s⟩⟩
  rw [hstep] at hv hden
  rcases hv with ⟨hdet, hq, hs, hpq, hrs⟩
  dsimp at hden
  have hq' : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hs' : (0 : ℚ) < s := Nat.cast_pos.mpr hs
  have hqs' : (0 : ℚ) < ((q + s : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdet' : (p : ℚ) * s + 1 = q * r := by exact_mod_cast hdet
  refine ⟨div_nonneg (Nat.cast_nonneg p) hq'.le, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hq' hqs']; push_cast; nlinarith
  · rw [div_lt_div_iff₀ hqs' hs']; push_cast; nlinarith
  · rw [div_le_one hs']; exact Nat.cast_le.mpr hrs
  · have hsub : (r : ℚ) / s - (p : ℚ) / q = 1 / ((q : ℚ) * s) := by
      rw [div_sub_div _ _ hs'.ne' hq'.ne']; congr 1 <;> linarith
    rw [hsub]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 1 ≤ q := hq
    have h2 : 1 ≤ s := hs
    have hprod : l.length + 1 ≤ q * s := by nlinarith
    exact_mod_cast hprod

private lemma dyadicStep_gap :
    ∀ (l : List Bool) (I : ℚ × ℚ),
      (dyadicStep I l).2 - (dyadicStep I l).1 = (I.2 - I.1) * (1 / 2 : ℚ) ^ l.length
  | [], I => by simp [dyadicStep]
  | false :: l, (u, v) => by rw [dyadicStep, dyadicStep_gap l]; dsimp; rw [pow_succ]; ring
  | true :: l, (u, v) => by rw [dyadicStep, dyadicStep_gap l]; dsimp; rw [pow_succ]; ring

private lemma dyadic_bounds (l : List Bool) :
    0 ≤ dyadicLeft l ∧ dyadicLeft l < dyadicRat l ∧
    dyadicRat l < dyadicRight l ∧ dyadicRight l ≤ 1 ∧
    dyadicRight l - dyadicLeft l = (1 / 2 : ℚ) ^ l.length := by
  have hgap := dyadicStep_gap l (0, 1)
  have hmon : ∀ (k : List Bool) (I : ℚ × ℚ),
      I.1 ≤ I.2 → I.1 ≤ (dyadicStep I k).1 ∧ (dyadicStep I k).1 ≤ (dyadicStep I k).2 ∧
        (dyadicStep I k).2 ≤ I.2 := by
    intro k
    induction k with
    | nil => intro I hI; exact ⟨le_refl _, hI, le_refl _⟩
    | cons b k ih =>
      intro I hI; rcases I with ⟨u, v⟩; dsimp at hI
      cases b
      · obtain ⟨h1, h2, h3⟩ := ih (u, (u + v) / 2) (by linarith)
        dsimp [dyadicStep] at h1 h2 h3 ⊢; exact ⟨h1, h2, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := ih ((u + v) / 2, v) (by linarith)
        dsimp [dyadicStep] at h1 h2 h3 ⊢; exact ⟨by linarith, h2, h3⟩
  obtain ⟨h0, h12, h1⟩ := hmon l (0, 1) zero_le_one
  unfold dyadicLeft dyadicRat dyadicRight
  rcases hstep : dyadicStep (0, 1) l with ⟨u, v⟩
  rw [hstep] at h0 h12 h1 hgap; dsimp at h0 h12 h1 hgap
  have hlt : u < v := by
    have hp : (0 : ℚ) < (1 / 2 : ℚ) ^ l.length := by positivity
    linarith
  refine ⟨h0, by linarith, by linarith, h1, by linarith⟩

private lemma sternBrocotStep_false_aux :
    ∀ (l : List Bool) (p q r s : ℕ),
      sternBrocotStep ((p, p + q), (r, r + s)) l =
        let ((a, b), (c, d)) := sternBrocotStep ((p, q), (r, s)) l
        ((a, a + b), (c, c + d))
  | [], _, _, _, _ => rfl
  | false :: l, p, q, r, s => by
      dsimp [sternBrocotStep]
      have h := sternBrocotStep_false_aux l p q (p + r) (q + s)
      rw [show (p + r) + (q + s) = (p + q) + (r + s) by ring] at h; exact h
  | true :: l, p, q, r, s => by
      dsimp [sternBrocotStep]
      have h := sternBrocotStep_false_aux l (p + r) (q + s) r s
      rw [show (p + r) + (q + s) = (p + q) + (r + s) by ring] at h; exact h

private lemma sternBrocotRat_cons_false (l : List Bool) :
    sternBrocotRat (false :: l) = sternBrocotRat l / (sternBrocotRat l + 1) := by
  unfold sternBrocotRat; dsimp [sternBrocotStep]
  have h := sternBrocotStep_false_aux l 0 1 1 1; dsimp at h; rw [h]
  have hv := fareyValid_sternBrocotStep l ((0, 1), (1, 1)) fareyValid_root
  rcases hstep : sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [hstep] at hv; rcases hv with ⟨_, hb, hd, _, _⟩; dsimp
  have hbd : (0 : ℚ) < ((b + d : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  push_cast; field_simp; ring

private lemma sternBrocotStep_map_not :
    ∀ (l : List Bool) (p q r s : ℕ), p ≤ q → r ≤ s →
      sternBrocotStep ((s - r, s), (q - p, q)) (l.map (! ·)) =
        let ((a, b), (c, d)) := sternBrocotStep ((p, q), (r, s)) l
        ((d - c, d), (b - a, b))
  | [], _, _, _, _, _, _ => rfl
  | false :: l, p, q, r, s, hpq, hrs => by
      simp only [List.map_cons, Bool.not_false, sternBrocotStep]
      have h := sternBrocotStep_map_not l p q (p + r) (q + s) hpq (by omega)
      have hsub : (q + s) - (p + r) = (s - r) + (q - p) := by omega
      rw [← hsub, Nat.add_comm s q]; exact h
  | true :: l, p, q, r, s, hpq, hrs => by
      simp only [List.map_cons, Bool.not_true, sternBrocotStep]
      have h := sternBrocotStep_map_not l (p + r) (q + s) r s (by omega) hrs
      have hsub : (q + s) - (p + r) = (s - r) + (q - p) := by omega
      rw [← hsub, Nat.add_comm s q]; exact h

private lemma sternBrocotRat_map_not (l : List Bool) :
    sternBrocotRat (l.map (! ·)) = 1 - sternBrocotRat l := by
  unfold sternBrocotRat
  have h := sternBrocotStep_map_not l 0 1 1 1 (by norm_num) (by norm_num)
  dsimp at h; rw [h]
  have hv := fareyValid_sternBrocotStep l ((0, 1), (1, 1)) fareyValid_root
  rcases hstep : sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [hstep] at hv; rcases hv with ⟨_, hb, hd, hab, hcd⟩; dsimp
  have hbd : (0 : ℚ) < ((b + d : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  push_cast [hab, hcd]; field_simp; ring

private lemma dyadicStep_half :
    ∀ (l : List Bool) (u v : ℚ),
      dyadicStep (u / 2, v / 2) l =
        let (a, b) := dyadicStep (u, v) l
        (a / 2, b / 2)
  | [], _, _ => rfl
  | false :: l, u, v => by
      dsimp [dyadicStep]
      have h := dyadicStep_half l u ((u + v) / 2)
      rw [show (u / 2 + v / 2) / 2 = ((u + v) / 2) / 2 by ring]; exact h
  | true :: l, u, v => by
      dsimp [dyadicStep]
      have h := dyadicStep_half l ((u + v) / 2) v
      rw [show (u / 2 + v / 2) / 2 = ((u + v) / 2) / 2 by ring]; exact h

private lemma dyadicRat_cons_false (l : List Bool) :
    dyadicRat (false :: l) = dyadicRat l / 2 := by
  unfold dyadicRat; dsimp [dyadicStep]
  have h := dyadicStep_half l 0 1; norm_num at h ⊢; rw [h]
  rcases dyadicStep (0, 1) l with ⟨a, b⟩; dsimp; ring

private lemma dyadicStep_map_not :
    ∀ (l : List Bool) (u v : ℚ),
      dyadicStep (1 - v, 1 - u) (l.map (! ·)) =
        let (a, b) := dyadicStep (u, v) l
        (1 - b, 1 - a)
  | [], _, _ => rfl
  | false :: l, u, v => by
      simp only [List.map_cons, Bool.not_false, dyadicStep]
      have h := dyadicStep_map_not l u ((u + v) / 2)
      rw [show (1 - v + (1 - u)) / 2 = 1 - (u + v) / 2 by ring]; exact h
  | true :: l, u, v => by
      simp only [List.map_cons, Bool.not_true, dyadicStep]
      have h := dyadicStep_map_not l ((u + v) / 2) v
      rw [show (1 - v + (1 - u)) / 2 = 1 - (u + v) / 2 by ring]; exact h

private lemma dyadicRat_map_not (l : List Bool) :
    dyadicRat (l.map (! ·)) = 1 - dyadicRat l := by
  unfold dyadicRat
  have h := dyadicStep_map_not l 0 1; norm_num at h ⊢; rw [h]
  rcases dyadicStep (0, 1) l with ⟨a, b⟩; dsimp; ring

private lemma sternBrocotRat_cons_true (l : List Bool) :
    sternBrocotRat (true :: l) =
      1 - sternBrocotRat (l.map (! ·)) / (sternBrocotRat (l.map (! ·)) + 1) := by
  have h := sternBrocotRat_map_not (false :: l.map (! ·))
  simp only [List.map_cons, Bool.not_false, List.map_map, Function.comp_def,
    Bool.not_not, List.map_id'] at h
  exact h.trans (by rw [sternBrocotRat_cons_false])

private lemma dyadicRat_cons_true (l : List Bool) :
    dyadicRat (true :: l) = 1 - dyadicRat (l.map (! ·)) / 2 := by
  have h := dyadicRat_map_not (false :: l.map (! ·))
  simp only [List.map_cons, Bool.not_false, List.map_map, Function.comp_def,
    Bool.not_not, List.map_id'] at h
  exact h.trans (by rw [dyadicRat_cons_false])

private lemma sternBrocotRat_cons_false_lt_half (l : List Bool) :
    sternBrocotRat (false :: l) < 1 / 2 := by
  rw [sternBrocotRat_cons_false]
  obtain ⟨_, h0, _, _, _⟩ := sternBrocot_bounds l
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma half_lt_sternBrocotRat_cons_true (l : List Bool) :
    1 / 2 < sternBrocotRat (true :: l) := by
  rw [sternBrocotRat_cons_true]
  have h := sternBrocotRat_cons_false_lt_half (l.map (! ·))
  rw [sternBrocotRat_cons_false] at h; linarith

private lemma dyadicRat_cons_false_lt_half (l : List Bool) :
    dyadicRat (false :: l) < 1 / 2 := by
  rw [dyadicRat_cons_false]; obtain ⟨_, h0, _, _, _⟩ := dyadic_bounds l; linarith

private lemma half_lt_dyadicRat_cons_true (l : List Bool) :
    1 / 2 < dyadicRat (true :: l) := by
  rw [dyadicRat_cons_true]; obtain ⟨_, h0, _, _, _⟩ := dyadic_bounds (l.map (! ·)); linarith

private lemma sternBrocotRat_lt_iff_dyadicRat_lt :
    ∀ (l₁ l₂ : List Bool),
      sternBrocotRat l₁ < sternBrocotRat l₂ ↔ dyadicRat l₁ < dyadicRat l₂
  | [], [] => by simp
  | [], false :: k =>
      ⟨fun h ↦ False.elim (not_lt_of_gt (sternBrocotRat_cons_false_lt_half k) (by simpa using h)),
       fun h ↦ False.elim (not_lt_of_gt (dyadicRat_cons_false_lt_half k) (by simpa using h))⟩
  | [], true :: k =>
      ⟨fun _ ↦ by simpa using half_lt_dyadicRat_cons_true k,
       fun _ ↦ by simpa using half_lt_sternBrocotRat_cons_true k⟩
  | false :: k, [] =>
      ⟨fun _ ↦ by simpa using dyadicRat_cons_false_lt_half k,
       fun _ ↦ by simpa using sternBrocotRat_cons_false_lt_half k⟩
  | true :: k, [] =>
      ⟨fun h ↦ False.elim (not_lt_of_gt (half_lt_sternBrocotRat_cons_true k) (by simpa using h)),
       fun h ↦ False.elim (not_lt_of_gt (half_lt_dyadicRat_cons_true k) (by simpa using h))⟩
  | false :: k₁, true :: k₂ =>
      ⟨fun _ ↦ lt_trans (dyadicRat_cons_false_lt_half k₁) (half_lt_dyadicRat_cons_true k₂),
       fun _ ↦ lt_trans (sternBrocotRat_cons_false_lt_half k₁)
         (half_lt_sternBrocotRat_cons_true k₂)⟩
  | true :: k₁, false :: k₂ =>
      ⟨fun h ↦ False.elim (not_lt_of_gt (lt_trans (sternBrocotRat_cons_false_lt_half k₂)
         (half_lt_sternBrocotRat_cons_true k₁)) h),
       fun h ↦ False.elim (not_lt_of_gt (lt_trans (dyadicRat_cons_false_lt_half k₂)
         (half_lt_dyadicRat_cons_true k₁)) h)⟩
  | false :: k₁, false :: k₂ => by
      rw [sternBrocotRat_cons_false, sternBrocotRat_cons_false,
        dyadicRat_cons_false, dyadicRat_cons_false]
      obtain ⟨_, ha0, _, _, _⟩ := sternBrocot_bounds k₁
      obtain ⟨_, hb0, _, _, _⟩ := sternBrocot_bounds k₂
      have hdiv : sternBrocotRat k₁ / (sternBrocotRat k₁ + 1) <
          sternBrocotRat k₂ / (sternBrocotRat k₂ + 1) ↔ sternBrocotRat k₁ < sternBrocotRat k₂ := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        constructor <;> intro h <;> linarith
      rw [hdiv, sternBrocotRat_lt_iff_dyadicRat_lt k₁ k₂]
      constructor <;> intro h <;> linarith
  | true :: k₁, true :: k₂ => by
      rw [sternBrocotRat_cons_true, sternBrocotRat_cons_true,
        dyadicRat_cons_true, dyadicRat_cons_true]
      obtain ⟨_, ha0, _, _, _⟩ := sternBrocot_bounds (k₁.map (! ·))
      obtain ⟨_, hb0, _, _, _⟩ := sternBrocot_bounds (k₂.map (! ·))
      have hdiv : sternBrocotRat (k₂.map (! ·)) / (sternBrocotRat (k₂.map (! ·)) + 1) <
          sternBrocotRat (k₁.map (! ·)) / (sternBrocotRat (k₁.map (! ·)) + 1) ↔
            sternBrocotRat (k₂.map (! ·)) < sternBrocotRat (k₁.map (! ·)) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        constructor <;> intro h <;> linarith
      have ih := sternBrocotRat_lt_iff_dyadicRat_lt (k₂.map (! ·)) (k₁.map (! ·))
      constructor
      · intro hlt; have h2 := ih.mp (hdiv.mp (by linarith)); linarith
      · intro hlt; have h1 := hdiv.mpr (ih.mpr (by linarith)); linarith
termination_by l₁ l₂ => l₁.length + l₂.length

private lemma sternBrocotRat_le_iff_dyadicRat_le (l₁ l₂ : List Bool) :
    sternBrocotRat l₁ ≤ sternBrocotRat l₂ ↔ dyadicRat l₁ ≤ dyadicRat l₂ := by
  rw [← not_lt, ← not_lt, sternBrocotRat_lt_iff_dyadicRat_lt]

private lemma sternBrocotStep_append (l k : List Bool) (I : (ℕ × ℕ) × (ℕ × ℕ)) :
    sternBrocotStep I (l ++ k) = sternBrocotStep (sternBrocotStep I l) k := by
  induction l generalizing I with
  | nil => rfl
  | cons b l ih => rcases I with ⟨⟨p, q⟩, ⟨r, s⟩⟩; cases b <;> exact ih _

private lemma dyadicStep_append (l k : List Bool) (I : ℚ × ℚ) :
    dyadicStep I (l ++ k) = dyadicStep (dyadicStep I l) k := by
  induction l generalizing I with
  | nil => rfl
  | cons b l ih => rcases I with ⟨u, v⟩; cases b <;> exact ih _

private lemma sternBrocotLeft_append_false (l : List Bool) :
    sternBrocotLeft (l ++ [false]) = sternBrocotLeft l := by
  unfold sternBrocotLeft; rw [sternBrocotStep_append]
  rcases sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨p, q⟩, ⟨r, s⟩⟩; rfl

private lemma sternBrocotRight_append_false (l : List Bool) :
    sternBrocotRight (l ++ [false]) = sternBrocotRat l := by
  unfold sternBrocotRight sternBrocotRat; rw [sternBrocotStep_append]
  rcases sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨p, q⟩, ⟨r, s⟩⟩; rfl

private lemma sternBrocotLeft_append_true (l : List Bool) :
    sternBrocotLeft (l ++ [true]) = sternBrocotRat l := by
  unfold sternBrocotLeft sternBrocotRat; rw [sternBrocotStep_append]
  rcases sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨p, q⟩, ⟨r, s⟩⟩; rfl

private lemma sternBrocotRight_append_true (l : List Bool) :
    sternBrocotRight (l ++ [true]) = sternBrocotRight l := by
  unfold sternBrocotRight; rw [sternBrocotStep_append]
  rcases sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨p, q⟩, ⟨r, s⟩⟩; rfl

private lemma dyadicLeft_append_false (l : List Bool) :
    dyadicLeft (l ++ [false]) = dyadicLeft l := by
  unfold dyadicLeft; rw [dyadicStep_append]; rcases dyadicStep (0, 1) l with ⟨u, v⟩; rfl

private lemma dyadicRight_append_false (l : List Bool) :
    dyadicRight (l ++ [false]) = dyadicRat l := by
  unfold dyadicRight dyadicRat; rw [dyadicStep_append]; rcases dyadicStep (0, 1) l with ⟨u, v⟩; rfl

private lemma dyadicLeft_append_true (l : List Bool) :
    dyadicLeft (l ++ [true]) = dyadicRat l := by
  unfold dyadicLeft dyadicRat; rw [dyadicStep_append]; rcases dyadicStep (0, 1) l with ⟨u, v⟩; rfl

private lemma dyadicRight_append_true (l : List Bool) :
    dyadicRight (l ++ [true]) = dyadicRight l := by
  unfold dyadicRight; rw [dyadicStep_append]; rcases dyadicStep (0, 1) l with ⟨u, v⟩; rfl

private lemma sternBrocot_cover (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ l : List Bool, l.length = n ∧
      (sternBrocotLeft l : ℝ) ≤ z ∧ z ≤ (sternBrocotRight l : ℝ) := by
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_, ?_⟩
    · unfold sternBrocotLeft sternBrocotStep; simpa using hz0
    · unfold sternBrocotRight sternBrocotStep; simpa using hz1
  | succ m ih =>
    obtain ⟨l, hlen, hl, hr⟩ := ih
    by_cases hz : z ≤ (sternBrocotRat l : ℝ)
    · refine ⟨l ++ [false], by simp [hlen], ?_, ?_⟩
      · rw [sternBrocotLeft_append_false]; exact hl
      · rw [sternBrocotRight_append_false]; exact hz
    · push Not at hz
      refine ⟨l ++ [true], by simp [hlen], ?_, ?_⟩
      · rw [sternBrocotLeft_append_true]; exact hz.le
      · rw [sternBrocotRight_append_true]; exact hr

private lemma exists_sternBrocotRat_between {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    ∃ l : List Bool, x < (sternBrocotRat l : ℝ) ∧ (sternBrocotRat l : ℝ) < y := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (y - x) / 2 by linarith)
  let z := (x + y) / 2
  obtain ⟨l, hlen, hl, hr⟩ := sternBrocot_cover n (show 0 ≤ z by dsimp [z]; linarith)
    (show z ≤ 1 by dsimp [z]; linarith)
  obtain ⟨_, hlt1, hlt2, _, hgap⟩ := sternBrocot_bounds l
  have hgapR : (sternBrocotRight l : ℝ) - (sternBrocotLeft l : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    have hgap' : ((sternBrocotRight l - sternBrocotLeft l : ℚ) : ℝ) ≤
        ((1 / ((l.length : ℚ) + 1) : ℚ) : ℝ) := by exact_mod_cast hgap
    push_cast [hlen] at hgap'; exact hgap'
  have hm1 : (sternBrocotLeft l : ℝ) < (sternBrocotRat l : ℝ) := by exact_mod_cast hlt1
  have hm2 : (sternBrocotRat l : ℝ) < (sternBrocotRight l : ℝ) := by exact_mod_cast hlt2
  refine ⟨l, ?_, ?_⟩ <;> dsimp [z] at hl hr <;> linarith

private lemma exists_dyadicRat_between {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    ∃ l : List Bool, x < (dyadicRat l : ℝ) ∧ (dyadicRat l : ℝ) < y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (y - x) / 2 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let z := (x + y) / 2
  have hcov : ∀ m : ℕ, ∃ l : List Bool, l.length = m ∧
      (dyadicLeft l : ℝ) ≤ z ∧ z ≤ (dyadicRight l : ℝ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], rfl, ?_, ?_⟩
      · unfold dyadicLeft dyadicStep; dsimp [z]; norm_num; linarith
      · unfold dyadicRight dyadicStep; dsimp [z]; norm_num; linarith
    | succ d ih =>
      obtain ⟨l, hlen, hl, hr⟩ := ih
      by_cases hz : z ≤ (dyadicRat l : ℝ)
      · refine ⟨l ++ [false], by simp [hlen], ?_, ?_⟩
        · rw [dyadicLeft_append_false]; exact hl
        · rw [dyadicRight_append_false]; exact hz
      · push Not at hz
        refine ⟨l ++ [true], by simp [hlen], ?_, ?_⟩
        · rw [dyadicLeft_append_true]; exact hz.le
        · rw [dyadicRight_append_true]; exact hr
  obtain ⟨l, hlen, hl, hr⟩ := hcov n
  obtain ⟨_, hlt1, hlt2, _, hgap⟩ := dyadic_bounds l
  have hgapR : (dyadicRight l : ℝ) - (dyadicLeft l : ℝ) = (1 / 2 : ℝ) ^ n := by
    have hgap' : ((dyadicRight l - dyadicLeft l : ℚ) : ℝ) =
        (((1 / 2 : ℚ) ^ l.length : ℚ) : ℝ) := congrArg (fun q : ℚ ↦ (q : ℝ)) hgap
    push_cast [hlen] at hgap'; exact hgap'
  have hm1 : (dyadicLeft l : ℝ) < (dyadicRat l : ℝ) := by exact_mod_cast hlt1
  have hm2 : (dyadicRat l : ℝ) < (dyadicRight l : ℝ) := by exact_mod_cast hlt2
  refine ⟨l, ?_, ?_⟩ <;> dsimp [z] at hl hr <;> linarith

private def minkowskiLowerSet (x : ℝ) : Set ℝ :=
  insert (0 : ℝ) {y | ∃ l : List Bool, (sternBrocotRat l : ℝ) ≤ x ∧ y = (dyadicRat l : ℝ)}

/-- Minkowski's question mark function $? : \mathbb{R} \to \mathbb{R}$, defined on $[0, 1]$ as the
supremum of dyadic rationals corresponding to Stern–Brocot mediants $\le x$, and extended by $0$
on $(-\infty, 0]$ and $1$ on $[1, \infty)$. -/
noncomputable def minkowskiQuestionMark (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else sSup (insert (0 : ℝ)
    {y | ∃ l : List Bool, (sternBrocotRat l : ℝ) ≤ x ∧ y = (dyadicRat l : ℝ)})

lemma minkowskiQuestionMark_def (x : ℝ) :
    minkowskiQuestionMark x =
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else sSup (insert (0 : ℝ)
        {y | ∃ l : List Bool, (sternBrocotRat l : ℝ) ≤ x ∧ y = (dyadicRat l : ℝ)}) := by
  unfold minkowskiQuestionMark; rfl

private lemma minkowskiLowerSet_mem_le_one {x y : ℝ} (hy : y ∈ minkowskiLowerSet x) :
    y ≤ 1 := by
  rcases hy with rfl | ⟨l, _, rfl⟩
  · exact zero_le_one
  · obtain ⟨_, _, hlt, h1, _⟩ := dyadic_bounds l
    exact_mod_cast le_trans hlt.le h1

private lemma minkowskiLowerSet_bddAbove (x : ℝ) : BddAbove (minkowskiLowerSet x) :=
  ⟨1, fun _ hy ↦ minkowskiLowerSet_mem_le_one hy⟩

/-- Minkowski's question mark function vanishes on $(-\infty, 0]$. -/
theorem minkowskiQuestionMark_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    minkowskiQuestionMark x = 0 := by
  rw [minkowskiQuestionMark_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

/-- Minkowski's question mark function equals $1$ on $[1, \infty)$. -/
theorem minkowskiQuestionMark_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    minkowskiQuestionMark x = 1 := by
  rw [minkowskiQuestionMark_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

/-- Boundary value $?(0) = 0$. -/
@[simp]
theorem minkowskiQuestionMark_zero : minkowskiQuestionMark 0 = 0 :=
  minkowskiQuestionMark_of_nonpos (le_refl 0)

/-- Boundary value $?(1) = 1$. -/
@[simp]
theorem minkowskiQuestionMark_one : minkowskiQuestionMark 1 = 1 :=
  minkowskiQuestionMark_of_one_le (le_refl 1)

private lemma minkowskiQuestionMark_eq_sSup_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestionMark x = sSup (minkowskiLowerSet x) := by
  rcases eq_or_lt_of_le hx0 with rfl | h0
  · rw [minkowskiQuestionMark_zero]
    have hset : minkowskiLowerSet 0 = {0} := by
      ext y
      simp only [minkowskiLowerSet, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff,
        or_iff_left_iff_imp]
      rintro ⟨l, hl, _⟩
      obtain ⟨hL0, hlt, _, _, _⟩ := sternBrocot_bounds l
      have hpos : (0 : ℝ) < (sternBrocotRat l : ℝ) := by exact_mod_cast lt_of_le_of_lt hL0 hlt
      linarith
    rw [hset, csSup_singleton]
  · rcases eq_or_lt_of_le hx1 with rfl | h1
    · rw [minkowskiQuestionMark_one]
      refine le_antisymm ?_ (csSup_le ⟨0, Or.inl rfl⟩ fun _ hy ↦ minkowskiLowerSet_mem_le_one hy)
      have htend : Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [sub_zero] at htend
      refine le_of_tendsto' htend fun n ↦ ?_
      let l := List.replicate n true
      have hmem : (dyadicRat l : ℝ) ∈ minkowskiLowerSet 1 := by
        refine Or.inr ⟨l, ?_, rfl⟩
        obtain ⟨_, _, hlt, hR1, _⟩ := sternBrocot_bounds l
        exact_mod_cast le_trans hlt.le hR1
      have hR : dyadicRight l = 1 := by
        have hrep : ∀ m : ℕ, dyadicStep (0, 1) (List.replicate m true) =
            (1 - (1 / 2 : ℚ) ^ m, 1) := by
          intro m
          induction m with
          | zero => simp [dyadicStep]
          | succ d ih =>
            rw [List.replicate_succ', dyadicStep_append, ih]
            dsimp [dyadicStep]; rw [pow_succ]; congr 1; ring
        unfold dyadicRight; rw [hrep n]
      obtain ⟨_, hlt1, _, _, hgap⟩ := dyadic_bounds l
      have hlen : l.length = n := List.length_replicate
      have hge : 1 - (1 / 2 : ℝ) ^ n ≤ (dyadicRat l : ℝ) := by
        have hgap' : ((dyadicRight l - dyadicLeft l : ℚ) : ℝ) =
            (((1 / 2 : ℚ) ^ l.length : ℚ) : ℝ) := congrArg (fun q : ℚ ↦ (q : ℝ)) hgap
        have hR' : (dyadicRight l : ℝ) = 1 := by exact_mod_cast hR
        have hlt' : (dyadicLeft l : ℝ) < (dyadicRat l : ℝ) := by exact_mod_cast hlt1
        push_cast [hlen] at hgap'; linarith
      exact le_trans hge (le_csSup (minkowskiLowerSet_bddAbove 1) hmem)
    · rw [minkowskiQuestionMark_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
      rfl

private lemma minkowskiQuestionMark_nonneg (x : ℝ) : 0 ≤ minkowskiQuestionMark x := by
  by_cases hx0 : x ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos hx0]
  · by_cases hx1 : 1 ≤ x
    · rw [minkowskiQuestionMark_of_one_le hx1]; exact zero_le_one
    · rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc (by linarith) (by linarith)]
      exact le_csSup (minkowskiLowerSet_bddAbove x) (Or.inl rfl)

private lemma minkowskiQuestionMark_le_one (x : ℝ) : minkowskiQuestionMark x ≤ 1 := by
  by_cases hx0 : x ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos hx0]; exact zero_le_one
  · by_cases hx1 : 1 ≤ x
    · rw [minkowskiQuestionMark_of_one_le hx1]
    · rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc (by linarith) (by linarith)]
      exact csSup_le ⟨0, Or.inl rfl⟩ fun _ hy ↦ minkowskiLowerSet_mem_le_one hy

/-- Minkowski's question mark function is non-decreasing on $\mathbb{R}$. -/
theorem monotone_minkowskiQuestionMark : Monotone minkowskiQuestionMark := by
  intro x y hxy
  by_cases hy0 : y ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos (le_trans hxy hy0), minkowskiQuestionMark_of_nonpos hy0]
  · by_cases hx1 : 1 ≤ x
    · rw [minkowskiQuestionMark_of_one_le hx1, minkowskiQuestionMark_of_one_le (le_trans hx1 hxy)]
    · by_cases hx0 : x ≤ 0
      · rw [minkowskiQuestionMark_of_nonpos hx0]; exact minkowskiQuestionMark_nonneg y
      · by_cases hy1 : 1 ≤ y
        · rw [minkowskiQuestionMark_of_one_le hy1]; exact minkowskiQuestionMark_le_one x
        · rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc (by linarith) (by linarith),
            minkowskiQuestionMark_eq_sSup_of_mem_Icc (by linarith) (by linarith)]
          refine csSup_le_csSup (minkowskiLowerSet_bddAbove y) ⟨0, Or.inl rfl⟩ ?_
          rintro z (rfl | ⟨l, hl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨l, le_trans hl hxy, rfl⟩

/-- Minkowski's question mark function sends every Stern–Brocot rational mediant to the
corresponding dyadic rational midpoint. -/
@[simp]
theorem minkowskiQuestionMark_sternBrocotRat (l : List Bool) :
    minkowskiQuestionMark (sternBrocotRat l : ℝ) = (dyadicRat l : ℝ) := by
  obtain ⟨hL0, hlt1, hlt2, hR1, _⟩ := sternBrocot_bounds l
  have hx0 : (0 : ℝ) ≤ (sternBrocotRat l : ℝ) := by exact_mod_cast le_trans hL0 hlt1.le
  have hx1 : (sternBrocotRat l : ℝ) ≤ 1 := by exact_mod_cast le_trans hlt2.le hR1
  rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc hx0 hx1]
  refine le_antisymm ?_ (le_csSup (minkowskiLowerSet_bddAbove _) (Or.inr ⟨l, le_refl _, rfl⟩))
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro y (rfl | ⟨k, hk, rfl⟩)
  · obtain ⟨hd0, hdlt, _, _, _⟩ := dyadic_bounds l
    exact_mod_cast le_trans hd0 hdlt.le
  · have hk' : sternBrocotRat k ≤ sternBrocotRat l := by exact_mod_cast hk
    exact_mod_cast (sternBrocotRat_le_iff_dyadicRat_le k l).mp hk'

/-- Minkowski's question mark function is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_minkowskiQuestionMark : StrictMonoOn minkowskiQuestionMark (Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨l₁, hx1, hm1⟩ := exists_sternBrocotRat_between hx.1 (show x < (x + y) / 2 by linarith)
    (by linarith [hy.2])
  obtain ⟨l₂, hm2, hy2⟩ := exists_sternBrocotRat_between (show 0 ≤ (x + y) / 2 by linarith [hx.1])
    (show (x + y) / 2 < y by linarith) hy.2
  have hlt_sb : sternBrocotRat l₁ < sternBrocotRat l₂ := by exact_mod_cast lt_trans hm1 hm2
  have hlt_dy : (dyadicRat l₁ : ℝ) < (dyadicRat l₂ : ℝ) := by
    exact_mod_cast (sternBrocotRat_lt_iff_dyadicRat_lt l₁ l₂).mp hlt_sb
  calc minkowskiQuestionMark x
      ≤ minkowskiQuestionMark (sternBrocotRat l₁ : ℝ) := monotone_minkowskiQuestionMark hx1.le
    _ = (dyadicRat l₁ : ℝ) := minkowskiQuestionMark_sternBrocotRat l₁
    _ < (dyadicRat l₂ : ℝ) := hlt_dy
    _ = minkowskiQuestionMark (sternBrocotRat l₂ : ℝ) :=
        (minkowskiQuestionMark_sternBrocotRat l₂).symm
    _ ≤ minkowskiQuestionMark y := monotone_minkowskiQuestionMark hy2.le

/-- Functional equation $?(x / (x + 1)) = ?(x) / 2$ for $x \in [0, 1]$. -/
theorem minkowskiQuestionMark_div_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestionMark (x / (x + 1)) = minkowskiQuestionMark x / 2 := by
  have hy0 : 0 ≤ x / (x + 1) := div_nonneg hx0 (by linarith)
  have hy_half : x / (x + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc hy0 (by linarith),
    minkowskiQuestionMark_eq_sSup_of_mem_Icc hx0 hx1]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro w (rfl | ⟨k, hk, rfl⟩)
    · have h0 := le_csSup (minkowskiLowerSet_bddAbove x) (Or.inl rfl); linarith
    · cases k with
      | nil =>
        rw [sternBrocotRat_nil] at hk; rw [dyadicRat_nil]; push_cast at hk ⊢
        have hxeq : x = 1 := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)] at hk; linarith
        subst hxeq
        have h1 : 1 ≤ sSup (minkowskiLowerSet 1) := by
          rw [← minkowskiQuestionMark_eq_sSup_of_mem_Icc zero_le_one (le_refl 1),
            minkowskiQuestionMark_one]
        linarith
      | cons b l =>
        cases b
        · rw [sternBrocotRat_cons_false] at hk; rw [dyadicRat_cons_false]; push_cast at hk ⊢
          obtain ⟨hL0, hlt1, _, _, _⟩ := sternBrocot_bounds l
          have hs0 : (0 : ℝ) < (sternBrocotRat l : ℝ) := by exact_mod_cast lt_of_le_of_lt hL0 hlt1
          have hsl : (sternBrocotRat l : ℝ) ≤ x := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)] at hk; nlinarith
          have hle := le_csSup (minkowskiLowerSet_bddAbove x) (Or.inr ⟨l, hsl, rfl⟩)
          linarith
        · exfalso
          have h1' : ((1 / 2 : ℚ) : ℝ) < (sternBrocotRat (true :: l) : ℝ) :=
            Rat.cast_lt.mpr (half_lt_sternBrocotRat_cons_true l)
          norm_num at h1'; linarith
  · rw [div_le_iff₀ (by norm_num)]
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro y (rfl | ⟨l, hl, rfl⟩)
    · have h0 := le_csSup (minkowskiLowerSet_bddAbove (x / (x + 1))) (Or.inl rfl); linarith
    · obtain ⟨hL0, hlt1, _, _, _⟩ := sternBrocot_bounds l
      have hs0 : (0 : ℝ) ≤ (sternBrocotRat l : ℝ) := by exact_mod_cast le_trans hL0 hlt1.le
      have hfalse : (sternBrocotRat (false :: l) : ℝ) ≤ x / (x + 1) := by
        rw [sternBrocotRat_cons_false]; push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hle := le_csSup (minkowskiLowerSet_bddAbove _) (Or.inr ⟨false :: l, hfalse, rfl⟩)
      rw [dyadicRat_cons_false] at hle; push_cast at hle; linarith

private lemma minkowskiQuestionMark_endpoints :
    ∀ l : List Bool,
      minkowskiQuestionMark (sternBrocotLeft l : ℝ) = (dyadicLeft l : ℝ) ∧
      minkowskiQuestionMark (sternBrocotRight l : ℝ) = (dyadicRight l : ℝ) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    have hL : (sternBrocotLeft [] : ℝ) = 0 := by unfold sternBrocotLeft sternBrocotStep; norm_num
    have hR : (sternBrocotRight [] : ℝ) = 1 := by unfold sternBrocotRight sternBrocotStep; norm_num
    have hdL : (dyadicLeft [] : ℝ) = 0 := by unfold dyadicLeft dyadicStep; norm_num
    have hdR : (dyadicRight [] : ℝ) = 1 := by unfold dyadicRight dyadicStep; norm_num
    rw [hL, hR, hdL, hdR, minkowskiQuestionMark_zero, minkowskiQuestionMark_one]
    exact ⟨rfl, rfl⟩
  | append_singleton l b ih =>
    cases b
    · rw [sternBrocotLeft_append_false, sternBrocotRight_append_false,
        dyadicLeft_append_false, dyadicRight_append_false]
      exact ⟨ih.1, minkowskiQuestionMark_sternBrocotRat l⟩
    · rw [sternBrocotLeft_append_true, sternBrocotRight_append_true,
        dyadicLeft_append_true, dyadicRight_append_true]
      exact ⟨minkowskiQuestionMark_sternBrocotRat l, ih.2⟩

/-- Symmetry functional equation $?(1 - x) = 1 - ?(x)$ for all $x \in \mathbb{R}$. -/
theorem minkowskiQuestionMark_one_sub (x : ℝ) :
    minkowskiQuestionMark (1 - x) = 1 - minkowskiQuestionMark x := by
  by_cases hx0 : x ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos hx0, minkowskiQuestionMark_of_one_le (by linarith),
      sub_zero]
  · by_cases hx1 : 1 ≤ x
    · rw [minkowskiQuestionMark_of_one_le hx1, minkowskiQuestionMark_of_nonpos (by linarith),
        sub_self]
    · have hle : minkowskiQuestionMark (1 - x) + minkowskiQuestionMark x ≤ 1 := by
        by_contra hgt; push Not at hgt
        rw [minkowskiQuestionMark_eq_sSup_of_mem_Icc (by linarith) (by linarith)] at hgt
        obtain ⟨y, hy_mem, hy_gt⟩ := exists_lt_of_lt_csSup ⟨0, Or.inl rfl⟩
          (show 1 - minkowskiQuestionMark x < sSup (minkowskiLowerSet (1 - x)) by linarith)
        rcases hy_mem with rfl | ⟨l, hl, rfl⟩
        · linarith [minkowskiQuestionMark_le_one x]
        · have hl' : x ≤ (sternBrocotRat (l.map (! ·)) : ℝ) := by
            have hmap : (sternBrocotRat (l.map (! ·)) : ℝ) = 1 - (sternBrocotRat l : ℝ) := by
              exact_mod_cast sternBrocotRat_map_not l
            linarith
          have hmono := monotone_minkowskiQuestionMark hl'
          rw [minkowskiQuestionMark_sternBrocotRat] at hmono
          have hdmap : (dyadicRat (l.map (! ·)) : ℝ) = 1 - (dyadicRat l : ℝ) := by
            exact_mod_cast dyadicRat_map_not l
          linarith
      have hge : 1 ≤ minkowskiQuestionMark (1 - x) + minkowskiQuestionMark x := by
        have htend : Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [sub_zero] at htend
        refine le_of_tendsto' htend fun n ↦ ?_
        obtain ⟨l, hlen, hl, hr⟩ := sternBrocot_cover n (z := x) (by linarith) (by linarith)
        have hL_eq : sternBrocotLeft (l.map (! ·)) = 1 - sternBrocotRight l := by
          unfold sternBrocotLeft sternBrocotRight
          have h := sternBrocotStep_map_not l 0 1 1 1 (by norm_num) (by norm_num)
          dsimp at h; rw [h]
          have hv := fareyValid_sternBrocotStep l ((0, 1), (1, 1)) fareyValid_root
          rcases hstep : sternBrocotStep ((0, 1), (1, 1)) l with ⟨⟨a, b⟩, ⟨c, d⟩⟩
          rw [hstep] at hv; rcases hv with ⟨_, _, hd, _, hcd⟩; dsimp
          have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
          push_cast [hcd]; field_simp
        have hdL_eq : dyadicLeft (l.map (! ·)) = 1 - dyadicRight l := by
          unfold dyadicLeft dyadicRight
          have h := dyadicStep_map_not l 0 1; norm_num at h; rw [h]
        have h1 : (dyadicLeft l : ℝ) ≤ minkowskiQuestionMark x := by
          rw [← (minkowskiQuestionMark_endpoints l).1]; exact monotone_minkowskiQuestionMark hl
        have h2 : 1 - (dyadicRight l : ℝ) ≤ minkowskiQuestionMark (1 - x) := by
          have hdL_eq' : (dyadicLeft (l.map (! ·)) : ℝ) = 1 - (dyadicRight l : ℝ) := by
            exact_mod_cast hdL_eq
          have hL_eq' : (sternBrocotLeft (l.map (! ·)) : ℝ) =
              1 - (sternBrocotRight l : ℝ) := by
            exact_mod_cast hL_eq
          rw [← hdL_eq', ← (minkowskiQuestionMark_endpoints (l.map (! ·))).1, hL_eq']
          exact monotone_minkowskiQuestionMark (by linarith)
        obtain ⟨_, _, _, _, hgap⟩ := dyadic_bounds l
        have hgap' : (dyadicRight l : ℝ) - (dyadicLeft l : ℝ) = (1 / 2 : ℝ) ^ n := by
          have hg : ((dyadicRight l - dyadicLeft l : ℚ) : ℝ) =
              (((1 / 2 : ℚ) ^ l.length : ℚ) : ℝ) := congrArg (fun q : ℚ ↦ (q : ℝ)) hgap
          push_cast [hlen] at hg; exact hg
        linarith
      linarith

/-- Continuity of Minkowski's question mark function on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_minkowskiQuestionMark : Continuous minkowskiQuestionMark := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx_neg : x < 0
  · exact continuousAt_const.congr
      (EventuallyEq.symm (by filter_upwards [Iio_mem_nhds hx_neg] with z hz using
        minkowskiQuestionMark_of_nonpos hz.le))
  · push Not at hx_neg
    by_cases hx_gt1 : 1 < x
    · exact continuousAt_const.congr
        (EventuallyEq.symm (by filter_upwards [Ioi_mem_nhds hx_gt1] with z hz using
          minkowskiQuestionMark_of_one_le hz.le))
    · push Not at hx_gt1
      have hcont0 : ContinuousAt minkowskiQuestionMark 0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
        let l := List.replicate n false
        obtain ⟨_, hlt1, hlt2, _, _⟩ := sternBrocot_bounds l
        have hR_pos : (0 : ℝ) < (sternBrocotRight l : ℝ) := by
          have hL0 : sternBrocotLeft l = 0 := by
            have hrep : ∀ m : ℕ, sternBrocotStep ((0, 1), (1, 1)) (List.replicate m false) =
                ((0, 1), (1, m + 1)) := by
              intro m
              induction m with
              | zero => simp [sternBrocotStep]
              | succ d ih =>
                rw [List.replicate_succ', sternBrocotStep_append, ih]
                dsimp [sternBrocotStep]; ring_nf
            unfold sternBrocotLeft; rw [hrep n]; norm_num
          have hlt' : (sternBrocotLeft l : ℝ) < (sternBrocotRight l : ℝ) := by
            exact_mod_cast lt_trans hlt1 hlt2
          have hL0' : (sternBrocotLeft l : ℝ) = 0 := by exact_mod_cast hL0
          linarith
        refine ⟨(sternBrocotRight l : ℝ), hR_pos, fun {z} hz ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hz
        rw [Real.dist_eq, minkowskiQuestionMark_zero, sub_zero]
        by_cases hz0 : z ≤ 0
        · rw [minkowskiQuestionMark_of_nonpos hz0, abs_zero]; exact hε
        · push Not at hz0
          have hzR : z ≤ (sternBrocotRight l : ℝ) := (abs_lt.mp hz).2.le
          have hdR : dyadicRight l = (1 / 2 : ℚ) ^ n := by
            have hrep : ∀ m : ℕ, dyadicStep (0, 1) (List.replicate m false) =
                (0, (1 / 2 : ℚ) ^ m) := by
              intro m
              induction m with
              | zero => simp [dyadicStep]
              | succ d ih =>
                rw [List.replicate_succ', dyadicStep_append, ih]
                dsimp [dyadicStep]; rw [pow_succ]; ring_nf
            unfold dyadicRight; rw [hrep n]
          have hmono := monotone_minkowskiQuestionMark hzR
          rw [(minkowskiQuestionMark_endpoints l).2] at hmono
          have hdR' : (dyadicRight l : ℝ) = (1 / 2 : ℝ) ^ n := by
            have hdR'' : ((dyadicRight l : ℚ) : ℝ) = (((1 / 2 : ℚ) ^ n : ℚ) : ℝ) :=
              congrArg (fun q : ℚ ↦ (q : ℝ)) hdR
            push_cast at hdR''; exact hdR''
          rw [abs_of_nonneg (minkowskiQuestionMark_nonneg z)]
          linarith
      rcases eq_or_lt_of_le hx_neg with rfl | hx_pos
      · exact hcont0
      · rcases eq_or_lt_of_le hx_gt1 with rfl | hx_lt1
        · have heq : minkowskiQuestionMark = fun z : ℝ ↦ 1 - minkowskiQuestionMark (1 - z) := by
            funext z; rw [minkowskiQuestionMark_one_sub]; ring
          rw [heq]
          have h0' : ContinuousAt minkowskiQuestionMark (1 - 1) := by simpa using hcont0
          exact continuousAt_const.sub (h0'.comp (continuousAt_const.sub continuousAt_id))
        · rw [Metric.continuousAt_iff]
          intro ε hε
          have hqx0 : 0 < minkowskiQuestionMark x := by
            rw [← minkowskiQuestionMark_zero]
            exact strictMonoOn_minkowskiQuestionMark ⟨le_refl 0, zero_le_one⟩
              ⟨hx_pos.le, hx_lt1.le⟩ hx_pos
          have hqx1 : minkowskiQuestionMark x < 1 := by
            rw [← minkowskiQuestionMark_one]
            exact strictMonoOn_minkowskiQuestionMark ⟨hx_pos.le, hx_lt1.le⟩
              ⟨zero_le_one, le_refl 1⟩ hx_lt1
          let y₁ := max 0 (minkowskiQuestionMark x - ε / 2)
          let y₂ := min 1 (minkowskiQuestionMark x + ε / 2)
          obtain ⟨k₁, hk1_lo, hk1_hi⟩ := exists_dyadicRat_between
            (x := y₁) (y := minkowskiQuestionMark x)
            (le_max_left 0 _)
            (max_lt hqx0 (show minkowskiQuestionMark x - ε / 2 < minkowskiQuestionMark x by
              linarith))
            hqx1.le
          obtain ⟨k₂, hk2_lo, hk2_hi⟩ := exists_dyadicRat_between
            (x := minkowskiQuestionMark x) (y := y₂) hqx0.le
            (lt_min hqx1 (show minkowskiQuestionMark x < minkowskiQuestionMark x + ε / 2 by
              linarith))
            (min_le_left 1 _)
          have hsb1 : (sternBrocotRat k₁ : ℝ) < x := by
            by_contra hle; push Not at hle
            have hmono := monotone_minkowskiQuestionMark hle
            rw [minkowskiQuestionMark_sternBrocotRat] at hmono; linarith
          have hsb2 : x < (sternBrocotRat k₂ : ℝ) := by
            by_contra hle; push Not at hle
            have hmono := monotone_minkowskiQuestionMark hle
            rw [minkowskiQuestionMark_sternBrocotRat] at hmono; linarith
          refine ⟨min (x - (sternBrocotRat k₁ : ℝ)) ((sternBrocotRat k₂ : ℝ) - x),
            lt_min (by linarith) (by linarith), fun {z} hz ↦ ?_⟩
          rw [Real.dist_eq] at hz ⊢
          have hz1 : (sternBrocotRat k₁ : ℝ) ≤ z := by
            have hmin := min_le_left (x - (sternBrocotRat k₁ : ℝ)) ((sternBrocotRat k₂ : ℝ) - x)
            linarith [(abs_lt.mp hz).1]
          have hz2 : z ≤ (sternBrocotRat k₂ : ℝ) := by
            have hmin := min_le_right (x - (sternBrocotRat k₁ : ℝ)) ((sternBrocotRat k₂ : ℝ) - x)
            linarith [(abs_lt.mp hz).2]
          have hq1 := monotone_minkowskiQuestionMark hz1
          have hq2 := monotone_minkowskiQuestionMark hz2
          rw [minkowskiQuestionMark_sternBrocotRat] at hq1 hq2
          rw [abs_lt]
          constructor
          · have : minkowskiQuestionMark x - ε / 2 ≤ y₁ := le_max_right _ _
            linarith
          · have : y₂ ≤ minkowskiQuestionMark x + ε / 2 := min_le_right _ _
            linarith

/-! ### Identification $F_{1/2} = {?}$ (Section 3.3) -/

/-- Main theorem of Section 3.3 of Mitrea–Sterk (`arXiv:2508.16327v1`): for the piecewise
Möbius/linear pair `(minkowskiMapZero, minkowskiMapOne)` (Equation (7)) with symmetric weight
$p = 1/2$, the escape probability function $F_{1/2}$ coincides with Minkowski's question mark
function $?$ on all of $\mathbb{R}$. -/
theorem escapeProb_minkowski_half_eq_questionMark (x : ℝ) :
    escapeProb minkowskiMapZero minkowskiMapOne (1 / 2) x = minkowskiQuestionMark x := by
  have hfix := isRfiPair_minkowski.eq_escapeProb_of_fixedPt (p := 1 / 2) (by norm_num) (by norm_num)
    (G := minkowskiQuestionMark)
    ⟨1, fun z ↦ by
      rw [abs_of_nonneg (minkowskiQuestionMark_nonneg z)]
      exact minkowskiQuestionMark_le_one z⟩
    (fun z hz ↦ minkowskiQuestionMark_of_nonpos hz)
    (fun z hz ↦ minkowskiQuestionMark_of_one_le hz)
    (fun z ↦ ?_)
  · exact (congrFun hfix x).symm
  · rw [rfiBellmanFun_def]; norm_num
    by_cases hz0 : z ≤ 0
    · have hf0 : minkowskiMapZero z ≤ 0 := by
        rw [minkowskiMapZero_eq_nested_ite, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hz0))]
        linarith
      have hf1 : minkowskiMapOne z ≤ 0 := by
        rw [minkowskiMapOne_def, minkowskiMapZero_eq_nested_ite,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
        by_cases h1 : 1 - z ≤ 1 / 2
        · linarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]; linarith
      rw [minkowskiQuestionMark_of_nonpos hf0, minkowskiQuestionMark_of_nonpos hf1,
        minkowskiQuestionMark_of_nonpos hz0]
      ring
    · push Not at hz0
      by_cases hz1 : 1 ≤ z
      · have hf0 : 1 ≤ minkowskiMapZero z := by
          rw [minkowskiMapZero_eq_nested_ite,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
          linarith
        have hf1 : 1 ≤ minkowskiMapOne z := by
          rw [minkowskiMapOne_def, minkowskiMapZero_eq_nested_ite,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith))]
          linarith
        rw [minkowskiQuestionMark_of_one_le hf0, minkowskiQuestionMark_of_one_le hf1,
          minkowskiQuestionMark_of_one_le hz1]
        ring
      · push Not at hz1
        by_cases hzhalf : z ≤ 1 / 2
        · have hf0_eq : minkowskiMapZero z = z / (1 - z) :=
            minkowskiMapZero_of_mem_Icc hz0.le hzhalf
          have hy0 : 0 ≤ z / (1 - z) := div_nonneg hz0.le (by linarith)
          have hy1 : z / (1 - z) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hinv : (z / (1 - z)) / (z / (1 - z) + 1) = z := by
            have hz1' : 1 - z ≠ 0 := by linarith
            field_simp; ring
          have hq0 : minkowskiQuestionMark (minkowskiMapZero z) = 2 * minkowskiQuestionMark z := by
            rw [hf0_eq]
            have hdiv := minkowskiQuestionMark_div_add_one hy0 hy1
            rw [hinv] at hdiv; linarith
          have hf1 : minkowskiMapOne z ≤ 0 := by
            rw [minkowskiMapOne_def, minkowskiMapZero_eq_nested_ite,
              ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
            by_cases h1 : 1 - z ≤ 1 / 2
            · rw [show z = 1 / 2 by linarith]; norm_num
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]; linarith
          rw [hq0, minkowskiQuestionMark_of_nonpos hf1]
          ring
        · push Not at hzhalf
          have hf0 : 1 ≤ minkowskiMapZero z := by
            rw [minkowskiMapZero_of_not_mem_Icc (fun h ↦ by linarith)]; linarith
          have h1z0 : 0 < 1 - z := by linarith
          have h1zhalf : 1 - z ≤ 1 / 2 := by linarith
          have hf0_1z : minkowskiMapZero (1 - z) = (1 - z) / (1 - (1 - z)) :=
            minkowskiMapZero_of_mem_Icc h1z0.le h1zhalf
          have hy0 : 0 ≤ (1 - z) / (1 - (1 - z)) := div_nonneg h1z0.le (by linarith)
          have hy1 : (1 - z) / (1 - (1 - z)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hinv : ((1 - z) / (1 - (1 - z))) / ((1 - z) / (1 - (1 - z)) + 1) = 1 - z := by
            have h1z : 1 - (1 - z) = z := by ring
            have hz' : z ≠ 0 := by linarith
            rw [h1z]; field_simp; ring
          have hq0_1z : minkowskiQuestionMark (minkowskiMapZero (1 - z)) =
              2 * minkowskiQuestionMark (1 - z) := by
            rw [hf0_1z]
            have hdiv := minkowskiQuestionMark_div_add_one hy0 hy1
            rw [hinv] at hdiv; linarith
          have hq1 : minkowskiQuestionMark (minkowskiMapOne z) =
              2 * minkowskiQuestionMark z - 1 := by
            rw [minkowskiMapOne_def, minkowskiQuestionMark_one_sub, hq0_1z,
              minkowskiQuestionMark_one_sub]
            ring
          rw [minkowskiQuestionMark_of_one_le hf0, hq1]
          ring

end Papers.arxiv_2508_16327
