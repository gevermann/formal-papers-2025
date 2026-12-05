module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.MultivariateBernstein
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Bernstein Positivity Certificates on Punctured Boxes

Exact computable `Bool` positivity and nonnegativity certificates over `ℤ` and `ℚ` on the
punctured boxes `[0, 1]^2 \ {(0, 0)}`, `[0, 1/2]^2 \ {(0, 0)}`, and general rational boxes
`[Lx/Dx, Hx/Dx] × [Ly/Dy, Hy/Dy] \ {(Lx/Dx, Ly/Dy)}` by extending
`PaperLib.Analysis.Polynomial.MultivariateBernstein`, proved under standard Lean axioms.

## Main declarations

- Punctured Bernstein certificate: `checkBernsteinPunctured2Int`,
  `evalBernstein2Int_pos_punctured`.
- Unit-box & general rational-box punctured certificates: `checkUnitBoxPunctured2Int`,
  `evalPoly2Int_pos_unitBox_punctured`, `checkBoxPunctured2Int`,
  `evalPoly2Int_pos_box_punctured`.
- Half-unit `[0, 1/2]^2` division-free scaling & certificates: `halfScale2Int`,
  `evalPoly2Int_halfScale2Int`, `checkHalfBoxPunctured2Int`,
  `evalPoly2Int_pos_halfBox_punctured`, `checkHalfBoxNonneg2Int`,
  `evalPoly2Int_nonneg_halfBox`.
- Rational bivariate polynomial evaluator & certificates: `evalPoly1Rat`, `evalPoly2Rat`,
  `clearDenom2`, `evalPoly2Int_clearDenom2`, `checkUnitBoxPunctured2Rat`,
  `evalPoly2Rat_pos_unitBox_punctured`, `checkHalfBoxPunctured2Rat`,
  `evalPoly2Rat_pos_halfBox_punctured`, `checkHalfBoxNonneg2Rat`,
  `evalPoly2Rat_nonneg_halfBox`.
-/

public section

namespace Papers.arxiv_2506_18632

section WeightedHelpers

private lemma evalWeighted_nil {α : Type*} (w x : ℝ) (f : α → ℝ) :
    Polynomial.evalWeighted w x f [] = 0 := rfl

private lemma evalWeighted_cons {α : Type*} (w x : ℝ) (f : α → ℝ) (a : α) (rest : List α) :
    Polynomial.evalWeighted w x f (a :: rest) =
      f a * w ^ rest.length + x * Polynomial.evalWeighted w x f rest := rfl

private lemma evalHorner_nil {α : Type*} (f : α → ℝ) (x : ℝ) :
    Polynomial.evalHorner f x [] = 0 := rfl

private lemma evalHorner_cons {α : Type*} (f : α → ℝ) (x : ℝ) (a : α) (rest : List α) :
    Polynomial.evalHorner f x (a :: rest) = f a + x * Polynomial.evalHorner f x rest := rfl

private lemma evalWeighted_at_zero {α : Type*} (f : α → ℝ) {L : List α} (hne : L ≠ []) :
    Polynomial.evalWeighted 1 0 f L = f (L.head hne) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a rest => simp [evalWeighted_cons]

private lemma evalWeighted_at_one {α : Type*} (f : α → ℝ) {L : List α} (hne : L ≠ []) :
    Polynomial.evalWeighted 0 1 f L = f (L.getLast hne) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalWeighted_cons, evalWeighted_nil]
    | cons b rs =>
      have ih' := ih (List.cons_ne_nil b rs)
      simp only [evalWeighted_cons, List.length_cons,
        zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add, one_mul] at ih' ⊢
      exact ih'

private lemma evalWeighted_nonneg_of_nonneg {α : Type*} {f : α → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {L : List α} (hL : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ Polynomial.evalWeighted (1 - t) t f L := by
  induction L with
  | nil => simp [evalWeighted_nil]
  | cons a _ ih =>
    have ha := hL a (List.mem_cons_self ..)
    have hrest := ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    simp only [evalWeighted_cons]
    positivity

private lemma evalWeighted_pos_of_exists {α : Type*} {f : α → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {L : List α} (hnn : ∀ a ∈ L, 0 ≤ f a)
    (hpos : ∃ a ∈ L, 0 < f a) : 0 < Polynomial.evalWeighted (1 - t) t f L := by
  induction L with
  | nil => rcases hpos with ⟨_, ha, _⟩; cases ha
  | cons a rest ih =>
    simp only [evalWeighted_cons]
    have h1p : 0 < 1 - t := sub_pos.mpr ht1
    have ha_nn : 0 ≤ f a := hnn a (List.mem_cons_self ..)
    have hrest_nn : 0 ≤ Polynomial.evalWeighted (1 - t) t f rest :=
      evalWeighted_nonneg_of_nonneg ht0.le ht1.le fun b hb ↦ hnn b (List.mem_cons_of_mem a hb)
    rcases hpos with ⟨b, hb, hfb⟩
    rcases List.mem_cons.mp hb with rfl | hb_rest
    · exact add_pos_of_pos_of_nonneg (mul_pos hfb (pow_pos h1p _)) (mul_nonneg ht0.le hrest_nn)
    · have hrest_pos := ih (fun c hc ↦ hnn c (List.mem_cons_of_mem a hc)) ⟨b, hb_rest, hfb⟩
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha_nn (pow_nonneg h1p.le _))
        (mul_pos ht0 hrest_pos)

private lemma mem_le_maxLen1 (cs : List (List ℤ)) {r : List ℤ} (hr : r ∈ cs) :
    r.length ≤ Polynomial.maxLen1 cs := by
  have hfold : ∀ (L : List (List ℤ)) (m : ℕ),
      m ≤ L.foldl (fun acc x ↦ max acc x.length) m := fun L ↦ by
    induction L with
    | nil => exact fun _ ↦ le_rfl
    | cons a _ ih => exact fun m ↦ (le_max_left m a.length).trans (ih _)
  have hmem : ∀ (L : List (List ℤ)) (m : ℕ), r ∈ L →
      r.length ≤ L.foldl (fun acc x ↦ max acc x.length) m := fun L ↦ by
    induction L with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro m ha
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact (le_max_right m r.length).trans (hfold rest _)
      · exact ih (max m a.length) hrest
  exact hmem cs 0 hr

private lemma pos_of_mul_twoPow_pos {n : ℕ} {y : ℝ} (h : 0 < (2 : ℝ) ^ n * y) : 0 < y :=
  pos_of_mul_pos_right h (by positivity)

private lemma nonneg_of_mul_twoPow_nonneg {n : ℕ} {y : ℝ} (h : 0 ≤ (2 : ℝ) ^ n * y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right h (by positivity)

private lemma pos_of_mul_natPow_pos {D n : ℕ} (hD : 0 < D) {y : ℝ}
    (h : 0 < (D : ℝ) ^ n * y) : 0 < y :=
  pos_of_mul_pos_right h (pow_pos (Nat.cast_pos.mpr hD) n).le

private lemma exists_unit_param_int {D : ℕ} (hD : 0 < D) {L H : ℤ} (hLH : L ≤ H) {x : ℝ}
    (hLx : (L : ℝ) / (D : ℝ) ≤ x) (hxH : x ≤ (H : ℝ) / (D : ℝ)) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ 1 ∧ ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * ζ) / (D : ℝ) = x := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases heq : L = H
  · subst heq; exact ⟨0, le_rfl, zero_le_one, by simp [le_antisymm hxH hLx]⟩
  · have hW : (0 : ℝ) < (H : ℝ) - (L : ℝ) :=
      sub_pos.mpr (Int.cast_lt.mpr (lt_of_le_of_ne hLH heq))
    refine ⟨(x * (D : ℝ) - (L : ℝ)) / ((H : ℝ) - (L : ℝ)),
      div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hDpos).mp hLx)) hW.le,
      (div_le_one hW).mpr (sub_le_sub_right ((le_div_iff₀ hDpos).mp hxH) _), ?_⟩
    field_simp [hDpos.ne', hW.ne']; ring

private lemma getLast_eq_of_getLast?_eq_some {α : Type*} {L : List α} {x : α}
    (h : L.getLast? = some x) (hne : L ≠ []) : L.getLast hne = x := by
  have h1 : L.getLast? = some (L.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [h] at h1
  exact (Option.some.inj h1).symm

private lemma head_eq_of_head?_eq_some {α : Type*} {L : List α} {x : α}
    (h : L.head? = some x) (hne : L ≠ []) : L.head hne = x := by
  have h1 : L.head? = some (L.head hne) := List.head?_eq_some_head hne
  rw [h] at h1
  exact (Option.some.inj h1).symm

end WeightedHelpers

section PuncturedBernstein

/-- Computable `Bool` certificate that a 2D scaled Bernstein integer matrix `bs` is nonnegative
everywhere and strictly positive at the three non-origin corners `(0, 1)`, `(1, 0)`, and `(1, 1)`,
which guarantees strict positivity on all of `[0, 1]^2 \ {(0, 0)}`. -/
@[expose] def checkBernsteinPunctured2Int (bs : List (List ℤ)) : Bool :=
  match bs with
  | [] => false
  | r₀ :: _ =>
    match r₀.getLast?, bs.getLast? with
    | some c01, some rL =>
      match rL.head?, rL.getLast? with
      | some c10, some c11 =>
        decide (0 < c01) && decide (0 < c10) && decide (0 < c11) &&
          bs.all (fun row ↦ !row.isEmpty && row.all (fun c ↦ decide (0 ≤ c)))
      | _, _ => false
    | _, _ => false

/-- Soundness of `checkBernsteinPunctured2Int`: every entry is nonnegative and the three
non-origin corners `(0, 1)`, `(1, 0)`, `(1, 1)` are strictly positive, so `evalBernstein2Int bs ξ η`
is strictly positive on `[0, 1]^2 \ {(0, 0)}`. -/
theorem evalBernstein2Int_pos_punctured {bs : List (List ℤ)}
    (hcert : checkBernsteinPunctured2Int bs = true) {ξ η : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hne : ξ ≠ 0 ∨ η ≠ 0) : 0 < Polynomial.evalBernstein2Int bs ξ η := by
  cases bs with
  | nil => simp [checkBernsteinPunctured2Int] at hcert
  | cons r₀ rest =>
    have hbs_ne : (r₀ :: rest) ≠ [] := List.cons_ne_nil r₀ rest
    simp only [checkBernsteinPunctured2Int] at hcert
    cases h01 : r₀.getLast? with
    | none => simp [h01] at hcert
    | some c01 =>
      cases hL : (r₀ :: rest).getLast? with
      | none => simp [h01, hL] at hcert
      | some rL =>
        cases h10 : rL.head? with
        | none => simp [h01, hL, h10] at hcert
        | some c10 =>
          cases h11 : rL.getLast? with
          | none => simp [h01, hL, h10, h11] at hcert
          | some c11 =>
            simp only [h01, hL, h10, h11, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcert
            rcases hcert with ⟨⟨⟨hc01, hc10⟩, hc11⟩, hall⟩
            have hr₀_ne : r₀ ≠ [] := fun h ↦ by simp [h] at h01
            have hrL_ne : rL ≠ [] := fun h ↦ by simp [h] at h10
            have hc01_eq : r₀.getLast hr₀_ne = c01 := getLast_eq_of_getLast?_eq_some h01 hr₀_ne
            have hrL_eq : (r₀ :: rest).getLast hbs_ne = rL :=
              getLast_eq_of_getLast?_eq_some hL hbs_ne
            have hc10_eq : rL.head hrL_ne = c10 := head_eq_of_head?_eq_some h10 hrL_ne
            have hc11_eq : rL.getLast hrL_ne = c11 := getLast_eq_of_getLast?_eq_some h11 hrL_ne
            have hr₀_mem : r₀ ∈ (r₀ :: rest) := List.mem_cons_self ..
            have hrL_mem : rL ∈ (r₀ :: rest) := hrL_eq ▸ List.getLast_mem hbs_ne
            have hc01_mem : c01 ∈ r₀ := hc01_eq ▸ List.getLast_mem hr₀_ne
            have hc10_mem : c10 ∈ rL := hc10_eq ▸ List.head_mem hrL_ne
            have hc01_pos : (0 : ℝ) < c01 := Int.cast_pos.mpr hc01
            have hc10_pos : (0 : ℝ) < c10 := Int.cast_pos.mpr hc10
            have hc11_pos : (0 : ℝ) < c11 := Int.cast_pos.mpr hc11
            have hall' : ∀ row ∈ (r₀ :: rest), ∀ c ∈ row, (0 : ℤ) ≤ c :=
              fun row hrow ↦ (hall row hrow).2
            have hr₀_nn : ∀ c ∈ r₀, (0 : ℝ) ≤ c := fun c hc ↦
              by exact_mod_cast hall' r₀ hr₀_mem c hc
            have hrL_nn : ∀ c ∈ rL, (0 : ℝ) ≤ c := fun c hc ↦
              by exact_mod_cast hall' rL hrL_mem c hc
            have hrow_nn : ∀ row ∈ (r₀ :: rest), 0 ≤ Polynomial.evalBernstein1Int row η :=
              fun row hrow ↦ Polynomial.evalBernstein1Int_nonneg hη0 hη1 (hall' row hrow)
            have hr₀_pos_at_1 : Polynomial.evalBernstein1Int r₀ 1 = (c01 : ℝ) := by
              change Polynomial.evalWeighted (1 - 1) 1 (Int.cast : ℤ → ℝ) r₀ = (c01 : ℝ)
              rw [sub_self, evalWeighted_at_one (Int.cast : ℤ → ℝ) hr₀_ne, hc01_eq]
            have hrL_pos_at_0 : Polynomial.evalBernstein1Int rL 0 = (c10 : ℝ) := by
              change Polynomial.evalWeighted (1 - 0) 0 (Int.cast : ℤ → ℝ) rL = (c10 : ℝ)
              rw [sub_zero, evalWeighted_at_zero (Int.cast : ℤ → ℝ) hrL_ne, hc10_eq]
            have hrL_pos_at_1 : Polynomial.evalBernstein1Int rL 1 = (c11 : ℝ) := by
              change Polynomial.evalWeighted (1 - 1) 1 (Int.cast : ℤ → ℝ) rL = (c11 : ℝ)
              rw [sub_self, evalWeighted_at_one (Int.cast : ℤ → ℝ) hrL_ne, hc11_eq]
            have hr₀_pos_open : 0 < η → η < 1 →
                0 < Polynomial.evalBernstein1Int r₀ η := fun h0 h1 ↦
              evalWeighted_pos_of_exists h0 h1 hr₀_nn ⟨c01, hc01_mem, hc01_pos⟩
            have hrL_pos_open : 0 < η → η < 1 →
                0 < Polynomial.evalBernstein1Int rL η := fun h0 h1 ↦
              evalWeighted_pos_of_exists h0 h1 hrL_nn ⟨c10, hc10_mem, hc10_pos⟩
            by_cases hξz : ξ = 0
            · subst hξz
              have hηnz : η ≠ 0 := hne.resolve_left (not_not.mpr rfl)
              have hηp : 0 < η := lt_of_le_of_ne hη0 hηnz.symm
              have hev : Polynomial.evalBernstein2Int (r₀ :: rest) 0 η =
                  Polynomial.evalBernstein1Int r₀ η := by
                change Polynomial.evalWeighted (1 - 0) 0
                    (fun r ↦ Polynomial.evalBernstein1Int r η) (r₀ :: rest) =
                  Polynomial.evalBernstein1Int r₀ η
                rw [sub_zero, evalWeighted_at_zero _ hbs_ne]
                rfl
              rw [hev]
              by_cases hηo : η = 1
              · subst hηo; rw [hr₀_pos_at_1]; exact hc01_pos
              · exact hr₀_pos_open hηp (lt_of_le_of_ne hη1 hηo)
            · by_cases hξo : ξ = 1
              · subst hξo
                have hev : Polynomial.evalBernstein2Int (r₀ :: rest) 1 η =
                    Polynomial.evalBernstein1Int rL η := by
                  change Polynomial.evalWeighted (1 - 1) 1
                      (fun r ↦ Polynomial.evalBernstein1Int r η) (r₀ :: rest) =
                    Polynomial.evalBernstein1Int rL η
                  rw [sub_self, evalWeighted_at_one _ hbs_ne, hrL_eq]
                rw [hev]
                by_cases hηz : η = 0
                · subst hηz; rw [hrL_pos_at_0]; exact hc10_pos
                · by_cases hηo : η = 1
                  · subst hηo; rw [hrL_pos_at_1]; exact hc11_pos
                  · exact hrL_pos_open (lt_of_le_of_ne hη0 (Ne.symm hηz))
                      (lt_of_le_of_ne hη1 hηo)
              · refine evalWeighted_pos_of_exists
                  (lt_of_le_of_ne hξ0 (Ne.symm hξz)) (lt_of_le_of_ne hξ1 hξo) hrow_nn ?_
                by_cases hηz : η = 0
                · subst hηz; exact ⟨rL, hrL_mem, by rw [hrL_pos_at_0]; exact hc10_pos⟩
                · by_cases hηo : η = 1
                  · subst hηo; exact ⟨r₀, hr₀_mem, by rw [hr₀_pos_at_1]; exact hc01_pos⟩
                  · exact ⟨r₀, hr₀_mem, hr₀_pos_open (lt_of_le_of_ne hη0 (Ne.symm hηz))
                      (lt_of_le_of_ne hη1 hηo)⟩

/-- Computable certificate that `evalPoly2Int cs u v > 0` for all `(u, v) ∈ [0, 1]^2 \ {(0, 0)}`.
-/
@[expose] def checkUnitBoxPunctured2Int (cs : List (List ℤ)) : Bool :=
  checkBernsteinPunctured2Int (Polynomial.bernsteinScaled2Int cs)

/-- Soundness of `checkUnitBoxPunctured2Int` on `[0, 1]^2 \ {(0, 0)}`. -/
theorem evalPoly2Int_pos_unitBox_punctured {cs : List (List ℤ)}
    (hcert : checkUnitBoxPunctured2Int cs = true) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hne : u ≠ 0 ∨ v ≠ 0) : 0 < Polynomial.evalPoly2Int cs u v := by
  rw [← Polynomial.evalBernstein2Int_bernsteinScaled2Int]
  exact evalBernstein2Int_pos_punctured hcert hu0 hu1 hv0 hv1 hne

/-- Computable certificate that `evalPoly2Int cs x y > 0` for all `(x, y)` in the punctured
rational box `[Lx/Dx, Hx/Dx] × [Ly/Dy, Hy/Dy] \ {(Lx/Dx, Ly/Dy)}`. -/
@[expose] def checkBoxPunctured2Int (Dx : ℕ) (Lx Hx : ℤ) (Dy : ℕ) (Ly Hy : ℤ)
    (cs : List (List ℤ)) : Bool :=
  checkBernsteinPunctured2Int
    (Polynomial.bernsteinScaled2Int (Polynomial.boxShift2Int Dx Lx Hx Dy Ly Hy cs))

/-- Soundness of `checkBoxPunctured2Int` on the punctured rational box
`[Lx/Dx, Hx/Dx] × [Ly/Dy, Hy/Dy] \ {(Lx/Dx, Ly/Dy)}`. -/
theorem evalPoly2Int_pos_box_punctured {Dx Dy : ℕ} (hDx : 0 < Dx) (hDy : 0 < Dy)
    {Lx Hx Ly Hy : ℤ} (hLxHx : Lx ≤ Hx) (hLyHy : Ly ≤ Hy)
    {cs : List (List ℤ)} (hcert : checkBoxPunctured2Int Dx Lx Hx Dy Ly Hy cs = true)
    {x y : ℝ} (hxL : (Lx : ℝ) / (Dx : ℝ) ≤ x) (hxH : x ≤ (Hx : ℝ) / (Dx : ℝ))
    (hyL : (Ly : ℝ) / (Dy : ℝ) ≤ y) (hyH : y ≤ (Hy : ℝ) / (Dy : ℝ))
    (hne : x ≠ (Lx : ℝ) / (Dx : ℝ) ∨ y ≠ (Ly : ℝ) / (Dy : ℝ)) :
    0 < Polynomial.evalPoly2Int cs x y := by
  obtain ⟨ξ, hξ0, hξ1, hxξ⟩ := exists_unit_param_int hDx hLxHx hxL hxH
  obtain ⟨η, hη0, hη1, hyη⟩ := exists_unit_param_int hDy hLyHy hyL hyH
  have hξη : ξ ≠ 0 ∨ η ≠ 0 := by
    rcases hne with hxne | hyne
    · left; intro h; rw [← hxξ, h] at hxne; simp at hxne
    · right; intro h; rw [← hyη, h] at hyne; simp at hyne
  have hB := evalBernstein2Int_pos_punctured hcert hξ0 hξ1 hη0 hη1 hξη
  rw [Polynomial.evalBernstein2Int_bernsteinScaled2Int,
    Polynomial.evalPoly2Int_boxShift2Int hDx hDy, hxξ, hyη] at hB
  exact pos_of_mul_natPow_pos hDx (pos_of_mul_natPow_pos hDy hB)

end PuncturedBernstein

section HalfUnitBox

/-- Scale a 1D coefficient list `row` for `y = η / 2` multiplied by `2 ^ d`. -/
@[expose] def halfScaleRow (d : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: rest => (a * ((2 : ℤ) ^ d)) :: halfScaleRow (d - 1) rest

/-- Scale all rows of a 2D polynomial `cs` for `(x, y) = (ξ / 2, η / 2)`. -/
@[expose] def halfScale2Rows (dy : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | row :: rest => halfScaleRow (dy + rest.length) row :: halfScale2Rows dy rest

/-- Fast division-free substitution `(x, y) = (ξ / 2, η / 2)` on a 2D integer polynomial `cs`,
returning integer coefficients of `2 ^ (maxLen1 cs - 1 + (cs.length - 1)) * P(ξ / 2, η / 2)`. -/
@[expose] def halfScale2Int (cs : List (List ℤ)) : List (List ℤ) :=
  halfScale2Rows (Polynomial.maxLen1 cs - 1) cs

private lemma evalPoly1Int_halfScaleRow (d : ℕ) (row : List ℤ) (h : row.length ≤ d + 1)
    (η : ℝ) :
    Polynomial.evalPoly1Int (halfScaleRow d row) η =
      (2 : ℝ) ^ d * Polynomial.evalPoly1Int row (η / 2) := by
  induction row generalizing d with
  | nil => simp [halfScaleRow]
  | cons a rest ih =>
    cases rest with
    | nil => simp [halfScaleRow, Polynomial.evalPoly1Int_cons]; ring
    | cons b rs =>
      have hlen : (b :: rs).length ≤ d := by simpa using h
      have hd : 1 ≤ d := le_trans (by simp) hlen
      have hih := ih (d - 1) (by omega)
      simp only [halfScaleRow, Polynomial.evalPoly1Int_cons, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat] at hih ⊢
      rw [hih]
      have h2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [h2]; ring

private lemma evalPoly2Int_halfScale2Rows (dy : ℕ) (cs : List (List ℤ))
    (hcs : ∀ r ∈ cs, r.length ≤ dy + 1) (ξ η : ℝ) :
    Polynomial.evalPoly2Int (halfScale2Rows dy cs) ξ η =
      (2 : ℝ) ^ (dy + (cs.length - 1)) * Polynomial.evalPoly2Int cs (ξ / 2) (η / 2) := by
  induction cs with
  | nil => simp [halfScale2Rows]
  | cons row rest ih =>
    have hrow : row.length ≤ dy + rest.length + 1 :=
      (hcs row (List.mem_cons_self ..)).trans (by omega)
    have h1 := evalPoly1Int_halfScaleRow (dy + rest.length) row hrow η
    cases rest with
    | nil =>
      simp only [halfScale2Rows, Polynomial.evalPoly2Int_cons, Polynomial.evalPoly2Int_nil,
        mul_zero, add_zero]
      simpa using h1
    | cons r' rs' =>
      have hrest := ih fun r hr ↦ hcs r (List.mem_cons_of_mem row hr)
      simp only [halfScale2Rows, Polynomial.evalPoly2Int_cons, List.length_cons,
        Nat.add_sub_cancel] at h1 hrest ⊢
      rw [h1, hrest]
      have hpow : (2 : ℝ) ^ (dy + (rs'.length + 1)) = 2 * (2 : ℝ) ^ (dy + rs'.length) := by
        rw [show dy + (rs'.length + 1) = (dy + rs'.length) + 1 by omega, pow_succ']
      rw [hpow]; ring

/-- Exact evaluation identity for `halfScale2Int`. -/
theorem evalPoly2Int_halfScale2Int (cs : List (List ℤ)) (ξ η : ℝ) :
    Polynomial.evalPoly2Int (halfScale2Int cs) ξ η =
      (2 : ℝ) ^ ((Polynomial.maxLen1 cs - 1) + (cs.length - 1)) *
        Polynomial.evalPoly2Int cs (ξ / 2) (η / 2) :=
  evalPoly2Int_halfScale2Rows (Polynomial.maxLen1 cs - 1) cs
    (fun r hr ↦ by have := mem_le_maxLen1 cs hr; omega) ξ η

/-- Fast computable certificate that `evalPoly2Int cs ε₀ ε₁ > 0` for all
`(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}`. -/
@[expose] def checkHalfBoxPunctured2Int (cs : List (List ℤ)) : Bool :=
  checkBernsteinPunctured2Int (Polynomial.bernsteinScaled2Int (halfScale2Int cs))

/-- Fast computable certificate that `evalPoly2Int cs ε₀ ε₁ ≥ 0` for all
`(ε₀, ε₁) ∈ [0, 1/2]^2`. -/
@[expose] def checkHalfBoxNonneg2Int (cs : List (List ℤ)) : Bool :=
  (Polynomial.bernsteinScaled2Int (halfScale2Int cs)).all
    (fun row ↦ row.all (fun c ↦ decide (0 ≤ c)))

/-- Soundness of `checkHalfBoxPunctured2Int` on `[0, 1/2]^2 \ {(0, 0)}`. -/
theorem evalPoly2Int_pos_halfBox_punctured {cs : List (List ℤ)}
    (hcert : checkHalfBoxPunctured2Int cs = true) {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) : 0 < Polynomial.evalPoly2Int cs ε₀ ε₁ := by
  have hξ0 : 0 ≤ 2 * ε₀ := by linarith
  have hξ1 : 2 * ε₀ ≤ 1 := by linarith
  have hη0 : 0 ≤ 2 * ε₁ := by linarith
  have hη1 : 2 * ε₁ ≤ 1 := by linarith
  have hξη : 2 * ε₀ ≠ 0 ∨ 2 * ε₁ ≠ 0 := by
    rcases hne with h | h
    · left; exact mul_ne_zero two_ne_zero h
    · right; exact mul_ne_zero two_ne_zero h
  have hB := evalBernstein2Int_pos_punctured hcert hξ0 hξ1 hη0 hη1 hξη
  rw [Polynomial.evalBernstein2Int_bernsteinScaled2Int, evalPoly2Int_halfScale2Int] at hB
  simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at hB
  exact pos_of_mul_twoPow_pos hB

/-- Soundness of `checkHalfBoxNonneg2Int` on `[0, 1/2]^2`. -/
theorem evalPoly2Int_nonneg_halfBox {cs : List (List ℤ)}
    (hcert : checkHalfBoxNonneg2Int cs = true) {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2) :
    0 ≤ Polynomial.evalPoly2Int cs ε₀ ε₁ := by
  simp only [checkHalfBoxNonneg2Int, List.all_eq_true, decide_eq_true_eq] at hcert
  have hB := Polynomial.evalBernstein2Int_nonneg
    (by linarith : 0 ≤ 2 * ε₀) (by linarith : 2 * ε₀ ≤ 1)
    (by linarith : 0 ≤ 2 * ε₁) (by linarith : 2 * ε₁ ≤ 1) hcert
  rw [Polynomial.evalBernstein2Int_bernsteinScaled2Int, evalPoly2Int_halfScale2Int] at hB
  simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at hB
  exact nonneg_of_mul_twoPow_nonneg hB

end HalfUnitBox

section RationalBivar

/-- Horner evaluation of a 1D rational polynomial `[a_0, a_1, ..., a_d]` at `x : ℝ`. -/
@[expose] def evalPoly1Rat (cs : List ℚ) (x : ℝ) : ℝ :=
  Polynomial.evalHorner (Rat.cast : ℚ → ℝ) x cs

@[simp, grind =] lemma evalPoly1Rat_nil (x : ℝ) : evalPoly1Rat [] x = 0 := rfl

@[simp, grind =] lemma evalPoly1Rat_cons (c : ℚ) (rest : List ℚ) (x : ℝ) :
    evalPoly1Rat (c :: rest) x = (c : ℝ) + x * evalPoly1Rat rest x := rfl

/-- Horner evaluation of a 2D rational polynomial `cs` in `(x, y)` (outer in `x`, inner in `y`). -/
@[expose] def evalPoly2Rat (cs : List (List ℚ)) (x y : ℝ) : ℝ :=
  Polynomial.evalHorner (fun r ↦ evalPoly1Rat r y) x cs

@[simp, grind =] lemma evalPoly2Rat_nil (x y : ℝ) : evalPoly2Rat [] x y = 0 := rfl

@[simp, grind =] lemma evalPoly2Rat_cons (row : List ℚ) (rest : List (List ℚ)) (x y : ℝ) :
    evalPoly2Rat (row :: rest) x y = evalPoly1Rat row y + x * evalPoly2Rat rest x y := rfl

/-- Least common denominator of a 1D rational coefficient list. -/
@[expose] def lcmDenoms1 (row : List ℚ) : ℕ :=
  row.foldl (fun acc q ↦ Nat.lcm acc q.den) 1

/-- Least common denominator of a 2D rational coefficient matrix. -/
@[expose] def lcmDenoms2 (cs : List (List ℚ)) : ℕ :=
  cs.foldl (fun acc row ↦ Nat.lcm acc (lcmDenoms1 row)) 1

/-- Clear denominators from a 1D rational coefficient list using common multiple `D`. -/
@[expose] def clearDenomRow (D : ℕ) (row : List ℚ) : List ℤ :=
  row.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)

/-- Clear all denominators from a 2D rational polynomial `cs` using `lcmDenoms2 cs`. -/
@[expose] def clearDenom2 (cs : List (List ℚ)) : List (List ℤ) :=
  let D := lcmDenoms2 cs
  cs.map (clearDenomRow D)

private lemma dvd_foldl_lcm {α : Type*} (g : α → ℕ) (L : List α) (m : ℕ) :
    m ∣ L.foldl (fun acc a ↦ Nat.lcm acc (g a)) m ∧
      ∀ a ∈ L, g a ∣ L.foldl (fun acc a ↦ Nat.lcm acc (g a)) m := by
  induction L generalizing m with
  | nil => exact ⟨dvd_rfl, fun _ h ↦ by cases h⟩
  | cons b _ ih =>
    obtain ⟨hm, hrest⟩ := ih (Nat.lcm m (g b))
    refine ⟨(Nat.dvd_lcm_left m (g b)).trans hm, fun a ha ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (Nat.dvd_lcm_right m (g a)).trans hm
    · exact hrest a hmem

private lemma pos_foldl_lcm {α : Type*} (g : α → ℕ) (hg : ∀ a, 0 < g a)
    (L : List α) (m : ℕ) (hm : 0 < m) :
    0 < L.foldl (fun acc a ↦ Nat.lcm acc (g a)) m := by
  induction L generalizing m with
  | nil => exact hm
  | cons b _ ih =>
    exact ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' (hg b).ne'))

private lemma lcmDenoms1_pos (row : List ℚ) : 0 < lcmDenoms1 row :=
  pos_foldl_lcm Rat.den (fun q ↦ q.den_pos) row 1 Nat.one_pos

private lemma lcmDenoms2_pos (cs : List (List ℚ)) : 0 < lcmDenoms2 cs :=
  pos_foldl_lcm lcmDenoms1 lcmDenoms1_pos cs 1 Nat.one_pos

private lemma evalPoly1Int_clearDenomRow (D : ℕ) (row : List ℚ)
    (hD : ∀ q ∈ row, q.den ∣ D) (y : ℝ) :
    Polynomial.evalPoly1Int (clearDenomRow D row) y = (D : ℝ) * evalPoly1Rat row y := by
  induction row with
  | nil => simp [clearDenomRow]
  | cons q rest ih =>
    have hq : q.den ∣ D := hD q (List.mem_cons_self ..)
    have hrest := ih fun r hr ↦ hD r (List.mem_cons_of_mem q hr)
    simp only [clearDenomRow, List.map_cons, Polynomial.evalPoly1Int_cons, evalPoly1Rat_cons,
      Int.cast_mul, Int.cast_natCast] at hrest ⊢
    have hmul : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hq
    have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hrest, hqcast]
    field_simp [hqden]
    rw [← hmul]; ring

private lemma evalHorner_clearDenom2 (D : ℕ) (cs : List (List ℚ))
    (hD : ∀ row ∈ cs, ∀ q ∈ row, q.den ∣ D) (x y : ℝ) :
    Polynomial.evalHorner (fun r ↦ Polynomial.evalPoly1Int r y) x
        (cs.map (clearDenomRow D)) =
      (D : ℝ) * evalPoly2Rat cs x y := by
  induction cs with
  | nil => simp [evalHorner_nil]
  | cons row rest ih =>
    have h1 := evalPoly1Int_clearDenomRow D row (hD row (List.mem_cons_self ..)) y
    have hrest := ih fun r hr q hq ↦ hD r (List.mem_cons_of_mem row hr) q hq
    simp only [List.map_cons, evalHorner_cons, evalPoly2Rat_cons]
    rw [h1, hrest]; ring

/-- Exact identity relating `clearDenom2 cs` to `evalPoly2Rat cs`. -/
theorem evalPoly2Int_clearDenom2 (cs : List (List ℚ)) (x y : ℝ) :
    Polynomial.evalPoly2Int (clearDenom2 cs) x y =
      (lcmDenoms2 cs : ℝ) * evalPoly2Rat cs x y :=
  evalHorner_clearDenom2 (lcmDenoms2 cs) cs
    (fun row hrow q hq ↦ ((dvd_foldl_lcm Rat.den row 1).2 q hq).trans
      ((dvd_foldl_lcm lcmDenoms1 cs 1).2 row hrow)) x y

/-- Computable certificate that `evalPoly2Rat cs u v > 0` on `[0, 1]^2 \ {(0, 0)}`. -/
@[expose] def checkUnitBoxPunctured2Rat (cs : List (List ℚ)) : Bool :=
  checkUnitBoxPunctured2Int (clearDenom2 cs)

/-- Soundness of `checkUnitBoxPunctured2Rat` on `[0, 1]^2 \ {(0, 0)}`. -/
theorem evalPoly2Rat_pos_unitBox_punctured {cs : List (List ℚ)}
    (hcert : checkUnitBoxPunctured2Rat cs = true) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hne : u ≠ 0 ∨ v ≠ 0) : 0 < evalPoly2Rat cs u v := by
  have hpos := evalPoly2Int_pos_unitBox_punctured hcert hu0 hu1 hv0 hv1 hne
  rw [evalPoly2Int_clearDenom2] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

/-- Computable certificate that `evalPoly2Rat cs ε₀ ε₁ > 0` on `[0, 1/2]^2 \ {(0, 0)}`. -/
@[expose] def checkHalfBoxPunctured2Rat (cs : List (List ℚ)) : Bool :=
  checkHalfBoxPunctured2Int (clearDenom2 cs)

/-- Computable certificate that `evalPoly2Rat cs ε₀ ε₁ ≥ 0` on `[0, 1/2]^2`. -/
@[expose] def checkHalfBoxNonneg2Rat (cs : List (List ℚ)) : Bool :=
  checkHalfBoxNonneg2Int (clearDenom2 cs)

/-- Soundness of `checkHalfBoxPunctured2Rat` on `[0, 1/2]^2 \ {(0, 0)}`. -/
theorem evalPoly2Rat_pos_halfBox_punctured {cs : List (List ℚ)}
    (hcert : checkHalfBoxPunctured2Rat cs = true) {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) : 0 < evalPoly2Rat cs ε₀ ε₁ := by
  have hpos := evalPoly2Int_pos_halfBox_punctured hcert h0a h0b h1a h1b hne
  rw [evalPoly2Int_clearDenom2] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

/-- Soundness of `checkHalfBoxNonneg2Rat` on `[0, 1/2]^2`. -/
theorem evalPoly2Rat_nonneg_halfBox {cs : List (List ℚ)}
    (hcert : checkHalfBoxNonneg2Rat cs = true) {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2) :
    0 ≤ evalPoly2Rat cs ε₀ ε₁ := by
  have hnn := evalPoly2Int_nonneg_halfBox hcert h0a h0b h1a h1b
  rw [evalPoly2Int_clearDenom2] at hnn
  exact nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr (lcmDenoms2_pos cs))

end RationalBivar

section Witnesses

private example : checkUnitBoxPunctured2Int [[0, 1], [1]] = true := by decide
private example : checkUnitBoxPunctured2Int [[0, 1], [0, 1]] = false := by decide
private example : checkHalfBoxPunctured2Int [[0, 2], [1, -1]] = true := by decide
private example :
    checkHalfBoxPunctured2Rat [[0, mkRat 1 2], [mkRat 1 2, mkRat (-1) 2]] = true := by decide

end Witnesses

end Papers.arxiv_2506_18632
