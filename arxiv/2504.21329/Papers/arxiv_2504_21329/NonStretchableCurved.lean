module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.NonStretchableDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Curved Crossing Count for the Non-Stretchable Drawing (Section 3)

Proves `nsCurvedDrawing_crossingCount : nsCurvedDrawing.crossingCount = 15`.
-/

open Set

namespace Papers.arxiv_2504_21329

public section

private theorem fin4_castSucc_0 : (0 : Fin 4).castSucc = 0 := rfl
private theorem fin4_castSucc_1 : (1 : Fin 4).castSucc = 1 := rfl
private theorem fin4_castSucc_2 : (2 : Fin 4).castSucc = 2 := rfl
private theorem fin4_castSucc_3 : (3 : Fin 4).castSucc = 3 := rfl
private theorem fin4_succ_0 : (0 : Fin 4).succ = 1 := rfl
private theorem fin4_succ_1 : (1 : Fin 4).succ = 2 := rfl
private theorem fin4_succ_2 : (2 : Fin 4).succ = 3 := rfl
private theorem fin4_succ_3 : (3 : Fin 4).succ = 4 := rfl

private theorem botU_no_cross {c₁ c₂ : Fin 16} {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 5}
    (h₁ : j₁ = i₁.castSucc ∨ j₁ = i₁.succ) (h₂ : j₂ = i₂.castSucc ∨ j₂ = i₂.succ)
    (hne : s(NSVert.botU c₁ i₁, NSVert.a j₁) ≠ s(NSVert.botU c₂ i₂, NSVert.a j₂))
    {y : ℝ} (hy₁ : -((c₁.val : ℝ) + 1) < y) (hy₂ : -((c₂.val : ℝ) + 1) < y) (hy0 : y < 0) :
    nsCurveUp (.botU c₁ i₁) (.a j₁) y ≠ nsCurveUp (.botU c₂ i₂) (.a j₂) y := by
  have hdisj : ∀ (i : Fin 4) (c : Fin 16) (j : Fin 5),
      (j = i.castSucc ∨ j = i.succ) → -((c.val : ℝ) + 1) < y →
      nsCurvedXPos (.a i.castSucc) < nsCurveUp (.botU c i) (.a j) y ∧
      nsCurveUp (.botU c i) (.a j) y < nsCurvedXPos (.a i.succ) := by
    intro i c j hj hy
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hj with rfl | rfl
    · have hb := (botU_x_strict_between (i := i) (Or.inl rfl) hy hy0).1 rfl
      rcases hi' with rfl | rfl | rfl | rfl <;>
        (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_a0, nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3, nsCurvedXPos_a4,
           nsCurvedXPos_botU0, nsCurvedXPos_botU1, nsCurvedXPos_botU2, nsCurvedXPos_botU3] at hb ⊢
         constructor <;> linarith)
    · have hb := (botU_x_strict_between (i := i) (Or.inr rfl) hy hy0).2 rfl
      rcases hi' with rfl | rfl | rfl | rfl <;>
        (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_a0, nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3, nsCurvedXPos_a4,
           nsCurvedXPos_botU0, nsCurvedXPos_botU1, nsCurvedXPos_botU2, nsCurvedXPos_botU3] at hb ⊢
         constructor <;> linarith)
  by_cases hi : i₁ = i₂
  · subst hi
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · -- Both left legs: same `a i₁.castSucc`, same `x(botU _ i₁)`, different depths `c₁ ≠ c₂`.
      have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
      have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
      have hd1 : 0 < (c₁.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
      have hd2 : 0 < (c₂.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
      have hxne : nsCurvedXPos (.a i₁.castSucc) ≠ nsCurvedXPos (.botU c₁ i₁) := by
        have hi' : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
        rcases hi' with rfl | rfl | rfl | rfl <;>
          (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
             nsCurvedXPos_a0, nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
             nsCurvedXPos_botU0, nsCurvedXPos_botU1, nsCurvedXPos_botU2, nsCurvedXPos_botU3]
           norm_num)
      have hxbot : nsCurvedXPos (.botU c₂ i₁) = nsCurvedXPos (.botU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      intro heq
      simp only [nsCurveUp_botU_a, linearInterp_eq, hxbot] at heq
      have hfac : (nsCurvedXPos (.a i₁.castSucc) - nsCurvedXPos (.botU c₁ i₁)) *
          (y / ((c₁.val : ℝ) + 1) - y / ((c₂.val : ℝ) + 1)) = 0 := by
        have h1 : (y - -((c₁.val : ℝ) + 1)) / (0 - -((c₁.val : ℝ) + 1)) =
            1 + y / ((c₁.val : ℝ) + 1) := by field_simp; ring
        have h2 : (y - -((c₂.val : ℝ) + 1)) / (0 - -((c₂.val : ℝ) + 1)) =
            1 + y / ((c₂.val : ℝ) + 1) := by field_simp; ring
        rw [h1, h2] at heq; linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact hxne (sub_eq_zero.mp h0)
      · have hdiv : y / ((c₁.val : ℝ) + 1) = y / ((c₂.val : ℝ) + 1) := sub_eq_zero.mp h0
        have : (c₁.val : ℝ) + 1 = (c₂.val : ℝ) + 1 := by
          field_simp at hdiv
          nlinarith
        exact hcv (by linarith)
    · -- Left leg vs right leg: left leg `< x(botU)`, right leg `> x(botU)`.
      have hb1 := (botU_x_strict_between (i := i₁) (Or.inl rfl) hy₁ hy0).1 rfl
      have hb2 := (botU_x_strict_between (i := i₁) (Or.inr rfl) hy₂ hy0).2 rfl
      have hxbot : nsCurvedXPos (.botU c₂ i₁) = nsCurvedXPos (.botU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      linarith
    · -- Right leg vs left leg.
      have hb1 := (botU_x_strict_between (i := i₁) (Or.inr rfl) hy₁ hy0).2 rfl
      have hb2 := (botU_x_strict_between (i := i₁) (Or.inl rfl) hy₂ hy0).1 rfl
      have hxbot : nsCurvedXPos (.botU c₂ i₁) = nsCurvedXPos (.botU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      linarith
    · -- Both right legs: same `a i₁.succ`, same `x(botU)`, different `c₁ ≠ c₂`.
      have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
      have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
      have hd1 : 0 < (c₁.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
      have hd2 : 0 < (c₂.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
      have hxne : nsCurvedXPos (.a i₁.succ) ≠ nsCurvedXPos (.botU c₁ i₁) := by
        have hi' : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
        rcases hi' with rfl | rfl | rfl | rfl <;>
          (simp only [fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
             nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3, nsCurvedXPos_a4,
             nsCurvedXPos_botU0, nsCurvedXPos_botU1, nsCurvedXPos_botU2, nsCurvedXPos_botU3]
           norm_num)
      have hxbot : nsCurvedXPos (.botU c₂ i₁) = nsCurvedXPos (.botU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      intro heq
      simp only [nsCurveUp_botU_a, linearInterp_eq, hxbot] at heq
      have hfac : (nsCurvedXPos (.a i₁.succ) - nsCurvedXPos (.botU c₁ i₁)) *
          (y / ((c₁.val : ℝ) + 1) - y / ((c₂.val : ℝ) + 1)) = 0 := by
        have h1 : (y - -((c₁.val : ℝ) + 1)) / (0 - -((c₁.val : ℝ) + 1)) =
            1 + y / ((c₁.val : ℝ) + 1) := by field_simp; ring
        have h2 : (y - -((c₂.val : ℝ) + 1)) / (0 - -((c₂.val : ℝ) + 1)) =
            1 + y / ((c₂.val : ℝ) + 1) := by field_simp; ring
        rw [h1, h2] at heq; linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact hxne (sub_eq_zero.mp h0)
      · have hdiv : y / ((c₁.val : ℝ) + 1) = y / ((c₂.val : ℝ) + 1) := sub_eq_zero.mp h0
        have : (c₁.val : ℝ) + 1 = (c₂.val : ℝ) + 1 := by field_simp at hdiv; nlinarith
        exact hcv (by linarith)
  · -- Different slots `i₁ ≠ i₂` have disjoint open `x`-intervals.
    have hb1 := hdisj i₁ c₁ j₁ h₁ hy₁
    have hb2 := hdisj i₂ c₂ j₂ h₂ hy₂
    have hi1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
    have hi2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 := by fin_cases i₂ <;> simp
    rcases hi1 with rfl | rfl | rfl | rfl <;> rcases hi2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hi
      | (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_a0, nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
           nsCurvedXPos_a4] at hb1 hb2
         linarith)

/-- Helper: in `nsCurvedDrawing`, no two `L_top` edges cross. -/
private theorem topU_no_cross {c₁ c₂ : Fin 16} {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 5}
    (h₁ : j₁ = i₁.castSucc ∨ j₁ = i₁.succ) (h₂ : j₂ = i₂.castSucc ∨ j₂ = i₂.succ)
    (hne : s(NSVert.b j₁, NSVert.topU c₁ i₁) ≠ s(NSVert.b j₂, NSVert.topU c₂ i₂))
    {y : ℝ} (hy2 : 2 < y)
    (hy₁ : y < 2 + ((c₁.val : ℝ) + 1)) (hy₂ : y < 2 + ((c₂.val : ℝ) + 1)) :
    nsCurveUp (.b j₁) (.topU c₁ i₁) y ≠ nsCurveUp (.b j₂) (.topU c₂ i₂) y := by
  have hdisj : ∀ (i : Fin 4) (c : Fin 16) (j : Fin 5),
      (j = i.castSucc ∨ j = i.succ) → y < 2 + ((c.val : ℝ) + 1) →
      nsCurvedXPos (.b i.castSucc) < nsCurveUp (.b j) (.topU c i) y ∧
      nsCurveUp (.b j) (.topU c i) y < nsCurvedXPos (.b i.succ) := by
    intro i c j hj hy
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hj with rfl | rfl
    · have hb := (topU_x_strict_between (i := i) (Or.inl rfl) hy2 hy).1 rfl
      rcases hi' with rfl | rfl | rfl | rfl <;>
        (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_b0, nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3, nsCurvedXPos_b4,
           nsCurvedXPos_topU0, nsCurvedXPos_topU1, nsCurvedXPos_topU2, nsCurvedXPos_topU3] at hb ⊢
         constructor <;> linarith)
    · have hb := (topU_x_strict_between (i := i) (Or.inr rfl) hy2 hy).2 rfl
      rcases hi' with rfl | rfl | rfl | rfl <;>
        (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_b0, nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3, nsCurvedXPos_b4,
           nsCurvedXPos_topU0, nsCurvedXPos_topU1, nsCurvedXPos_topU2, nsCurvedXPos_topU3] at hb ⊢
         constructor <;> linarith)
  by_cases hi : i₁ = i₂
  · subst hi
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
      have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
      have hd1 : 0 < (c₁.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
      have hd2 : 0 < (c₂.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
      have hxne : nsCurvedXPos (.topU c₁ i₁) ≠ nsCurvedXPos (.b i₁.castSucc) := by
        have hi' : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
        rcases hi' with rfl | rfl | rfl | rfl <;>
          (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
             nsCurvedXPos_b0, nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
             nsCurvedXPos_topU0, nsCurvedXPos_topU1, nsCurvedXPos_topU2, nsCurvedXPos_topU3]
           norm_num)
      have hxtop : nsCurvedXPos (.topU c₂ i₁) = nsCurvedXPos (.topU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      intro heq
      simp only [nsCurveUp_b_topU, linearInterp_eq, hxtop] at heq
      have hfac : (nsCurvedXPos (.topU c₁ i₁) - nsCurvedXPos (.b i₁.castSucc)) *
          ((y - 2) / ((c₁.val : ℝ) + 1) - (y - 2) / ((c₂.val : ℝ) + 1)) = 0 := by
        have h1 : 2 + ((c₁.val : ℝ) + 1) - 2 = (c₁.val : ℝ) + 1 := by ring
        have h2 : 2 + ((c₂.val : ℝ) + 1) - 2 = (c₂.val : ℝ) + 1 := by ring
        rw [h1, h2] at heq; linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact hxne (sub_eq_zero.mp h0)
      · have hdiv : (y - 2) / ((c₁.val : ℝ) + 1) = (y - 2) / ((c₂.val : ℝ) + 1) := sub_eq_zero.mp h0
        have : (c₁.val : ℝ) + 1 = (c₂.val : ℝ) + 1 := by field_simp at hdiv; nlinarith
        exact hcv (by linarith)
    · have hb1 := (topU_x_strict_between (i := i₁) (Or.inl rfl) hy2 hy₁).1 rfl
      have hb2 := (topU_x_strict_between (i := i₁) (Or.inr rfl) hy2 hy₂).2 rfl
      have hxtop : nsCurvedXPos (.topU c₂ i₁) = nsCurvedXPos (.topU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      linarith
    · have hb1 := (topU_x_strict_between (i := i₁) (Or.inr rfl) hy2 hy₁).2 rfl
      have hb2 := (topU_x_strict_between (i := i₁) (Or.inl rfl) hy2 hy₂).1 rfl
      have hxtop : nsCurvedXPos (.topU c₂ i₁) = nsCurvedXPos (.topU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      linarith
    · have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
      have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
      have hd1 : 0 < (c₁.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
      have hd2 : 0 < (c₂.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
      have hxne : nsCurvedXPos (.topU c₁ i₁) ≠ nsCurvedXPos (.b i₁.succ) := by
        have hi' : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
        rcases hi' with rfl | rfl | rfl | rfl <;>
          (simp only [fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
             nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3, nsCurvedXPos_b4,
             nsCurvedXPos_topU0, nsCurvedXPos_topU1, nsCurvedXPos_topU2, nsCurvedXPos_topU3]
           norm_num)
      have hxtop : nsCurvedXPos (.topU c₂ i₁) = nsCurvedXPos (.topU c₁ i₁) := by
        fin_cases i₁ <;> rfl
      intro heq
      simp only [nsCurveUp_b_topU, linearInterp_eq, hxtop] at heq
      have hfac : (nsCurvedXPos (.topU c₁ i₁) - nsCurvedXPos (.b i₁.succ)) *
          ((y - 2) / ((c₁.val : ℝ) + 1) - (y - 2) / ((c₂.val : ℝ) + 1)) = 0 := by
        have h1 : 2 + ((c₁.val : ℝ) + 1) - 2 = (c₁.val : ℝ) + 1 := by ring
        have h2 : 2 + ((c₂.val : ℝ) + 1) - 2 = (c₂.val : ℝ) + 1 := by ring
        rw [h1, h2] at heq; linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact hxne (sub_eq_zero.mp h0)
      · have hdiv : (y - 2) / ((c₁.val : ℝ) + 1) = (y - 2) / ((c₂.val : ℝ) + 1) := sub_eq_zero.mp h0
        have : (c₁.val : ℝ) + 1 = (c₂.val : ℝ) + 1 := by field_simp at hdiv; nlinarith
        exact hcv (by linarith)
  · have hb1 := hdisj i₁ c₁ j₁ h₁ hy₁
    have hb2 := hdisj i₂ c₂ j₂ h₂ hy₂
    have hi1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by fin_cases i₁ <;> simp
    have hi2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 := by fin_cases i₂ <;> simp
    rcases hi1 with rfl | rfl | rfl | rfl <;> rcases hi2 with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hi
      | (simp only [fin4_castSucc_0, fin4_castSucc_1, fin4_castSucc_2, fin4_castSucc_3,
           fin4_succ_0, fin4_succ_1, fin4_succ_2, fin4_succ_3,
           nsCurvedXPos_b0, nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
           nsCurvedXPos_b4] at hb1 hb2
         linarith)

/-- Helper: `x`-coordinate range of any upward edge in `[0, 2]`: left pillars have `x < 0`,
right pillars have `x > 12`, and core edges have `0 ≤ x ≤ 12`. -/
private theorem nsCurveUp_band_bounds {u v : NSVert} (h : nsEdgeUp u v)
    {y : ℝ} (hlo : nsHeight u < y) (hhi : y < nsHeight v) :
    ((∃ c, u = .a 0 ∧ v = .pilL c ∨ u = .pilL c ∧ v = .b 0) → nsCurveUp u v y < 0) ∧
    ((∃ c, u = .a 4 ∧ v = .pilR c ∨ u = .pilR c ∧ v = .b 4) → 12 < nsCurveUp u v y) ∧
    ((0 ≤ nsHeight u ∧ nsHeight v ≤ 2 ∧
      ¬ (∃ c, u = .a 0 ∧ v = .pilL c ∨ u = .pilL c ∧ v = .b 0) ∧
      ¬ (∃ c, u = .a 4 ∧ v = .pilR c ∨ u = .pilR c ∧ v = .b 4)) →
      0 ≤ nsCurveUp u v y ∧ nsCurveUp u v y ≤ 12) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [nsHeight_a, nsHeight_pilL, nsCurveUp_a_pilL, nsCurvedXPos_a0,
        linearInterp_eq] at hlo hhi ⊢
      have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _; nlinarith
    · simp only [nsHeight_pilL, nsHeight_b, nsCurveUp_pilL_b, nsCurvedXPos_b0,
        linearInterp_eq] at hlo hhi ⊢
      have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _; nlinarith
  · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [nsHeight_a, nsHeight_pilR, nsCurveUp_a_pilR, nsCurvedXPos_a4,
        linearInterp_eq] at hlo hhi ⊢
      have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _; nlinarith
    · simp only [nsHeight_pilR, nsHeight_b, nsCurveUp_pilR_b, nsCurvedXPos_b4,
        linearInterp_eq] at hlo hhi ⊢
      have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _; nlinarith
  · rintro ⟨h0, h2, hnotL, hnotR⟩
    cases u with
    | a i =>
      cases v with
      | b j =>
        simp only [nsEdgeUp_iff] at h
        simp only [nsHeight_a, nsHeight_b, nsCurveUp_a_b] at hlo hhi ⊢
        rcases h with ⟨hi, hj, hij⟩
        rcases le_or_gt y 1 with hy1 | hy1
        · rw [bentCurve_le_one _ _ _ _ hy1]
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact absurd rfl hij |
              (simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
                 c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3]
               constructor <;> linarith)
        · rw [bentCurve_ge_one _ _ _ _ hy1.le]
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact absurd rfl hij |
              (simp only [nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
                 c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3]
               constructor <;> linarith)
      | pilL c =>
        simp only [nsEdgeUp_iff] at h
        have hi0 : i = 0 := by fin_cases i <;> simp at h ⊢
        subst hi0; exact absurd ⟨c, Or.inl ⟨rfl, rfl⟩⟩ hnotL
      | pilR c =>
        simp only [nsEdgeUp_iff] at h
        have hi4 : i = 4 := by fin_cases i <;> simp at h ⊢
        subst hi4; exact absurd ⟨c, Or.inl ⟨rfl, rfl⟩⟩ hnotR
      | zL j =>
        simp only [nsEdgeUp_iff] at h
        have hi1 : i = 1 := by fin_cases i <;> simp at h ⊢
        subst hi1
        simp only [nsHeight_a, nsHeight_zL, nsCurveUp_a_zL, nsCurvedXPos_a1,
          linearInterp_eq] at hlo hhi ⊢
        have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
        norm_num at hlo hhi ⊢; constructor <;> nlinarith
      | zR j =>
        simp only [nsEdgeUp_iff] at h
        have hi3 : i = 3 := by fin_cases i <;> simp at h ⊢
        subst hi3
        simp only [nsHeight_a, nsHeight_zR, nsCurveUp_a_zR, nsCurvedXPos_a3,
          linearInterp_eq] at hlo hhi ⊢
        have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
        norm_num at hlo hhi ⊢; constructor <;> nlinarith
      | _ => simp [nsEdgeUp_iff] at h
    | w1 =>
      cases v with
      | b j =>
        simp only [nsEdgeUp_iff] at h
        simp only [nsHeight_w1, nsHeight_b, nsCurveUp_w1_b, linearInterp_eq] at hlo hhi ⊢
        rcases h with rfl | rfl <;>
          (simp only [nsCurvedXPos_b1, nsCurvedXPos_b2]; constructor <;> linarith)
      | _ => simp [nsEdgeUp_iff] at h
    | w3 =>
      cases v with
      | b j =>
        simp only [nsEdgeUp_iff] at h
        simp only [nsHeight_w3, nsHeight_b, nsCurveUp_w3_b, linearInterp_eq] at hlo hhi ⊢
        rcases h with rfl | rfl <;>
          (simp only [nsCurvedXPos_b2, nsCurvedXPos_b3]; constructor <;> linarith)
      | _ => simp [nsEdgeUp_iff] at h
    | zL j =>
      cases v with
      | w2 =>
        simp only [nsHeight_zL, nsHeight_w2, nsCurveUp_zL_w2, linearInterp_eq] at hlo hhi ⊢
        have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
        norm_num at hlo hhi ⊢; constructor <;> nlinarith
      | _ => simp [nsEdgeUp_iff] at h
    | zR j =>
      cases v with
      | w2 =>
        simp only [nsHeight_zR, nsHeight_w2, nsCurveUp_zR_w2, linearInterp_eq] at hlo hhi ⊢
        have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
        norm_num at hlo hhi ⊢; constructor <;> nlinarith
      | _ => simp [nsEdgeUp_iff] at h
    | pilL c =>
      cases v with
      | b j =>
        simp only [nsEdgeUp_iff] at h
        have hj0 : j = 0 := by fin_cases j <;> simp at h ⊢
        subst hj0; exact absurd ⟨c, Or.inr ⟨rfl, rfl⟩⟩ hnotL
      | _ => simp [nsEdgeUp_iff] at h
    | pilR c =>
      cases v with
      | b j =>
        simp only [nsEdgeUp_iff] at h
        have hj4 : j = 4 := by fin_cases j <;> simp at h ⊢
        subst hj4; exact absurd ⟨c, Or.inr ⟨rfl, rfl⟩⟩ hnotR
      | _ => simp [nsEdgeUp_iff] at h
    | botU c _ => simp only [nsHeight_botU] at h0; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | b _ =>
      cases v with
      | topU c _ => simp only [nsHeight_topU] at h2; linarith [Nat.cast_nonneg (α := ℝ) c.val]
      | _ => simp [nsEdgeUp_iff] at h
    | topU _ _ | w2 => cases v <;> simp [nsEdgeUp_iff] at h

/-- Symmetry helper for membership in `nsCrossingPairs`. -/
private theorem mem_nsCrossingPairs_iff_or_swap {e₁ e₂ : Sym2 NSVert} :
    s(e₁, e₂) ∈ nsCrossingPairs ↔
      s(e₁, e₂) ∈ nsCrossingPairs ∨ s(e₂, e₁) ∈ nsCrossingPairs :=
  ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ by rwa [Sym2.eq_swap])⟩

/-- Crossing classification between two `C₆` edges. -/
private theorem hc6_c6 {i₁ j₁ i₂ j₂ : Fin 5}
    (h₁ : nsEdgeUp (.a i₁) (.b j₁)) (h₂ : nsEdgeUp (.a i₂) (.b j₂))
    (hne : s(NSVert.a i₁, NSVert.b j₁) ≠ s(NSVert.a i₂, NSVert.b j₂)) {y : ℝ}
    (hlo : 0 < y) (hhi : y < 2)
    (hx : nsCurveUp (.a i₁) (.b j₁) y = nsCurveUp (.a i₂) (.b j₂) y) :
    s(s(NSVert.a i₁, NSVert.b j₁), s(NSVert.a i₂, NSVert.b j₂)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i₁) < y' → y' < nsHeight (.b j₁) →
      nsHeight (.a i₂) < y' → y' < nsHeight (.b j₂) →
      nsCurveUp (.a i₁) (.b j₁) y' = nsCurveUp (.a i₂) (.b j₂) y' → y = y') := by
  simp only [nsEdgeUp_iff] at h₁ h₂
  rcases h₁ with ⟨hi₁, hj₁, hij₁⟩
  rcases h₂ with ⟨hi₂, hj₂, hij₂⟩
  simp only [nsHeight_a, nsHeight_b, nsCurveUp_a_b] at hx ⊢
  rcases hi₁ with rfl | rfl | rfl <;> rcases hj₁ with rfl | rfl | rfl <;>
    rcases hi₂ with rfl | rfl | rfl <;> rcases hj₂ with rfl | rfl | rfl
  all_goals try exact absurd rfl hij₁
  all_goals try exact absurd rfl hij₂
  all_goals try exact absurd rfl hne
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3] at hx ⊢
  all_goals
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [bentCurve_le_one _ _ _ _ hy1, bentCurve_le_one _ _ _ _ hy1] at hx
      first
      | (exfalso; linarith)
      | (refine ⟨(by
          rw [mem_nsCrossingPairs_iff_or_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' hy0' hy2' _ _ hx' ↦ ?_⟩
         rcases le_or_gt y' 1 with hy1' | hy1'
         · rw [bentCurve_le_one _ _ _ _ hy1', bentCurve_le_one _ _ _ _ hy1'] at hx'
           linarith
         · rw [bentCurve_ge_one _ _ _ _ hy1'.le, bentCurve_ge_one _ _ _ _ hy1'.le] at hx'
           linarith)
    · rw [bentCurve_ge_one _ _ _ _ hy1.le, bentCurve_ge_one _ _ _ _ hy1.le] at hx
      first
      | (exfalso; linarith)
      | (refine ⟨(by
          rw [mem_nsCrossingPairs_iff_or_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' hy0' hy2' _ _ hx' ↦ ?_⟩
         rcases le_or_gt y' 1 with hy1' | hy1'
         · rw [bentCurve_le_one _ _ _ _ hy1', bentCurve_le_one _ _ _ _ hy1'] at hx'
           linarith
         · rw [bentCurve_ge_one _ _ _ _ hy1'.le, bentCurve_ge_one _ _ _ _ hy1'.le] at hx'
           linarith)

/-- Crossing classification between a `C₆` edge and a `V₁` edge. -/
private theorem hc6_v1 {i j jb : Fin 5}
    (h₁ : nsEdgeUp (.a i) (.b j)) (h₂ : nsEdgeUp .w1 (.b jb))
    {y : ℝ} (hlo : 1 < y) (hhi : y < 2)
    (hx : nsCurveUp (.a i) (.b j) y = nsCurveUp .w1 (.b jb) y) :
    s(s(NSVert.a i, NSVert.b j), s(NSVert.w1, NSVert.b jb)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i) < y' → y' < nsHeight (.b j) →
      nsHeight .w1 < y' → y' < nsHeight (.b jb) →
      nsCurveUp (.a i) (.b j) y' = nsCurveUp .w1 (.b jb) y' → y = y') := by
  simp only [nsEdgeUp_iff] at h₁ h₂
  rcases h₁ with ⟨hi, hj, hij⟩
  simp only [nsHeight_a, nsHeight_b, nsHeight_w1, nsCurveUp_a_b, nsCurveUp_w1_b,
    linearInterp_eq] at hx ⊢
  rw [bentCurve_ge_one _ _ _ _ hlo.le] at hx
  rcases h₂ with rfl | rfl <;>
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3] at hx ⊢
  all_goals first
    | (exfalso; linarith)
    | (refine ⟨(by
          rw [Sym2.eq_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' _ _ hlo' hhi' hx' ↦ ?_⟩
       rw [bentCurve_ge_one _ _ _ _ hlo'.le] at hx'; linarith)

/-- Crossing classification between a `C₆` edge and a `V₃` edge. -/
private theorem hc6_v3 {i j jb : Fin 5}
    (h₁ : nsEdgeUp (.a i) (.b j)) (h₂ : nsEdgeUp .w3 (.b jb))
    {y : ℝ} (hlo : 1 < y) (hhi : y < 2)
    (hx : nsCurveUp (.a i) (.b j) y = nsCurveUp .w3 (.b jb) y) :
    s(s(NSVert.a i, NSVert.b j), s(NSVert.w3, NSVert.b jb)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i) < y' → y' < nsHeight (.b j) →
      nsHeight .w3 < y' → y' < nsHeight (.b jb) →
      nsCurveUp (.a i) (.b j) y' = nsCurveUp .w3 (.b jb) y' → y = y') := by
  simp only [nsEdgeUp_iff] at h₁ h₂
  rcases h₁ with ⟨hi, hj, hij⟩
  simp only [nsHeight_a, nsHeight_b, nsHeight_w3, nsCurveUp_a_b, nsCurveUp_w3_b,
    linearInterp_eq] at hx ⊢
  rw [bentCurve_ge_one _ _ _ _ hlo.le] at hx
  rcases h₂ with rfl | rfl <;>
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3] at hx ⊢
  all_goals first
    | (exfalso; linarith)
    | (refine ⟨(by
          rw [Sym2.eq_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' _ _ hlo' hhi' hx' ↦ ?_⟩
       rw [bentCurve_ge_one _ _ _ _ hlo'.le] at hx'; linarith)

/-- Crossing classification between a `C₆` edge and `(a 1, zL k)`. -/
private theorem hc6_a1zL {i j : Fin 5} {k : Fin 3}
    (h₁ : nsEdgeUp (.a i) (.b j)) {y : ℝ} (hlo : 0 < y) (hhi : y < 1 / 2)
    (hx : nsCurveUp (.a i) (.b j) y = nsCurveUp (.a 1) (.zL k) y) :
    s(s(NSVert.a i, NSVert.b j), s(NSVert.a 1, NSVert.zL k)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i) < y' → y' < nsHeight (.b j) →
      nsHeight (.a 1) < y' → y' < nsHeight (.zL k) →
      nsCurveUp (.a i) (.b j) y' = nsCurveUp (.a 1) (.zL k) y' → y = y') := by
  simp only [nsEdgeUp_iff] at h₁
  rcases h₁ with ⟨hi, hj, hij⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [nsHeight_a, nsHeight_b, nsHeight_zL, nsCurveUp_a_b, nsCurveUp_a_zL,
    nsCurvedXPos_a1, linearInterp_eq] at hx ⊢
  rw [bentCurve_le_one _ _ _ _ (by linarith)] at hx
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hx ⊢
  all_goals norm_num at hx
  all_goals first
    | (exfalso; linarith)
    | (refine ⟨(by
          rw [Sym2.eq_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' _ _ hlo' hhi' hx' ↦ ?_⟩
       rw [bentCurve_le_one _ _ _ _ (by linarith)] at hx'; norm_num at hx'; linarith)

/-- Crossing classification between a `C₆` edge and `(a 3, zR k)`. -/
private theorem hc6_a3zR {i j : Fin 5} {k : Fin 3}
    (h₁ : nsEdgeUp (.a i) (.b j)) {y : ℝ} (hlo : 0 < y) (hhi : y < 1 / 2)
    (hx : nsCurveUp (.a i) (.b j) y = nsCurveUp (.a 3) (.zR k) y) :
    s(s(NSVert.a i, NSVert.b j), s(NSVert.a 3, NSVert.zR k)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i) < y' → y' < nsHeight (.b j) →
      nsHeight (.a 3) < y' → y' < nsHeight (.zR k) →
      nsCurveUp (.a i) (.b j) y' = nsCurveUp (.a 3) (.zR k) y' → y = y') := by
  simp only [nsEdgeUp_iff] at h₁
  rcases h₁ with ⟨hi, hj, hij⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [nsHeight_a, nsHeight_b, nsHeight_zR, nsCurveUp_a_b, nsCurveUp_a_zR,
    nsCurvedXPos_a3, linearInterp_eq] at hx ⊢
  rw [bentCurve_le_one _ _ _ _ (by linarith)] at hx
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hx ⊢
  all_goals norm_num at hx
  all_goals first
    | (exfalso; linarith)
    | (refine ⟨(by
          rw [Sym2.eq_swap]
          simp only [mem_nsCrossingPairs_iff, eq_self, true_or, or_true]),
          fun y' _ _ hlo' hhi' hx' ↦ ?_⟩
       rw [bentCurve_le_one _ _ _ _ (by linarith)] at hx'; norm_num at hx'; linarith)

/-- `C₆` never crosses `(zL k, w2)` on `(1/2, 1)`. -/
private theorem hc6_zLw2 {i j : Fin 5} {k : Fin 3}
    (h₁ : nsEdgeUp (.a i) (.b j)) {y : ℝ} (hlo : 1 / 2 < y) (hhi : y < 1) :
    nsCurveUp (.a i) (.b j) y ≠ nsCurveUp (.zL k) .w2 y := by
  intro hx
  simp only [nsEdgeUp_iff] at h₁
  rcases h₁ with ⟨hi, hj, hij⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [nsCurveUp_a_b, nsCurveUp_zL_w2, linearInterp_eq] at hx
  rw [bentCurve_le_one _ _ _ _ hhi.le] at hx
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hx
  all_goals norm_num at hx
  all_goals linarith

/-- `C₆` never crosses `(zR k, w2)` on `(1/2, 1)`. -/
private theorem hc6_zRw2 {i j : Fin 5} {k : Fin 3}
    (h₁ : nsEdgeUp (.a i) (.b j)) {y : ℝ} (hlo : 1 / 2 < y) (hhi : y < 1) :
    nsCurveUp (.a i) (.b j) y ≠ nsCurveUp (.zR k) .w2 y := by
  intro hx
  simp only [nsEdgeUp_iff] at h₁
  rcases h₁ with ⟨hi, hj, hij⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [nsCurveUp_a_b, nsCurveUp_zR_w2, linearInterp_eq] at hx
  rw [bentCurve_le_one _ _ _ _ hhi.le] at hx
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_a3,
    c6Mid_2_1, c6Mid_1_2, c6Mid_1_3, c6Mid_3_1, c6Mid_3_2, c6Mid_2_3,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hx
  all_goals norm_num at hx
  all_goals linarith

/-- Symmetry wrapper for crossing classification. -/
private theorem hsymm {u₁ v₁ u₂ v₂ : NSVert} {y : ℝ}
    (h : s(s(u₂, v₂), s(u₁, v₁)) ∈ nsCrossingPairs ∧
      (∀ y', nsHeight u₂ < y' → y' < nsHeight v₂ → nsHeight u₁ < y' → y' < nsHeight v₁ →
        nsCurveUp u₂ v₂ y' = nsCurveUp u₁ v₁ y' → y = y')) :
    s(s(u₁, v₁), s(u₂, v₂)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight u₁ < y' → y' < nsHeight v₁ → nsHeight u₂ < y' → y' < nsHeight v₂ →
      nsCurveUp u₁ v₁ y' = nsCurveUp u₂ v₂ y' → y = y') :=
  ⟨by rw [Sym2.eq_swap]; exact h.1, fun y' h1 h2 h3 h4 hx' ↦ h.2 y' h3 h4 h1 h2 hx'.symm⟩

private theorem nsEdgeUp_a_pilL {i : Fin 5} {c : Fin 16} (h : nsEdgeUp (.a i) (.pilL c)) :
    i = 0 := by
  fin_cases i <;> simp [nsEdgeUp_iff] at h ⊢

private theorem nsEdgeUp_a_pilR {i : Fin 5} {c : Fin 16} (h : nsEdgeUp (.a i) (.pilR c)) :
    i = 4 := by
  fin_cases i <;> simp [nsEdgeUp_iff] at h ⊢

private theorem nsEdgeUp_a_zL {i : Fin 5} {k : Fin 3} (h : nsEdgeUp (.a i) (.zL k)) :
    i = 1 := by
  fin_cases i <;> simp [nsEdgeUp_iff] at h ⊢

private theorem nsEdgeUp_a_zR {i : Fin 5} {k : Fin 3} (h : nsEdgeUp (.a i) (.zR k)) :
    i = 3 := by
  fin_cases i <;> simp [nsEdgeUp_iff] at h ⊢

private theorem nsEdgeUp_pilL_b {c : Fin 16} {j : Fin 5} (h : nsEdgeUp (.pilL c) (.b j)) :
    j = 0 := by
  fin_cases j <;> simp [nsEdgeUp_iff] at h ⊢

private theorem nsEdgeUp_pilR_b {c : Fin 16} {j : Fin 5} (h : nsEdgeUp (.pilR c) (.b j)) :
    j = 4 := by
  fin_cases j <;> simp [nsEdgeUp_iff] at h ⊢

/-- Classify crossings when the first upward edge starts at `NSVert.a i₁`. -/
private theorem nsCurveUp_class_a {i₁ : Fin 5} {v₁ u₂ v₂ : NSVert}
    (h₁ : nsEdgeUp (.a i₁) v₁) (h₂ : nsEdgeUp u₂ v₂)
    (hne : s(NSVert.a i₁, v₁) ≠ s(u₂, v₂)) {y : ℝ}
    (hlo₁ : nsHeight (.a i₁) < y) (hhi₁ : y < nsHeight v₁)
    (hlo₂ : nsHeight u₂ < y) (hhi₂ : y < nsHeight v₂)
    (hx : nsCurveUp (.a i₁) v₁ y = nsCurveUp u₂ v₂ y) :
    s(s(NSVert.a i₁, v₁), s(u₂, v₂)) ∈ nsCrossingPairs ∧
    (∀ y', nsHeight (.a i₁) < y' → y' < nsHeight v₁ → nsHeight u₂ < y' → y' < nsHeight v₂ →
      nsCurveUp (.a i₁) v₁ y' = nsCurveUp u₂ v₂ y' → y = y') := by
  cases v₁ with
  | pilL c₁ =>
    have hi0 : i₁ = 0 := nsEdgeUp_a_pilL h₁
    subst hi0
    have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).1 ⟨c₁, Or.inl ⟨rfl, rfl⟩⟩
    cases u₂ with
    | a i₂ =>
      cases v₂ with
      | pilL c₂ =>
        have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
        subst hi20
        have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
        have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
        simp only [nsHeight_a, nsHeight_pilL, nsCurveUp_a_pilL, nsCurvedXPos_a0,
          linearInterp_eq] at hlo₁ hhi₁ hx
        exfalso; apply hcv; nlinarith
      | pilR c₂ =>
        have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
        subst hi24
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | b _ | zL _ | zR _ =>
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
          ⟨by simp, (by simp only [nsHeight_b, nsHeight_zL, nsHeight_zR]; norm_num),
           by simp, by simp⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | zL _ | zR _ =>
      cases v₂ with
      | w2 =>
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
          ⟨(by simp only [nsHeight_zL, nsHeight_zR]; norm_num),
           (by simp only [nsHeight_w2]; norm_num),
           by simp, by simp⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilL _ | pilR _ | w1 | w3 =>
      cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
      simp only [nsHeight_pilL, nsHeight_pilR, nsHeight_w1, nsHeight_w3] at hhi₁ hlo₂; linarith
    | botU _ _ =>
      cases v₂ with
      | a _ => simp only [nsHeight_a] at hlo₁ hhi₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | b _ =>
      cases v₂ with
      | topU _ _ => simp only [nsHeight_pilL, nsHeight_b] at hhi₁ hlo₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
  | pilR c₁ =>
    have hi4 : i₁ = 4 := nsEdgeUp_a_pilR h₁
    subst hi4
    have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.1 ⟨c₁, Or.inl ⟨rfl, rfl⟩⟩
    cases u₂ with
    | a i₂ =>
      cases v₂ with
      | pilR c₂ =>
        have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
        subst hi24
        have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
        have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
        simp only [nsHeight_a, nsHeight_pilR, nsCurveUp_a_pilR, nsCurvedXPos_a4,
          linearInterp_eq] at hlo₁ hhi₁ hx
        exfalso; apply hcv; nlinarith
      | pilL c₂ =>
        have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
        subst hi20
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | b _ | zL _ | zR _ =>
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
          ⟨by simp, (by simp only [nsHeight_b, nsHeight_zL, nsHeight_zR]; norm_num),
           by simp, by simp⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | zL _ | zR _ =>
      cases v₂ with
      | w2 =>
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
          ⟨(by simp only [nsHeight_zL, nsHeight_zR]; norm_num),
           (by simp only [nsHeight_w2]; norm_num),
           by simp, by simp⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilL _ | pilR _ | w1 | w3 =>
      cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
      simp only [nsHeight_pilL, nsHeight_pilR, nsHeight_w1, nsHeight_w3] at hhi₁ hlo₂; linarith
    | botU _ _ =>
      cases v₂ with
      | a _ => simp only [nsHeight_a] at hlo₁ hhi₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | b _ =>
      cases v₂ with
      | topU _ _ => simp only [nsHeight_pilR, nsHeight_b] at hhi₁ hlo₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
  | b j₁ =>
    have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
      ⟨by simp, by simp,
       by simp, by simp⟩
    cases u₂ with
    | a i₂ =>
      cases v₂ with
      | b j₂ => simp only [nsHeight_a, nsHeight_b] at hlo₁ hhi₁; exact hc6_c6 h₁ h₂ hne hlo₁ hhi₁ hx
      | pilL c₂ =>
        have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
        subst hi20
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | pilR c₂ =>
        have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
        subst hi24
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | zL k =>
        have hi21 : i₂ = 1 := nsEdgeUp_a_zL h₂
        subst hi21
        simp only [nsHeight_a, nsHeight_zL] at hlo₂ hhi₂; exact hc6_a1zL h₁ hlo₂ hhi₂ hx
      | zR k =>
        have hi23 : i₂ = 3 := nsEdgeUp_a_zR h₂
        subst hi23
        simp only [nsHeight_a, nsHeight_zR] at hlo₂ hhi₂; exact hc6_a3zR h₁ hlo₂ hhi₂ hx
      | _ => simp [nsEdgeUp_iff] at h₂
    | w1 =>
      cases v₂ with
      | b jb => simp only [nsHeight_w1, nsHeight_b] at hlo₂ hhi₂; exact hc6_v1 h₁ h₂ hlo₂ hhi₂ hx
      | _ => simp [nsEdgeUp_iff] at h₂
    | w3 =>
      cases v₂ with
      | b jb => simp only [nsHeight_w3, nsHeight_b] at hlo₂ hhi₂; exact hc6_v3 h₁ h₂ hlo₂ hhi₂ hx
      | _ => simp [nsEdgeUp_iff] at h₂
    | zL k =>
      cases v₂ with
      | w2 =>
        simp only [nsHeight_zL, nsHeight_w2] at hlo₂ hhi₂
        exact absurd hx (hc6_zLw2 h₁ hlo₂ hhi₂)
      | _ => simp [nsEdgeUp_iff] at h₂
    | zR k =>
      cases v₂ with
      | w2 =>
        simp only [nsHeight_zR, nsHeight_w2] at hlo₂ hhi₂
        exact absurd hx (hc6_zRw2 h₁ hlo₂ hhi₂)
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilL c₂ =>
      cases v₂ with
      | b jb =>
        have hjb0 : jb = 0 := nsEdgeUp_pilL_b h₂
        subst hjb0
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilR c₂ =>
      cases v₂ with
      | b jb =>
        have hjb4 : jb = 4 := nsEdgeUp_pilR_b h₂
        subst hjb4
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
        linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | botU _ _ =>
      cases v₂ with
      | a _ => simp only [nsHeight_a] at hlo₁ hhi₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | b _ =>
      cases v₂ with
      | topU _ _ => simp only [nsHeight_b] at hhi₁ hlo₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
  | zL k₁ =>
    have hi1 : i₁ = 1 := nsEdgeUp_a_zL h₁
    subst hi1
    have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
      ⟨by simp, (by simp only [nsHeight_zL]; norm_num),
       by simp, by simp⟩
    cases u₂ with
    | a i₂ =>
      cases v₂ with
      | b j₂ =>
        simp only [nsHeight_a, nsHeight_zL] at hlo₁ hhi₁
        exact hsymm (hc6_a1zL h₂ hlo₁ hhi₁ hx.symm)
      | pilL c₂ =>
        have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
        subst hi20
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | pilR c₂ =>
        have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
        subst hi24
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | zL k₂ =>
        have hi21 : i₂ = 1 := nsEdgeUp_a_zL h₂
        subst hi21
        have hk : k₁ ≠ k₂ := fun heq ↦ by subst heq; exact hne rfl
        have hkv : (k₁.val : ℝ) ≠ (k₂.val : ℝ) := fun heq ↦ hk (Fin.ext (by exact_mod_cast heq))
        simp only [nsHeight_a, nsHeight_zL, nsCurveUp_a_zL, nsCurvedXPos_a1,
          linearInterp_eq] at hlo₁ hhi₁ hx
        norm_num at hlo₁ hhi₁ hx
        exfalso; rcases hx with heq | hy0
        · exact hkv (by exact_mod_cast heq)
        · linarith
      | zR k₂ =>
        have hi23 : i₂ = 3 := nsEdgeUp_a_zR h₂
        subst hi23
        simp only [nsHeight_a, nsHeight_zL, nsCurveUp_a_zL, nsCurveUp_a_zR,
          nsCurvedXPos_a1, nsCurvedXPos_a3, linearInterp_eq] at hlo₁ hhi₁ hx
        norm_num at hlo₁ hhi₁ hx
        have hk1 : (k₁.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k₁.val ≤ 2)
        have hk2 : 0 ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
        exfalso; nlinarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | botU _ _ =>
      cases v₂ with
      | a _ => simp only [nsHeight_a] at hlo₁ hhi₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | b _ =>
      cases v₂ with
      | topU _ _ => simp only [nsHeight_zL, nsHeight_b] at hhi₁ hlo₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilL _ | pilR _ | w1 | w3 | zL _ | zR _ =>
      cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
      simp only [nsHeight_zL, nsHeight_zR, nsHeight_pilL, nsHeight_pilR, nsHeight_w1,
        nsHeight_w3] at hhi₁ hlo₂
      linarith
    | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
  | zR k₁ =>
    have hi3 : i₁ = 3 := nsEdgeUp_a_zR h₁
    subst hi3
    have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
      ⟨by simp, (by simp only [nsHeight_zR]; norm_num),
       by simp, by simp⟩
    cases u₂ with
    | a i₂ =>
      cases v₂ with
      | b j₂ =>
        simp only [nsHeight_a, nsHeight_zR] at hlo₁ hhi₁
        exact hsymm (hc6_a3zR h₂ hlo₁ hhi₁ hx.symm)
      | pilL c₂ =>
        have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
        subst hi20
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | pilR c₂ =>
        have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
        subst hi24
        have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
        linarith
      | zL k₂ =>
        have hi21 : i₂ = 1 := nsEdgeUp_a_zL h₂
        subst hi21
        simp only [nsHeight_a, nsHeight_zR, nsCurveUp_a_zR, nsCurveUp_a_zL,
          nsCurvedXPos_a3, nsCurvedXPos_a1, linearInterp_eq] at hlo₁ hhi₁ hx
        norm_num at hlo₁ hhi₁ hx
        have hk1 : 0 ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
        have hk2 : (k₂.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k₂.val ≤ 2)
        exfalso; nlinarith
      | zR k₂ =>
        have hi23 : i₂ = 3 := nsEdgeUp_a_zR h₂
        subst hi23
        have hk : k₁ ≠ k₂ := fun heq ↦ by subst heq; exact hne rfl
        have hkv : (k₁.val : ℝ) ≠ (k₂.val : ℝ) := fun heq ↦ hk (Fin.ext (by exact_mod_cast heq))
        simp only [nsHeight_a, nsHeight_zR, nsCurveUp_a_zR, nsCurvedXPos_a3,
          linearInterp_eq] at hlo₁ hhi₁ hx
        norm_num at hlo₁ hhi₁ hx
        exfalso; rcases hx with heq | hy0
        · exact hkv (by exact_mod_cast heq)
        · linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | botU _ _ =>
      cases v₂ with
      | a _ => simp only [nsHeight_a] at hlo₁ hhi₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | b _ =>
      cases v₂ with
      | topU _ _ => simp only [nsHeight_zR, nsHeight_b] at hhi₁ hlo₂; linarith
      | _ => simp [nsEdgeUp_iff] at h₂
    | pilL _ | pilR _ | w1 | w3 | zL _ | zR _ =>
      cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
      simp only [nsHeight_zL, nsHeight_zR, nsHeight_pilL, nsHeight_pilR, nsHeight_w1,
        nsHeight_w3] at hhi₁ hlo₂
      linarith
    | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
  | _ => simp [nsEdgeUp_iff] at h₁

/-- Every crossing `(p, y)` in `nsCurvedDrawing` has `p ∈ nsCrossingPairs`, and `y` is uniquely
determined by `p`. -/
private theorem nsCurvedDrawing_crossing_classify :
    (∀ q ∈ nsCurvedDrawing.crossingSet, q.1 ∈ nsCrossingPairs) ∧
    (∀ p y₁ y₂, nsCurvedDrawing.EdgeCrossesAt p y₁ →
      nsCurvedDrawing.EdgeCrossesAt p y₂ → y₁ = y₂) := by
  -- Helper: classify any crossing between two upward edges `h₁ : nsEdgeUp u₁ v₁` and `h₂ : nsEdgeUp
  -- u₂ v₂`.
  have hclass : ∀ {u₁ v₁ u₂ v₂ : NSVert} (h₁ : nsEdgeUp u₁ v₁) (h₂ : nsEdgeUp u₂ v₂)
      (hne : s(u₁, v₁) ≠ s(u₂, v₂)) {y : ℝ}
      (hlo₁ : nsHeight u₁ < y) (hhi₁ : y < nsHeight v₁)
      (hlo₂ : nsHeight u₂ < y) (hhi₂ : y < nsHeight v₂)
      (hx : nsCurveUp u₁ v₁ y = nsCurveUp u₂ v₂ y),
      s(s(u₁, v₁), s(u₂, v₂)) ∈ nsCrossingPairs ∧
      (∀ y', nsHeight u₁ < y' → y' < nsHeight v₁ → nsHeight u₂ < y' → y' < nsHeight v₂ →
        nsCurveUp u₁ v₁ y' = nsCurveUp u₂ v₂ y' → y = y') := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx
    -- Split by edge type of `(u₁, v₁)` and `(u₂, v₂)`.
    -- First handle `L_bot` (y < 0) and `L_top` (y > 2) immediately via height disjointness.
    cases u₁ with
    | botU c₁ i₁ =>
      cases v₁ with
      | a j₁ =>
        simp only [nsHeight_botU, nsHeight_a] at hlo₁ hhi₁
        cases u₂ with
        | botU c₂ i₂ =>
          cases v₂ with
          | a j₂ =>
            simp only [nsHeight_botU, nsHeight_a] at hlo₂ hhi₂
            exact absurd hx (botU_no_cross h₁ h₂ hne hlo₁ hlo₂ hhi₁)
          | _ => simp [nsEdgeUp_iff] at h₂
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_b] at hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
        | _ =>
          simp only [nsHeight_a, nsHeight_pilL, nsHeight_pilR, nsHeight_w1, nsHeight_w3,
            nsHeight_zL, nsHeight_zR] at hlo₂
          linarith
      | _ => simp [nsEdgeUp_iff] at h₁
    | b j₁ =>
      cases v₁ with
      | topU c₁ i₁ =>
        simp only [nsHeight_b, nsHeight_topU] at hlo₁ hhi₁
        cases u₂ with
        | b j₂ =>
          cases v₂ with
          | topU c₂ i₂ =>
            simp only [nsHeight_b, nsHeight_topU] at hlo₂ hhi₂
            exact absurd hx (topU_no_cross h₁ h₂ hne hlo₁ hhi₁ hhi₂)
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ =>
          cases v₂ with
          | a _ => simp only [nsHeight_a] at hhi₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
        | _ =>
          cases v₂ with
          | topU _ _ | botU _ _ => simp [nsEdgeUp_iff] at h₂
          | _ =>
            simp only [nsHeight_a, nsHeight_b, nsHeight_pilL, nsHeight_pilR, nsHeight_w1,
              nsHeight_w2, nsHeight_w3, nsHeight_zL, nsHeight_zR] at hhi₂
            linarith
      | _ => simp [nsEdgeUp_iff] at h₁
    | topU _ _ | w2 => cases v₁ <;> simp [nsEdgeUp_iff] at h₁
    | a i₁ => exact nsCurveUp_class_a h₁ h₂ hne hlo₁ hhi₁ hlo₂ hhi₂ hx
    | zL k₁ =>
      cases v₁ with
      | w2 =>
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
          ⟨(by simp only [nsHeight_zL]; norm_num), (by simp only [nsHeight_w2]; norm_num),
           by simp, by simp⟩
        cases u₂ with
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            simp only [nsHeight_zL, nsHeight_w2] at hlo₁ hhi₁
            exact absurd hx.symm (hc6_zLw2 h₂ hlo₁ hhi₁)
          | pilL c₂ =>
            have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
            subst hi20
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
            linarith
          | pilR c₂ =>
            have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
            subst hi24
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
            linarith
          | zL _ | zR _ => simp only [nsHeight_zL, nsHeight_zR] at hlo₁ hhi₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | zL k₂ =>
          cases v₂ with
          | w2 =>
            have hk : k₁ ≠ k₂ := fun heq ↦ by subst heq; exact hne rfl
            have hkv : (k₁.val : ℝ) ≠ (k₂.val : ℝ) := fun heq ↦ hk (Fin.ext (by exact_mod_cast heq))
            simp only [nsHeight_zL, nsHeight_w2, nsCurveUp_zL_w2, linearInterp_eq] at hlo₁ hhi₁ hx
            norm_num at hlo₁ hhi₁ hx
            exfalso; apply hkv; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | zR k₂ =>
          cases v₂ with
          | w2 =>
            simp only [nsHeight_zL, nsHeight_w2, nsCurveUp_zL_w2, nsCurveUp_zR_w2,
              linearInterp_eq] at hlo₁ hhi₁ hx
            norm_num at hlo₁ hhi₁ hx
            have hk1 : (k₁.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k₁.val ≤ 2)
            have hk2 : 0 ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
            exfalso; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ =>
          cases v₂ with
          | a _ => simp only [nsHeight_zL, nsHeight_a] at hlo₁ hhi₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_w2, nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilL _ | pilR _ | w1 | w3 =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_w2, nsHeight_pilL, nsHeight_pilR, nsHeight_w1,
            nsHeight_w3] at hhi₁ hlo₂
          linarith
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
    | zR k₁ =>
      cases v₁ with
      | w2 =>
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
          ⟨(by simp only [nsHeight_zR]; norm_num), (by simp only [nsHeight_w2]; norm_num),
           by simp, by simp⟩
        cases u₂ with
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            simp only [nsHeight_zR, nsHeight_w2] at hlo₁ hhi₁
            exact absurd hx.symm (hc6_zRw2 h₂ hlo₁ hhi₁)
          | pilL c₂ =>
            have hi20 : i₂ = 0 := nsEdgeUp_a_pilL h₂
            subst hi20
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
            linarith
          | pilR c₂ =>
            have hi24 : i₂ = 4 := nsEdgeUp_a_pilR h₂
            subst hi24
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inl ⟨rfl, rfl⟩⟩
            linarith
          | zL _ | zR _ => simp only [nsHeight_zL, nsHeight_zR] at hlo₁ hhi₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | zL k₂ =>
          cases v₂ with
          | w2 =>
            simp only [nsHeight_zR, nsHeight_w2, nsCurveUp_zR_w2, nsCurveUp_zL_w2,
              linearInterp_eq] at hlo₁ hhi₁ hx
            norm_num at hlo₁ hhi₁ hx
            have hk1 : 0 ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
            have hk2 : (k₂.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k₂.val ≤ 2)
            exfalso; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | zR k₂ =>
          cases v₂ with
          | w2 =>
            have hk : k₁ ≠ k₂ := fun heq ↦ by subst heq; exact hne rfl
            have hkv : (k₁.val : ℝ) ≠ (k₂.val : ℝ) := fun heq ↦ hk (Fin.ext (by exact_mod_cast heq))
            simp only [nsHeight_zR, nsHeight_w2, nsCurveUp_zR_w2, linearInterp_eq] at hlo₁ hhi₁ hx
            norm_num at hlo₁ hhi₁ hx
            exfalso; apply hkv; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ =>
          cases v₂ with
          | a _ => simp only [nsHeight_zR, nsHeight_a] at hlo₁ hhi₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_w2, nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilL _ | pilR _ | w1 | w3 =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_w2, nsHeight_pilL, nsHeight_pilR, nsHeight_w1,
            nsHeight_w3] at hhi₁ hlo₂
          linarith
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
    | pilL c₁ =>
      cases v₁ with
      | b j₁ =>
        have hj0 : j₁ = 0 := nsEdgeUp_pilL_b h₁
        subst hj0
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).1 ⟨c₁, Or.inr ⟨rfl, rfl⟩⟩
        cases u₂ with
        | pilL c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj20 : j₂ = 0 := nsEdgeUp_pilL_b h₂
            subst hj20
            have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
            have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
            simp only [nsHeight_pilL, nsHeight_b, nsCurveUp_pilL_b, nsCurvedXPos_b0,
              linearInterp_eq] at hlo₁ hhi₁ hx
            exfalso; apply hcv; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilR c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj24 : j₂ = 4 := nsEdgeUp_pilR_b h₂
            subst hj24
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | w1 | w3 =>
          cases v₂ with
          | b j₂ =>
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
              ⟨by simp, by simp, by simp, by simp⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
              ⟨by simp, by simp, by simp, by simp⟩
            linarith
          | pilL _ | pilR _ | zL _ | zR _ =>
            simp only [nsHeight_pilL, nsHeight_pilR, nsHeight_zL, nsHeight_zR] at hlo₁ hhi₂
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ | zL _ | zR _ =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_pilL, nsHeight_a, nsHeight_w2] at hlo₁ hhi₂; linarith
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
    | pilR c₁ =>
      cases v₁ with
      | b j₁ =>
        have hj4 : j₁ = 4 := nsEdgeUp_pilR_b h₁
        subst hj4
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.1 ⟨c₁, Or.inr ⟨rfl, rfl⟩⟩
        cases u₂ with
        | pilR c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj24 : j₂ = 4 := nsEdgeUp_pilR_b h₂
            subst hj24
            have hc : c₁ ≠ c₂ := fun heq ↦ by subst heq; exact hne rfl
            have hcv : (c₁.val : ℝ) ≠ (c₂.val : ℝ) := fun heq ↦ hc (Fin.ext (by exact_mod_cast heq))
            simp only [nsHeight_pilR, nsHeight_b, nsCurveUp_pilR_b, nsCurvedXPos_b4,
              linearInterp_eq] at hlo₁ hhi₁ hx
            exfalso; apply hcv; nlinarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilL c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj20 : j₂ = 0 := nsEdgeUp_pilL_b h₂
            subst hj20
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | w1 | w3 =>
          cases v₂ with
          | b j₂ =>
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
              ⟨by simp, by simp, by simp, by simp⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.2
              ⟨by simp, by simp, by simp, by simp⟩
            linarith
          | pilL _ | pilR _ | zL _ | zR _ =>
            simp only [nsHeight_pilR, nsHeight_pilL, nsHeight_zL, nsHeight_zR] at hlo₁ hhi₂
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ | zL _ | zR _ =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_pilR, nsHeight_a, nsHeight_w2] at hlo₁ hhi₂; linarith
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
    | w1 =>
      cases v₁ with
      | b j₁ =>
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
          ⟨by simp, by simp, by simp, by simp⟩
        cases u₂ with
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            simp only [nsHeight_w1, nsHeight_b] at hlo₁ hhi₁
            exact hsymm (hc6_v1 h₂ h₁ hlo₁ hhi₁ hx.symm)
          | pilL _ | pilR _ | zL _ | zR _ =>
            simp only [nsHeight_w1, nsHeight_pilL, nsHeight_pilR, nsHeight_zL,
              nsHeight_zR] at hlo₁ hhi₂
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | w1 =>
          cases v₂ with
          | b j₂ =>
            simp only [nsEdgeUp_iff] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact absurd rfl hne
            · simp only [nsHeight_w1, nsHeight_b, nsCurveUp_w1_b, nsCurvedXPos_b1,
                nsCurvedXPos_b2, linearInterp_eq] at hlo₁ hhi₁ hx; linarith
            · simp only [nsHeight_w1, nsHeight_b, nsCurveUp_w1_b, nsCurvedXPos_b1,
                nsCurvedXPos_b2, linearInterp_eq] at hlo₁ hhi₁ hx; linarith
            · exact absurd rfl hne
          | _ => simp [nsEdgeUp_iff] at h₂
        | w3 =>
          cases v₂ with
          | b j₂ =>
            simp only [nsEdgeUp_iff] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
              (simp only [nsHeight_w1, nsHeight_b, nsCurveUp_w1_b, nsCurveUp_w3_b,
                 nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
                 linearInterp_eq] at hlo₁ hhi₁ hx; linarith)
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilL c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj20 : j₂ = 0 := nsEdgeUp_pilL_b h₂
            subst hj20
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilR c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj24 : j₂ = 4 := nsEdgeUp_pilR_b h₂
            subst hj24
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ | zL _ | zR _ =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_w1, nsHeight_a, nsHeight_w2] at hlo₁ hhi₂; linarith
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
    | w3 =>
      cases v₁ with
      | b j₁ =>
        have hb1 := (nsCurveUp_band_bounds h₁ hlo₁ hhi₁).2.2
          ⟨by simp, by simp, by simp, by simp⟩
        cases u₂ with
        | a i₂ =>
          cases v₂ with
          | b j₂ =>
            simp only [nsHeight_w3, nsHeight_b] at hlo₁ hhi₁
            exact hsymm (hc6_v3 h₂ h₁ hlo₁ hhi₁ hx.symm)
          | pilL _ | pilR _ | zL _ | zR _ =>
            simp only [nsHeight_w3, nsHeight_pilL, nsHeight_pilR, nsHeight_zL,
              nsHeight_zR] at hlo₁ hhi₂
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | w1 =>
          cases v₂ with
          | b j₂ =>
            simp only [nsEdgeUp_iff] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
              (simp only [nsHeight_w3, nsHeight_b, nsCurveUp_w3_b, nsCurveUp_w1_b,
                 nsCurvedXPos_b1, nsCurvedXPos_b2, nsCurvedXPos_b3,
                 linearInterp_eq] at hlo₁ hhi₁ hx; linarith)
          | _ => simp [nsEdgeUp_iff] at h₂
        | w3 =>
          cases v₂ with
          | b j₂ =>
            simp only [nsEdgeUp_iff] at h₁ h₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact absurd rfl hne
            · simp only [nsHeight_w3, nsHeight_b, nsCurveUp_w3_b, nsCurvedXPos_b2,
                nsCurvedXPos_b3, linearInterp_eq] at hlo₁ hhi₁ hx; linarith
            · simp only [nsHeight_w3, nsHeight_b, nsCurveUp_w3_b, nsCurvedXPos_b2,
                nsCurvedXPos_b3, linearInterp_eq] at hlo₁ hhi₁ hx; linarith
            · exact absurd rfl hne
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilL c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj20 : j₂ = 0 := nsEdgeUp_pilL_b h₂
            subst hj20
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | pilR c₂ =>
          cases v₂ with
          | b j₂ =>
            have hj24 : j₂ = 4 := nsEdgeUp_pilR_b h₂
            subst hj24
            have hb2 := (nsCurveUp_band_bounds h₂ hlo₂ hhi₂).2.1 ⟨c₂, Or.inr ⟨rfl, rfl⟩⟩
            linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | botU _ _ | zL _ | zR _ =>
          cases v₂ <;> simp only [nsEdgeUp_iff] at h₂
          simp only [nsHeight_w3, nsHeight_a, nsHeight_w2] at hlo₁ hhi₂; linarith
        | b _ =>
          cases v₂ with
          | topU _ _ => simp only [nsHeight_b] at hhi₁ hlo₂; linarith
          | _ => simp [nsEdgeUp_iff] at h₂
        | topU _ _ | w2 => cases v₂ <;> simp [nsEdgeUp_iff] at h₂
      | _ => simp [nsEdgeUp_iff] at h₁
  -- Helper: orient any `nsAdj` edge upward.
  have hori : ∀ {u v : NSVert} (h : nsReebGraph.graph.Adj u v),
      ∃ (a b : NSVert) (hab : nsEdgeUp a b),
        s(u, v) = s(a, b) ∧ nsReebGraph.lo u v = nsHeight a ∧ nsReebGraph.hi u v = nsHeight b ∧
        ∀ y ∈ Icc (nsHeight a) (nsHeight b), nsCurvedDrawing.xEdge h y = nsCurveUp a b y := by
    intro u v h
    rcases h with h | h
    · have hlt := nsEdgeUp_height_lt h
      refine ⟨u, v, h, rfl, by simp [ReebGraph.lo_eq_min, nsReebGraph_height, min_eq_left hlt.le],
        by simp [ReebGraph.hi_eq_max, nsReebGraph_height, max_eq_right hlt.le],
        fun y _ ↦ nsCurvedDrawing_xEdge_of_up h y⟩
    · have hgt := nsEdgeUp_height_lt h
      refine ⟨v, u, h, Sym2.eq_swap, ReebGraph.lo_eq_right hgt.le,
        ReebGraph.hi_eq_left hgt.le, fun y hy ↦ ?_⟩
      have hy' : y ∈ Icc (nsReebGraph.lo u v) (nsReebGraph.hi u v) := by
        rwa [ReebGraph.lo_eq_right hgt.le, ReebGraph.hi_eq_left hgt.le]
      rw [← nsCurvedDrawing.xEdge_symm (Or.inr h) y hy', nsCurvedDrawing_xEdge_of_up h y]
  constructor
  · rintro ⟨p, y⟩ hq
    rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
    rcases hq with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    obtain ⟨a₁, b₁, ha₁, hs₁, hlo₁', hhi₁', hx₁⟩ := hori h₁
    obtain ⟨a₂, b₂, ha₂, hs₂, hlo₂', hhi₂', hx₂⟩ := hori h₂
    rw [hs₁, hs₂] at hne ⊢
    rw [hlo₁'] at hlo₁; rw [hhi₁'] at hhi₁; rw [hlo₂'] at hlo₂; rw [hhi₂'] at hhi₂
    rw [hx₁ y ⟨hlo₁.le, hhi₁.le⟩, hx₂ y ⟨hlo₂.le, hhi₂.le⟩] at hx
    exact (hclass ha₁ ha₂ hne hlo₁ hhi₁ hlo₂ hhi₂ hx).1
  · intro p y₁ y₂ hc₁ hc₂
    rw [ReebDrawing.edgeCrossesAt_iff] at hc₁
    rcases hc₁ with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    obtain ⟨a₁, b₁, ha₁, hs₁, hlo₁', hhi₁', hx₁⟩ := hori h₁
    obtain ⟨a₂, b₂, ha₂, hs₂, hlo₂', hhi₂', hx₂⟩ := hori h₂
    rw [hs₁, hs₂] at hne hc₂
    rw [hlo₁'] at hlo₁; rw [hhi₁'] at hhi₁; rw [hlo₂'] at hlo₂; rw [hhi₂'] at hhi₂
    rw [hx₁ y₁ ⟨hlo₁.le, hhi₁.le⟩, hx₂ y₁ ⟨hlo₂.le, hhi₂.le⟩] at hx
    have huniq := (hclass ha₁ ha₂ hne hlo₁ hhi₁ hlo₂ hhi₂ hx).2
    have hc₂' := (nsCurvedDrawing.edgeCrossesAt_mk_iff (Or.inl ha₁) (Or.inl ha₂) y₂).mp hc₂
    rcases hc₂' with ⟨_, hl1', hh1', hl2', hh2', hx'⟩
    have hl1'' : nsHeight a₁ < y₂ := by
      rwa [ReebGraph.lo_eq_left (nsEdgeUp_height_lt ha₁).le] at hl1'
    have hh1'' : y₂ < nsHeight b₁ := by
      rwa [ReebGraph.hi_eq_right (nsEdgeUp_height_lt ha₁).le] at hh1'
    have hl2'' : nsHeight a₂ < y₂ := by
      rwa [ReebGraph.lo_eq_left (nsEdgeUp_height_lt ha₂).le] at hl2'
    have hh2'' : y₂ < nsHeight b₂ := by
      rwa [ReebGraph.hi_eq_right (nsEdgeUp_height_lt ha₂).le] at hh2'
    rw [nsCurvedDrawing_xEdge_of_up ha₁, nsCurvedDrawing_xEdge_of_up ha₂] at hx'
    exact huniq y₂ hl1'' hh1'' hl2'' hh2'' hx'

/-- Every pair in `nsCrossingPairs` actually crosses in `nsCurvedDrawing`. -/
private theorem nsCrossingPairs_subset_pairCrossingSet :
    (nsCrossingPairs : Set (Sym2 (Sym2 NSVert))) ⊆ nsCurvedDrawing.pairCrossingSet := by
  have hmk : ∀ {u₁ v₁ u₂ v₂ : NSVert} (h₁ : nsEdgeUp u₁ v₁) (h₂ : nsEdgeUp u₂ v₂)
      (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (y : ℝ),
      nsHeight u₁ < y → y < nsHeight v₁ → nsHeight u₂ < y → y < nsHeight v₂ →
      nsCurveUp u₁ v₁ y = nsCurveUp u₂ v₂ y →
      s(s(u₁, v₁), s(u₂, v₂)) ∈ nsCurvedDrawing.pairCrossingSet := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hl1 hh1 hl2 hh2 hx
    rw [ReebDrawing.mem_pairCrossingSet_iff, ReebDrawing.edgePairCrosses_iff]
    refine ⟨y, (nsCurvedDrawing.edgeCrossesAt_mk_iff (Or.inl h₁) (Or.inl h₂) y).mpr ?_⟩
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [ReebGraph.lo_eq_left (nsEdgeUp_height_lt h₁).le]
    · rwa [ReebGraph.hi_eq_right (nsEdgeUp_height_lt h₁).le]
    · rwa [ReebGraph.lo_eq_left (nsEdgeUp_height_lt h₂).le]
    · rwa [ReebGraph.hi_eq_right (nsEdgeUp_height_lt h₂).le]
    · rw [nsCurvedDrawing_xEdge_of_up h₁, nsCurvedDrawing_xEdge_of_up h₂]; exact hx
  have hc6_le : ∀ {i₁ j₁ i₂ j₂ : Fin 5} (y : ℝ),
      nsEdgeUp (.a i₁) (.b j₁) → nsEdgeUp (.a i₂) (.b j₂) →
      s(NSVert.a i₁, .b j₁) ≠ s(.a i₂, .b j₂) → 0 < y → y ≤ 1 →
      nsCurvedXPos (.a i₁) + (c6Mid i₁ j₁ - nsCurvedXPos (.a i₁)) * y =
        nsCurvedXPos (.a i₂) + (c6Mid i₂ j₂ - nsCurvedXPos (.a i₂)) * y →
      s(s(NSVert.a i₁, .b j₁), s(.a i₂, .b j₂)) ∈ nsCurvedDrawing.pairCrossingSet :=
    fun y h₁ h₂ hne h0 h1 hx ↦ hmk h₁ h₂ hne y h0 (by simp only [nsHeight_b]; linarith)
      h0 (by simp only [nsHeight_b]; linarith) (by
        simp only [nsCurveUp_a_b]
        rw [bentCurve_le_one _ _ _ _ h1, bentCurve_le_one _ _ _ _ h1]; exact hx)
  have hc6_ge : ∀ {i₁ j₁ i₂ j₂ : Fin 5} (y : ℝ),
      nsEdgeUp (.a i₁) (.b j₁) → nsEdgeUp (.a i₂) (.b j₂) →
      s(NSVert.a i₁, .b j₁) ≠ s(.a i₂, .b j₂) → 1 ≤ y → y < 2 →
      c6Mid i₁ j₁ + (nsCurvedXPos (.b j₁) - c6Mid i₁ j₁) * (y - 1) =
        c6Mid i₂ j₂ + (nsCurvedXPos (.b j₂) - c6Mid i₂ j₂) * (y - 1) →
      s(s(NSVert.a i₁, .b j₁), s(.a i₂, .b j₂)) ∈ nsCurvedDrawing.pairCrossingSet :=
    fun y h₁ h₂ hne h1 h2 hx ↦ hmk h₁ h₂ hne y (by simp only [nsHeight_a]; linarith) h2
      (by simp only [nsHeight_a]; linarith) h2 (by
        simp only [nsCurveUp_a_b]
        rw [bentCurve_ge_one _ _ _ _ h1, bentCurve_ge_one _ _ _ _ h1]; exact hx)
  have hzL : ∀ (k : Fin 3),
      s(s(NSVert.a 1, NSVert.zL k), s(NSVert.a 2, NSVert.b 1)) ∈
        nsCurvedDrawing.pairCrossingSet := fun k ↦ by
    have hk0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    refine hmk (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (5 / (16 + (k.val : ℝ))) (by simp only [nsHeight_a]; positivity)
      (by simp only [nsHeight_zL]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
      (by simp only [nsHeight_a]; positivity)
      (by simp only [nsHeight_b]; rw [div_lt_iff₀ (by linarith)]; linarith) ?_
    simp only [nsCurveUp_a_zL, nsCurveUp_a_b, nsCurvedXPos_a1, nsCurvedXPos_a2, nsCurvedXPos_b1,
      c6Mid_2_1, linearInterp_eq]
    rw [bentCurve_le_one _ _ _ _ (by rw [div_le_one (by linarith)]; linarith)]
    field_simp; ring
  have hzR : ∀ (k : Fin 3),
      s(s(NSVert.a 3, NSVert.zR k), s(NSVert.a 2, NSVert.b 3)) ∈
        nsCurvedDrawing.pairCrossingSet := fun k ↦ by
    have hk0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hk2 : (k.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
    have hpos : 0 < 5 / (19 - (k.val : ℝ)) := div_pos (by norm_num) (by linarith)
    refine hmk (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (5 / (19 - (k.val : ℝ))) hpos
      (by simp only [nsHeight_zR]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith) hpos
      (by simp only [nsHeight_b]; rw [div_lt_iff₀ (by linarith)]; linarith) ?_
    simp only [nsCurveUp_a_zR, nsCurveUp_a_b, nsCurvedXPos_a3, nsCurvedXPos_a2, nsCurvedXPos_b3,
      c6Mid_2_3, linearInterp_eq]
    rw [bentCurve_le_one _ _ _ _ (by rw [div_le_one (by linarith)]; linarith)]
    have hne : (19 : ℝ) - (k.val : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  intro p hp
  simp only [Finset.mem_coe, mem_nsCrossingPairs_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc6_le (1 / 2) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, c6Mid_1_2, c6Mid_2_1]; norm_num)
  · exact hc6_le (1 / 3) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_a1, nsCurvedXPos_a2, c6Mid_1_3, c6Mid_2_1]; norm_num)
  · exact hc6_le (1 / 3) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_a2, nsCurvedXPos_a3, c6Mid_2_3, c6Mid_3_1]; norm_num)
  · exact hc6_le (1 / 2) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_a2, nsCurvedXPos_a3, c6Mid_2_3, c6Mid_3_2]; norm_num)
  · exact hc6_ge (5 / 3) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_b1, nsCurvedXPos_b2, c6Mid_1_2, c6Mid_3_1]; norm_num)
  · exact hc6_ge (4 / 3) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_b1, nsCurvedXPos_b3, c6Mid_1_3, c6Mid_3_1]; norm_num)
  · exact hc6_ge (5 / 3) (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp)
      (by norm_num) (by norm_num)
      (by simp only [nsCurvedXPos_b2, nsCurvedXPos_b3, c6Mid_1_3, c6Mid_3_2]; norm_num)
  · exact hmk (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp) (12 / 7)
      (by simp only [nsHeight_w1]; norm_num) (by simp only [nsHeight_b]; norm_num)
      (by simp only [nsHeight_a]; norm_num) (by simp only [nsHeight_b]; norm_num) (by
        simp only [nsCurveUp_w1_b, nsCurveUp_a_b, nsCurvedXPos_b2, nsCurvedXPos_a3,
          nsCurvedXPos_b1, c6Mid_3_1, linearInterp_eq]; rw [bentCurve_ge_one] <;> norm_num)
  · exact hmk (by simp [nsEdgeUp_iff]) (by simp [nsEdgeUp_iff]) (by simp) (12 / 7)
      (by simp only [nsHeight_w3]; norm_num) (by simp only [nsHeight_b]; norm_num)
      (by simp only [nsHeight_a]; norm_num) (by simp only [nsHeight_b]; norm_num) (by
        simp only [nsCurveUp_w3_b, nsCurveUp_a_b, nsCurvedXPos_b2, nsCurvedXPos_a1,
          nsCurvedXPos_b3, c6Mid_1_3, linearInterp_eq]; rw [bentCurve_ge_one] <;> norm_num)
  · exact hzL 0
  · exact hzL 1
  · exact hzL 2
  · exact hzR 0
  · exact hzR 1
  · exact hzR 2

/-- The curved `xy`-monotone drawing `nsCurvedDrawing` has exactly `15` crossings. -/
theorem nsCurvedDrawing_crossingCount : nsCurvedDrawing.crossingCount = (15 : ℕ) := by
  obtain ⟨hsub, huniq⟩ := nsCurvedDrawing_crossing_classify
  have hpeq : nsCurvedDrawing.pairCrossingSet = (nsCrossingPairs : Set (Sym2 (Sym2 NSVert))) := by
    refine Set.Subset.antisymm ?_ nsCrossingPairs_subset_pairCrossingSet
    intro p hp
    rw [ReebDrawing.mem_pairCrossingSet_iff, ReebDrawing.edgePairCrosses_iff] at hp
    rcases hp with ⟨y, hy⟩
    exact hsub (p, y) (ReebDrawing.mem_crossingSet_iff.mpr hy)
  rw [nsCurvedDrawing.crossingCount_eq_pairCrossingCount_of_unique huniq,
    ReebDrawing.pairCrossingCount_eq_ncard, hpeq, Set.ncard_coe_finset, nsCrossingPairs_card]

end

end Papers.arxiv_2504_21329
