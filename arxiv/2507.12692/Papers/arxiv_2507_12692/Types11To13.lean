module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Chan Zhao, "Classification of
   three-dimensional Nijenhuis Leibniz algebras", arXiv:2507.12692 (v1),
   https://arxiv.org/abs/2507.12692v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12692.Defs

/-!
# Classification of Nijenhuis Operators on Three-Dimensional Leibniz Algebras (Types 11–13)

This module formalizes Theorems 2.11–2.13 (`\label{thm:3nb11}` through `\label{thm:3nb13}`) of
Ma and Zhao (`arXiv:2507.12692v1`), giving the complete classification of Nijenhuis operators on the
three-dimensional real left Leibniz algebras `Alg11 α` (`α ≠ 0`), `Alg12`, and `Alg13`. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_12692.thm_3nb11`: classification of Nijenhuis operators on `Alg11 α` for
  `α ≠ 0` (`[g, e] = f`, `[g, f] = α e + f`; Theorem 2.11).
- `Papers.arxiv_2507_12692.thm_3nb12`: classification of Nijenhuis operators on `Alg12`
  (`[g, e] = f`, `[g, g] = e`; Theorem 2.12).
- `Papers.arxiv_2507_12692.thm_3nb13`: classification of Nijenhuis operators on `Alg13`
  (`[g, e] = e`, `[g, f] = f`; Theorem 2.13).

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.11 (`\label{thm:3nb11}`,
  lines 1798–2279): `thm_3nb11`.
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.12 (`\label{thm:3nb12}`,
  lines 2281–2327): `thm_3nb12`.
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.13 (`\label{thm:3nb13}`,
  lines 2330–2434): `thm_3nb13`.
-/

public section

namespace Papers.arxiv_2507_12692

/-! ### Basis coordinate reduction helpers -/

private theorem e_eq_ofVec_1113 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.e : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

private theorem f_eq_ofVec_1113 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.f : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 1, 0] := by
  ext i; fin_cases i <;> simp

private theorem g_eq_ofVec_1113 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.g : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 0, 1] := by
  ext i; fin_cases i <;> simp

private theorem toEnd_ofVec_1113 (idx : Fin 13) (α : ℝ) (P : NParams) (u : Fin 3 → ℝ) :
    NParams.toEnd idx α P (Leibniz3D.ofVec idx α u) =
      Leibniz3D.ofVec idx α ![
        P.k₁ * u 0 + P.ℓ₁ * u 1 + P.p₁ * u 2,
        P.k₂ * u 0 + P.ℓ₂ * u 1 + P.p₂ * u 2,
        P.k₃ * u 0 + P.ℓ₃ * u 1 + P.p₃ * u 2] := by
  have hu : Leibniz3D.ofVec idx α u =
      u 0 • Leibniz3D.e + u 1 • Leibniz3D.f + u 2 • Leibniz3D.g := by
    simpa using Leibniz3D.eq_smul_basis (Leibniz3D.ofVec idx α u)
  rw [hu]
  simp only [map_add, map_smul, NParams.toEnd_e, NParams.toEnd_f, NParams.toEnd_g]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### Theorem 2.11: Nijenhuis operators on `Alg11 α` (`[g, e] = f, [g, f] = α e + f`, `α ≠ 0`) -/

private theorem rawBracket_10 (α : ℝ) (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 10 α u v = ![α * u 2 * v 1, u 2 * v 0 + u 2 * v 1, 0] := rfl

private theorem coord_alg11 {α : ℝ} (hα : α ≠ 0) (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 10 α P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      (P.p₃ - P.ℓ₂) * (P.k₁ + P.k₂ - P.ℓ₂) + P.k₂ * (P.ℓ₁ - α * P.k₂) = 0 ∧
      α * P.k₂ * (P.p₃ - P.k₁) + P.ℓ₁ * (P.ℓ₂ - P.p₃ - P.k₂) = 0 ∧
      α * P.k₁ * (P.k₁ - P.p₃ - P.ℓ₂) + P.ℓ₁ * (P.k₁ - P.p₃ - P.ℓ₁) +
        α * P.p₃ * P.ℓ₂ + α * P.k₂ * P.ℓ₁ = 0 ∧
      (P.p₃ - P.ℓ₂) * (P.p₁ + P.p₂) - α * P.p₂ * P.k₂ = 0 ∧
      α * P.p₂ * (P.p₃ - P.k₁) - P.ℓ₁ * (P.p₁ + P.p₂) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩ i j m ↦ ?_⟩
  · have h102 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 1 0 2
    have h012 : 0 = P.k₃ * (α * P.k₃) + P.ℓ₃ * P.k₃ := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 0 1 2
    have h200 : α * P.p₃ * P.k₂ + (P.k₁ * P.ℓ₁ + P.ℓ₁ * P.ℓ₂ + P.p₁ * P.ℓ₃) =
        P.ℓ₁ * P.p₃ + (P.k₁ * (α * P.k₂) + P.ℓ₁ * (P.k₁ + P.k₂)) := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 0 0
    have h201 : P.p₃ * P.k₁ + P.p₃ * P.k₂ + (P.k₂ * P.ℓ₁ + P.ℓ₂ * P.ℓ₂ + P.p₂ * P.ℓ₃) =
        P.ℓ₂ * P.p₃ + (P.k₂ * (α * P.k₂) + P.ℓ₂ * (P.k₁ + P.k₂)) := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 0 1
    have h210 : α * P.p₃ * P.ℓ₂ + (P.k₁ * (P.k₁ * α + P.ℓ₁) + P.ℓ₁ * (P.k₂ * α + P.ℓ₂) +
        P.p₁ * (P.k₃ * α + P.ℓ₃)) =
        P.k₁ * (α * P.p₃) + P.ℓ₁ * P.p₃ + (P.k₁ * (α * P.ℓ₂) + P.ℓ₁ * (P.ℓ₁ + P.ℓ₂)) := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 1 0
    have h220 : α * P.p₃ * P.p₂ = P.k₁ * (α * P.p₂) + P.ℓ₁ * (P.p₁ + P.p₂) := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 2 0
    have h221 : P.p₃ * P.p₁ + P.p₃ * P.p₂ = P.k₂ * (α * P.p₂) + P.ℓ₂ * (P.p₁ + P.p₂) := by
      simpa [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 2 1
    have hk₃ : P.k₃ = 0 := sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by
      rw [mul_zero]; linear_combination -h012 - P.k₃ * h102))
    refine ⟨hk₃, h102, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h201 - P.p₂ * h102
    · linear_combination h200 - P.p₁ * h102
    · linear_combination h210 - P.p₁ * (α * hk₃ + h102)
    · linear_combination h221
    · linear_combination h220
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 10 α).symm
          (⁅NParams.toEnd 10 α P (Leibniz3D.basisVec a : Alg11 α),
              NParams.toEnd 10 α P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 10 α P (NParams.toEnd 10 α P
              ⁅(Leibniz3D.basisVec a : Alg11 α), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 10 α).symm
          (NParams.toEnd 10 α P
              ⁅NParams.toEnd 10 α P (Leibniz3D.basisVec a : Alg11 α), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 10 α P
              ⁅(Leibniz3D.basisVec a : Alg11 α),
                NParams.toEnd 10 α P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Leibniz3D.bracket_def, rawBracket_10, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113, hk₃, hℓ₃]
    · linear_combination h₂
    · linear_combination h₁
    · linear_combination h₃
    · linear_combination -h₂
    · linear_combination h₅
    · linear_combination h₄

private lemma coord_alg11_of_quad {α r : ℝ} (hα : α ≠ 0) (hr : α * r ^ 2 - r - 1 = 0)
    (k₁ ℓ₁ ℓ₂ p₂ : ℝ) :
    IsNijenhuisOp (NParams.toEnd 10 α
      ⟨k₁, r * (k₁ - ℓ₂) + r ^ 2 * ℓ₁, 0, ℓ₁, ℓ₂, 0, (α * r - 1) * p₂, p₂, k₁ + r * ℓ₁⟩) := by
  rw [coord_alg11 hα]
  refine ⟨rfl, rfl, ?_, ?_, ?_, by dsimp; ring, by dsimp; ring⟩ <;> dsimp
  · linear_combination -((k₁ - ℓ₂ + r * ℓ₁) ^ 2) * hr
  · linear_combination (ℓ₁ * (k₁ - ℓ₂ + r * ℓ₁)) * hr
  · linear_combination (ℓ₁ ^ 2) * hr

/-- **Theorem 2.11**: Classification of Nijenhuis operators on the
three-dimensional real Leibniz algebra `Alg11 α` (`[g, e] = f`, `[g, f] = α e + f`) for `α ≠ 0`. -/
theorem thm_3nb11 {α : ℝ} (hα : α ≠ 0) (N : Alg11 α →ₗ[ℝ] Alg11 α) :
    IsNijenhuisOp N ↔
      (∃ k₁ p₁ : ℝ, p₁ ≠ 0 ∧ N = NParams.toEnd 10 α ⟨k₁, 0, 0, 0, k₁, 0, p₁, 0, k₁⟩) ∨
      (-1 / 4 ≤ α ∧ ∃ k₁ k₂ : ℝ, k₂ ≠ 0 ∧ N = NParams.toEnd 10 α
        ⟨k₁, k₂, 0, 0, k₁ + (1 + Real.sqrt (1 + 4 * α)) / 2 * k₂, 0, 0, 0, k₁⟩) ∨
      (-1 / 4 < α ∧ ∃ k₁ k₂ : ℝ, k₂ ≠ 0 ∧ N = NParams.toEnd 10 α
        ⟨k₁, k₂, 0, 0, k₁ + (1 - Real.sqrt (1 + 4 * α)) / 2 * k₂, 0, 0, 0, k₁⟩) ∨
      (∃ k₁ p₃ : ℝ, N = NParams.toEnd 10 α ⟨k₁, 0, 0, 0, k₁, 0, 0, 0, p₃⟩) ∨
      (∃ k₁ k₂ p₃ : ℝ, N = NParams.toEnd 10 α ⟨k₁, k₂, 0, α * k₂, k₁ + k₂, 0, 0, 0, p₃⟩) ∨
      (-1 / 4 < α ∧ ∃ k₁ k₂ p₃ : ℝ,
        k₂ ≠ (-1 + Real.sqrt (1 + 4 * α)) / (2 * α) * (p₃ - k₁) ∧ p₃ ≠ k₁ ∧
        N = NParams.toEnd 10 α ⟨k₁, k₂, 0, (-1 + Real.sqrt (1 + 4 * α)) / 2 * (p₃ - k₁),
          (1 - Real.sqrt (1 + 4 * α)) / 2 * k₂ + p₃, 0, 0, 0, p₃⟩) ∨
      (-1 / 4 ≤ α ∧ ∃ k₁ k₂ p₃ : ℝ,
        k₂ ≠ (-1 - Real.sqrt (1 + 4 * α)) / (2 * α) * (p₃ - k₁) ∧ p₃ ≠ k₁ ∧
        N = NParams.toEnd 10 α ⟨k₁, k₂, 0, (-1 - Real.sqrt (1 + 4 * α)) / 2 * (p₃ - k₁),
          (1 + Real.sqrt (1 + 4 * α)) / 2 * k₂ + p₃, 0, 0, 0, p₃⟩) ∨
      (α < -1 / 4 ∧ ∃ k₁ p₁ p₂ : ℝ, p₂ ≠ 0 ∧
        N = NParams.toEnd 10 α ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
      (-1 / 4 ≤ α ∧ ∃ k₁ p₁ p₂ : ℝ, p₂ ≠ 0 ∧
        p₁ ≠ (-1 + Real.sqrt (1 + 4 * α)) / 2 * p₂ ∧
        p₁ ≠ (-1 - Real.sqrt (1 + 4 * α)) / 2 * p₂ ∧
        N = NParams.toEnd 10 α ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
      (-1 / 4 ≤ α ∧ ∃ k₁ ℓ₁ ℓ₂ p₂ : ℝ, p₂ ≠ 0 ∧
        let r := (1 - Real.sqrt (1 + 4 * α)) / (2 * α);
        N = NParams.toEnd 10 α ⟨k₁, r * (k₁ - ℓ₂) + r ^ 2 * ℓ₁, 0, ℓ₁, ℓ₂, 0,
          (-1 - Real.sqrt (1 + 4 * α)) / 2 * p₂, p₂, k₁ + r * ℓ₁⟩) ∨
      (-1 / 4 < α ∧ ∃ k₁ ℓ₁ ℓ₂ p₂ : ℝ, p₂ ≠ 0 ∧
        let r := (1 + Real.sqrt (1 + 4 * α)) / (2 * α);
        N = NParams.toEnd 10 α ⟨k₁, r * (k₁ - ℓ₂) + r ^ 2 * ℓ₁, 0, ℓ₁, ℓ₂, 0,
          (-1 + Real.sqrt (1 + 4 * α)) / 2 * p₂, p₂, k₁ + r * ℓ₁⟩) := by
  rw [← NParams.toEnd_ofEnd N]
  set P := NParams.ofEnd N
  refine ⟨fun hN ↦ ?_, fun h ↦ ?_⟩
  · rcases (coord_alg11 hα P).mp hN with ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩
    by_cases hp₂ : P.p₂ = 0
    · by_cases hp₁ : P.p₁ = 0
      · by_cases hℓ₁ : P.ℓ₁ = 0
        · by_cases hk₂ : P.k₂ = 0
          · have hk₁ : P.k₁ = P.ℓ₂ := by
              have h1' : (P.p₃ - P.ℓ₂) * (P.k₁ - P.ℓ₂) = 0 := by
                linear_combination h₁ - (P.p₃ - P.ℓ₂) * hk₂ - P.k₂ * hℓ₁ + α * P.k₂ * hk₂
              rcases mul_eq_zero.mp h1' with hp3 | hk1
              · have h3' : α * (P.k₁ - P.ℓ₂) ^ 2 = 0 := by
                  linear_combination h₃ + α * (P.k₁ - P.ℓ₂) * hp3 -
                    (P.k₁ - P.p₃ - P.ℓ₁ + α * P.k₂) * hℓ₁
                exact sub_eq_zero.mp (sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by
                  rw [mul_zero]; exact h3')))
              · exact sub_eq_zero.mp hk1
            right; right; right; left
            refine ⟨P.k₁, P.p₃, congrArg (NParams.toEnd 10 α) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hk₁, hp₁, hp₂]
          · have hp₃ : P.p₃ = P.k₁ := sub_eq_zero.mp (mul_left_cancel₀ (mul_ne_zero hα hk₂) (by
              linear_combination h₂ - (P.ℓ₂ - P.p₃ - P.k₂) * hℓ₁))
            have hsq : (P.k₁ - P.ℓ₂ + P.k₂ / 2) ^ 2 = (1 + 4 * α) / 4 * P.k₂ ^ 2 := by
              linear_combination h₁ - (P.k₁ + P.k₂ - P.ℓ₂) * hp₃ - P.k₂ * hℓ₁
            have hdisc : 0 ≤ 1 + 4 * α := by
              have hk₂sq : 0 < P.k₂ ^ 2 := sq_pos_of_ne_zero hk₂
              have hnonneg : 0 ≤ (1 + 4 * α) / 4 * P.k₂ ^ 2 := hsq ▸ sq_nonneg _
              nlinarith
            have hα_ge : -1 / 4 ≤ α := by linarith
            have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt hdisc
            have hfac : (P.k₁ - P.ℓ₂ + (1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂) *
                (P.k₁ - P.ℓ₂ + (1 - Real.sqrt (1 + 4 * α)) / 2 * P.k₂) = 0 := by
              linear_combination hsq - (P.k₂ ^ 2 / 4) * hs
            rcases mul_eq_zero.mp hfac with hplus | hminus
            · right; left
              refine ⟨hα_ge, P.k₁, P.k₂, hk₂, congrArg (NParams.toEnd 10 α) ?_⟩
              have hℓ₂ : P.ℓ₂ = P.k₁ + (1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ := by
                linear_combination -hplus
              ext <;> simp [hk₃, hℓ₃, hℓ₁, hℓ₂, hp₁, hp₂, hp₃]
            · by_cases hα_eq : α = -1 / 4
              · have hs0 : Real.sqrt (1 + 4 * α) = 0 := by rw [hα_eq]; norm_num
                have hℓ₂ : P.ℓ₂ = P.k₁ + (1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ := by
                  linear_combination -hminus - P.k₂ * hs0
                right; left
                refine ⟨hα_ge, P.k₁, P.k₂, hk₂, congrArg (NParams.toEnd 10 α) ?_⟩
                ext <;> simp [hk₃, hℓ₃, hℓ₁, hℓ₂, hp₁, hp₂, hp₃]
              · have hα_gt : -1 / 4 < α := lt_of_le_of_ne hα_ge (Ne.symm hα_eq)
                have hℓ₂ : P.ℓ₂ = P.k₁ + (1 - Real.sqrt (1 + 4 * α)) / 2 * P.k₂ := by
                  linear_combination -hminus
                right; right; left
                refine ⟨hα_gt, P.k₁, P.k₂, hk₂, congrArg (NParams.toEnd 10 α) ?_⟩
                ext <;> simp [hk₃, hℓ₃, hℓ₁, hℓ₂, hp₁, hp₂, hp₃]
        · have hfac : (P.ℓ₁ - α * P.k₂) *
              (P.ℓ₁ ^ 2 + P.ℓ₁ * (P.p₃ - P.k₁) - α * (P.p₃ - P.k₁) ^ 2) = 0 := by
            have h23 : P.ℓ₁ * (α * P.k₁ * (P.k₁ - P.p₃ - P.ℓ₂) + P.ℓ₁ * (P.k₁ - P.p₃ - P.ℓ₁) +
                α * P.p₃ * P.ℓ₂ + α * P.k₂ * P.ℓ₁) -
                α * (P.p₃ - P.k₁) *
                  (α * P.k₂ * (P.p₃ - P.k₁) + P.ℓ₁ * (P.ℓ₂ - P.p₃ - P.k₂)) = 0 := by
              rw [h₃, h₂]; ring
            linear_combination -h23
          by_cases hne : P.ℓ₁ = α * P.k₂
          · have hℓ₂ : P.ℓ₂ = P.k₁ + P.k₂ := sub_eq_zero.mp (mul_left_cancel₀ hℓ₁ (by
              linear_combination h₂ + (P.p₃ - P.k₁) * hne))
            right; right; right; right; left
            refine ⟨P.k₁, P.k₂, P.p₃, congrArg (NParams.toEnd 10 α) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hne, hℓ₂, hp₁, hp₂]
          · have hIB2b : P.ℓ₁ ^ 2 + P.ℓ₁ * (P.p₃ - P.k₁) - α * (P.p₃ - P.k₁) ^ 2 = 0 :=
              (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
            have hp₃_ne : P.p₃ ≠ P.k₁ := by
              intro hp3
              rw [hp3] at hIB2b
              exact hℓ₁ (sq_eq_zero_iff.mp (by linear_combination hIB2b))
            have hd_ne : P.p₃ - P.k₁ ≠ 0 := sub_ne_zero.mpr hp₃_ne
            have hsq : (P.ℓ₁ + (P.p₃ - P.k₁) / 2) ^ 2 = (1 + 4 * α) / 4 * (P.p₃ - P.k₁) ^ 2 := by
              linear_combination hIB2b
            have hdisc : 0 ≤ 1 + 4 * α := by
              have hdsq : 0 < (P.p₃ - P.k₁) ^ 2 := sq_pos_of_ne_zero hd_ne
              have hnonneg : 0 ≤ (1 + 4 * α) / 4 * (P.p₃ - P.k₁) ^ 2 := hsq ▸ sq_nonneg _
              nlinarith
            have hα_ge : -1 / 4 ≤ α := by linarith
            have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt hdisc
            have hqfac : (P.ℓ₁ - (-1 - Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁)) *
                (P.ℓ₁ - (-1 + Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁)) = 0 := by
              linear_combination hsq - (P.p₃ - P.k₁) ^ 2 / 4 * hs
            rcases mul_eq_zero.mp hqfac with hminus | hplus
            · have hℓ₁_eq : P.ℓ₁ = (-1 - Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁) :=
                sub_eq_zero.mp hminus
              have hk₂_ne : P.k₂ ≠ (-1 - Real.sqrt (1 + 4 * α)) / (2 * α) * (P.p₃ - P.k₁) := by
                intro hk2
                apply hne
                rw [hℓ₁_eq, hk2]; field_simp [hα]
              have hℓ₂ : P.ℓ₂ = (1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃ := by
                apply mul_left_cancel₀ hℓ₁
                have hrel : ((-1 - Real.sqrt (1 + 4 * α)) / 2) *
                    ((-1 + Real.sqrt (1 + 4 * α)) / 2) = -α := by
                  linear_combination -(1 / 4 : ℝ) * hs
                calc P.ℓ₁ * P.ℓ₂ = P.ℓ₁ * (P.p₃ + P.k₂) - α * P.k₂ * (P.p₃ - P.k₁) := by
                      linear_combination h₂
                  _ = P.ℓ₁ * (P.p₃ + P.k₂) +
                      ((-1 - Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁)) *
                        ((-1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂) := by
                      linear_combination -(P.k₂ * (P.p₃ - P.k₁)) * hrel
                  _ = P.ℓ₁ * ((1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃) := by
                      rw [← hℓ₁_eq]; ring
              right; right; right; right; right; right; left
              refine ⟨hα_ge, P.k₁, P.k₂, P.p₃, hk₂_ne, hp₃_ne, congrArg (NParams.toEnd 10 α) ?_⟩
              ext <;> simp [hk₃, hℓ₃, hℓ₁_eq, hℓ₂, hp₁, hp₂]
            · by_cases hα_eq : α = -1 / 4
              · have hs0 : Real.sqrt (1 + 4 * α) = 0 := by rw [hα_eq]; norm_num
                have hℓ₁_eq : P.ℓ₁ = (-1 - Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁) := by
                  linear_combination hplus + (P.p₃ - P.k₁) * hs0
                have hk₂_ne : P.k₂ ≠ (-1 - Real.sqrt (1 + 4 * α)) / (2 * α) * (P.p₃ - P.k₁) := by
                  intro hk2; apply hne; rw [hℓ₁_eq, hk2]; field_simp [hα]
                have hℓ₂ : P.ℓ₂ = (1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃ := by
                  apply mul_left_cancel₀ hℓ₁
                  have hrel : ((-1 - Real.sqrt (1 + 4 * α)) / 2) *
                      ((-1 + Real.sqrt (1 + 4 * α)) / 2) = -α := by
                    linear_combination -(1 / 4 : ℝ) * hs
                  calc P.ℓ₁ * P.ℓ₂ = P.ℓ₁ * (P.p₃ + P.k₂) - α * P.k₂ * (P.p₃ - P.k₁) := by
                        linear_combination h₂
                    _ = P.ℓ₁ * (P.p₃ + P.k₂) +
                        ((-1 - Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁)) *
                          ((-1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂) := by
                        linear_combination -(P.k₂ * (P.p₃ - P.k₁)) * hrel
                    _ = P.ℓ₁ * ((1 + Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃) := by
                        rw [← hℓ₁_eq]; ring
                right; right; right; right; right; right; left
                refine ⟨hα_ge, P.k₁, P.k₂, P.p₃, hk₂_ne, hp₃_ne, congrArg (NParams.toEnd 10 α) ?_⟩
                ext <;> simp [hk₃, hℓ₃, hℓ₁_eq, hℓ₂, hp₁, hp₂]
              · have hα_gt : -1 / 4 < α := lt_of_le_of_ne hα_ge (Ne.symm hα_eq)
                have hℓ₁_eq : P.ℓ₁ = (-1 + Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁) :=
                  sub_eq_zero.mp hplus
                have hk₂_ne : P.k₂ ≠ (-1 + Real.sqrt (1 + 4 * α)) / (2 * α) * (P.p₃ - P.k₁) := by
                  intro hk2; apply hne; rw [hℓ₁_eq, hk2]; field_simp [hα]
                have hℓ₂ : P.ℓ₂ = (1 - Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃ := by
                  apply mul_left_cancel₀ hℓ₁
                  have hrel : ((-1 + Real.sqrt (1 + 4 * α)) / 2) *
                      ((-1 - Real.sqrt (1 + 4 * α)) / 2) = -α := by
                    linear_combination -(1 / 4 : ℝ) * hs
                  calc P.ℓ₁ * P.ℓ₂ = P.ℓ₁ * (P.p₃ + P.k₂) - α * P.k₂ * (P.p₃ - P.k₁) := by
                        linear_combination h₂
                    _ = P.ℓ₁ * (P.p₃ + P.k₂) +
                        ((-1 + Real.sqrt (1 + 4 * α)) / 2 * (P.p₃ - P.k₁)) *
                          ((-1 - Real.sqrt (1 + 4 * α)) / 2 * P.k₂) := by
                      linear_combination -(P.k₂ * (P.p₃ - P.k₁)) * hrel
                    _ = P.ℓ₁ * ((1 - Real.sqrt (1 + 4 * α)) / 2 * P.k₂ + P.p₃) := by
                        rw [← hℓ₁_eq]; ring
                right; right; right; right; right; left
                refine ⟨hα_gt, P.k₁, P.k₂, P.p₃, hk₂_ne, hp₃_ne, congrArg (NParams.toEnd 10 α) ?_⟩
                ext <;> simp [hk₃, hℓ₃, hℓ₁_eq, hℓ₂, hp₁, hp₂]
      · have hℓ₁ : P.ℓ₁ = 0 := mul_right_cancel₀ hp₁ (by
          linear_combination -h₅ + α * hp₂ * (P.p₃ - P.k₁) - P.ℓ₁ * hp₂)
        have hp₃ : P.p₃ = P.ℓ₂ := sub_eq_zero.mp (mul_right_cancel₀ hp₁ (by
          linear_combination h₄ - (P.p₃ - P.ℓ₂) * hp₂ + α * hp₂ * P.k₂))
        have hk₂ : P.k₂ = 0 := sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by
          linear_combination -h₁ + (P.k₁ + P.k₂ - P.ℓ₂) * hp₃ + P.k₂ * hℓ₁))
        have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by
          linear_combination h₃ + (α * P.k₁ - α * P.ℓ₂) * hp₃ -
            (P.k₁ - P.p₃ - P.ℓ₁ + α * P.k₂) * hℓ₁)))
        left
        refine ⟨P.k₁, P.p₁, hp₁, congrArg (NParams.toEnd 10 α) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hk₁, hp₂, hp₃]
    · have hαp₂ : α * P.p₂ ≠ 0 := mul_ne_zero hα hp₂
      have hp₃ : P.p₃ = P.ℓ₁ * (P.p₁ + P.p₂) / (α * P.p₂) + P.k₁ := by
        have h5' : P.p₃ - P.k₁ = P.ℓ₁ * (P.p₁ + P.p₂) / (α * P.p₂) := by
          rw [eq_div_iff hαp₂]; linear_combination h₅
        linear_combination h5'
      have hk₂ : P.k₂ = (P.k₁ - P.ℓ₂) * (P.p₁ + P.p₂) / (α * P.p₂) +
          P.ℓ₁ * (P.p₁ + P.p₂) ^ 2 / (α ^ 2 * P.p₂ ^ 2) := by
        have h4' : α * P.p₂ * P.k₂ = (P.p₃ - P.ℓ₂) * (P.p₁ + P.p₂) := by linear_combination -h₄
        rw [hp₃] at h4'
        field_simp [hα, hp₂] at h4' ⊢
        linear_combination h4'
      set Q := (P.p₁ + P.p₂) ^ 2 - P.p₂ * (P.p₁ + P.p₂) - α * P.p₂ ^ 2
      have hQ1 : (α * P.p₂ * (P.k₁ - P.ℓ₂) + P.ℓ₁ * (P.p₁ + P.p₂)) ^ 2 * Q = 0 := by
        have h1' := h₁
        rw [hp₃, hk₂] at h1'
        field_simp [hα, hp₂] at h1'
        linear_combination -h1'
      have hQ2 : P.ℓ₁ * (α * P.p₂ * (P.k₁ - P.ℓ₂) + P.ℓ₁ * (P.p₁ + P.p₂)) * Q = 0 := by
        have h2' := h₂
        rw [hp₃, hk₂] at h2'
        field_simp [hα, hp₂] at h2'
        linear_combination h2'
      have hQ3 : P.ℓ₁ ^ 2 * Q = 0 := by
        have h3' := h₃
        rw [hp₃, hk₂] at h3'
        field_simp [hα, hp₂] at h3'
        linear_combination h3'
      by_cases hQ : Q = 0
      · have hsq : (P.p₁ + P.p₂ / 2) ^ 2 = (1 + 4 * α) / 4 * P.p₂ ^ 2 := by
          dsimp [Q] at hQ; linear_combination hQ
        have hdisc : 0 ≤ 1 + 4 * α := by
          have hp₂sq : 0 < P.p₂ ^ 2 := sq_pos_of_ne_zero hp₂
          have hnonneg : 0 ≤ (1 + 4 * α) / 4 * P.p₂ ^ 2 := hsq ▸ sq_nonneg _
          nlinarith
        have hα_ge : -1 / 4 ≤ α := by linarith
        have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt hdisc
        have hfac : (P.p₁ - (-1 - Real.sqrt (1 + 4 * α)) / 2 * P.p₂) *
            (P.p₁ - (-1 + Real.sqrt (1 + 4 * α)) / 2 * P.p₂) = 0 := by
          linear_combination hsq - (P.p₂ ^ 2 / 4) * hs
        rcases mul_eq_zero.mp hfac with hminus | hplus
        · have hp₁ : P.p₁ = (-1 - Real.sqrt (1 + 4 * α)) / 2 * P.p₂ := sub_eq_zero.mp hminus
          set r := (1 - Real.sqrt (1 + 4 * α)) / (2 * α)
          have hr_eq : (P.p₁ + P.p₂) / (α * P.p₂) = r := by
            rw [hp₁]; dsimp [r]; field_simp [hα, hp₂]; ring
          have hp₃' : P.p₃ = P.k₁ + r * P.ℓ₁ := by
            calc P.p₃ = P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) + P.k₁ := by rw [hp₃]; ring
              _ = P.k₁ + r * P.ℓ₁ := by rw [hr_eq]; ring
          have hk₂' : P.k₂ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by
            calc P.k₂ = (P.k₁ - P.ℓ₂) * ((P.p₁ + P.p₂) / (α * P.p₂)) +
                  P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) ^ 2 := by rw [hk₂]; ring
              _ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by rw [hr_eq]; ring
          right; right; right; right; right; right; right; right; right; left
          refine ⟨hα_ge, P.k₁, P.ℓ₁, P.ℓ₂, P.p₂, hp₂, congrArg (NParams.toEnd 10 α) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hk₂', hp₁, hp₃']
        · by_cases hα_eq : α = -1 / 4
          · have hs0 : Real.sqrt (1 + 4 * α) = 0 := by rw [hα_eq]; norm_num
            have hp₁ : P.p₁ = (-1 - Real.sqrt (1 + 4 * α)) / 2 * P.p₂ := by
              linear_combination hplus + P.p₂ * hs0
            set r := (1 - Real.sqrt (1 + 4 * α)) / (2 * α)
            have hr_eq : (P.p₁ + P.p₂) / (α * P.p₂) = r := by
              rw [hp₁]; dsimp [r]; field_simp [hα, hp₂]; ring
            have hp₃' : P.p₃ = P.k₁ + r * P.ℓ₁ := by
              calc P.p₃ = P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) + P.k₁ := by rw [hp₃]; ring
                _ = P.k₁ + r * P.ℓ₁ := by rw [hr_eq]; ring
            have hk₂' : P.k₂ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by
              calc P.k₂ = (P.k₁ - P.ℓ₂) * ((P.p₁ + P.p₂) / (α * P.p₂)) +
                    P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) ^ 2 := by rw [hk₂]; ring
                _ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by rw [hr_eq]; ring
            right; right; right; right; right; right; right; right; right; left
            refine ⟨hα_ge, P.k₁, P.ℓ₁, P.ℓ₂, P.p₂, hp₂, congrArg (NParams.toEnd 10 α) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂', hp₁, hp₃']
          · have hα_gt : -1 / 4 < α := lt_of_le_of_ne hα_ge (Ne.symm hα_eq)
            have hp₁ : P.p₁ = (-1 + Real.sqrt (1 + 4 * α)) / 2 * P.p₂ := sub_eq_zero.mp hplus
            set r := (1 + Real.sqrt (1 + 4 * α)) / (2 * α)
            have hr_eq : (P.p₁ + P.p₂) / (α * P.p₂) = r := by
              rw [hp₁]; dsimp [r]; field_simp [hα, hp₂]; ring
            have hp₃' : P.p₃ = P.k₁ + r * P.ℓ₁ := by
              calc P.p₃ = P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) + P.k₁ := by rw [hp₃]; ring
                _ = P.k₁ + r * P.ℓ₁ := by rw [hr_eq]; ring
            have hk₂' : P.k₂ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by
              calc P.k₂ = (P.k₁ - P.ℓ₂) * ((P.p₁ + P.p₂) / (α * P.p₂)) +
                    P.ℓ₁ * ((P.p₁ + P.p₂) / (α * P.p₂)) ^ 2 := by rw [hk₂]; ring
                _ = r * (P.k₁ - P.ℓ₂) + r ^ 2 * P.ℓ₁ := by rw [hr_eq]; ring
            right; right; right; right; right; right; right; right; right; right
            refine ⟨hα_gt, P.k₁, P.ℓ₁, P.ℓ₂, P.p₂, hp₂, congrArg (NParams.toEnd 10 α) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂', hp₁, hp₃']
      · have hℓ₁ : P.ℓ₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ3).resolve_right hQ)
        have hlin : α * P.p₂ * (P.k₁ - P.ℓ₂) = 0 := by
          have hsq0 : (α * P.p₂ * (P.k₁ - P.ℓ₂) + P.ℓ₁ * (P.p₁ + P.p₂)) ^ 2 = 0 :=
            (mul_eq_zero.mp hQ1).resolve_right hQ
          have hbase := sq_eq_zero_iff.mp hsq0
          linear_combination hbase - (P.p₁ + P.p₂) * hℓ₁
        have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hαp₂)
        have hk₂' : P.k₂ = 0 := by rw [hk₂, hk₁, hℓ₁]; simp
        have hp₃' : P.p₃ = P.k₁ := by rw [hp₃, hℓ₁]; simp
        by_cases hα_lt : α < -1 / 4
        · right; right; right; right; right; right; right; left
          refine ⟨hα_lt, P.k₁, P.p₁, P.p₂, hp₂, congrArg (NParams.toEnd 10 α) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hk₂', hℓ₁, hk₁, hp₃']
        · have hα_ge : -1 / 4 ≤ α := not_lt.mp hα_lt
          have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
          have hp₁_ne1 : P.p₁ ≠ (-1 + Real.sqrt (1 + 4 * α)) / 2 * P.p₂ := by
            intro hp1
            apply hQ
            dsimp [Q]
            rw [hp1]
            linear_combination (P.p₂ ^ 2 / 4) * hs
          have hp₁_ne2 : P.p₁ ≠ (-1 - Real.sqrt (1 + 4 * α)) / 2 * P.p₂ := by
            intro hp1
            apply hQ
            dsimp [Q]
            rw [hp1]
            linear_combination (P.p₂ ^ 2 / 4) * hs
          right; right; right; right; right; right; right; right; left
          refine ⟨hα_ge, P.k₁, P.p₁, P.p₂, hp₂, hp₁_ne1, hp₁_ne2,
            congrArg (NParams.toEnd 10 α) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hk₂', hℓ₁, hk₁, hp₃']
  · rcases h with ⟨k₁, p₁, _, hN⟩ | ⟨hα_ge, k₁, k₂, _, hN⟩ | ⟨hα_gt, k₁, k₂, _, hN⟩ |
      ⟨k₁, p₃, hN⟩ | ⟨k₁, k₂, p₃, hN⟩ | ⟨hα_gt, k₁, k₂, p₃, _, _, hN⟩ |
      ⟨hα_ge, k₁, k₂, p₃, _, _, hN⟩ | ⟨_, k₁, p₁, p₂, _, hN⟩ |
      ⟨_, k₁, p₁, p₂, _, _, _, hN⟩ | ⟨hα_ge, k₁, ℓ₁, ℓ₂, p₂, _, hN⟩ |
      ⟨hα_gt, k₁, ℓ₁, ℓ₂, p₂, _, hN⟩
    · rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, by dsimp; ring, by dsimp; ring,
        by dsimp; ring, by dsimp; ring⟩; dsimp
      linear_combination (k₂ ^ 2 / 4) * hs
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, by dsimp; ring, by dsimp; ring,
        by dsimp; ring, by dsimp; ring⟩; dsimp
      linear_combination (k₂ ^ 2 / 4) * hs
    · rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring
    · rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      rw [hN, coord_alg11 hα]
      refine ⟨rfl, rfl, ?_, ?_, ?_, by dsimp; ring, by dsimp; ring⟩ <;> dsimp
      · linear_combination (k₂ ^ 2 / 4) * hs
      · linear_combination -((p₃ - k₁) * k₂ / 4) * hs
      · linear_combination -((p₃ - k₁) ^ 2 / 4) * hs
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      rw [hN, coord_alg11 hα]
      refine ⟨rfl, rfl, ?_, ?_, ?_, by dsimp; ring, by dsimp; ring⟩ <;> dsimp
      · linear_combination (k₂ ^ 2 / 4) * hs
      · linear_combination -((p₃ - k₁) * k₂ / 4) * hs
      · linear_combination -((p₃ - k₁) ^ 2 / 4) * hs
    · rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring
    · rw [hN, coord_alg11 hα]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      set r := (1 - Real.sqrt (1 + 4 * α)) / (2 * α)
      have hr : α * r ^ 2 - r - 1 = 0 := by
        have h1 : α * r ^ 2 - r - 1 = (Real.sqrt (1 + 4 * α) ^ 2 - (1 + 4 * α)) / (4 * α) := by
          dsimp [r]; field_simp [hα]; ring
        rw [h1, hs, sub_self, zero_div]
      have hp₁ : (-1 - Real.sqrt (1 + 4 * α)) / 2 * p₂ = (α * r - 1) * p₂ := by
        dsimp [r]; field_simp [hα]; ring
      rw [hN, hp₁]
      exact coord_alg11_of_quad hα hr k₁ ℓ₁ ℓ₂ p₂
    · have hs : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
      set r := (1 + Real.sqrt (1 + 4 * α)) / (2 * α)
      have hr : α * r ^ 2 - r - 1 = 0 := by
        have h1 : α * r ^ 2 - r - 1 = (Real.sqrt (1 + 4 * α) ^ 2 - (1 + 4 * α)) / (4 * α) := by
          dsimp [r]; field_simp [hα]; ring
        rw [h1, hs, sub_self, zero_div]
      have hp₁ : (-1 + Real.sqrt (1 + 4 * α)) / 2 * p₂ = (α * r - 1) * p₂ := by
        dsimp [r]; field_simp [hα]; ring
      rw [hN, hp₁]
      exact coord_alg11_of_quad hα hr k₁ ℓ₁ ℓ₂ p₂

/-! ### Theorem 2.12: Nijenhuis operators on `Alg12` (`[g, e] = f, [g, g] = e`) -/

private theorem rawBracket_11 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 11 0 u v = ![u 2 * v 2, u 2 * v 0, 0] := rfl

private theorem coord_alg12 (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 11 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₁ = 0 ∧ P.ℓ₂ = P.k₁ ∧ P.ℓ₃ = 0 ∧ P.p₃ = P.k₁ := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₃, hℓ₁, hℓ₂, hℓ₃, hp₃⟩ i j m ↦ ?_⟩
  · have h110 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 1 1 0
    have h000 : P.k₃ * P.k₃ = P.ℓ₁ * P.k₃ := by
      simpa [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 0 0 0
    have h201 : P.p₃ * P.k₁ + (P.k₂ * P.ℓ₁ + P.ℓ₂ * P.ℓ₂ + P.p₂ * P.ℓ₃) =
        P.ℓ₂ * P.p₃ + (P.k₂ * P.k₃ + P.ℓ₂ * P.k₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 0 1
    have h210 : P.p₃ * P.ℓ₃ = P.k₁ * P.ℓ₃ + P.ℓ₁ * P.ℓ₁ := by
      simpa [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 1 0
    have h220 : P.p₃ * P.p₃ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.p₃ + (P.k₁ * P.p₃ + P.ℓ₁ * P.p₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 2 0
    have hℓ₁ : P.ℓ₁ = 0 := sq_eq_zero_iff.mp (by linear_combination -h210 + (P.p₃ - P.k₁) * h110)
    have hk₃ : P.k₃ = 0 := sq_eq_zero_iff.mp (by linear_combination h000 + P.k₃ * hℓ₁)
    have hp₃ : P.p₃ = P.k₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linear_combination h220 - P.k₂ * hℓ₁ + P.p₁ * hℓ₁ - P.p₁ * hk₃))
    have hℓ₂ : P.ℓ₂ = P.k₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linear_combination h201 - P.k₂ * hℓ₁ - (P.k₁ - P.ℓ₂) * hp₃ - P.p₂ * h110 + P.k₂ * hk₃))
    exact ⟨hk₃, hℓ₁, hℓ₂, h110, hp₃⟩
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 11 0).symm
          (⁅NParams.toEnd 11 0 P (Leibniz3D.basisVec a : Alg12),
              NParams.toEnd 11 0 P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 11 0 P (NParams.toEnd 11 0 P
              ⁅(Leibniz3D.basisVec a : Alg12), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 11 0).symm
          (NParams.toEnd 11 0 P
              ⁅NParams.toEnd 11 0 P (Leibniz3D.basisVec a : Alg12), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 11 0 P
              ⁅(Leibniz3D.basisVec a : Alg12),
                NParams.toEnd 11 0 P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Leibniz3D.bracket_def, rawBracket_11, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113, hk₃, hℓ₁, hℓ₂, hℓ₃, hp₃]
    · ring

/-- **Theorem 2.12**: Classification of Nijenhuis operators on the
three-dimensional real Leibniz algebra `Alg12` (`[g, e] = f`, `[g, g] = e`). -/
theorem thm_3nb12 (N : Alg12 →ₗ[ℝ] Alg12) :
    IsNijenhuisOp N ↔
      ∃ k₁ k₂ p₁ p₂ : ℝ, N = NParams.toEnd 11 0 ⟨k₁, k₂, 0, 0, k₁, 0, p₁, p₂, k₁⟩ := by
  rw [← NParams.toEnd_ofEnd N]
  set P := NParams.ofEnd N
  rw [coord_alg12]
  refine ⟨fun ⟨hk₃, hℓ₁, hℓ₂, hℓ₃, hp₃⟩ ↦ ?_, fun ⟨k₁, k₂, p₁, p₂, hN⟩ ↦ ?_⟩
  · refine ⟨P.k₁, P.k₂, P.p₁, P.p₂, congrArg (NParams.toEnd 11 0) ?_⟩
    ext <;> simp [hk₃, hℓ₁, hℓ₂, hℓ₃, hp₃]
  · have hP := congrArg NParams.ofEnd hN
    simp only [NParams.ofEnd_toEnd] at hP
    rw [hP]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Theorem 2.13: Nijenhuis operators on `Alg13` (`[g, e] = e, [g, f] = f`) -/

private theorem rawBracket_12 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 12 0 u v = ![u 2 * v 0, u 2 * v 1, 0] := rfl

private theorem coord_alg13 (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 12 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      P.p₁ * (P.p₃ - P.k₁) - P.p₂ * P.ℓ₁ = 0 ∧
      P.p₂ * (P.p₃ - P.ℓ₂) - P.p₁ * P.k₂ = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₃, hℓ₃, h₁, h₂⟩ i j m ↦ ?_⟩
  · have h002 : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_12, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 0 0 2
    have h112 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_12, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 1 1 2
    have h220 : P.p₃ * P.p₁ = P.k₁ * P.p₁ + P.ℓ₁ * P.p₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_12, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 2 0
    have h221 : P.p₃ * P.p₂ = P.k₂ * P.p₁ + P.ℓ₂ * P.p₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_12, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113] using h 2 2 1
    refine ⟨h002, h112, ?_, ?_⟩
    · linear_combination h220
    · linear_combination h221
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 12 0).symm
          (⁅NParams.toEnd 12 0 P (Leibniz3D.basisVec a : Alg13),
              NParams.toEnd 12 0 P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 12 0 P (NParams.toEnd 12 0 P
              ⁅(Leibniz3D.basisVec a : Alg13), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 12 0).symm
          (NParams.toEnd 12 0 P
              ⁅NParams.toEnd 12 0 P (Leibniz3D.basisVec a : Alg13), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 12 0 P
              ⁅(Leibniz3D.basisVec a : Alg13),
                NParams.toEnd 12 0 P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Leibniz3D.bracket_def, rawBracket_12, e_eq_ofVec_1113, f_eq_ofVec_1113,
        g_eq_ofVec_1113, toEnd_ofVec_1113, hk₃, hℓ₃]
    · ring
    · ring
    · ring
    · ring
    · linear_combination h₁
    · linear_combination h₂

/-- **Theorem 2.13**: Classification of Nijenhuis operators on the
three-dimensional real Leibniz algebra `Alg13` (`[g, e] = e`, `[g, f] = f`). -/
theorem thm_3nb13 (N : Alg13 →ₗ[ℝ] Alg13) :
    IsNijenhuisOp N ↔
      (∃ k₁ k₂ ℓ₁ ℓ₂ p₃ : ℝ, N = NParams.toEnd 12 0 ⟨k₁, k₂, 0, ℓ₁, ℓ₂, 0, 0, 0, p₃⟩) ∨
      (∃ k₁ k₂ ℓ₂ p₂ : ℝ, p₂ ≠ 0 ∧ N = NParams.toEnd 12 0 ⟨k₁, k₂, 0, 0, ℓ₂, 0, 0, p₂, ℓ₂⟩) ∨
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₂ : ℝ, p₁ ≠ 0 ∧
        N = NParams.toEnd 12 0 ⟨k₁, p₂ ^ 2 * ℓ₁ / p₁ ^ 2 + p₂ * k₁ / p₁ - p₂ * ℓ₂ / p₁,
          0, ℓ₁, ℓ₂, 0, p₁, p₂, p₂ * ℓ₁ / p₁ + k₁⟩) := by
  rw [← NParams.toEnd_ofEnd N]
  set P := NParams.ofEnd N
  rw [coord_alg13]
  refine ⟨fun ⟨hk₃, hℓ₃, h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp₁ : P.p₁ = 0
    · by_cases hp₂ : P.p₂ = 0
      · left
        refine ⟨P.k₁, P.k₂, P.ℓ₁, P.ℓ₂, P.p₃, congrArg (NParams.toEnd 12 0) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hp₁, hp₂]
      · right; left
        have hℓ₁ : P.ℓ₁ = 0 := mul_left_cancel₀ hp₂ (by
          linear_combination -h₁ + (P.p₃ - P.k₁) * hp₁)
        have hp₃ : P.p₃ = P.ℓ₂ := sub_eq_zero.mp (mul_left_cancel₀ hp₂ (by
          linear_combination h₂ + P.k₂ * hp₁))
        refine ⟨P.k₁, P.k₂, P.ℓ₂, P.p₂, hp₂, congrArg (NParams.toEnd 12 0) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hp₁, hℓ₁, hp₃]
    · right; right
      have hp₃ : P.p₃ = P.p₂ * P.ℓ₁ / P.p₁ + P.k₁ := by
        have h1' : P.p₃ - P.k₁ = P.p₂ * P.ℓ₁ / P.p₁ := by
          rw [eq_div_iff hp₁]; linear_combination h₁
        linear_combination h1'
      have hk₂ : P.k₂ = P.p₂ ^ 2 * P.ℓ₁ / P.p₁ ^ 2 + P.p₂ * P.k₁ / P.p₁ - P.p₂ * P.ℓ₂ / P.p₁ := by
        have h2' : P.p₁ * P.k₂ = P.p₂ * (P.p₃ - P.ℓ₂) := by linear_combination -h₂
        rw [hp₃] at h2'
        field_simp [hp₁] at h2' ⊢
        linear_combination h2'
      refine ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₂, hp₁, congrArg (NParams.toEnd 12 0) ?_⟩
      ext <;> simp [hk₃, hℓ₃, hp₃, hk₂]
  · rcases h with ⟨k₁, k₂, ℓ₁, ℓ₂, p₃, hN⟩ | ⟨k₁, k₂, ℓ₂, p₂, _, hN⟩ |
      ⟨k₁, ℓ₁, ℓ₂, p₁, p₂, hp₁, hN⟩
    · have hP := congrArg NParams.ofEnd hN
      simp only [NParams.ofEnd_toEnd] at hP
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> dsimp <;> ring
    · have hP := congrArg NParams.ofEnd hN
      simp only [NParams.ofEnd_toEnd] at hP
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> dsimp <;> ring
    · have hP := congrArg NParams.ofEnd hN
      simp only [NParams.ofEnd_toEnd] at hP
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> dsimp <;> (field_simp [hp₁]; ring)

end Papers.arxiv_2507_12692
