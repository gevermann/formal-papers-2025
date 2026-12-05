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
# Classification of Nijenhuis Operators on Three-Dimensional Leibniz Algebras (Types 5–8)

This module formalizes the complete classification of Nijenhuis operators on the four
three-dimensional real left Leibniz algebras `Alg5`, `Alg6`, `Alg7 α` (`α ≠ 0`), and `Alg8`
established by Ma and Zhao (`arXiv:2507.12692v1`, Theorems 2.5–2.8). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_12692.thm_3nb5`: classification of Nijenhuis operators on `Alg5`
  (`[f, f] = e`, `[g, g] = e`).
- `Papers.arxiv_2507_12692.thm_3nb6`: classification of Nijenhuis operators on `Alg6`
  (`[f, f] = e`, `[g, g] = -e`), splitting into three families.
- `Papers.arxiv_2507_12692.thm_3nb7`: classification of Nijenhuis operators on `Alg7 α`
  (`α ≠ 0`, `[f, f] = e`, `[g, f] = e`, `[g, g] = α e`), splitting into five families according to
  `1 / 4 < α`, `α ≤ 1 / 4`, and `α < 1 / 4`.
- `Papers.arxiv_2507_12692.thm_3nb8`: classification of Nijenhuis operators on `Alg8`
  (`[g, f] = e`), splitting into three families.

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb5}`: `thm_3nb5`.
- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb6}`: `thm_3nb6`.
- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb7}`: `thm_3nb7`.
- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb8}`: `thm_3nb8`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12692

private theorem e_eq_ofVec (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.e : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

private theorem f_eq_ofVec (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.f : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 1, 0] := by
  ext i; fin_cases i <;> simp

private theorem g_eq_ofVec (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.g : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 0, 1] := by
  ext i; fin_cases i <;> simp

private theorem toEnd_ofVec (idx : Fin 13) (α : ℝ) (P : NParams) (u : Fin 3 → ℝ) :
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

private theorem rawBracket_4 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 4 0 u v = ![u 1 * v 1 + u 2 * v 2, 0, 0] := rfl

private theorem rawBracket_5 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 5 0 u v = ![u 1 * v 1 - u 2 * v 2, 0, 0] := rfl

private theorem rawBracket_6 (α : ℝ) (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 6 α u v = ![u 1 * v 1 + u 2 * v 1 + α * u 2 * v 2, 0, 0] := rfl

private theorem rawBracket_7 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 7 0 u v = ![u 2 * v 1, 0, 0] := rfl

/-! ### Type 5 -/

private theorem isNijenhuisOp_alg5_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 4 0 P) ↔
      P.k₂ = 0 ∧ P.k₃ = 0 ∧
      (P.k₁ - P.ℓ₂) ^ 2 + P.ℓ₃ ^ 2 = 0 ∧
      (P.p₃ - P.k₁) ^ 2 + P.p₂ ^ 2 = 0 ∧
      P.p₂ * (P.ℓ₂ - P.k₁) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₂, hk₃, hℓ, hp, _⟩ ↦ ?_⟩
  · have hk₂ : P.k₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_4, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 1 1
    have hk₃ : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_4, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 2 2
    have h110 : P.ℓ₂ * P.ℓ₂ + P.ℓ₃ * P.ℓ₃ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.ℓ₂ + P.k₁ * P.ℓ₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_4, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 1 0
    have h220 : P.p₂ * P.p₂ + P.p₃ * P.p₃ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.p₃ + P.k₁ * P.p₃ := by
      simpa [Leibniz3D.bracket_def, rawBracket_4, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 2 0
    have hℓ : (P.k₁ - P.ℓ₂) ^ 2 + P.ℓ₃ ^ 2 = 0 := by
      linear_combination h110 - P.p₁ * hk₃ - P.ℓ₁ * hk₂
    have hp : (P.p₃ - P.k₁) ^ 2 + P.p₂ ^ 2 = 0 := by
      linear_combination h220 - P.p₁ * hk₃ - P.ℓ₁ * hk₂
    have hℓ₂ : P.ℓ₂ = P.k₁ := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₃]
    exact ⟨hk₂, hk₃, hℓ, hp, by simp [hℓ₂]⟩
  · have hℓ₂ : P.ℓ₂ = P.k₁ := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₃]
    have hℓ₃ : P.ℓ₃ = 0 := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₃]
    have hp₃ : P.p₃ = P.k₁ := by nlinarith [sq_nonneg (P.p₃ - P.k₁), sq_nonneg P.p₂]
    have hp₂ : P.p₂ = 0 := by nlinarith [sq_nonneg (P.p₃ - P.k₁), sq_nonneg P.p₂]
    intro i j m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Leibniz3D.bracket_def, rawBracket_4, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk₂, hk₃, hℓ₂, hℓ₃, hp₂, hp₃]

/-- Characterization of Nijenhuis operators on the Type 5 three-dimensional Leibniz algebra `Alg5`
(`[f, f] = e`, `[g, g] = e`). -/
theorem thm_3nb5 (N : Alg5 →ₗ[ℝ] Alg5) :
    IsNijenhuisOp N ↔
      ∃ k₁ ℓ₁ p₁ : ℝ, N = NParams.toEnd 4 0 ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, 0, k₁⟩ := by
  rw [← NParams.toEnd_ofEnd N, isNijenhuisOp_alg5_iff]
  set P := NParams.ofEnd N
  refine ⟨fun ⟨hk₂, hk₃, hℓ, hp, _⟩ ↦ ?_, ?_⟩
  · have hℓ₂ : P.ℓ₂ = P.k₁ := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₃]
    have hℓ₃ : P.ℓ₃ = 0 := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₃]
    have hp₃ : P.p₃ = P.k₁ := by nlinarith [sq_nonneg (P.p₃ - P.k₁), sq_nonneg P.p₂]
    have hp₂ : P.p₂ = 0 := by nlinarith [sq_nonneg (P.p₃ - P.k₁), sq_nonneg P.p₂]
    refine ⟨P.k₁, P.ℓ₁, P.p₁, congrArg (NParams.toEnd 4 0) ?_⟩
    ext <;> simp [hk₂, hk₃, hℓ₂, hℓ₃, hp₂, hp₃]
  · rintro ⟨k₁, ℓ₁, p₁, hN⟩
    have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, 0, k₁⟩ := by
      simpa [P] using congrArg NParams.ofEnd hN
    rw [hP]
    simp

/-! ### Type 6 -/

private theorem isNijenhuisOp_alg6_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 5 0 P) ↔
      P.k₂ = 0 ∧ P.k₃ = 0 ∧
      (P.ℓ₃ - P.ℓ₂ + P.k₁) * (P.ℓ₃ + P.ℓ₂ - P.k₁) = 0 ∧
      P.p₂ * (P.ℓ₂ - P.k₁) + P.ℓ₃ * (P.k₁ - P.p₃) = 0 ∧
      (P.p₂ - P.p₃ + P.k₁) * (P.p₂ + P.p₃ - P.k₁) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₂, hk₃, hℓ, hℓp, hp⟩ ↦ ?_⟩
  · have hk₂ : P.k₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 1 1
    have hk₃ : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 2 2
    have h110 : P.ℓ₂ * P.ℓ₂ - P.ℓ₃ * P.ℓ₃ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.ℓ₂ + P.k₁ * P.ℓ₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 1 0
    have h120 : P.ℓ₂ * P.p₂ - P.ℓ₃ * P.p₃ = -(P.k₁ * P.ℓ₃) + P.k₁ * P.p₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 2 0
    have h220 : P.p₂ * P.p₂ - P.p₃ * P.p₃ +
        (-(P.k₁ * P.k₁) + -(P.ℓ₁ * P.k₂) + -(P.p₁ * P.k₃)) =
        -(P.k₁ * P.p₃) + -(P.k₁ * P.p₃) := by
      simpa [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 2 0
    refine ⟨hk₂, hk₃, ?_, ?_, ?_⟩
    · linear_combination -h110 + P.p₁ * hk₃ + P.ℓ₁ * hk₂
    · linear_combination h120
    · linear_combination h220 + P.p₁ * hk₃ + P.ℓ₁ * hk₂
  · intro i j m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Leibniz3D.bracket_def, rawBracket_5, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk₂, hk₃]
    · linear_combination -hℓ
    · linear_combination hℓp
    · linear_combination hℓp
    · linear_combination hp

/-- Characterization of Nijenhuis operators on the Type 6 three-dimensional Leibniz algebra `Alg6`
(`[f, f] = e`, `[g, g] = -e`). -/
theorem thm_3nb6 (N : Alg6 →ₗ[ℝ] Alg6) :
    IsNijenhuisOp N ↔
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₃ : ℝ,
        N = NParams.toEnd 5 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, ℓ₂ - k₁, p₁, p₃ - k₁, p₃⟩) ∨
      (∃ k₁ ℓ₁ p₁ p₃ : ℝ,
        p₃ ≠ k₁ ∧ N = NParams.toEnd 5 0 ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, k₁ - p₃, p₃⟩) ∨
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₃ : ℝ,
        ℓ₂ ≠ k₁ ∧ N = NParams.toEnd 5 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, k₁ - ℓ₂, p₁, k₁ - p₃, p₃⟩) := by
  rw [← NParams.toEnd_ofEnd N, isNijenhuisOp_alg6_iff]
  set P := NParams.ofEnd N
  refine ⟨fun ⟨hk₂, hk₃, hℓ, hℓp, hp⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp hℓ with hℓ1 | hℓ2
    · have hℓ₃ : P.ℓ₃ = P.ℓ₂ - P.k₁ := by linarith
      have hfac : (P.ℓ₂ - P.k₁) * (P.p₂ + P.k₁ - P.p₃) = 0 := by
        linear_combination hℓp - (P.k₁ - P.p₃) * hℓ₃
      rcases mul_eq_zero.mp hfac with hℓ₂ | hp₂
      · have hℓ₂' : P.ℓ₂ = P.k₁ := sub_eq_zero.mp hℓ₂
        have hℓ₃' : P.ℓ₃ = 0 := by linarith
        rcases mul_eq_zero.mp hp with hp1 | hp2
        · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
          ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃']; linarith
        · have hp₂' : P.p₂ = P.k₁ - P.p₃ := by linarith
          by_cases hp₃ : P.p₃ = P.k₁
          · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
            ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃']; linarith
          · refine Or.inr (Or.inl ⟨P.k₁, P.ℓ₁, P.p₁, P.p₃, hp₃, congrArg (NParams.toEnd 5 0) ?_⟩)
            ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃', hp₂']
      · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
        ext <;> simp [hk₂, hk₃, hℓ₃]; linarith
    · have hℓ₃ : P.ℓ₃ = P.k₁ - P.ℓ₂ := by linarith
      have hfac : (P.ℓ₂ - P.k₁) * (P.p₂ - P.k₁ + P.p₃) = 0 := by
        linear_combination hℓp - (P.k₁ - P.p₃) * hℓ₃
      rcases mul_eq_zero.mp hfac with hℓ₂ | hp₂
      · have hℓ₂' : P.ℓ₂ = P.k₁ := sub_eq_zero.mp hℓ₂
        have hℓ₃' : P.ℓ₃ = 0 := by linarith
        rcases mul_eq_zero.mp hp with hp1 | hp2
        · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
          ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃']; linarith
        · have hp₂' : P.p₂ = P.k₁ - P.p₃ := by linarith
          by_cases hp₃ : P.p₃ = P.k₁
          · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
            ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃']; linarith
          · refine Or.inr (Or.inl ⟨P.k₁, P.ℓ₁, P.p₁, P.p₃, hp₃, congrArg (NParams.toEnd 5 0) ?_⟩)
            ext <;> simp [hk₂, hk₃, hℓ₂', hℓ₃', hp₂']
      · by_cases hℓ₂_eq : P.ℓ₂ = P.k₁
        · have hℓ₃' : P.ℓ₃ = 0 := by linarith
          have hp₂' : P.p₂ = P.k₁ - P.p₃ := by linarith
          by_cases hp₃ : P.p₃ = P.k₁
          · refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, congrArg (NParams.toEnd 5 0) ?_⟩
            ext <;> simp [hk₂, hk₃, hℓ₂_eq, hℓ₃']; linarith
          · refine Or.inr (Or.inl ⟨P.k₁, P.ℓ₁, P.p₁, P.p₃, hp₃, congrArg (NParams.toEnd 5 0) ?_⟩)
            ext <;> simp [hk₂, hk₃, hℓ₂_eq, hℓ₃', hp₂']
        · have hp₂' : P.p₂ = P.k₁ - P.p₃ := by linarith
          refine Or.inr (Or.inr ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₃, hℓ₂_eq,
            congrArg (NParams.toEnd 5 0) ?_⟩)
          ext <;> simp [hk₂, hk₃, hℓ₃, hp₂']
  · rintro (⟨k₁, ℓ₁, ℓ₂, p₁, p₃, hN⟩ | ⟨k₁, ℓ₁, p₁, p₃, _, hN⟩ | ⟨k₁, ℓ₁, ℓ₂, p₁, p₃, _, hN⟩)
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, ℓ₂, ℓ₂ - k₁, p₁, p₃ - k₁, p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> ring
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, k₁ - p₃, p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> ring
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, ℓ₂, k₁ - ℓ₂, p₁, k₁ - p₃, p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> ring

/-! ### Type 7 -/

private theorem quad_homog_iff {α x y : ℝ} :
    x ^ 2 + x * y + α * y ^ 2 = 0 ↔
      (1 / 4 < α ∧ x = 0 ∧ y = 0) ∨
      (α ≤ 1 / 4 ∧ x = (-1 - Real.sqrt (1 - 4 * α)) / 2 * y) ∨
      (α < 1 / 4 ∧ y ≠ 0 ∧ x = (-1 + Real.sqrt (1 - 4 * α)) / 2 * y) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq : (2 * x + y) ^ 2 + (4 * α - 1) * y ^ 2 = 0 := by linear_combination 4 * h
    rcases lt_or_ge (1 / 4 : ℝ) α with hα | hα
    · have hy0 : (4 * α - 1) * y ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
      have hy : y = 0 := by
        rcases mul_eq_zero.mp hy0 with h0 | h0
        · linarith
        · nlinarith
      have hx : x = 0 := by nlinarith
      exact Or.inl ⟨hα, hx, hy⟩
    · set s := Real.sqrt (1 - 4 * α)
      have hs : s ^ 2 = 1 - 4 * α := Real.sq_sqrt (by linarith)
      have hsq' : (2 * x + y) ^ 2 = (s * y) ^ 2 := by linear_combination hsq - y ^ 2 * hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
      · have hx : x = (-1 + s) / 2 * y := by linear_combination (1 / 2 : ℝ) * hpos
        by_cases hα_eq : α = 1 / 4
        · have hs0 : s = 0 := by simp [s, hα_eq]
          exact Or.inr (Or.inl ⟨hα, by simp [hx, hs0]⟩)
        · by_cases hy : y = 0
          · exact Or.inr (Or.inl ⟨hα, by simp [hx, hy]⟩)
          · exact Or.inr (Or.inr ⟨lt_of_le_of_ne hα hα_eq, hy, hx⟩)
      · exact Or.inr (Or.inl ⟨hα, by linear_combination (1 / 2 : ℝ) * hneg⟩)
  · rintro (⟨_, hx, hy⟩ | ⟨hα, hx⟩ | ⟨hα, _, hx⟩)
    · subst hx hy; ring
    · have hs : Real.sqrt (1 - 4 * α) ^ 2 = 1 - 4 * α := Real.sq_sqrt (by linarith)
      subst hx; linear_combination y ^ 2 / 4 * hs
    · have hs : Real.sqrt (1 - 4 * α) ^ 2 = 1 - 4 * α := Real.sq_sqrt (by linarith)
      subst hx; linear_combination y ^ 2 / 4 * hs

private theorem isNijenhuisOp_alg7_iff {α : ℝ} (hα : α ≠ 0) (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 6 α P) ↔
      P.k₂ = 0 ∧ P.k₃ = 0 ∧
      (P.ℓ₂ - P.k₁) ^ 2 + P.ℓ₃ * (P.ℓ₂ - P.k₁) + α * P.ℓ₃ ^ 2 = 0 ∧
      α * P.ℓ₃ * (P.p₃ - P.k₁) + P.p₂ * (P.ℓ₂ + P.ℓ₃ - P.k₁) = 0 ∧
      (P.ℓ₂ - P.k₁) * (P.p₃ - P.k₁) - P.ℓ₃ * P.p₂ = 0 ∧
      α * (P.p₃ - P.k₁) ^ 2 + P.p₂ * (P.p₃ - P.k₁) + P.p₂ ^ 2 = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₂, hk₃, hℓ, hℓp1, hℓp2, hp⟩ ↦ ?_⟩
  · have hk₂ : P.k₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 0 1
    have h022 : P.k₃ = 0 ∨ α = 0 ∨ P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 2 2
    have hk₃ : P.k₃ = 0 := by
      rcases h022 with h0 | h0 | h0
      · exact h0
      · exact absurd h0 hα
      · exact h0
    have h110 : P.ℓ₂ * P.ℓ₂ + P.ℓ₃ * P.ℓ₂ + α * P.ℓ₃ * P.ℓ₃ +
        (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * (P.ℓ₂ + P.ℓ₃) + P.k₁ * P.ℓ₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 1 0
    have h120 : P.ℓ₂ * P.p₂ + P.ℓ₃ * P.p₂ + α * P.ℓ₃ * P.p₃ =
        P.k₁ * (α * P.ℓ₃) + P.k₁ * P.p₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 2 0
    have h210 : P.p₂ * P.ℓ₂ + P.p₃ * P.ℓ₂ + α * P.p₃ * P.ℓ₃ +
        (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * (P.p₂ + P.p₃) + P.k₁ * (P.ℓ₂ + α * P.ℓ₃) := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 1 0
    have h220 : P.p₂ * P.p₂ + P.p₃ * P.p₂ + α * P.p₃ * P.p₃ +
        (P.k₁ * (P.k₁ * α) + P.ℓ₁ * (P.k₂ * α) + P.p₁ * (P.k₃ * α)) =
        P.k₁ * (α * P.p₃) + P.k₁ * (P.p₂ + α * P.p₃) := by
      simpa [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 2 0
    refine ⟨hk₂, hk₃, ?_, ?_, ?_, ?_⟩
    · linear_combination h110 - P.p₁ * hk₃ - P.ℓ₁ * hk₂
    · linear_combination h120
    · linear_combination h210 - h120 - P.p₁ * hk₃ - P.ℓ₁ * hk₂
    · linear_combination h220 - (α * P.p₁) * hk₃ - (α * P.ℓ₁) * hk₂
  · intro i j m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Leibniz3D.bracket_def, rawBracket_6, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk₂, hk₃]
    · linear_combination hℓ
    · linear_combination hℓp1
    · linear_combination hℓp1 + hℓp2
    · linear_combination hp

/-- Characterization of Nijenhuis operators on the Type 7 three-dimensional Leibniz algebra `Alg7 α`
(`α ≠ 0`, `[f, f] = e`, `[g, f] = e`, `[g, g] = α e`). -/
theorem thm_3nb7 {α : ℝ} (hα : α ≠ 0) (N : Alg7 α →ₗ[ℝ] Alg7 α) :
    IsNijenhuisOp N ↔
      (1 / 4 < α ∧ ∃ k₁ ℓ₁ p₁ : ℝ, N = NParams.toEnd 6 α ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, 0, k₁⟩) ∨
      (α ≤ 1 / 4 ∧ ∃ k₁ ℓ₁ p₁ p₃ : ℝ,
        N = NParams.toEnd 6 α
          ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, (-1 - Real.sqrt (1 - 4 * α)) / 2 * (p₃ - k₁), p₃⟩) ∨
      (α < 1 / 4 ∧ ∃ k₁ ℓ₁ p₁ p₃ : ℝ, p₃ ≠ k₁ ∧
        N = NParams.toEnd 6 α
          ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, (-1 + Real.sqrt (1 - 4 * α)) / 2 * (p₃ - k₁), p₃⟩) ∨
      (α ≤ 1 / 4 ∧ ∃ ℓ₁ ℓ₂ ℓ₃ p₁ p₃ : ℝ, ℓ₃ ≠ 0 ∧
        let r := (1 + Real.sqrt (1 - 4 * α)) / 2;
        N = NParams.toEnd 6 α ⟨ℓ₂ + r * ℓ₃, 0, 0, ℓ₁, ℓ₂, ℓ₃, p₁, r * (ℓ₂ + r * ℓ₃ - p₃), p₃⟩) ∨
      (α < 1 / 4 ∧ ∃ ℓ₁ ℓ₂ ℓ₃ p₁ p₃ : ℝ, ℓ₃ ≠ 0 ∧
        let r := (1 - Real.sqrt (1 - 4 * α)) / 2;
        N = NParams.toEnd 6 α ⟨ℓ₂ + r * ℓ₃, 0, 0, ℓ₁, ℓ₂, ℓ₃, p₁, r * (ℓ₂ + r * ℓ₃ - p₃), p₃⟩) := by
  rw [← NParams.toEnd_ofEnd N, isNijenhuisOp_alg7_iff hα]
  set P := NParams.ofEnd N
  refine ⟨fun ⟨hk₂, hk₃, hℓ, _, hℓp2, hp⟩ ↦ ?_, ?_⟩
  · by_cases hℓ₃ : P.ℓ₃ = 0
    · have hℓ₂ : P.ℓ₂ = P.k₁ := by
        have hsq : (P.ℓ₂ - P.k₁) ^ 2 = 0 := by
          linear_combination hℓ - (P.ℓ₂ - P.k₁ + α * P.ℓ₃) * hℓ₃
        nlinarith
      have hp' : P.p₂ ^ 2 + P.p₂ * (P.p₃ - P.k₁) + α * (P.p₃ - P.k₁) ^ 2 = 0 := by
        linear_combination hp
      rcases quad_homog_iff.mp hp' with ⟨hgt, hp₂, hp₃⟩ | ⟨hle, hp₂⟩ | ⟨hlt, hp₃, hp₂⟩
      · refine Or.inl ⟨hgt, P.k₁, P.ℓ₁, P.p₁, congrArg (NParams.toEnd 6 α) ?_⟩
        ext <;> simp [hk₂, hk₃, hℓ₂, hℓ₃, hp₂]; linarith
      · refine Or.inr (Or.inl ⟨hle, P.k₁, P.ℓ₁, P.p₁, P.p₃, congrArg (NParams.toEnd 6 α) ?_⟩)
        ext <;> simp [hk₂, hk₃, hℓ₂, hℓ₃, hp₂]
      · refine Or.inr (Or.inr (Or.inl ⟨hlt, P.k₁, P.ℓ₁, P.p₁, P.p₃, sub_ne_zero.mp hp₃,
          congrArg (NParams.toEnd 6 α) ?_⟩))
        ext <;> simp [hk₂, hk₃, hℓ₂, hℓ₃, hp₂]
    · have hℓ' : (P.ℓ₂ - P.k₁) ^ 2 + (P.ℓ₂ - P.k₁) * P.ℓ₃ + α * P.ℓ₃ ^ 2 = 0 := by
        linear_combination hℓ
      rcases quad_homog_iff.mp hℓ' with ⟨_, _, hℓ₃_zero⟩ | ⟨hle, hℓ₂⟩ | ⟨hlt, _, hℓ₂⟩
      · exact absurd hℓ₃_zero hℓ₃
      · set r := (1 + Real.sqrt (1 - 4 * α)) / 2
        have hk₁ : P.k₁ = P.ℓ₂ + r * P.ℓ₃ := by
          dsimp [r]; linarith
        have hprod : P.ℓ₃ * (r * (P.ℓ₂ + r * P.ℓ₃ - P.p₃) - P.p₂) = 0 := by
          linear_combination hℓp2 + (P.p₃ - P.k₁ - r * P.ℓ₃) * hk₁
        have hp₂ : P.p₂ = r * (P.ℓ₂ + r * P.ℓ₃ - P.p₃) :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hℓ₃)).symm
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hle, P.ℓ₁, P.ℓ₂, P.ℓ₃, P.p₁, P.p₃, hℓ₃,
          congrArg (NParams.toEnd 6 α) ?_⟩)))
        ext <;> simp [hk₂, hk₃, hk₁, hp₂]
      · set r := (1 - Real.sqrt (1 - 4 * α)) / 2
        have hk₁ : P.k₁ = P.ℓ₂ + r * P.ℓ₃ := by
          dsimp [r]; linarith
        have hprod : P.ℓ₃ * (r * (P.ℓ₂ + r * P.ℓ₃ - P.p₃) - P.p₂) = 0 := by
          linear_combination hℓp2 + (P.p₃ - P.k₁ - r * P.ℓ₃) * hk₁
        have hp₂ : P.p₂ = r * (P.ℓ₂ + r * P.ℓ₃ - P.p₃) :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hℓ₃)).symm
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hlt, P.ℓ₁, P.ℓ₂, P.ℓ₃, P.p₁, P.p₃, hℓ₃,
          congrArg (NParams.toEnd 6 α) ?_⟩)))
        ext <;> simp [hk₂, hk₃, hk₁, hp₂]
  · rintro (⟨_, k₁, ℓ₁, p₁, hN⟩ | ⟨hle, k₁, ℓ₁, p₁, p₃, hN⟩ | ⟨hlt, k₁, ℓ₁, p₁, p₃, hp₃, hN⟩ |
      ⟨hle, ℓ₁, ℓ₂, ℓ₃, p₁, p₃, _, hN⟩ | ⟨hlt, ℓ₁, ℓ₂, ℓ₃, p₁, p₃, _, hN⟩)
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁, 0, k₁⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> ring
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁,
          (-1 - Real.sqrt (1 - 4 * α)) / 2 * (p₃ - k₁), p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]
      refine ⟨rfl, rfl, by ring, by ring, by ring, ?_⟩
      have hq := (@quad_homog_iff α _ (p₃ - k₁)).mpr (Or.inr (Or.inl ⟨hle, rfl⟩))
      linear_combination hq
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, 0, p₁,
          (-1 + Real.sqrt (1 - 4 * α)) / 2 * (p₃ - k₁), p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]
      refine ⟨rfl, rfl, by ring, by ring, by ring, ?_⟩
      have hq := (@quad_homog_iff α _ (p₃ - k₁)).mpr
        (Or.inr (Or.inr ⟨hlt, sub_ne_zero.mpr hp₃, rfl⟩))
      linear_combination hq
    · dsimp only at hN
      set r := (1 + Real.sqrt (1 - 4 * α)) / 2
      have hP : P = ⟨ℓ₂ + r * ℓ₃, 0, 0, ℓ₁, ℓ₂, ℓ₃, p₁, r * (ℓ₂ + r * ℓ₃ - p₃), p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      have hs : Real.sqrt (1 - 4 * α) ^ 2 = 1 - 4 * α := Real.sq_sqrt (by linarith)
      have hr : r ^ 2 - r + α = 0 := by
        dsimp [r]; linear_combination (1 / 4 : ℝ) * hs
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_, by ring, ?_⟩
      · linear_combination ℓ₃ ^ 2 * hr
      · linear_combination (-ℓ₃ * (ℓ₂ + r * ℓ₃ - p₃)) * hr
      · linear_combination (p₃ - (ℓ₂ + r * ℓ₃)) ^ 2 * hr
    · dsimp only at hN
      set r := (1 - Real.sqrt (1 - 4 * α)) / 2
      have hP : P = ⟨ℓ₂ + r * ℓ₃, 0, 0, ℓ₁, ℓ₂, ℓ₃, p₁, r * (ℓ₂ + r * ℓ₃ - p₃), p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      have hs : Real.sqrt (1 - 4 * α) ^ 2 = 1 - 4 * α := Real.sq_sqrt (by linarith)
      have hr : r ^ 2 - r + α = 0 := by
        dsimp [r]; linear_combination (1 / 4 : ℝ) * hs
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_, by ring, ?_⟩
      · linear_combination ℓ₃ ^ 2 * hr
      · linear_combination (-ℓ₃ * (ℓ₂ + r * ℓ₃ - p₃)) * hr
      · linear_combination (p₃ - (ℓ₂ + r * ℓ₃)) ^ 2 * hr

/-! ### Type 8 -/

private theorem isNijenhuisOp_alg8_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 7 0 P) ↔
      P.k₂ = 0 ∧ P.k₃ = 0 ∧
      P.ℓ₃ * (P.ℓ₂ - P.k₁) = 0 ∧
      (P.p₃ - P.k₁) * (P.ℓ₂ - P.k₁) = 0 ∧
      P.p₂ * P.ℓ₃ = 0 ∧
      P.p₂ * (P.p₃ - P.k₁) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₂, hk₃, hℓ, hℓp, hpℓ, hp⟩ ↦ ?_⟩
  · have hk₂ : P.k₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 0 1
    have hk₃ : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 1 2
    have h110 : P.ℓ₃ * P.ℓ₂ = P.k₁ * P.ℓ₃ := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 1 0
    have h210 : P.p₃ * P.ℓ₂ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.p₃ + P.k₁ * P.ℓ₂ := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 1 0
    have h120 : P.ℓ₃ = 0 ∨ P.p₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 2 0
    have h220 : P.p₃ = P.k₁ ∨ P.p₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 2 2 0
    refine ⟨hk₂, hk₃, ?_, ?_, mul_eq_zero.mpr h120.symm, ?_⟩
    · linear_combination h110
    · linear_combination h210 - P.p₁ * hk₃ - P.ℓ₁ * hk₂
    · exact mul_eq_zero.mpr (h220.symm.imp id sub_eq_zero.mpr)
  · have hcases : (P.ℓ₃ = 0 ∧ P.p₃ = P.k₁) ∨ (P.p₂ = 0 ∧ P.ℓ₂ = P.k₁) := by
      rcases mul_eq_zero.mp hpℓ with hp₂ | hℓ₃
      · rcases mul_eq_zero.mp hℓ with hℓ₃ | hℓ₂
        · rcases mul_eq_zero.mp hℓp with hp₃ | hℓ₂
          · exact Or.inl ⟨hℓ₃, sub_eq_zero.mp hp₃⟩
          · exact Or.inr ⟨hp₂, sub_eq_zero.mp hℓ₂⟩
        · exact Or.inr ⟨hp₂, sub_eq_zero.mp hℓ₂⟩
      · rcases mul_eq_zero.mp hp with hp₂ | hp₃
        · rcases mul_eq_zero.mp hℓp with hp₃ | hℓ₂
          · exact Or.inl ⟨hℓ₃, sub_eq_zero.mp hp₃⟩
          · exact Or.inr ⟨hp₂, sub_eq_zero.mp hℓ₂⟩
        · exact Or.inl ⟨hℓ₃, sub_eq_zero.mp hp₃⟩
    rcases hcases with ⟨hℓ₃, hp₃⟩ | ⟨hp₂, hℓ₂⟩
    · intro i j m
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk₂, hk₃, hℓ₃, hp₃, mul_comm,
          (by ring : P.k₁ * P.ℓ₂ + P.k₁ * P.k₁ = P.k₁ * P.k₁ + P.k₁ * P.ℓ₂)]
    · intro i j m
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp [Leibniz3D.bracket_def, rawBracket_7, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk₂, hk₃, hp₂, hℓ₂, mul_comm]

/-- Characterization of Nijenhuis operators on the Type 8 three-dimensional Leibniz algebra `Alg8`
(`[g, f] = e`). -/
theorem thm_3nb8 (N : Alg8 →ₗ[ℝ] Alg8) :
    IsNijenhuisOp N ↔
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₂ : ℝ,
        p₂ ≠ 0 ∧ N = NParams.toEnd 7 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ ℓ₁ ℓ₂ p₁ : ℝ,
        ℓ₂ ≠ k₁ ∧ N = NParams.toEnd 7 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, 0, k₁⟩) ∨
      (∃ k₁ ℓ₁ ℓ₃ p₁ p₃ : ℝ,
        N = NParams.toEnd 7 0 ⟨k₁, 0, 0, ℓ₁, k₁, ℓ₃, p₁, 0, p₃⟩) := by
  rw [← NParams.toEnd_ofEnd N, isNijenhuisOp_alg8_iff]
  set P := NParams.ofEnd N
  refine ⟨fun ⟨hk₂, hk₃, hℓ, hℓp, hpℓ, hp⟩ ↦ ?_, ?_⟩
  · by_cases hp₂ : P.p₂ = 0
    · by_cases hℓ₂ : P.ℓ₂ = P.k₁
      · refine Or.inr (Or.inr ⟨P.k₁, P.ℓ₁, P.ℓ₃, P.p₁, P.p₃, congrArg (NParams.toEnd 7 0) ?_⟩)
        ext <;> simp [hk₂, hk₃, hℓ₂, hp₂]
      · have hℓ₂' : P.ℓ₂ - P.k₁ ≠ 0 := sub_ne_zero.mpr hℓ₂
        have hℓ₃ : P.ℓ₃ = 0 := (mul_eq_zero.mp hℓ).resolve_right hℓ₂'
        have hp₃ : P.p₃ = P.k₁ := sub_eq_zero.mp ((mul_eq_zero.mp hℓp).resolve_right hℓ₂')
        refine Or.inr (Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, hℓ₂, congrArg (NParams.toEnd 7 0) ?_⟩)
        ext <;> simp [hk₂, hk₃, hℓ₃, hp₂, hp₃]
    · have hℓ₃ : P.ℓ₃ = 0 := (mul_eq_zero.mp hpℓ).resolve_left hp₂
      have hp₃ : P.p₃ = P.k₁ := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hp₂)
      refine Or.inl ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₂, hp₂, congrArg (NParams.toEnd 7 0) ?_⟩
      ext <;> simp [hk₂, hk₃, hℓ₃, hp₃]
  · rintro (⟨k₁, ℓ₁, ℓ₂, p₁, p₂, _, hN⟩ | ⟨k₁, ℓ₁, ℓ₂, p₁, _, hN⟩ | ⟨k₁, ℓ₁, ℓ₃, p₁, p₃, hN⟩)
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, p₂, k₁⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> ring
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, 0, k₁⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> ring
    · have hP : P = ⟨k₁, 0, 0, ℓ₁, k₁, ℓ₃, p₁, 0, p₃⟩ := by
        simpa [P] using congrArg NParams.ofEnd hN
      rw [hP]; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> ring

end Papers.arxiv_2507_12692
