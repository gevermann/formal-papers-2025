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
# Classification of Nijenhuis Operators on Three-Dimensional Leibniz Algebras (Types 9–10)

This module formalizes Theorems 2.9–2.10 (`\label{thm:3nb9}` and `\label{thm:3nb10}`) of
Ma and Zhao (`arXiv:2507.12692v1`), giving the complete classification of Nijenhuis operators on the
three-dimensional real left Leibniz algebras `Alg9` and `Alg10`.

## Main declarations

- `Papers.arxiv_2507_12692.thm_3nb9`: classification of Nijenhuis operators on `Alg9`
  (Theorem 2.9).
- `Papers.arxiv_2507_12692.thm_3nb10`: classification of Nijenhuis operators on `Alg10`
  (Theorem 2.10).

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.9 (`\label{thm:3nb9}`,
  lines 1330–1668): `thm_3nb9` (with Case (9) `(3,3)` entry `k₂ + ℓ₂` from proof Case (IIB2)).
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.10 (`\label{thm:3nb10}`,
  lines 1670–1796): `thm_3nb10`.
-/

public section

namespace Papers.arxiv_2507_12692

/-! ### Basis coordinate reduction helpers -/

private theorem e_eq_ofVec_913 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.e : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![1, 0, 0] := by
  ext i; fin_cases i <;> simp

private theorem f_eq_ofVec_913 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.f : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 1, 0] := by
  ext i; fin_cases i <;> simp

private theorem g_eq_ofVec_913 (idx : Fin 13) (α : ℝ) :
    (Leibniz3D.g : Leibniz3D idx α) = Leibniz3D.ofVec idx α ![0, 0, 1] := by
  ext i; fin_cases i <;> simp

private theorem toEnd_ofVec_913 (idx : Fin 13) (α : ℝ) (P : NParams) (u : Fin 3 → ℝ) :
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

private theorem rawBracket_8 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 8 0 u v = ![u 2 * v 1, u 2 * v 0, 0] := rfl

/-! ### Theorem 2.9: Nijenhuis operators on `Alg9` (`[g, e] = f, [g, f] = e`) -/

private theorem coord_alg9 (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 8 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      (P.k₁ - P.ℓ₂) * (P.p₃ - P.ℓ₂) - P.k₂ * (P.k₂ - P.ℓ₁) = 0 ∧
      P.k₂ * (P.p₃ - P.k₁) - P.ℓ₁ * (P.p₃ - P.ℓ₂) = 0 ∧
      P.ℓ₁ * (P.k₂ - P.ℓ₁) - (P.k₁ - P.ℓ₂) * (P.p₃ - P.k₁) = 0 ∧
      P.p₁ * (P.p₃ - P.ℓ₂) - P.p₂ * P.k₂ = 0 ∧
      P.p₂ * (P.p₃ - P.k₁) - P.p₁ * P.ℓ₁ = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩ i j m ↦ ?_⟩
  · have h012 : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 0 1 2
    have h102 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 1 0 2
    have h200 : P.p₃ * P.k₂ + (P.k₁ * P.ℓ₁ + P.ℓ₁ * P.ℓ₂ + P.p₁ * P.ℓ₃) =
        P.ℓ₁ * P.p₃ + (P.k₁ * P.k₂ + P.ℓ₁ * P.k₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 0 0
    have h201 : P.p₃ * P.k₁ + (P.k₂ * P.ℓ₁ + P.ℓ₂ * P.ℓ₂ + P.p₂ * P.ℓ₃) =
        P.ℓ₂ * P.p₃ + (P.k₂ * P.k₂ + P.ℓ₂ * P.k₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 0 1
    have h210 : P.p₃ * P.ℓ₂ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂ + P.p₁ * P.k₃) =
        P.k₁ * P.p₃ + (P.k₁ * P.ℓ₂ + P.ℓ₁ * P.ℓ₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 1 0
    have h220 : P.p₃ * P.p₂ = P.k₁ * P.p₂ + P.ℓ₁ * P.p₁ := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 2 0
    have h221 : P.p₃ * P.p₁ = P.k₂ * P.p₂ + P.ℓ₂ * P.p₁ := by
      simpa [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 2 1
    refine ⟨h012, h102, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h201 - P.p₂ * h102
    · linear_combination h200 - P.p₁ * h102
    · linear_combination h210 - P.p₁ * h012
    · linear_combination h221
    · linear_combination h220
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 8 0).symm
          (⁅NParams.toEnd 8 0 P (Leibniz3D.basisVec a : Alg9),
              NParams.toEnd 8 0 P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 8 0 P (NParams.toEnd 8 0 P
              ⁅(Leibniz3D.basisVec a : Alg9), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 8 0).symm
          (NParams.toEnd 8 0 P
              ⁅NParams.toEnd 8 0 P (Leibniz3D.basisVec a : Alg9), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 8 0 P
              ⁅(Leibniz3D.basisVec a : Alg9),
                NParams.toEnd 8 0 P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Leibniz3D.bracket_def, rawBracket_8, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913, hk₃, hℓ₃]
    · linear_combination h₂
    · linear_combination h₁
    · linear_combination h₃
    · linear_combination -h₂
    · linear_combination h₅
    · linear_combination h₄

/-- **Theorem 2.9**: Classification of Nijenhuis operators on the
three-dimensional real Leibniz algebra `Alg9` (`[g, e] = f`, `[g, f] = e`). Case (9) uses the
`(3,3)` entry `k₂ + ℓ₂` derived in proof Case (IIB2). -/
theorem thm_3nb9 (N : Alg9 →ₗ[ℝ] Alg9) :
    IsNijenhuisOp N ↔
      (∃ k₁ p₁ p₂ : ℝ, N = NParams.toEnd 8 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ ℓ₁ p₁ : ℝ, ℓ₁ ≠ 0 ∧
        N = NParams.toEnd 8 0 ⟨k₁, 0, 0, ℓ₁, k₁ - ℓ₁, 0, p₁, -p₁, k₁ - ℓ₁⟩) ∨
      (∃ k₁ ℓ₁ p₁ : ℝ, ℓ₁ ≠ 0 ∧
        N = NParams.toEnd 8 0 ⟨k₁, 0, 0, ℓ₁, k₁ + ℓ₁, 0, p₁, p₁, k₁ + ℓ₁⟩) ∨
      (∃ k₁ p₃ : ℝ, p₃ ≠ k₁ ∧ N = NParams.toEnd 8 0 ⟨k₁, 0, 0, 0, k₁, 0, 0, 0, p₃⟩) ∨
      (∃ k₁ k₂ p₃ : ℝ, k₂ ≠ 0 ∧ N = NParams.toEnd 8 0 ⟨k₁, k₂, 0, k₂, k₁, 0, 0, 0, p₃⟩) ∨
      (∃ k₁ k₂ p₁ : ℝ, k₂ ≠ 0 ∧ p₁ ≠ 0 ∧
        N = NParams.toEnd 8 0 ⟨k₁, k₂, 0, k₂, k₁, 0, p₁, p₁, k₁ + k₂⟩) ∨
      (∃ k₁ k₂ p₁ : ℝ, k₂ ≠ 0 ∧ p₁ ≠ 0 ∧
        N = NParams.toEnd 8 0 ⟨k₁, k₂, 0, k₂, k₁, 0, p₁, -p₁, k₁ - k₂⟩) ∨
      (∃ k₁ k₂ ℓ₂ p₁ : ℝ, k₂ ≠ 0 ∧ k₁ ≠ ℓ₂ ∧
        N = NParams.toEnd 8 0 ⟨k₁, k₂, 0, k₁ - ℓ₂ + k₂, ℓ₂, 0, p₁, -p₁, ℓ₂ - k₂⟩) ∨
      (∃ k₁ k₂ ℓ₂ p₁ : ℝ, k₂ ≠ 0 ∧ k₁ ≠ ℓ₂ ∧
        N = NParams.toEnd 8 0 ⟨k₁, k₂, 0, ℓ₂ - k₁ + k₂, ℓ₂, 0, p₁, p₁, k₂ + ℓ₂⟩) := by
  rw [← NParams.toEnd_ofEnd N]
  set P := NParams.ofEnd N
  rw [coord_alg9]
  refine ⟨fun ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk₂ : P.k₂ = 0
    · by_cases hp₃ : P.p₃ = P.ℓ₂
      · have hsq : (P.ℓ₂ - P.k₁ + P.ℓ₁) * (P.ℓ₂ - P.k₁ - P.ℓ₁) = 0 := by
          linear_combination h₃ - P.ℓ₁ * hk₂ + (P.k₁ - P.ℓ₂) * hp₃
        rcases mul_eq_zero.mp hsq with hIA1 | hIA2
        · by_cases hℓ₁ : P.ℓ₁ = 0
          · have hℓ₂ : P.ℓ₂ = P.k₁ := by linarith
            have hp₃' : P.p₃ = P.k₁ := by linarith
            left
            refine ⟨P.k₁, P.p₁, P.p₂, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hℓ₂, hp₃']
          · have hℓ₂ : P.ℓ₂ = P.k₁ - P.ℓ₁ := by linarith
            have hp₃' : P.p₃ = P.k₁ - P.ℓ₁ := by linarith
            have hp₂ : P.p₂ = -P.p₁ := mul_left_cancel₀ hℓ₁ (by
              linear_combination -h₅ + P.p₂ * hp₃')
            right; left
            refine ⟨P.k₁, P.ℓ₁, P.p₁, hℓ₁, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₂, hp₂, hp₃']
        · by_cases hℓ₁ : P.ℓ₁ = 0
          · have hℓ₂ : P.ℓ₂ = P.k₁ := by linarith
            have hp₃' : P.p₃ = P.k₁ := by linarith
            left
            refine ⟨P.k₁, P.p₁, P.p₂, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hℓ₂, hp₃']
          · have hℓ₂ : P.ℓ₂ = P.k₁ + P.ℓ₁ := by linarith
            have hp₃' : P.p₃ = P.k₁ + P.ℓ₁ := by linarith
            have hp₂ : P.p₂ = P.p₁ := mul_left_cancel₀ hℓ₁ (by
              linear_combination h₅ - P.p₂ * hp₃')
            right; right; left
            refine ⟨P.k₁, P.ℓ₁, P.p₁, hℓ₁, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₂, hp₂, hp₃']
      · have hne : P.p₃ - P.ℓ₂ ≠ 0 := sub_ne_zero.mpr hp₃
        have hℓ₁ : P.ℓ₁ = 0 := mul_right_cancel₀ hne (by
          linear_combination -h₂ + hk₂ * (P.p₃ - P.k₁))
        have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp (mul_right_cancel₀ hne (by
          linear_combination h₁ + hk₂ * (P.k₂ - P.ℓ₁)))
        have hp₁ : P.p₁ = 0 := mul_right_cancel₀ hne (by linear_combination h₄ + P.p₂ * hk₂)
        have hp₃' : P.p₃ ≠ P.k₁ := by rwa [hk₁]
        have hp₂ : P.p₂ = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hp₃') (by
          linear_combination h₅ + P.p₁ * hℓ₁)
        right; right; right; left
        refine ⟨P.k₁, P.p₃, hp₃', congrArg (NParams.toEnd 8 0) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hk₁, hp₁, hp₂]
    · have hℓ₁_eq : P.ℓ₁ = (P.k₁ - P.ℓ₂) * (P.ℓ₂ - P.p₃) / P.k₂ + P.k₂ := by
        rw [← sub_eq_iff_eq_add, eq_div_iff hk₂]; linear_combination h₁
      have hfac : (P.k₁ - P.ℓ₂) * ((P.k₂ - P.ℓ₂ + P.p₃) * (P.k₂ + P.ℓ₂ - P.p₃)) = 0 := by
        have h2' : P.k₂ * (P.k₂ * (P.p₃ - P.k₁) - P.ℓ₁ * (P.p₃ - P.ℓ₂)) = 0 := by
          rw [h₂, mul_zero]
        rw [hℓ₁_eq] at h2'
        have h2'' : P.k₂ ^ 2 * (P.p₃ - P.k₁) -
            ((P.k₁ - P.ℓ₂) * (P.ℓ₂ - P.p₃) + P.k₂ ^ 2) * (P.p₃ - P.ℓ₂) = 0 := by
          field_simp [hk₂] at h2'; linear_combination h2'
        linear_combination -h2''
      by_cases hIIA : P.k₁ = P.ℓ₂
      · have hℓ₁ : P.ℓ₁ = P.k₂ := by rw [hℓ₁_eq, hIIA]; simp
        by_cases hp₂ : P.p₂ = 0
        · have hp₁' : P.p₁ = 0 := mul_right_cancel₀ hk₂ (by
            rw [zero_mul]; linear_combination -h₅ + hp₂ * (P.p₃ - P.k₁) - P.p₁ * hℓ₁)
          right; right; right; right; left
          refine ⟨P.k₁, P.k₂, P.p₃, hk₂, congrArg (NParams.toEnd 8 0) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hℓ₁, hIIA, hp₁', hp₂]
        · have hp₃_fac : (P.p₃ - P.k₁ - P.k₂) * (P.p₃ - P.k₁ + P.k₂) = 0 := by
            have h45 : (P.p₃ - P.k₁) * (P.p₂ * (P.p₃ - P.k₁) - P.p₁ * P.ℓ₁) +
                P.k₂ * (P.p₁ * (P.p₃ - P.ℓ₂) - P.p₂ * P.k₂) = 0 := by rw [h₄, h₅]; ring
            rw [hIIA, hℓ₁] at h45
            have h45' : P.p₂ * ((P.p₃ - P.ℓ₂ - P.k₂) * (P.p₃ - P.ℓ₂ + P.k₂)) = 0 := by
              linear_combination h45
            rw [← hIIA] at h45'
            exact mul_left_cancel₀ hp₂ (by rw [mul_zero]; exact h45')
          rcases mul_eq_zero.mp hp₃_fac with hIIA2a | hIIA2b
          · have hp₃ : P.p₃ = P.k₁ + P.k₂ := by linear_combination hIIA2a
            have hp₁ : P.p₁ = P.p₂ := mul_right_cancel₀ hk₂ (by
              linear_combination h₄ - P.p₁ * hp₃ - P.p₁ * hIIA)
            have hp₁_ne : P.p₁ ≠ 0 := by rwa [hp₁]
            right; right; right; right; right; left
            refine ⟨P.k₁, P.k₂, P.p₁, hk₂, hp₁_ne, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hℓ₁, hIIA, hp₁, hp₃]
          · have hp₃ : P.p₃ = P.k₁ - P.k₂ := by linear_combination hIIA2b
            have hp₁ : P.p₁ = -P.p₂ := mul_right_cancel₀ hk₂ (by
              linear_combination -h₄ + P.p₁ * hp₃ + P.p₁ * hIIA)
            have hp₁_ne : P.p₁ ≠ 0 := by rw [hp₁]; exact neg_ne_zero.mpr hp₂
            right; right; right; right; right; right; left
            refine ⟨P.k₁, P.k₂, P.p₁, hk₂, hp₁_ne, congrArg (NParams.toEnd 8 0) ?_⟩
            ext <;> simp [hk₃, hℓ₃, hℓ₁, hIIA, hp₁, hp₃]
      · have hIIB : (P.k₂ - P.ℓ₂ + P.p₃) * (P.k₂ + P.ℓ₂ - P.p₃) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hIIA)
        rcases mul_eq_zero.mp hIIB with hIIB1 | hIIB2
        · have hp₃ : P.p₃ = P.ℓ₂ - P.k₂ := by linear_combination hIIB1
          have hℓ₁ : P.ℓ₁ = P.k₁ - P.ℓ₂ + P.k₂ := by
            rw [hℓ₁_eq, hp₃]; field_simp [hk₂]; ring
          have hp₂ : P.p₂ = -P.p₁ := mul_right_cancel₀ hk₂ (by
            linear_combination -h₄ + P.p₁ * hp₃)
          right; right; right; right; right; right; right; left
          refine ⟨P.k₁, P.k₂, P.ℓ₂, P.p₁, hk₂, hIIA, congrArg (NParams.toEnd 8 0) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hℓ₁, hp₂, hp₃]
        · have hp₃ : P.p₃ = P.k₂ + P.ℓ₂ := by linear_combination -hIIB2
          have hℓ₁ : P.ℓ₁ = P.ℓ₂ - P.k₁ + P.k₂ := by
            rw [hℓ₁_eq, hp₃]; field_simp [hk₂]; ring
          have hp₂ : P.p₂ = P.p₁ := mul_right_cancel₀ hk₂ (by
            linear_combination -h₄ + P.p₁ * hp₃)
          right; right; right; right; right; right; right; right
          refine ⟨P.k₁, P.k₂, P.ℓ₂, P.p₁, hk₂, hIIA, congrArg (NParams.toEnd 8 0) ?_⟩
          ext <;> simp [hk₃, hℓ₃, hℓ₁, hp₂, hp₃]
  · rcases h with ⟨k₁, p₁, p₂, hN⟩ | ⟨k₁, ℓ₁, p₁, _, hN⟩ | ⟨k₁, ℓ₁, p₁, _, hN⟩ |
      ⟨k₁, p₃, _, hN⟩ | ⟨k₁, k₂, p₃, _, hN⟩ | ⟨k₁, k₂, p₁, _, _, hN⟩ |
      ⟨k₁, k₂, p₁, _, _, hN⟩ | ⟨k₁, k₂, ℓ₂, p₁, _, _, hN⟩ | ⟨k₁, k₂, ℓ₂, p₁, _, _, hN⟩ <;>
    · have hP := congrArg NParams.ofEnd hN
      simp only [NParams.ofEnd_toEnd] at hP
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring

/-! ### Theorem 2.10: Nijenhuis operators on `Alg10` (`[g, e] = f, [g, f] = -e`) -/

private theorem rawBracket_9 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 9 0 u v = ![-u 2 * v 1, u 2 * v 0, 0] := rfl

private theorem coord_alg10 (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 9 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      (P.k₁ - P.ℓ₂) * (P.p₃ - P.ℓ₂) + P.k₂ * (P.ℓ₁ + P.k₂) = 0 ∧
      P.ℓ₁ * (P.ℓ₂ - P.p₃) + P.k₂ * (P.k₁ - P.p₃) = 0 ∧
      (P.k₁ - P.ℓ₂) * (P.p₃ - P.k₁) - P.ℓ₁ * (P.ℓ₁ + P.k₂) = 0 ∧
      P.p₁ * (P.p₃ - P.ℓ₂) + P.p₂ * P.k₂ = 0 ∧
      P.p₂ * (P.k₁ - P.p₃) - P.p₁ * P.ℓ₁ = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩ i j m ↦ ?_⟩
  · have h012 : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 0 1 2
    have h102 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 1 0 2
    have h200 : -(P.p₃ * P.k₂) + (P.k₁ * P.ℓ₁ + P.ℓ₁ * P.ℓ₂ + P.p₁ * P.ℓ₃) =
        P.ℓ₁ * P.p₃ + (-(P.k₁ * P.k₂) + P.ℓ₁ * P.k₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 0 0
    have h201 : P.p₃ * P.k₁ + (P.k₂ * P.ℓ₁ + P.ℓ₂ * P.ℓ₂ + P.p₂ * P.ℓ₃) =
        P.ℓ₂ * P.p₃ + (-(P.k₂ * P.k₂) + P.ℓ₂ * P.k₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 0 1
    have h210 : -(P.p₃ * P.ℓ₂) + (-(P.k₁ * P.k₁) + -(P.ℓ₁ * P.k₂) + -(P.p₁ * P.k₃)) =
        -(P.k₁ * P.p₃) + (-(P.k₁ * P.ℓ₂) + P.ℓ₁ * P.ℓ₁) := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 1 0
    have h220 : -(P.p₃ * P.p₂) = -(P.k₁ * P.p₂) + P.ℓ₁ * P.p₁ := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 2 0
    have h221 : P.p₃ * P.p₁ = -(P.k₂ * P.p₂) + P.ℓ₂ * P.p₁ := by
      simpa [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913] using h 2 2 1
    refine ⟨h012, h102, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h201 - P.p₂ * h102
    · linear_combination h200 - P.p₁ * h102
    · linear_combination h210 + P.p₁ * h012
    · linear_combination h221
    · linear_combination h220
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 9 0).symm
          (⁅NParams.toEnd 9 0 P (Leibniz3D.basisVec a : Alg10),
              NParams.toEnd 9 0 P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 9 0 P (NParams.toEnd 9 0 P
              ⁅(Leibniz3D.basisVec a : Alg10), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 9 0).symm
          (NParams.toEnd 9 0 P
              ⁅NParams.toEnd 9 0 P (Leibniz3D.basisVec a : Alg10), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 9 0 P
              ⁅(Leibniz3D.basisVec a : Alg10),
                NParams.toEnd 9 0 P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Leibniz3D.bracket_def, rawBracket_9, e_eq_ofVec_913, f_eq_ofVec_913,
        g_eq_ofVec_913, toEnd_ofVec_913, hk₃, hℓ₃]
    · linear_combination h₂
    · linear_combination h₁
    · linear_combination h₃
    · linear_combination -h₂
    · linear_combination h₅
    · linear_combination h₄

/-- **Theorem 2.10**: Classification of Nijenhuis operators on the
three-dimensional real Leibniz algebra `Alg10` (`[g, e] = f`, `[g, f] = -e`). -/
theorem thm_3nb10 (N : Alg10 →ₗ[ℝ] Alg10) :
    IsNijenhuisOp N ↔
      (∃ k₁ p₁ p₂ : ℝ, N = NParams.toEnd 9 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ p₃ : ℝ, p₃ ≠ k₁ ∧ N = NParams.toEnd 9 0 ⟨k₁, 0, 0, 0, k₁, 0, 0, 0, p₃⟩) ∨
      (∃ k₁ k₂ p₃ : ℝ, k₂ ≠ 0 ∧ N = NParams.toEnd 9 0 ⟨k₁, k₂, 0, -k₂, k₁, 0, 0, 0, p₃⟩) := by
  rw [← NParams.toEnd_ofEnd N]
  set P := NParams.ofEnd N
  rw [coord_alg10]
  refine ⟨fun ⟨hk₃, hℓ₃, h₁, h₂, h₃, h₄, h₅⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk₂ : P.k₂ = 0
    · by_cases hp₃ : P.p₃ = P.ℓ₂
      · have hsum : (P.k₁ - P.ℓ₂) ^ 2 + P.ℓ₁ ^ 2 = 0 := by
          linear_combination -h₃ - P.ℓ₁ * hk₂ + (P.k₁ - P.ℓ₂) * hp₃
        have hℓ₁ : P.ℓ₁ = 0 := by nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₁]
        have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (P.k₁ - P.ℓ₂), sq_nonneg P.ℓ₁]))
        left
        refine ⟨P.k₁, P.p₁, P.p₂, congrArg (NParams.toEnd 9 0) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hk₁, hp₃]
      · have hne : P.p₃ - P.ℓ₂ ≠ 0 := sub_ne_zero.mpr hp₃
        have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp (mul_right_cancel₀ hne (by
          linear_combination h₁ - hk₂ * (P.ℓ₁ + P.k₂)))
        have hℓ₁ : P.ℓ₁ = 0 := mul_right_cancel₀ hne (by
          linear_combination -h₂ + hk₂ * (P.k₁ - P.p₃))
        have hp₁ : P.p₁ = 0 := mul_right_cancel₀ hne (by linear_combination h₄ - P.p₂ * hk₂)
        have hp₃' : P.p₃ ≠ P.k₁ := by rwa [hk₁]
        have hp₂ : P.p₂ = 0 := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hp₃')) (by
          linear_combination h₅ + P.p₁ * hℓ₁)
        right; left
        refine ⟨P.k₁, P.p₃, hp₃', congrArg (NParams.toEnd 9 0) ?_⟩
        ext <;> simp [hk₃, hℓ₃, hk₂, hℓ₁, hk₁, hp₁, hp₂]
    · have hℓ₁_eq : P.ℓ₁ = (P.k₁ - P.ℓ₂) * (P.ℓ₂ - P.p₃) / P.k₂ - P.k₂ := by
        rw [eq_sub_iff_add_eq, eq_div_iff hk₂]; linear_combination h₁
      have hfac : (P.k₁ - P.ℓ₂) * ((P.ℓ₂ - P.p₃) ^ 2 + P.k₂ ^ 2) = 0 := by
        have h2' : P.k₂ * (P.ℓ₁ * (P.ℓ₂ - P.p₃) + P.k₂ * (P.k₁ - P.p₃)) = 0 := by
          rw [h₂, mul_zero]
        rw [hℓ₁_eq] at h2'
        have h2'' : ((P.k₁ - P.ℓ₂) * (P.ℓ₂ - P.p₃) - P.k₂ ^ 2) * (P.ℓ₂ - P.p₃) +
            P.k₂ ^ 2 * (P.k₁ - P.p₃) = 0 := by
          field_simp [hk₂] at h2'; linear_combination h2'
        linear_combination h2''
      have hpos : (P.ℓ₂ - P.p₃) ^ 2 + P.k₂ ^ 2 ≠ 0 := by positivity
      have hk₁ : P.k₁ = P.ℓ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
      have hℓ₁ : P.ℓ₁ = -P.k₂ := by rw [hℓ₁_eq, hk₁]; simp
      have hp₁ : P.p₁ = 0 := by
        have h45 : (P.ℓ₂ - P.p₃) * (P.p₁ * (P.p₃ - P.ℓ₂) + P.p₂ * P.k₂) -
            P.k₂ * (P.p₂ * (P.k₁ - P.p₃) - P.p₁ * P.ℓ₁) = 0 := by rw [h₄, h₅]; ring
        rw [hk₁, hℓ₁] at h45
        have h45' : P.p₁ * ((P.ℓ₂ - P.p₃) ^ 2 + P.k₂ ^ 2) = 0 := by linear_combination -h45
        exact (mul_eq_zero.mp h45').resolve_right hpos
      have hp₂ : P.p₂ = 0 := mul_right_cancel₀ hk₂ (by
        linear_combination h₄ - hp₁ * (P.p₃ - P.ℓ₂))
      right; right
      refine ⟨P.k₁, P.k₂, P.p₃, hk₂, congrArg (NParams.toEnd 9 0) ?_⟩
      ext <;> simp [hk₃, hℓ₃, hℓ₁, hk₁, hp₁, hp₂]
  · rcases h with ⟨k₁, p₁, p₂, hN⟩ | ⟨k₁, p₃, _, hN⟩ | ⟨k₁, k₂, p₃, _, hN⟩ <;>
    · have hP := congrArg NParams.ofEnd hN
      simp only [NParams.ofEnd_toEnd] at hP
      rw [hP]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring

end Papers.arxiv_2507_12692
