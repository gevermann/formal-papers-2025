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
# Classification of Nijenhuis Operators on Three-Dimensional Leibniz Algebras (Types 1–4)

This module formalizes Theorems 2.1–2.4 (`\label{thm:3nb1}` through `\label{thm:3nb4}`) of Ma and
Zhao (`arXiv:2507.12692v1`), giving a complete classification of Nijenhuis operators on the first
four families of three-dimensional real left Leibniz algebras (`Alg1` through `Alg4`).

## Main declarations

- `Papers.arxiv_2507_12692.thm_3nb1`: classification of Nijenhuis operators on `Alg1`
  (`[f, f] = e`, `[f, g] = f`, `[g, e] = -2e`, `[g, f] = -f`), yielding four parameter families.
- `Papers.arxiv_2507_12692.thm_3nb2`: classification of Nijenhuis operators on `Alg2`
  (`[g, e] = e + f`, `[g, g] = e`), yielding four parameter families.
- `Papers.arxiv_2507_12692.thm_3nb3`: classification of Nijenhuis operators on `Alg3 α` (`α ≠ 0`,
  `[f, g] = f`, `[g, e] = α e`, `[g, f] = -f`), yielding four parameter families.
- `Papers.arxiv_2507_12692.thm_3nb4`: classification of Nijenhuis operators on `Alg4`
  (`[f, g] = f`, `[g, f] = -f`, `[g, g] = e`), yielding two parameter families.

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.1 (`\label{thm:3nb1}`,
  lines 250–394): `thm_3nb1`, incorporating the proof-consistent `+ k₁` sign in Case (3).
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.2 (`\label{thm:3nb2}`,
  lines 397–585): `thm_3nb2`, incorporating the proof-consistent third row `(k₁ - ℓ₂, p₂, ℓ₂)` in
  Case (2).
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.3 (`\label{thm:3nb3}`,
  lines 587–731): `thm_3nb3`.
- `NijOperatorsOn3-DLeibAlgs.tex`, Theorem 2.4 (`\label{thm:3nb4}`,
  lines 733–804): `thm_3nb4`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12692

/-! ### Theorem 2.1: Nijenhuis operators on `Alg1` -/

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

private theorem rawBracket_0 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 0 0 u v = ![u 1 * v 1 - 2 * u 2 * v 0, u 1 * v 2 - u 2 * v 1, 0] := rfl

private theorem rawBracket_1 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 1 0 u v = ![u 2 * v 0 + u 2 * v 2, u 2 * v 0, 0] := rfl

private theorem alg1_nijenhuis_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 0 0 P) ↔
      P.k₂ = 0 ∧ P.k₃ = 0 ∧
      (P.k₁ - P.ℓ₂) ^ 2 - 2 * P.ℓ₁ * P.ℓ₃ = 0 ∧
      -P.ℓ₁ * P.p₃ + P.ℓ₂ * P.p₂ + P.ℓ₁ * P.k₁ - P.ℓ₃ * P.p₁ - P.p₂ * P.k₁ = 0 ∧
      -2 * P.p₁ * P.p₃ + P.p₂ ^ 2 + 2 * P.p₁ * P.k₁ = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk2, hk3, he1, he2, he3⟩ i j m ↦ ?_⟩
  · have hk3 : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_0, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 0 2
    have hk2 : P.k₂ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_0, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3] using h 0 0 0
    refine ⟨hk2, hk3, ?_, ?_, ?_⟩
    · have h110 := h 1 1 0
      simp [Leibniz3D.bracket_def, rawBracket_0, f_eq_ofVec, toEnd_ofVec, hk2, hk3] at h110
      linarith
    · have h120 := h 1 2 0
      simp [Leibniz3D.bracket_def, rawBracket_0, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk2, hk3] at h120
      linarith
    · have h220 := h 2 2 0
      simp [Leibniz3D.bracket_def, rawBracket_0, g_eq_ofVec, toEnd_ofVec, hk2, hk3] at h220
      linear_combination h220
  · fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Leibniz3D.bracket_def, rawBracket_0, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk2, hk3]
    · ring
    · linear_combination he1
    · ring
    · linear_combination he2
    · ring
    · ring
    · ring
    · linear_combination he2
    · ring
    · ring
    · linear_combination he3
    · ring

/-- Classification of Nijenhuis operators on the first three-dimensional real Leibniz algebra
`Alg1` (`[f, f] = e`, `[f, g] = f`, `[g, e] = -2e`, `[g, f] = -f`), Theorem 2.1. -/
theorem thm_3nb1 (N : Alg1 →ₗ[ℝ] Alg1) :
    IsNijenhuisOp N ↔
      (∃ k₁ ℓ₃ p₃ : ℝ, N = NParams.toEnd 0 0 ⟨k₁, 0, 0, 0, k₁, ℓ₃, 0, 0, p₃⟩) ∨
      (∃ k₁ ℓ₁ ℓ₂ : ℝ, ℓ₁ ≠ 0 ∧
        N = NParams.toEnd 0 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, (k₁ - ℓ₂) ^ 2 / (2 * ℓ₁), 0, 0, k₁⟩) ∨
      (∃ k₁ p₁ p₂ : ℝ, p₁ ≠ 0 ∧
        N = NParams.toEnd 0 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, p₂ ^ 2 / (2 * p₁) + k₁⟩) ∨
      (∃ ℓ₁ ℓ₂ p₁ p₂ : ℝ, p₁ ≠ 0 ∧ ℓ₁ ≠ 0 ∧
        N = NParams.toEnd 0 0
          ⟨-p₂ * ℓ₁ / p₁ + ℓ₂, 0, 0, ℓ₁, ℓ₂, p₂ ^ 2 * ℓ₁ / (2 * p₁ ^ 2),
            p₁, p₂, p₂ * (p₂ - 2 * ℓ₁) / (2 * p₁) + ℓ₂⟩) := by
  constructor
  · intro hN
    rw [← NParams.toEnd_ofEnd N, alg1_nijenhuis_iff] at hN
    set P := NParams.ofEnd N
    rcases hN with ⟨hk2, hk3, he1, he2, he3⟩
    have hP : N = NParams.toEnd 0 0 P := (NParams.toEnd_ofEnd N).symm
    by_cases hp1 : P.p₁ = 0
    · have hp2 : P.p₂ = 0 := by
        have hsq : P.p₂ ^ 2 = 0 := by linear_combination he3 + 2 * P.p₃ * hp1 - 2 * P.k₁ * hp1
        exact sq_eq_zero_iff.mp hsq
      by_cases hℓ1 : P.ℓ₁ = 0
      · have hℓ2 : P.ℓ₂ = P.k₁ := by
          have hsq : (P.k₁ - P.ℓ₂) ^ 2 = 0 := by linear_combination he1 + 2 * P.ℓ₃ * hℓ1
          linarith [sq_eq_zero_iff.mp hsq]
        left
        refine ⟨P.k₁, P.ℓ₃, P.p₃, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk2, hk3, hp1, hp2, hℓ1, hℓ2]
      · have hp3 : P.p₃ = P.k₁ := by
          have hmul : P.ℓ₁ * (P.p₃ - P.k₁) = 0 := by
            linear_combination -he2 + (P.ℓ₂ - P.k₁) * hp2 - P.ℓ₃ * hp1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hℓ1)
        have hℓ3 : P.ℓ₃ = (P.k₁ - P.ℓ₂) ^ 2 / (2 * P.ℓ₁) := by
          have hmul : (2 * P.ℓ₁) * P.ℓ₃ = (P.k₁ - P.ℓ₂) ^ 2 := by linear_combination -he1
          have hdiv := congrArg (· / (2 * P.ℓ₁)) hmul
          simpa [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hℓ1)] using hdiv
        right; left
        refine ⟨P.k₁, P.ℓ₁, P.ℓ₂, hℓ1, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk2, hk3, hp1, hp2, hp3, hℓ3]
    · have hp3 : P.p₃ = P.p₂ ^ 2 / (2 * P.p₁) + P.k₁ := by
        have hmul : (2 * P.p₁) * P.p₃ = P.p₂ ^ 2 + (2 * P.p₁) * P.k₁ := by
          linear_combination -he3
        have hdiv := congrArg (· / (2 * P.p₁)) hmul
        simpa [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hp1), add_div] using hdiv
      by_cases hℓ1 : P.ℓ₁ = 0
      · have hℓ2 : P.ℓ₂ = P.k₁ := by
          have hsq : (P.k₁ - P.ℓ₂) ^ 2 = 0 := by linear_combination he1 + 2 * P.ℓ₃ * hℓ1
          linarith [sq_eq_zero_iff.mp hsq]
        have hℓ3 : P.ℓ₃ = 0 := by
          have hmul : P.ℓ₃ * P.p₁ = 0 := by
            linear_combination -he2 + (-P.p₃ + P.k₁) * hℓ1 + P.p₂ * hℓ2
          exact (mul_eq_zero.mp hmul).resolve_right hp1
        right; right; left
        refine ⟨P.k₁, P.p₁, P.p₂, hp1, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk2, hk3, hℓ1, hℓ2, hℓ3, hp3]
      · have hk1 : P.k₁ = -P.p₂ * P.ℓ₁ / P.p₁ + P.ℓ₂ := by
          have hsq : (P.ℓ₁ * P.p₂ + P.p₁ * (P.k₁ - P.ℓ₂)) ^ 2 = 0 := by
            have h2p1 : (2 * P.p₁) ≠ 0 := mul_ne_zero two_ne_zero hp1
            have hrel : 2 * P.p₁ * (-P.ℓ₁ * P.p₃ + P.ℓ₂ * P.p₂ + P.ℓ₁ * P.k₁ -
                P.ℓ₃ * P.p₁ - P.p₂ * P.k₁) = 0 := by rw [he2]; ring
            rw [hp3] at hrel
            field_simp [h2p1] at hrel
            linear_combination -P.ℓ₁ * hrel + P.p₁ ^ 2 * he1
          have hlin : P.ℓ₁ * P.p₂ + P.p₁ * (P.k₁ - P.ℓ₂) = 0 := sq_eq_zero_iff.mp hsq
          have hmul : P.p₁ * P.k₁ = -P.p₂ * P.ℓ₁ + P.p₁ * P.ℓ₂ := by linear_combination hlin
          have hdiv := congrArg (· / P.p₁) hmul
          simpa [mul_div_cancel_left₀ _ hp1, add_div] using hdiv
        have hℓ3 : P.ℓ₃ = P.p₂ ^ 2 * P.ℓ₁ / (2 * P.p₁ ^ 2) := by
          have hrel : (P.k₁ - P.ℓ₂) ^ 2 - 2 * P.ℓ₁ * P.ℓ₃ = 0 := he1
          rw [hk1] at hrel
          have hsq : (-P.p₂ * P.ℓ₁ / P.p₁) ^ 2 = P.p₂ ^ 2 * P.ℓ₁ ^ 2 / P.p₁ ^ 2 := by ring
          have hmul : (2 * P.ℓ₁ * P.p₁ ^ 2) * P.ℓ₃ = P.p₂ ^ 2 * P.ℓ₁ ^ 2 := by
            have hrel' : P.p₂ ^ 2 * P.ℓ₁ ^ 2 / P.p₁ ^ 2 - 2 * P.ℓ₁ * P.ℓ₃ = 0 := by
              linear_combination hrel - hsq
            have hm := congrArg (· * P.p₁ ^ 2) hrel'
            simp only [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hp1), zero_mul] at hm
            linear_combination -hm
          have h2ℓ1p1 : 2 * P.ℓ₁ * P.p₁ ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hℓ1) (pow_ne_zero 2 hp1)
          have hdiv := congrArg (· / (2 * P.ℓ₁ * P.p₁ ^ 2)) hmul
          rw [mul_div_cancel_left₀ _ h2ℓ1p1] at hdiv
          rw [hdiv]
          field_simp [hp1, hℓ1]
        have hp3' : P.p₃ = P.p₂ * (P.p₂ - 2 * P.ℓ₁) / (2 * P.p₁) + P.ℓ₂ := by
          rw [hp3, hk1]
          field_simp [hp1]
          ring
        right; right; right
        refine ⟨P.ℓ₁, P.ℓ₂, P.p₁, P.p₂, hp1, hℓ1, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk2, hk3, hk1, hℓ3, hp3']
  · rintro (⟨k₁, ℓ₃, p₃, rfl⟩ | ⟨k₁, ℓ₁, ℓ₂, hℓ1, rfl⟩ | ⟨k₁, p₁, p₂, hp1, rfl⟩ |
        ⟨ℓ₁, ℓ₂, p₁, p₂, hp1, hℓ1, rfl⟩)
    · rw [alg1_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg1_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> (field_simp [hℓ1]; ring)
    · rw [alg1_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> (field_simp [hp1]; ring)
    · rw [alg1_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> (field_simp [hp1, hℓ1]; ring)

/-! ### Theorem 2.2: Nijenhuis operators on `Alg2` -/

private theorem alg2_nijenhuis_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 1 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      (P.p₃ - P.k₁) ^ 2 + P.p₁ * (P.p₃ - P.k₁ - P.ℓ₁) + P.k₂ * P.ℓ₁ = 0 ∧
      P.p₁ * (P.p₃ - P.k₂ - P.ℓ₂) + P.k₂ * (P.k₁ + P.ℓ₂ - 2 * P.p₃) = 0 ∧
      P.ℓ₁ * (P.p₃ - P.k₁ - P.ℓ₁) = 0 ∧
      P.ℓ₁ * (P.p₃ - P.k₂ - P.ℓ₂) = 0 ∧
      (P.k₂ + P.ℓ₂ - P.k₁) * (P.ℓ₂ - P.p₃) + P.ℓ₁ * P.k₂ = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk3, hℓ3, he1, he2, he3, he4, he5⟩ i j m ↦ ?_⟩
  · have hℓ3 : P.ℓ₃ = 0 := by
      have h111 : P.ℓ₃ = 0 ∨ P.ℓ₁ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec] using h 1 1 1
      rcases h111 with hℓ | hℓ
      · exact hℓ
      · simpa [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hℓ] using h 1 1 0
    have hk3 : P.k₃ = 0 := by
      have h010 : P.k₃ = 0 ∨ P.ℓ₁ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hℓ3] using h 0 1 0
      rcases h010 with hk | hℓ1
      · exact hk
      · have h000 : P.k₃ * P.k₁ + P.k₃ * P.k₃ = P.k₁ * P.k₃ := by
          simpa [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
            toEnd_ofVec, hℓ3, hℓ1] using h 0 0 0
        exact sq_eq_zero_iff.mp (by linear_combination h000)
    refine ⟨hk3, hℓ3, ?_, ?_, ?_, ?_, ?_⟩
    · have h200 := h 2 0 0
      have h220 := h 2 2 0
      simp [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] at h200 h220
      linarith
    · have h220 := h 2 2 0
      have h221 := h 2 2 1
      simp [Leibniz3D.bracket_def, rawBracket_1, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] at h220 h221
      linarith
    · have h210 := h 2 1 0
      simp [Leibniz3D.bracket_def, rawBracket_1, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] at h210
      linarith
    · have h211 := h 2 1 1
      simp [Leibniz3D.bracket_def, rawBracket_1, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] at h211
      linarith
    · have h200 := h 2 0 0
      have h201 := h 2 0 1
      simp [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] at h200 h201
      linarith
  · fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [Leibniz3D.bracket_def, rawBracket_1, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3, hℓ3] <;>
      linarith

/-- Classification of Nijenhuis operators on the second three-dimensional real Leibniz algebra
`Alg2` (`[g, e] = e + f`, `[g, g] = e`), Theorem 2.2. -/
theorem thm_3nb2 (N : Alg2 →ₗ[ℝ] Alg2) :
    IsNijenhuisOp N ↔
      (∃ k₁ p₁ p₂ : ℝ, N = NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ ℓ₂ p₂ : ℝ, ℓ₂ ≠ k₁ ∧
        N = NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, ℓ₂, 0, k₁ - ℓ₂, p₂, ℓ₂⟩) ∨
      (∃ k₂ ℓ₂ p₁ p₂ : ℝ, k₂ ≠ 0 ∧
        N = NParams.toEnd 1 0 ⟨2 * k₂ + ℓ₂, k₂, 0, -k₂, ℓ₂, 0, p₁, p₂, k₂ + ℓ₂⟩) ∨
      (∃ k₁ k₂ ℓ₂ p₂ : ℝ, k₂ ≠ 0 ∧
        N = NParams.toEnd 1 0 ⟨k₁, k₂, 0, 0, ℓ₂, 0, k₁ - ℓ₂, p₂, ℓ₂⟩) := by
  constructor
  · intro hN
    rw [← NParams.toEnd_ofEnd N, alg2_nijenhuis_iff] at hN
    set P := NParams.ofEnd N
    rcases hN with ⟨hk3, hℓ3, he1, he2, he3, he4, he5⟩
    have hP : N = NParams.toEnd 1 0 P := (NParams.toEnd_ofEnd N).symm
    by_cases hp3 : P.p₃ = P.k₂ + P.ℓ₂
    · by_cases hk2 : P.k₂ = 0
      · have hp3_l2 : P.p₃ = P.ℓ₂ := by linarith
        by_cases h_eq : P.ℓ₂ = P.k₁ + P.ℓ₁
        · have hk1_l2 : P.ℓ₂ = P.k₁ := by
            have hsq : (P.ℓ₂ - P.k₁) ^ 2 = 0 := by
              linear_combination he1 - P.p₁ * (hp3_l2 + h_eq) -
                (P.p₃ + P.ℓ₂ - 2 * P.k₁) * hp3_l2 - P.ℓ₁ * hk2
            linarith [sq_eq_zero_iff.mp hsq]
          have hℓ1 : P.ℓ₁ = 0 := by linarith
          have hp3_k1 : P.p₃ = P.k₁ := by linarith
          left
          refine ⟨P.k₁, P.p₁, P.p₂, ?_⟩
          rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hk2, hℓ1, hk1_l2, hp3_k1]
        · have hℓ1 : P.ℓ₁ = 0 := by
            have hmul : P.ℓ₁ * (P.ℓ₂ - P.k₁ - P.ℓ₁) = 0 := by
              linear_combination he3 - P.ℓ₁ * hp3_l2
            refine (mul_eq_zero.mp hmul).resolve_right fun h ↦ h_eq (by linarith)
          have hne : P.ℓ₂ ≠ P.k₁ := by intro h; exact h_eq (by linarith)
          have hp1 : P.p₁ = P.k₁ - P.ℓ₂ := by
            have hmul : (P.ℓ₂ - P.k₁) * (P.ℓ₂ - P.k₁ + P.p₁) = 0 := by
              linear_combination he1 - (P.ℓ₂ - P.k₁ + P.p₁) * hp3_l2 +
                (P.k₁ - P.p₃) * hp3_l2 + P.p₁ * hℓ1 - P.ℓ₁ * hk2
            have hsum := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
            linarith
          right; left
          refine ⟨P.k₁, P.ℓ₂, P.p₂, hne, ?_⟩
          rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hk2, hℓ1, hp1, hp3_l2]
      · have hk1 : P.k₁ = 2 * P.k₂ + P.ℓ₂ := by
          have hmul : P.k₂ * (P.k₁ + P.ℓ₂ - 2 * P.p₃) = 0 := by
            linear_combination he2 - P.p₁ * hp3
          have hsum := (mul_eq_zero.mp hmul).resolve_left hk2
          linarith
        have hℓ1 : P.ℓ₁ = -P.k₂ := by
          have he5' := he5
          rw [hk1, hp3] at he5'
          have hmul : P.k₂ * (P.k₂ + P.ℓ₁) = 0 := by linear_combination he5'
          have hsum := (mul_eq_zero.mp hmul).resolve_left hk2
          linarith
        right; right; left
        refine ⟨P.k₂, P.ℓ₂, P.p₁, P.p₂, hk2, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hk1, hℓ1, hp3]
    · have hℓ1 : P.ℓ₁ = 0 :=
        (mul_eq_zero.mp he4).resolve_right fun h ↦ hp3 (by linarith)
      by_cases hp3_l2 : P.p₃ = P.ℓ₂
      · have hk2 : P.k₂ ≠ 0 := by intro h; exact hp3 (by linarith)
        have hp1 : P.p₁ = P.k₁ - P.ℓ₂ := by
          have hmul : P.k₂ * (P.k₁ - P.ℓ₂ - P.p₁) = 0 := by
            linear_combination he2 - (P.p₁ - 2 * P.k₂) * hp3_l2
          have hdiff := (mul_eq_zero.mp hmul).resolve_left hk2
          linarith
        right; right; right
        refine ⟨P.k₁, P.k₂, P.ℓ₂, P.p₂, hk2, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hℓ1, hp1, hp3_l2]
      · exfalso
        have hk1 : P.k₁ = P.k₂ + P.ℓ₂ := by
          have hmul : (P.k₂ + P.ℓ₂ - P.k₁) * (P.ℓ₂ - P.p₃) = 0 := by
            linear_combination he5 - P.k₂ * hℓ1
          have hdiff := (mul_eq_zero.mp hmul).resolve_right
            (sub_ne_zero.mpr (Ne.symm hp3_l2))
          linarith
        have hp1 : P.p₁ = P.k₁ - P.p₃ := by
          have hmul : (P.p₃ - P.k₁) * (P.p₃ - P.k₁ + P.p₁) = 0 := by
            linear_combination he1 + (P.p₁ - P.k₂) * hℓ1
          have hsum := (mul_eq_zero.mp hmul).resolve_left
            (sub_ne_zero.mpr (by rw [hk1]; exact hp3))
          linarith
        have hsq : (P.p₃ - P.ℓ₂) ^ 2 = 0 := by
          linear_combination -he2 + (P.p₃ - P.k₂ - P.ℓ₂) * hp1 +
            (P.p₃ - P.ℓ₂) * hk1
        exact hp3_l2 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (⟨k₁, p₁, p₂, rfl⟩ | ⟨k₁, ℓ₂, p₂, _, rfl⟩ |
        ⟨k₂, ℓ₂, p₁, p₂, _, rfl⟩ | ⟨k₁, k₂, ℓ₂, p₂, _, rfl⟩)
    · rw [alg2_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg2_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg2_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg2_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring

/-! ### Theorem 2.3: Nijenhuis operators on `Alg3 α` -/

private theorem rawBracket_2 (α : ℝ) (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 2 α u v = ![α * u 2 * v 0, u 1 * v 2 - u 2 * v 1, 0] := rfl

private theorem vec3_eval_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private theorem vec3_eval_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private theorem vec3_eval_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private theorem alg3_nijenhuis_iff {α : ℝ} (hα : α ≠ 0) (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 2 α P) ↔
      P.k₃ = 0 ∧ P.k₂ * P.ℓ₃ = 0 ∧ P.k₂ * P.ℓ₁ = 0 ∧ P.k₂ * (P.p₃ - P.ℓ₂) = 0 ∧
      P.ℓ₃ * P.ℓ₁ = 0 ∧ P.ℓ₃ * P.p₁ * (1 + α) + P.ℓ₁ * (P.k₁ - P.p₃) = 0 ∧
      P.ℓ₃ * P.p₁ + P.ℓ₁ * (P.k₁ - P.p₃) * (1 + α) = 0 ∧
      P.k₂ * P.p₁ = 0 ∧ P.p₁ * (P.p₃ - P.k₁) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_,
    fun ⟨hk3, he1, he2, he3, he4, he5, he6, he7, he8⟩ i j m ↦ ?_⟩
  · have hk3 : P.k₃ = 0 := by
      have h002 : P.k₃ = 0 ∨ α = 0 ∨ P.k₃ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec] using h 0 0 2
      rcases h002 with h0 | h0 | h0
      · exact h0
      · exact absurd h0 hα
      · exact h0
    refine ⟨hk3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h011 : P.k₂ = 0 ∨ P.ℓ₃ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 0 1 1
      exact mul_eq_zero.mpr h011
    · have h020 : P.ℓ₁ = 0 ∨ P.k₂ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 0 2 0
      exact mul_eq_zero.mpr h020.symm
    · have h021 := h 0 2 1
      simp [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3] at h021
      linarith
    · have h110 : (α = 0 ∨ P.ℓ₃ = 0) ∨ P.ℓ₁ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 1 1 0
      rcases h110 with (hℓ | hℓ) | hℓ
      · exact absurd hℓ hα
      · simp [hℓ]
      · simp [hℓ]
    · have h120 := h 1 2 0
      simp [Leibniz3D.bracket_def, rawBracket_2, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3] at h120
      linear_combination h120
    · have h210 := h 2 1 0
      simp [Leibniz3D.bracket_def, rawBracket_2, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3] at h210
      linear_combination -h210
    · have h221 : P.p₂ * P.p₃ - P.p₃ * P.p₂ = P.k₂ * (α * P.p₁) := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 2 2 1
      have hmul : α * (P.k₂ * P.p₁) = 0 := by linear_combination -h221
      exact (mul_eq_zero.mp hmul).resolve_left hα
    · have h220 : α * P.p₃ * P.p₁ = P.k₁ * (α * P.p₁) := by
        simpa [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 2 2 0
      have hmul : α * (P.p₁ * (P.p₃ - P.k₁)) = 0 := by linear_combination h220
      exact (mul_eq_zero.mp hmul).resolve_left hα
  · suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 2 α).symm
          (⁅NParams.toEnd 2 α P (Leibniz3D.basisVec a : Alg3 α),
              NParams.toEnd 2 α P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 2 α P (NParams.toEnd 2 α P
              ⁅(Leibniz3D.basisVec a : Alg3 α), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 2 α).symm
          (NParams.toEnd 2 α P
              ⁅NParams.toEnd 2 α P (Leibniz3D.basisVec a : Alg3 α), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 2 α P
              ⁅(Leibniz3D.basisVec a : Alg3 α),
                NParams.toEnd 2 α P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Leibniz3D.bracket_def, rawBracket_2, e_eq_ofVec, f_eq_ofVec,
        g_eq_ofVec, toEnd_ofVec, hk3,
        Fin.isValue, Fin.reduceFinMk, Leibniz3D.basisVec_zero, Leibniz3D.basisVec_one,
        Leibniz3D.basisVec_two, Fin.zero_eta, Fin.mk_one, map_add,
        LinearEquiv.symm_apply_apply, Pi.add_apply,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
        vec3_eval_0, vec3_eval_1, vec3_eval_2]
    all_goals
      by_cases hk2 : P.k₂ = 0
      · rcases mul_eq_zero.mp he4 with hℓ3 | hℓ1
        · by_cases hp3 : P.p₃ = P.k₁
          · simp only [hk2, hℓ3, hp3]; ring
          · have hne : P.p₃ - P.k₁ ≠ 0 := sub_ne_zero.mpr hp3
            have hℓ1 : P.ℓ₁ = 0 :=
              (mul_eq_zero.mp (by linear_combination he5 - (1 + α) * P.p₁ * hℓ3)).resolve_right
                (sub_ne_zero.mpr (Ne.symm hp3))
            have hp1 : P.p₁ = 0 := (mul_eq_zero.mp he8).resolve_right hne
            simp only [hk2, hℓ3, hℓ1, hp1]; ring
        · have hℓ3p1 : P.ℓ₃ * P.p₁ = 0 := by linear_combination he6 - (P.k₁ - P.p₃) * (1 + α) * hℓ1
          rcases mul_eq_zero.mp hℓ3p1 with hℓ3 | hp1
          · by_cases hp3 : P.p₃ = P.k₁
            · simp only [hk2, hℓ3, hℓ1, hp3]; ring
            · have hp1 : P.p₁ = 0 := (mul_eq_zero.mp he8).resolve_right (sub_ne_zero.mpr hp3)
              simp only [hk2, hℓ3, hℓ1, hp1]; ring
          · try simp only [hk2, hℓ1, hp1]
            ring
      · have hℓ3 : P.ℓ₃ = 0 := (mul_eq_zero.mp he1).resolve_left hk2
        have hℓ1 : P.ℓ₁ = 0 := (mul_eq_zero.mp he2).resolve_left hk2
        have hp3 : P.p₃ = P.ℓ₂ :=
          sub_eq_zero.mp ((mul_eq_zero.mp he3).resolve_left hk2)
        have hp1 : P.p₁ = 0 := (mul_eq_zero.mp he7).resolve_left hk2
        simp only [hℓ3, hℓ1, hp3, hp1]; ring

/-- Classification of Nijenhuis operators on the third three-dimensional real Leibniz algebra
`Alg3 α` (`α ≠ 0`, `[f, g] = f`, `[g, e] = α e`, `[g, f] = -f`), Theorem 2.3. -/
theorem thm_3nb3 {α : ℝ} (hα : α ≠ 0) (N : Alg3 α →ₗ[ℝ] Alg3 α) :
    IsNijenhuisOp N ↔
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₂ : ℝ, N = NParams.toEnd 2 α ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ ℓ₂ ℓ₃ p₂ : ℝ, ℓ₃ ≠ 0 ∧
        N = NParams.toEnd 2 α ⟨k₁, 0, 0, 0, ℓ₂, ℓ₃, 0, p₂, k₁⟩) ∨
      (∃ k₁ ℓ₂ ℓ₃ p₂ p₃ : ℝ, p₃ ≠ k₁ ∧
        N = NParams.toEnd 2 α ⟨k₁, 0, 0, 0, ℓ₂, ℓ₃, 0, p₂, p₃⟩) ∨
      (∃ k₁ k₂ ℓ₂ p₂ : ℝ, k₂ ≠ 0 ∧
        N = NParams.toEnd 2 α ⟨k₁, k₂, 0, 0, ℓ₂, 0, 0, p₂, ℓ₂⟩) := by
  constructor
  · intro hN
    rw [← NParams.toEnd_ofEnd N, alg3_nijenhuis_iff hα] at hN
    set P := NParams.ofEnd N
    rcases hN with ⟨hk3, he1, he2, he3, he4, he5, he6, he7, he8⟩
    have hP : N = NParams.toEnd 2 α P := (NParams.toEnd_ofEnd N).symm
    by_cases hk2 : P.k₂ = 0
    · by_cases hp3 : P.p₃ = P.k₁
      · by_cases hℓ3 : P.ℓ₃ = 0
        · left
          refine ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₂, ?_⟩
          rw [hP]; congr 1; ext <;> simp [hk3, hk2, hℓ3, hp3]
        · have hℓ1 : P.ℓ₁ = 0 := (mul_eq_zero.mp he4).resolve_left hℓ3
          have hp1 : P.p₁ = 0 := by
            have hmul : P.ℓ₃ * P.p₁ = 0 := by
              linear_combination he6 + P.ℓ₁ * (1 + α) * hp3
            exact (mul_eq_zero.mp hmul).resolve_left hℓ3
          right; left
          refine ⟨P.k₁, P.ℓ₂, P.ℓ₃, P.p₂, hℓ3, ?_⟩
          rw [hP]; congr 1; ext <;> simp [hk3, hk2, hℓ1, hp1, hp3]
      · have hp1 : P.p₁ = 0 :=
          (mul_eq_zero.mp he8).resolve_right (sub_ne_zero.mpr hp3)
        have hℓ1 : P.ℓ₁ = 0 := by
          have hmul : P.ℓ₁ * (P.k₁ - P.p₃) = 0 := by
            linear_combination he5 - P.ℓ₃ * (1 + α) * hp1
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hp3))
        right; right; left
        refine ⟨P.k₁, P.ℓ₂, P.ℓ₃, P.p₂, P.p₃, hp3, ?_⟩
        rw [hP]; congr 1; ext <;> simp [hk3, hk2, hp1, hℓ1]
    · have hℓ3 : P.ℓ₃ = 0 := (mul_eq_zero.mp he1).resolve_left hk2
      have hℓ1 : P.ℓ₁ = 0 := (mul_eq_zero.mp he2).resolve_left hk2
      have hp3 : P.p₃ = P.ℓ₂ :=
        sub_eq_zero.mp ((mul_eq_zero.mp he3).resolve_left hk2)
      have hp1 : P.p₁ = 0 := (mul_eq_zero.mp he7).resolve_left hk2
      right; right; right
      refine ⟨P.k₁, P.k₂, P.ℓ₂, P.p₂, hk2, ?_⟩
      rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hℓ1, hp3, hp1]
  · rintro (⟨k₁, ℓ₁, ℓ₂, p₁, p₂, rfl⟩ | ⟨k₁, ℓ₂, ℓ₃, p₂, _, rfl⟩ |
        ⟨k₁, ℓ₂, ℓ₃, p₂, p₃, _, rfl⟩ | ⟨k₁, k₂, ℓ₂, p₂, _, rfl⟩)
    · rw [alg3_nijenhuis_iff hα]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg3_nijenhuis_iff hα]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg3_nijenhuis_iff hα]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg3_nijenhuis_iff hα]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring

/-! ### Theorem 2.4: Nijenhuis operators on `Alg4` -/

private theorem rawBracket_3 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 3 0 u v = ![u 2 * v 2, u 1 * v 2 - u 2 * v 1, 0] := rfl

private theorem alg4_nijenhuis_iff (P : NParams) :
    IsNijenhuisOp (NParams.toEnd 3 0 P) ↔
      P.k₃ = 0 ∧ P.ℓ₃ = 0 ∧
      P.k₂ * (P.p₃ - P.ℓ₂) = 0 ∧
      P.k₂ * P.ℓ₁ = 0 ∧
      P.p₃ = P.k₁ ∧
      P.k₂ * (P.k₁ + P.ℓ₂ - 2 * P.p₃) = 0 := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  refine ⟨fun h ↦ ?_, fun ⟨hk3, hℓ3, he1, he2, he3, _⟩ i j m ↦ ?_⟩
  · have hk3 : P.k₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 0 0 0
    have hℓ3 : P.ℓ₃ = 0 := by
      simpa [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec] using h 1 1 0
    have he1 : P.k₂ * (P.p₃ - P.ℓ₂) = 0 := by
      have h021 := h 0 2 1
      simp [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, g_eq_ofVec,
        toEnd_ofVec, hk3] at h021
      linarith
    have he2 : P.k₂ * P.ℓ₁ = 0 := by
      have h020 : P.ℓ₁ = 0 ∨ P.k₂ = 0 := by
        simpa [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 0 2 0
      exact mul_eq_zero.mpr h020.symm
    have he3 : P.p₃ = P.k₁ := by
      have h220 : P.p₃ * P.p₃ + (P.k₁ * P.k₁ + P.ℓ₁ * P.k₂) =
          P.k₁ * P.p₃ + P.ℓ₁ * P.p₂ + (P.k₁ * P.p₃ + -(P.ℓ₁ * P.p₂)) := by
        simpa [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec, g_eq_ofVec,
          toEnd_ofVec, hk3] using h 2 2 0
      have hsq : (P.p₃ - P.k₁) ^ 2 = 0 := by linear_combination h220 - he2
      linarith [sq_eq_zero_iff.mp hsq]
    refine ⟨hk3, hℓ3, he1, he2, he3, ?_⟩
    rw [he3]
    linear_combination -he1 + P.k₂ * he3
  · rw [he3] at he1
    suffices ∀ a b c : Fin 3,
        (Leibniz3D.ofVec 3 0).symm
          (⁅NParams.toEnd 3 0 P (Leibniz3D.basisVec a : Alg4),
              NParams.toEnd 3 0 P (Leibniz3D.basisVec b)⁆ +
            NParams.toEnd 3 0 P (NParams.toEnd 3 0 P
              ⁅(Leibniz3D.basisVec a : Alg4), Leibniz3D.basisVec b⁆)) c =
        (Leibniz3D.ofVec 3 0).symm
          (NParams.toEnd 3 0 P
              ⁅NParams.toEnd 3 0 P (Leibniz3D.basisVec a : Alg4), Leibniz3D.basisVec b⁆ +
            NParams.toEnd 3 0 P
              ⁅(Leibniz3D.basisVec a : Alg4),
                NParams.toEnd 3 0 P (Leibniz3D.basisVec b)⁆) c by exact this i j m
    intro a b c
    by_cases hk2 : P.k₂ = 0
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec,
          g_eq_ofVec, toEnd_ofVec, hk3, hℓ3, he3, hk2] <;> ring
    · have hℓ1 : P.ℓ₁ = 0 := (mul_eq_zero.mp he2).resolve_left hk2
      have hℓ2 : P.ℓ₂ = P.k₁ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hk2)).symm
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [Leibniz3D.bracket_def, rawBracket_3, e_eq_ofVec, f_eq_ofVec,
          g_eq_ofVec, toEnd_ofVec, hk3, hℓ3, he3, hℓ1, hℓ2] <;> ring

/-- Classification of Nijenhuis operators on the fourth three-dimensional real Leibniz algebra
`Alg4` (`[f, g] = f`, `[g, f] = -f`, `[g, g] = e`), Theorem 2.4. -/
theorem thm_3nb4 (N : Alg4 →ₗ[ℝ] Alg4) :
    IsNijenhuisOp N ↔
      (∃ k₁ ℓ₁ ℓ₂ p₁ p₂ : ℝ, N = NParams.toEnd 3 0 ⟨k₁, 0, 0, ℓ₁, ℓ₂, 0, p₁, p₂, k₁⟩) ∨
      (∃ k₁ k₂ p₁ p₂ : ℝ, k₂ ≠ 0 ∧
        N = NParams.toEnd 3 0 ⟨k₁, k₂, 0, 0, k₁, 0, p₁, p₂, k₁⟩) := by
  constructor
  · intro hN
    rw [← NParams.toEnd_ofEnd N, alg4_nijenhuis_iff] at hN
    set P := NParams.ofEnd N
    rcases hN with ⟨hk3, hℓ3, he1, he2, he3, _⟩
    have hP : N = NParams.toEnd 3 0 P := (NParams.toEnd_ofEnd N).symm
    by_cases hk2 : P.k₂ = 0
    · left
      refine ⟨P.k₁, P.ℓ₁, P.ℓ₂, P.p₁, P.p₂, ?_⟩
      rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hk2, he3]
    · have hℓ1 : P.ℓ₁ = 0 := (mul_eq_zero.mp he2).resolve_left hk2
      have hℓ2 : P.ℓ₂ = P.k₁ := by
        have hdiff := sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hk2)
        linarith
      right
      refine ⟨P.k₁, P.k₂, P.p₁, P.p₂, hk2, ?_⟩
      rw [hP]; congr 1; ext <;> simp [hk3, hℓ3, hℓ1, hℓ2, he3]
  · rintro (⟨k₁, ℓ₁, ℓ₂, p₁, p₂, rfl⟩ | ⟨k₁, k₂, p₁, p₂, _, rfl⟩)
    · rw [alg4_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring
    · rw [alg4_nijenhuis_iff]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring

end Papers.arxiv_2507_12692
