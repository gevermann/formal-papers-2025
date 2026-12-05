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
# Source Discrepancy Counterexamples and Sharp Repairs

This module records formal counterexamples on the genuine three-dimensional real Leibniz algebras
`Alg1`, `Alg2`, and `Alg9` refuting the three printed matrix typos in the theorem statements of
`arXiv:2507.12692v1` (`\label{thm:3nb1}` Case (3), `\label{thm:3nb2}` Case (2), and
`\label{thm:3nb9}` Case (9)), together with verification of the sharp repaired formulas derived
in the source proofs.

## Main declarations

- `Papers.arxiv_2507_12692.erratum_thm_3nb1_case3_counterexample`: refutes the printed `(3,3)`
  entry `p₂² / (2 * p₁) - k₁` in Theorem 2.1 (`\label{thm:3nb1}`, Case (3)) at
  `(k₁, p₁, p₂) = (1, 1, 0)`.
- `Papers.arxiv_2507_12692.erratum_thm_3nb1_case3_repaired`: verifies the repaired formula
  `p₂² / (2 * p₁) + k₁` from proof Case (IIA) on all `(k₁, p₁, p₂)` with `p₁ ≠ 0`.
- `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_not_sufficient` and
  `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_not_necessary`: refute both directions of the
  printed row 3 `(ℓ₂ - k₁, 0, ℓ₂)` in Theorem 2.2 (`\label{thm:3nb2}`, Case (2)).
- `Papers.arxiv_2507_12692.erratum_thm_3nb2_case2_repaired`: verifies the repaired row 3
  `(k₁ - ℓ₂, p₂, ℓ₂)` from proof Case (IA2) on all `(k₁, ℓ₂, p₂)` with `ℓ₂ ≠ k₁`.
- `Papers.arxiv_2507_12692.erratum_thm_3nb9_case9_counterexample`: refutes the printed `(3,3)`
  entry `k₁ + ℓ₂` in Theorem 2.9 (`\label{thm:3nb9}`, Case (9)) at
  `(k₁, k₂, ℓ₂, p₁) = (0, 1, 1, 1)`.
- `Papers.arxiv_2507_12692.erratum_thm_3nb9_case9_repaired`: verifies the repaired `(3,3)`
  entry `k₂ + ℓ₂` from proof Case (IIB2) on all `(k₁, k₂, ℓ₂, p₁)` with `k₂ ≠ 0` and `k₁ ≠ ℓ₂`.

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb1}` (lines 277–283)
  vs. proof Case (IIA) (lines 354, 371).
- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb2}` (lines 415–421)
  vs. proof Case (IA2) (lines 495–510).
- `NijOperatorsOn3-DLeibAlgs.tex`, `\label{thm:3nb9}`
  (lines 1404–1410) vs. proof Case (IIB2) (lines 1651, 1661).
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

private theorem rawBracket_0 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 0 0 u v = ![u 1 * v 1 - 2 * u 2 * v 0, u 1 * v 2 - u 2 * v 1, 0] := rfl

private theorem rawBracket_1 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 1 0 u v = ![u 2 * v 0 + u 2 * v 2, u 2 * v 0, 0] := rfl

private theorem rawBracket_8 (u v : Fin 3 → ℝ) :
    Leibniz3D.rawBracket 8 0 u v = ![u 2 * v 1, u 2 * v 0, 0] := rfl

/-! ### Erratum 1: Theorem 2.1, Case (3) -/

/-- The printed Case (3) matrix in Theorem 2.1 (`\label{thm:3nb1}`, lines 277–283) has `(3,3)`
entry `p₂² / (2 * p₁) - k₁` instead of `p₂² / (2 * p₁) + k₁`. For `k₁ = 1, p₁ = 1, p₂ = 0`, the
printed operator fails the Nijenhuis identity on `(g, g)`. -/
theorem erratum_thm_3nb1_case3_counterexample :
    ∃ k₁ p₁ p₂ : ℝ, p₁ ≠ 0 ∧
      ¬ IsNijenhuisOp (NParams.toEnd 0 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, p₂ ^ 2 / (2 * p₁) - k₁⟩) := by
  refine ⟨1, 1, 0, one_ne_zero, fun h ↦ ?_⟩
  rw [isNijenhuisOp_iff] at h
  have hgg := congrArg (fun x : Alg1 ↦ (Leibniz3D.ofVec 0 0).symm x 0)
    (h Leibniz3D.g Leibniz3D.g)
  simp [g_eq_ofVec, Leibniz3D.bracket_def, rawBracket_0, toEnd_ofVec] at hgg
  norm_num at hgg

/-- Sharp repair of Theorem 2.1, Case (3), matching proof Case (IIA)
(lines 354, 371): replacing `- k₁` by `+ k₁` in the `(3,3)` entry yields a Nijenhuis operator
on `Alg1` for every `k₁, p₁, p₂ ∈ ℝ` with `p₁ ≠ 0`. -/
theorem erratum_thm_3nb1_case3_repaired (k₁ p₁ p₂ : ℝ) (hp₁ : p₁ ≠ 0) :
    IsNijenhuisOp (NParams.toEnd 0 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, p₂ ^ 2 / (2 * p₁) + k₁⟩) := by
  have hp3 : 2 * p₁ * (p₂ ^ 2 / (2 * p₁) + k₁) = p₂ ^ 2 + 2 * p₁ * k₁ := by field_simp [hp₁]
  generalize p₂ ^ 2 / (2 * p₁) + k₁ = p₃ at hp3 ⊢
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  intro i j m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [e_eq_ofVec, f_eq_ofVec, g_eq_ofVec, Leibniz3D.bracket_def,
      rawBracket_0, toEnd_ofVec] <;>
    ring_nf at hp3 ⊢; linarith

/-! ### Erratum 2: Theorem 2.2, Case (2) -/

/-- The printed Case (2) matrix in Theorem 2.2 (`\label{thm:3nb2}`, lines 415–421) writes
`(ℓ₂ - k₁, 0, ℓ₂)` in row 3 instead of `(k₁ - ℓ₂, p₂, ℓ₂)`. Even when `p₂ = 0`, the sign in the
`(3,1)` entry fails the Nijenhuis identity on `(g, g)` whenever `ℓ₂ ≠ k₁`. -/
theorem erratum_thm_3nb2_case2_not_sufficient :
    ∃ k₁ ℓ₂ : ℝ, ℓ₂ ≠ k₁ ∧
      ¬ IsNijenhuisOp (NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, ℓ₂, 0, ℓ₂ - k₁, 0, ℓ₂⟩) := by
  refine ⟨0, 1, one_ne_zero, fun h ↦ ?_⟩
  rw [isNijenhuisOp_iff] at h
  have hgg := congrArg (fun x : Alg2 ↦ (Leibniz3D.ofVec 1 0).symm x 0)
    (h Leibniz3D.g Leibniz3D.g)
  simp [g_eq_ofVec, Leibniz3D.bracket_def, rawBracket_1, toEnd_ofVec] at hgg

/-- Moreover, setting `p₂ = 0` in Theorem 2.2, Case (2) omits valid Nijenhuis
operators with `p₂ ≠ 0`: `N = NParams.toEnd 1 0 ⟨0, 0, 0, 0, 1, 0, -1, 1, 1⟩` is a Nijenhuis
operator on `Alg2` that does not belong to any of the four printed matrix families of
Theorem 2.2. -/
theorem erratum_thm_3nb2_case2_not_necessary :
    let N : Alg2 →ₗ[ℝ] Alg2 := NParams.toEnd 1 0 ⟨0, 0, 0, 0, 1, 0, -1, 1, 1⟩
    IsNijenhuisOp N ∧
      ¬ ((∃ k₁ p₁ p₂ : ℝ, N = NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, k₁, 0, p₁, p₂, k₁⟩) ∨
        (∃ k₁ ℓ₂ : ℝ, ℓ₂ ≠ k₁ ∧ N = NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, ℓ₂, 0, ℓ₂ - k₁, 0, ℓ₂⟩) ∨
        (∃ k₂ ℓ₂ p₁ p₂ : ℝ, k₂ ≠ 0 ∧
          N = NParams.toEnd 1 0 ⟨2 * k₂ + ℓ₂, k₂, 0, -k₂, ℓ₂, 0, p₁, p₂, k₂ + ℓ₂⟩) ∨
        (∃ k₁ k₂ ℓ₂ p₂ : ℝ, k₂ ≠ 0 ∧
          N = NParams.toEnd 1 0 ⟨k₁, k₂, 0, 0, ℓ₂, 0, k₁ - ℓ₂, p₂, ℓ₂⟩)) := by
  intro N
  refine ⟨?_, ?_⟩
  · rw [NParams.isNijenhuisOp_toEnd_iff_coord]
    intro i j m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [e_eq_ofVec, f_eq_ofVec, g_eq_ofVec, Leibniz3D.bracket_def, rawBracket_1, toEnd_ofVec]
  · rintro (⟨k₁, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨k₂, _, _, _, hk₂, h⟩ | ⟨_, k₂, _, _, hk₂, h⟩)
    · have hp := congrArg NParams.ofEnd h
      simp only [N, NParams.ofEnd_toEnd] at hp
      have hk₁ : (0 : ℝ) = k₁ := congrArg NParams.k₁ hp
      have hℓ₂ : (1 : ℝ) = k₁ := congrArg NParams.ℓ₂ hp
      linarith
    · have hp := congrArg NParams.ofEnd h
      simp only [N, NParams.ofEnd_toEnd] at hp
      have hp₂ : (1 : ℝ) = 0 := congrArg NParams.p₂ hp
      norm_num at hp₂
    · have hp := congrArg NParams.ofEnd h
      simp only [N, NParams.ofEnd_toEnd] at hp
      have hk₂' : (0 : ℝ) = k₂ := congrArg NParams.k₂ hp
      exact hk₂ hk₂'.symm
    · have hp := congrArg NParams.ofEnd h
      simp only [N, NParams.ofEnd_toEnd] at hp
      have hk₂' : (0 : ℝ) = k₂ := congrArg NParams.k₂ hp
      exact hk₂ hk₂'.symm

/-- Sharp repair of Theorem 2.2, Case (2), matching proof Case (IA2)
(lines 495–510): row 3 is `(k₁ - ℓ₂, p₂, ℓ₂)` with `p₂ ∈ ℝ` arbitrary and `ℓ₂ ≠ k₁`. -/
theorem erratum_thm_3nb2_case2_repaired (k₁ ℓ₂ p₂ : ℝ) :
    IsNijenhuisOp (NParams.toEnd 1 0 ⟨k₁, 0, 0, 0, ℓ₂, 0, k₁ - ℓ₂, p₂, ℓ₂⟩) := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  intro i j m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [e_eq_ofVec, f_eq_ofVec, g_eq_ofVec, Leibniz3D.bracket_def,
      rawBracket_1, toEnd_ofVec] <;>
    ring

/-! ### Erratum 3: Theorem 2.9, Case (9) -/

/-- The printed Case (9) matrix in Theorem 2.9 (`\label{thm:3nb9}`, lines 1404–1410) has `(3,3)`
entry `k₁ + ℓ₂` instead of `k₂ + ℓ₂`. For `k₁ = 0, k₂ = 1, ℓ₂ = 1, p₁ = 1`, the printed operator
fails the Nijenhuis identity on `(g, e)`. -/
theorem erratum_thm_3nb9_case9_counterexample :
    ∃ k₁ k₂ ℓ₂ p₁ : ℝ, k₂ ≠ 0 ∧ k₁ ≠ ℓ₂ ∧
      ¬ IsNijenhuisOp (NParams.toEnd 8 0 ⟨k₁, k₂, 0, ℓ₂ - k₁ + k₂, ℓ₂, 0, p₁, p₁, k₁ + ℓ₂⟩) := by
  refine ⟨0, 1, 1, 1, one_ne_zero, zero_ne_one, fun h ↦ ?_⟩
  rw [isNijenhuisOp_iff] at h
  have hge := congrArg (fun x : Alg9 ↦ (Leibniz3D.ofVec 8 0).symm x 0)
    (h Leibniz3D.g Leibniz3D.e)
  simp [e_eq_ofVec, g_eq_ofVec, Leibniz3D.bracket_def, rawBracket_8, toEnd_ofVec] at hge

/-- Sharp repair of Theorem 2.9, Case (9), matching proof Case (IIB2)
(lines 1651, 1661): replacing `k₁ + ℓ₂` by `k₂ + ℓ₂` in the `(3,3)` entry yields a Nijenhuis
operator on `Alg9` for all `k₁, k₂, ℓ₂, p₁ ∈ ℝ`. -/
theorem erratum_thm_3nb9_case9_repaired (k₁ k₂ ℓ₂ p₁ : ℝ) :
    IsNijenhuisOp (NParams.toEnd 8 0 ⟨k₁, k₂, 0, ℓ₂ - k₁ + k₂, ℓ₂, 0, p₁, p₁, k₂ + ℓ₂⟩) := by
  rw [NParams.isNijenhuisOp_toEnd_iff_coord]
  intro i j m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [e_eq_ofVec, f_eq_ofVec, g_eq_ofVec, Leibniz3D.bracket_def,
      rawBracket_8, toEnd_ofVec] <;>
    ring

end Papers.arxiv_2507_12692
