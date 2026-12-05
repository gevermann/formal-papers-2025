module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.SixPointCovariantBase
public import Mathlib.Algebra.Algebra.Rat

import Mathlib.Data.Fintype.Perm

/-!
# Multi-Index Six-Point Covariant Amplitude (Section 4.2)

Formalization of the multi-index six-point covariant tree-level amplitude and its general
$GL_d(R)$-covariance in Section 4.2 (`counting.tex:1244-1278`) for Mohammad Alminawi, *Covariance
of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`), building on
`Papers.arxiv_2510_24866.SixPointCovariantBase`. (The $d = 1$ scalar specialization
`sixPointCovariantAmplitude_scalar_eq` is proved in
`Papers.arxiv_2510_24866.CovariantRulesAndExamples`.)

## Main declarations

- **Re-exports**: all public declarations from
  `Papers.arxiv_2510_24866.SixPointCovariantBase` (including `glTransformTensor`,
  `glTransformProp`, and `term1_gl_covariant` through `term4_gl_covariant`).
- **Six-point multi-index covariant amplitude (`counting.tex:1244-1278`)**:
  `sixPointCovariantAmplitude`, `sixPointCovariantAmplitude_def`,
  `sixPointCovariantAmplitude_gl_covariant`.
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 2. Multi-Index Six-Point Covariant Formula (`counting.tex:1244-1278`) -/

section SixPointCovariant

section GLTransforms

variable {R : Type*} [CommRing R]

private lemma sum_swap_6_4 {α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype α₅] [Fintype α₆]
    [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄]
    (F : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → β₁ → β₂ → β₃ → β₄ → R) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
        F a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆,
        F a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ := by
  trans ∑ a : α₁ × α₂ × α₃ × α₄ × α₅ × α₆, ∑ b : β₁ × β₂ × β₃ × β₄,
      F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private lemma sum_gl_prod4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f₁ : α → R) (f₂ : β → R) (f₃ : γ → R) (f₄ : δ → R) (k₁ k₂ k₃ : R) :
    (∑ a, f₁ a) * k₁ * (∑ b, f₂ b) * k₂ * (∑ c, f₃ c) * k₃ * (∑ d, f₄ d) =
      ∑ a, ∑ b, ∑ c, ∑ d, f₁ a * k₁ * f₂ b * k₂ * f₃ c * k₃ * f₄ d := by
  have h2 : (∑ a, f₁ a) * k₁ * (∑ b, f₂ b) = ∑ a, ∑ b, f₁ a * k₁ * f₂ b := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have h3 : (∑ a, f₁ a) * k₁ * (∑ b, f₂ b) * k₂ * (∑ c, f₃ c) =
      ∑ a, ∑ b, ∑ c, f₁ a * k₁ * f₂ b * k₂ * f₃ c := by
    rw [h2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  rw [h3, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

private lemma mul_sum6 {α : Type*} [Fintype α] (r : R) (f : α → α → α → α → α → α → R) :
    r * (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, f a₁ a₂ a₃ a₄ a₅ a₆) =
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, r * f a₁ a₂ a₃ a₄ a₅ a₆ := by simp_rw [Finset.mul_sum]

private lemma sum_triple_seq {α : Type*} [Fintype α] (f g h : α → α → R) :
    (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, f b₁ b₂ * g b₃ b₄ * h b₅ b₆) =
      (∑ b₁, ∑ b₂, f b₁ b₂) * (∑ b₃, ∑ b₄, g b₃ b₄) * (∑ b₅, ∑ b₆, h b₅ b₆) := by
  have hp : (∑ b₁, ∑ b₂, f b₁ b₂) * (∑ b₃, ∑ b₄, g b₃ b₄) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, f b₁ b₂ * g b₃ b₄ := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  symm; rw [hp]; simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_triple_star {α : Type*} [Fintype α] (f g h : α → α → R) :
    (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, f b₁ b₂ * g b₃ b₅ * h b₄ b₆) =
      (∑ b₁, ∑ b₂, f b₁ b₂) * (∑ b₃, ∑ b₅, g b₃ b₅) * (∑ b₄, ∑ b₆, h b₄ b₆) := by
  trans ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₅, ∑ b₄, ∑ b₆, f b₁ b₂ * g b₃ b₅ * h b₄ b₆
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact sum_triple_seq f g h

private lemma sum6_lin_comb {ι : Type*} [Fintype ι] (P : ι → R)
    (w₁ w₂ w₃ w₄ w₅ w₆ : R) (f₁ f₂ f₃ f₄ f₅ f₆ : ι → R) :
    w₁ * (∑ c, P c * f₁ c) + w₂ * (∑ c, P c * f₂ c) + w₃ * (∑ c, P c * f₃ c) +
      w₄ * (∑ c, P c * f₄ c) + w₅ * (∑ c, P c * f₅ c) + w₆ * (∑ c, P c * f₆ c) =
      ∑ c, P c * (w₁ * f₁ c + w₂ * f₂ c + w₃ * f₃ c + w₄ * f₄ c + w₅ * f₅ c + w₆ * f₆ c) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_equiv_term5 {d : ℕ}
    (F : (Fin 6 → Fin d) → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d,
        ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d, F c b₁ b₂ b₃ b₄ b₅ b₆) =
      ∑ u₁ : Fin 3 → Fin d, ∑ u₂ : Fin 3 → Fin d, ∑ u₃ : Fin 3 → Fin d, ∑ u₄ : Fin 3 → Fin d,
        F ![u₁ 0, u₁ 1, u₃ 1, u₃ 2, u₄ 1, u₄ 2] (u₁ 2) (u₂ 0) (u₂ 1) (u₂ 2) (u₃ 0) (u₄ 0) := by
  let e : (Fin 3 → Fin d) × (Fin 3 → Fin d) × (Fin 3 → Fin d) × (Fin 3 → Fin d) ≃
      (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d :=
    { toFun := fun p ↦ (![p.1 0, p.1 1, p.2.2.1 1, p.2.2.1 2, p.2.2.2 1, p.2.2.2 2],
        p.1 2, p.2.1 0, p.2.1 1, p.2.1 2, p.2.2.1 0, p.2.2.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.2.1], ![q.2.2.1, q.2.2.2.1, q.2.2.2.2.1],
        ![q.2.2.2.2.2.1, q.1 2, q.1 3], ![q.2.2.2.2.2.2, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
        (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
          (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl)))
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d,
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

private lemma sum_equiv_term6 {d : ℕ}
    (F : (Fin 6 → Fin d) → Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d,
        ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d, F c b₁ b₂ b₃ b₄ b₅ b₆) =
      ∑ u₁ : Fin 3 → Fin d, ∑ u₂ : Fin 3 → Fin d, ∑ u₃ : Fin 3 → Fin d, ∑ u₄ : Fin 3 → Fin d,
        F ![u₁ 0, u₁ 1, u₂ 2, u₃ 2, u₄ 1, u₄ 2] (u₁ 2) (u₂ 0) (u₂ 1) (u₃ 0) (u₃ 1) (u₄ 0) := by
  let e : (Fin 3 → Fin d) × (Fin 3 → Fin d) × (Fin 3 → Fin d) × (Fin 3 → Fin d) ≃
      (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d :=
    { toFun := fun p ↦ (![p.1 0, p.1 1, p.2.1 2, p.2.2.1 2, p.2.2.2 1, p.2.2.2 2],
        p.1 2, p.2.1 0, p.2.1 1, p.2.2.1 0, p.2.2.1 1, p.2.2.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.2.1], ![q.2.2.1, q.2.2.2.1, q.1 2],
        ![q.2.2.2.2.1, q.2.2.2.2.2.1, q.1 3], ![q.2.2.2.2.2.2, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
        (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
          (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl)))
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d × Fin d × Fin d,
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

private lemma term5_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R3 : (Fin 3 → Fin d) → R) (Δ₁ Δ₂ Δ₃ : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d,
      glTransformTensor J R3 ![v 0, v 1, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂) *
      glTransformTensor J R3 ![b₂, b₃, b₄] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₃ c₁ * (J⁻¹) b₅ c₂ * Δ₂ c₁ c₂) *
      glTransformTensor J R3 ![b₅, v 2, v 3] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₄ c₁ * (J⁻¹) b₆ c₂ * Δ₃ c₁ c₂) *
      glTransformTensor J R3 ![b₆, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d,
          R3 ![c 0, c 1, b₁] * Δ₁ b₁ b₂ * R3 ![b₂, b₃, b₄] * Δ₂ b₃ b₅ *
            R3 ![b₅, c 2, c 3] * Δ₃ b₄ b₆ * R3 ![b₆, c 4, c 5] := by
  let P₁ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂
  let P₂ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₂ c₁ c₂
  let P₃ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₃ c₁ c₂
  change (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆,
    glTransformTensor J R3 ![v 0, v 1, b₁] * P₁ b₁ b₂ * glTransformTensor J R3 ![b₂, b₃, b₄] *
      P₂ b₃ b₅ * glTransformTensor J R3 ![b₅, v 2, v 3] * P₃ b₄ b₆ *
      glTransformTensor J R3 ![b₆, v 4, v 5]) = _
  simp_rw [glTransform3_flat, sum_gl_prod4]
  rw [sum_swap_6_4]; symm; simp_rw [mul_sum6]; rw [sum_equiv_term5]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦
    Finset.sum_congr rfl fun u₃ _ ↦ Finset.sum_congr rfl fun u₄ _ ↦ Eq.symm ?_
  trans (J (u₁ 0) (v 0) * J (u₁ 1) (v 1) * J (u₃ 1) (v 2) * J (u₃ 2) (v 3) *
      J (u₄ 1) (v 4) * J (u₄ 2) (v 5)) * (R3 u₁ * R3 u₂ * R3 u₃ * R3 u₄) *
      ((∑ b₁, ∑ b₂, J (u₁ 2) b₁ * P₁ b₁ b₂ * J (u₂ 0) b₂) *
        (∑ b₃, ∑ b₅, J (u₂ 1) b₃ * P₂ b₃ b₅ * J (u₃ 0) b₅) *
        (∑ b₄, ∑ b₆, J (u₂ 2) b₄ * P₃ b₄ b₆ * J (u₄ 0) b₆))
  · rw [← sum_triple_star, mul_sum6]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₁, contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₂,
      contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₃, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec3_eq u₁, vec3_eq u₂, vec3_eq u₃, vec3_eq u₄]; ring

private lemma term6_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R3 : (Fin 3 → Fin d) → R) (Δ₁ Δ₂ Δ₃ : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d,
      glTransformTensor J R3 ![v 0, v 1, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂) *
      glTransformTensor J R3 ![b₂, b₃, v 2] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₃ c₁ * (J⁻¹) b₄ c₂ * Δ₂ c₁ c₂) *
      glTransformTensor J R3 ![b₄, b₅, v 3] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₅ c₁ * (J⁻¹) b₆ c₂ * Δ₃ c₁ c₂) *
      glTransformTensor J R3 ![b₆, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d, ∑ b₅ : Fin d, ∑ b₆ : Fin d,
          R3 ![c 0, c 1, b₁] * Δ₁ b₁ b₂ * R3 ![b₂, b₃, c 2] * Δ₂ b₃ b₄ *
            R3 ![b₄, b₅, c 3] * Δ₃ b₅ b₆ * R3 ![b₆, c 4, c 5] := by
  let P₁ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂
  let P₂ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₂ c₁ c₂
  let P₃ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₃ c₁ c₂
  change (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆,
    glTransformTensor J R3 ![v 0, v 1, b₁] * P₁ b₁ b₂ * glTransformTensor J R3 ![b₂, b₃, v 2] *
      P₂ b₃ b₄ * glTransformTensor J R3 ![b₄, b₅, v 3] * P₃ b₅ b₆ *
      glTransformTensor J R3 ![b₆, v 4, v 5]) = _
  simp_rw [glTransform3_flat, sum_gl_prod4]
  rw [sum_swap_6_4]; symm; simp_rw [mul_sum6]; rw [sum_equiv_term6]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦
    Finset.sum_congr rfl fun u₃ _ ↦ Finset.sum_congr rfl fun u₄ _ ↦ Eq.symm ?_
  trans (J (u₁ 0) (v 0) * J (u₁ 1) (v 1) * J (u₂ 2) (v 2) * J (u₃ 2) (v 3) *
      J (u₄ 1) (v 4) * J (u₄ 2) (v 5)) * (R3 u₁ * R3 u₂ * R3 u₃ * R3 u₄) *
      ((∑ b₁, ∑ b₂, J (u₁ 2) b₁ * P₁ b₁ b₂ * J (u₂ 0) b₂) *
        (∑ b₃, ∑ b₄, J (u₂ 1) b₃ * P₂ b₃ b₄ * J (u₃ 0) b₄) *
        (∑ b₅, ∑ b₆, J (u₃ 1) b₅ * P₃ b₅ b₆ * J (u₄ 0) b₆))
  · rw [← sum_triple_seq, mul_sum6]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₁, contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₂,
      contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₃, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec3_eq u₁, vec3_eq u₂, vec3_eq u₃, vec3_eq u₄]; ring

end GLTransforms

section SixPointAmplitude

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Multi-index six-point covariant tree-level amplitude (`counting.tex:1244-1278`) over an
arbitrary internal field dimension `d : ℕ`:
- contact term $R_6(a_0, \dots, a_5)$, plus
- $\frac{1}{6!} \sum_{\sigma \in S_6}$ over all 6 channel topologies with exact weights
  `(15, 10, 45, 60, 15, 90)` and exact propagator channels. -/
noncomputable def sixPointCovariantAmplitude {d : ℕ}
    (R3 : (Fin 3 → Fin d) → R) (R4 : (Fin 4 → Fin d) → R)
    (R5 : (Fin 5 → Fin d) → R) (R6 : (Fin 6 → Fin d) → R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) (a : Fin 6 → Fin d) : R :=
  R6 a + algebraMap ℚ R (720⁻¹) * ∑ σ : Equiv.Perm (Fin 6), (
    15 * (∑ b₁, ∑ b₂, R5 ![a (σ 0), a (σ 1), a (σ 2), a (σ 3), b₁] *
      Δ (({4, 5} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, a (σ 4), a (σ 5)]) +
    10 * (∑ b₁, ∑ b₂, R4 ![a (σ 0), a (σ 1), a (σ 2), b₁] *
      Δ (({0, 1, 2} : Finset (Fin 6)).image σ) b₁ b₂ * R4 ![b₂, a (σ 3), a (σ 4), a (σ 5)]) +
    45 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R3 ![a (σ 0), a (σ 1), b₁] *
      Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R4 ![a (σ 2), a (σ 3), b₂, b₃] *
      Δ (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, a (σ 4), a (σ 5)]) +
    60 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R4 ![a (σ 0), a (σ 1), a (σ 2), b₁] *
      Δ (({0, 1, 2, 3} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, a (σ 3)] *
      Δ (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, a (σ 4), a (σ 5)]) +
    15 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3 ![a (σ 0), a (σ 1), b₁] *
      Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, b₄] *
      Δ (({2, 3} : Finset (Fin 6)).image σ) b₃ b₅ * R3 ![b₅, a (σ 2), a (σ 3)] *
      Δ (({4, 5} : Finset (Fin 6)).image σ) b₄ b₆ * R3 ![b₆, a (σ 4), a (σ 5)]) +
    90 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3 ![a (σ 0), a (σ 1), b₁] *
      Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, a (σ 2)] *
      Δ (({0, 1, 2} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, b₅, a (σ 3)] *
      Δ (({4, 5} : Finset (Fin 6)).image σ) b₅ b₆ * R3 ![b₆, a (σ 4), a (σ 5)]))

/-- Definitional unfolding of `sixPointCovariantAmplitude`. -/
theorem sixPointCovariantAmplitude_def {d : ℕ}
    (R3 : (Fin 3 → Fin d) → R) (R4 : (Fin 4 → Fin d) → R)
    (R5 : (Fin 5 → Fin d) → R) (R6 : (Fin 6 → Fin d) → R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) (a : Fin 6 → Fin d) :
    sixPointCovariantAmplitude R3 R4 R5 R6 Δ a =
      R6 a + algebraMap ℚ R (720⁻¹) * ∑ σ : Equiv.Perm (Fin 6), (
        15 * (∑ b₁, ∑ b₂, R5 ![a (σ 0), a (σ 1), a (σ 2), a (σ 3), b₁] *
          Δ (({4, 5} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, a (σ 4), a (σ 5)]) +
        10 * (∑ b₁, ∑ b₂, R4 ![a (σ 0), a (σ 1), a (σ 2), b₁] *
          Δ (({0, 1, 2} : Finset (Fin 6)).image σ) b₁ b₂ * R4 ![b₂, a (σ 3), a (σ 4), a (σ 5)]) +
        45 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R3 ![a (σ 0), a (σ 1), b₁] *
          Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R4 ![a (σ 2), a (σ 3), b₂, b₃] *
          Δ (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, a (σ 4), a (σ 5)]) +
        60 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R4 ![a (σ 0), a (σ 1), a (σ 2), b₁] *
          Δ (({0, 1, 2, 3} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, a (σ 3)] *
          Δ (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, a (σ 4), a (σ 5)]) +
        15 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3 ![a (σ 0), a (σ 1), b₁] *
          Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, b₄] *
          Δ (({2, 3} : Finset (Fin 6)).image σ) b₃ b₅ * R3 ![b₅, a (σ 2), a (σ 3)] *
          Δ (({4, 5} : Finset (Fin 6)).image σ) b₄ b₆ * R3 ![b₆, a (σ 4), a (σ 5)]) +
        90 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3 ![a (σ 0), a (σ 1), b₁] *
          Δ (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3 ![b₂, b₃, a (σ 2)] *
          Δ (({0, 1, 2} : Finset (Fin 6)).image σ) b₃ b₄ * R3 ![b₄, b₅, a (σ 3)] *
          Δ (({4, 5} : Finset (Fin 6)).image σ) b₅ b₆ * R3 ![b₆, a (σ 4), a (σ 5)])) := by rfl

/-- **General $GL_d$-covariance theorem (`counting.tex:1244-1278`)**:
under covariant tensor transformation of `R3, R4, R5, R6` and contravariant transformation of
every channel propagator `Δ`, `sixPointCovariantAmplitude` transforms as a $(0, 6)$-tensor under
arbitrary `J : Matrix.GeneralLinearGroup (Fin d) R`. -/
theorem sixPointCovariantAmplitude_gl_covariant {d : ℕ}
    (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R3 : (Fin 3 → Fin d) → R) (R4 : (Fin 4 → Fin d) → R)
    (R5 : (Fin 5 → Fin d) → R) (R6 : (Fin 6 → Fin d) → R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) (a : Fin 6 → Fin d) :
    sixPointCovariantAmplitude
        (glTransformTensor J R3) (glTransformTensor J R4)
        (glTransformTensor J R5) (glTransformTensor J R6)
        (glTransformProp J Δ) a =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (a j)) *
        sixPointCovariantAmplitude R3 R4 R5 R6 Δ c := by
  let permE (σ : Equiv.Perm (Fin 6)) : (Fin 6 → Fin d) ≃ (Fin 6 → Fin d) :=
    { toFun := fun c ↦ c ∘ σ, invFun := fun c ↦ c ∘ σ.symm,
      left_inv := fun c ↦ by ext j; simp, right_inv := fun c ↦ by ext j; simp }
  let termBody (R3' : (Fin 3 → Fin d) → R) (R4' : (Fin 4 → Fin d) → R)
      (R5' : (Fin 5 → Fin d) → R) (Δ' : Finset (Fin 6) → Fin d → Fin d → R)
      (x : Fin 6 → Fin d) (σ : Equiv.Perm (Fin 6)) : R :=
    15 * (∑ b₁, ∑ b₂, R5' ![x (σ 0), x (σ 1), x (σ 2), x (σ 3), b₁] *
      Δ' (({4, 5} : Finset (Fin 6)).image σ) b₁ b₂ * R3' ![b₂, x (σ 4), x (σ 5)]) +
    10 * (∑ b₁, ∑ b₂, R4' ![x (σ 0), x (σ 1), x (σ 2), b₁] *
      Δ' (({0, 1, 2} : Finset (Fin 6)).image σ) b₁ b₂ * R4' ![b₂, x (σ 3), x (σ 4), x (σ 5)]) +
    45 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R3' ![x (σ 0), x (σ 1), b₁] *
      Δ' (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R4' ![x (σ 2), x (σ 3), b₂, b₃] *
      Δ' (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3' ![b₄, x (σ 4), x (σ 5)]) +
    60 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, R4' ![x (σ 0), x (σ 1), x (σ 2), b₁] *
      Δ' (({0, 1, 2, 3} : Finset (Fin 6)).image σ) b₁ b₂ * R3' ![b₂, b₃, x (σ 3)] *
      Δ' (({4, 5} : Finset (Fin 6)).image σ) b₃ b₄ * R3' ![b₄, x (σ 4), x (σ 5)]) +
    15 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3' ![x (σ 0), x (σ 1), b₁] *
      Δ' (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3' ![b₂, b₃, b₄] *
      Δ' (({2, 3} : Finset (Fin 6)).image σ) b₃ b₅ * R3' ![b₅, x (σ 2), x (σ 3)] *
      Δ' (({4, 5} : Finset (Fin 6)).image σ) b₄ b₆ * R3' ![b₆, x (σ 4), x (σ 5)]) +
    90 * (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, R3' ![x (σ 0), x (σ 1), b₁] *
      Δ' (({0, 1} : Finset (Fin 6)).image σ) b₁ b₂ * R3' ![b₂, b₃, x (σ 2)] *
      Δ' (({0, 1, 2} : Finset (Fin 6)).image σ) b₃ b₄ * R3' ![b₄, b₅, x (σ 3)] *
      Δ' (({4, 5} : Finset (Fin 6)).image σ) b₅ b₆ * R3' ![b₆, x (σ 4), x (σ 5)])
  have hperm : ∀ σ : Equiv.Perm (Fin 6),
      termBody (glTransformTensor J R3) (glTransformTensor J R4)
        (glTransformTensor J R5) (glTransformProp J Δ) a σ =
        ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (a j)) *
          termBody R3 R4 R5 Δ c σ := fun σ ↦ by
    dsimp only [termBody]; simp only [glTransformProp_apply]
    have h1 := term1_gl_covariant J R5 R3 (Δ (({4, 5} : Finset (Fin 6)).image σ)) (a ∘ σ)
    have h2 := term2_gl_covariant J R4 (Δ (({0, 1, 2} : Finset (Fin 6)).image σ)) (a ∘ σ)
    have h3 := term3_gl_covariant J R3 R4 (Δ (({0, 1} : Finset (Fin 6)).image σ))
      (Δ (({4, 5} : Finset (Fin 6)).image σ)) (a ∘ σ)
    have h4 := term4_gl_covariant J R4 R3 (Δ (({0, 1, 2, 3} : Finset (Fin 6)).image σ))
      (Δ (({4, 5} : Finset (Fin 6)).image σ)) (a ∘ σ)
    have h5 := term5_gl_covariant J R3 (Δ (({0, 1} : Finset (Fin 6)).image σ))
      (Δ (({2, 3} : Finset (Fin 6)).image σ)) (Δ (({4, 5} : Finset (Fin 6)).image σ)) (a ∘ σ)
    have h6 := term6_gl_covariant J R3 (Δ (({0, 1} : Finset (Fin 6)).image σ))
      (Δ (({0, 1, 2} : Finset (Fin 6)).image σ)) (Δ (({4, 5} : Finset (Fin 6)).image σ)) (a ∘ σ)
    dsimp only [Function.comp_apply] at h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, sum6_lin_comb, ← (permE σ).sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [permE, Equiv.coe_fn_mk, Function.comp_apply]
    rw [Equiv.prod_comp σ (fun j ↦ J (c j) (a j))]
  rw [sixPointCovariantAmplitude_def, glTransformTensor_apply]
  change (∑ c, (∏ j, J (c j) (a j)) * R6 c) + algebraMap ℚ R (720⁻¹) *
    ∑ σ, termBody (glTransformTensor J R3) (glTransformTensor J R4)
      (glTransformTensor J R5) (glTransformProp J Δ) a σ = _
  simp_rw [hperm]; rw [Finset.sum_comm, Finset.mul_sum]
  trans (∑ c, (∏ j, J (c j) (a j)) * R6 c) +
      ∑ c, (∏ j, J (c j) (a j)) * (algebraMap ℚ R (720⁻¹) * ∑ σ, termBody R3 R4 R5 Δ c σ)
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_left_comm]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sixPointCovariantAmplitude_def]; exact (mul_add _ _ _).symm

end SixPointAmplitude

end SixPointCovariant

end Papers.arxiv_2510_24866
