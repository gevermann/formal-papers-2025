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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Fintype.Perm

/-!
# Six-Point GL_d Tensor Contraction Helpers (Section 4.2)

Provides the covariant $(0, m)$-tensor and contravariant $(2, 0)$-propagator transformations
(`glTransformTensor`, `glTransformProp`), matrix-inverse contraction identities, and the
term-by-term $GL_d(R)$-covariance theorems (`term1_gl_covariant` through `term4_gl_covariant`)
supporting the multi-index six-point covariant amplitude in Section 4.2 (`counting.tex:1244-1278`)
for Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*,
`arXiv:2510.24866v3` (`CC BY 4.0`, `counting.tex`).

## Main declarations

- **Field-redefinition tensor and propagator actions**:
  `glTransformTensor`, `glTransformTensor_def`, `glTransformTensor_apply`,
  `glTransformProp`, `glTransformProp_def`, `glTransformProp_apply`.
- **Contraction and flattening helpers**:
  `sum_gl_mul_inv`, `contract_prop_mat`, `glTransform3_flat`, `prod_univ6_gl`, `vec3_eq`,
  `vec6_0`, `vec6_1`, `vec6_2`, `vec6_3`, `vec6_4`, `vec6_5`.
- **Channel covariance theorems**:
  `term1_gl_covariant`, `term2_gl_covariant`, `term3_gl_covariant`, `term4_gl_covariant`.
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. Six-Point $GL_d$ Tensor Actions and Channel Helpers (`counting.tex:1244-1278`) -/

section GLTransforms

variable {R : Type*} [CommRing R]

/-- Covariant $(0, m)$-tensor transformation under $J \in GL_d(R)$:
$R'_m(v) = \sum_{u : \mathrm{Fin}\, m \to \mathrm{Fin}\, d}
  \left(\prod_{j=0}^{m-1} J_{u_j, v_j}\right) R_m(u)$. -/
def glTransformTensor {d m : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin m → Fin d) → R) (v : Fin m → Fin d) : R :=
  ∑ u : Fin m → Fin d, (∏ j : Fin m, J (u j) (v j)) * T u

/-- Definitional unfolding of `glTransformTensor`. -/
theorem glTransformTensor_def {d m : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin m → Fin d) → R) :
    glTransformTensor J T = fun v ↦ ∑ u : Fin m → Fin d, (∏ j : Fin m, J (u j) (v j)) * T u := by
  rfl

/-- Evaluation of `glTransformTensor` at an index tuple `v`. -/
theorem glTransformTensor_apply {d m : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin m → Fin d) → R) (v : Fin m → Fin d) :
    glTransformTensor J T v = ∑ u : Fin m → Fin d, (∏ j : Fin m, J (u j) (v j)) * T u := by rfl

/-- Contravariant $(2, 0)$-propagator transformation under $J \in GL_d(R)$:
$\Delta'(S, b_1, b_2) =
  \sum_{c_1, c_2} (J^{-1})_{b_1, c_1} (J^{-1})_{b_2, c_2} \Delta(S, c_1, c_2)$. -/
def glTransformProp {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) (S : Finset (Fin 6)) (b₁ b₂ : Fin d) : R :=
  ∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ S c₁ c₂

/-- Definitional unfolding of `glTransformProp`. -/
theorem glTransformProp_def {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) :
    glTransformProp J Δ =
      fun S b₁ b₂ ↦ ∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ S c₁ c₂ := by
  rfl

/-- Evaluation of `glTransformProp` at channel `S` and indices `b₁, b₂`. -/
theorem glTransformProp_apply {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (Δ : Finset (Fin 6) → Fin d → Fin d → R) (S : Finset (Fin 6)) (b₁ b₂ : Fin d) :
    glTransformProp J Δ S b₁ b₂ =
      ∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ S c₁ c₂ := by rfl

/-- Matrix-inverse contraction $\sum_b J_{u, b} (J^{-1})_{b, c} = \delta_{u, c}$. -/
theorem sum_gl_mul_inv {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R) (u c : Fin d) :
    (∑ b : Fin d, J u b * (J⁻¹) b c) = if u = c then 1 else 0 := by
  have h1 : ((J * J⁻¹ : Matrix.GeneralLinearGroup (Fin d) R) : Matrix (Fin d) (Fin d) R) = 1 := by
    rw [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [Matrix.GeneralLinearGroup.coe_mul] at h1
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 u) c

private lemma sum_pair_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → R) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
  trans ∑ p : α × β, ∑ q : γ × δ, F p.1 p.2 q.1 q.2
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private lemma sum_swap_4_3 {α₁ α₂ α₃ α₄ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (F : α₁ → α₂ → α₃ → α₄ → β₁ → β₂ → β₃ → R) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, F a₁ a₂ a₃ a₄ b₁ b₂ b₃) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ := by
  trans ∑ a : α₁ × α₂ × α₃ × α₄, ∑ b : β₁ × β₂ × β₃, F a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

/-- Propagator contraction with mutually inverse matrices `A` and `B`. -/
theorem contract_prop_mat {d : ℕ} (A B : Fin d → Fin d → R)
    (hAB : ∀ u c, (∑ b : Fin d, A u b * B b c) = if u = c then 1 else 0)
    (ΔS : Fin d → Fin d → R) (y₁ y₂ : Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d,
      A y₁ b₁ * (∑ c₁ : Fin d, ∑ c₂ : Fin d, B b₁ c₁ * B b₂ c₂ * ΔS c₁ c₂) * A y₂ b₂) =
      ΔS y₁ y₂ := by
  have h1 : ∀ b₁ b₂ : Fin d,
      A y₁ b₁ * (∑ c₁, ∑ c₂, B b₁ c₁ * B b₂ c₂ * ΔS c₁ c₂) * A y₂ b₂ =
        ∑ c₁, ∑ c₂, (A y₁ b₁ * B b₁ c₁) * (A y₂ b₂ * B b₂ c₂) * ΔS c₁ c₂ := fun _ _ ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [sum_pair_comm]
  have h2 : ∀ c₁ c₂ : Fin d,
      (∑ b₁, ∑ b₂, (A y₁ b₁ * B b₁ c₁) * (A y₂ b₂ * B b₂ c₂) * ΔS c₁ c₂) =
        (∑ b₁, A y₁ b₁ * B b₁ c₁) * (∑ b₂, A y₂ b₂ * B b₂ c₂) * ΔS c₁ c₂ := fun c₁ c₂ ↦ by
    symm; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [h2, hAB]
  rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp),
    Finset.sum_eq_single y₂ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

private lemma sum_gl_prod2 {α β : Type*} [Fintype α] [Fintype β]
    (f : α → R) (g : β → R) (k : R) :
    (∑ a, f a) * k * (∑ b, g b) = ∑ a, ∑ b, f a * k * g b := by
  rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

private lemma sum_gl_prod3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → R) (g : β → R) (h : γ → R) (k₁ k₂ : R) :
    (∑ a, f a) * k₁ * (∑ b, g b) * k₂ * (∑ c, h c) =
      ∑ a, ∑ b, ∑ c, f a * k₁ * g b * k₂ * h c := by
  rw [sum_gl_prod2 f g k₁, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

private lemma mul_sum2 {α : Type*} [Fintype α] (r : R) (f : α → α → R) :
    r * (∑ a₁, ∑ a₂, f a₁ a₂) = ∑ a₁, ∑ a₂, r * f a₁ a₂ := by simp_rw [Finset.mul_sum]

private lemma mul_sum4 {α : Type*} [Fintype α] (r : R) (f : α → α → α → α → R) :
    r * (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄) =
      ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, r * f a₁ a₂ a₃ a₄ := by simp_rw [Finset.mul_sum]

private lemma sum_pair_mul_pair {α : Type*} [Fintype α] (f g : α → α → R) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ * g b₁ b₂) =
      (∑ a₁, ∑ a₂, f a₁ a₂) * (∑ b₁, ∑ b₂, g b₁ b₂) := by
  symm; simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Expansion of `glTransformTensor` on a $3$-index tuple `![v₀, v₁, v₂]`. -/
theorem glTransform3_flat {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin 3 → Fin d) → R) (v₀ v₁ v₂ : Fin d) :
    glTransformTensor J T ![v₀, v₁, v₂] =
      ∑ u : Fin 3 → Fin d, J (u 0) v₀ * J (u 1) v₁ * J (u 2) v₂ * T u := by
  simp [glTransformTensor_apply, Fin.prod_univ_three, mul_assoc]

private lemma glTransform4_flat {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin 4 → Fin d) → R) (v₀ v₁ v₂ v₃ : Fin d) :
    glTransformTensor J T ![v₀, v₁, v₂, v₃] =
      ∑ u : Fin 4 → Fin d, J (u 0) v₀ * J (u 1) v₁ * J (u 2) v₂ * J (u 3) v₃ * T u := by
  simp [glTransformTensor_apply, Fin.prod_univ_four, mul_assoc]

private lemma glTransform5_flat {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (T : (Fin 5 → Fin d) → R) (v₀ v₁ v₂ v₃ v₄ : Fin d) :
    glTransformTensor J T ![v₀, v₁, v₂, v₃, v₄] =
      ∑ u : Fin 5 → Fin d,
        J (u 0) v₀ * J (u 1) v₁ * J (u 2) v₂ * J (u 3) v₃ * J (u 4) v₄ * T u := by
  simp [glTransformTensor_apply, Fin.prod_univ_five, mul_assoc]

/-- Explicit $6$-fold product of `GL` entries over `![c₀, c₁, c₂, c₃, c₄, c₅]`. -/
theorem prod_univ6_gl {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (v : Fin 6 → Fin d) (c₀ c₁ c₂ c₃ c₄ c₅ : Fin d) :
    (∏ j : Fin 6, J (![c₀, c₁, c₂, c₃, c₄, c₅] j) (v j)) =
      J c₀ (v 0) * J c₁ (v 1) * J c₂ (v 2) * J c₃ (v 3) * J c₄ (v 4) * J c₅ (v 5) := by
  rw [Fin.prod_univ_six]; rfl

/-- Eta-expansion of a `Fin 3 → α` vector into `![u 0, u 1, u 2]`. -/
theorem vec3_eq {α : Type*} (u : Fin 3 → α) : ![u 0, u 1, u 2] = u :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vec4_eq {α : Type*} (u : Fin 4 → α) : ![u 0, u 1, u 2, u 3] = u :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vec5_eq {α : Type*} (u : Fin 5 → α) : ![u 0, u 1, u 2, u 3, u 4] = u :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Zeroth coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a := rfl

/-- First coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 1 = b := rfl

/-- Second coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 2 = c := rfl

/-- Third coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 3 = d := rfl

/-- Fourth coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_4 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 4 = e := rfl

/-- Fifth coordinate of `![a, b, c, d, e, f]`. -/
theorem vec6_5 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 5 = f := rfl

private lemma sum_equiv_term1 {d : ℕ} (F : (Fin 6 → Fin d) → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, F c b₁ b₂) =
      ∑ u : Fin 5 → Fin d, ∑ w : Fin 3 → Fin d,
        F ![u 0, u 1, u 2, u 3, w 1, w 2] (u 4) (w 0) := by
  let e : (Fin 5 → Fin d) × (Fin 3 → Fin d) ≃ (Fin 6 → Fin d) × Fin d × Fin d :=
    { toFun := fun p ↦ (![p.1 0, p.1 1, p.1 2, p.1 3, p.2 1, p.2 2], p.1 4, p.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.1 2, q.1 3, q.2.1], ![q.2.2, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl)
        (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d, F q.1 q.2.1 q.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

private lemma sum_equiv_term2 {d : ℕ} (F : (Fin 6 → Fin d) → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, F c b₁ b₂) =
      ∑ u : Fin 4 → Fin d, ∑ w : Fin 4 → Fin d,
        F ![u 0, u 1, u 2, w 1, w 2, w 3] (u 3) (w 0) := by
  let e : (Fin 4 → Fin d) × (Fin 4 → Fin d) ≃ (Fin 6 → Fin d) × Fin d × Fin d :=
    { toFun := fun p ↦ (![p.1 0, p.1 1, p.1 2, p.2 1, p.2 2, p.2 3], p.1 3, p.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.1 2, q.2.1], ![q.2.2, q.1 3, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl)
        (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d, F q.1 q.2.1 q.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

private lemma sum_equiv_term3 {d : ℕ} (F : (Fin 6 → Fin d) → Fin d → Fin d → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
        F c b₁ b₂ b₃ b₄) =
      ∑ u : Fin 3 → Fin d, ∑ m : Fin 4 → Fin d, ∑ w : Fin 3 → Fin d,
        F ![u 0, u 1, m 0, m 1, w 1, w 2] (u 2) (m 2) (m 3) (w 0) := by
  let e : (Fin 3 → Fin d) × (Fin 4 → Fin d) × (Fin 3 → Fin d) ≃
      (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d :=
    { toFun := fun p ↦
        (![p.1 0, p.1 1, p.2.1 0, p.2.1 1, p.2.2 1, p.2.2 2], p.1 2, p.2.1 2, p.2.1 3, p.2.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.2.1], ![q.1 2, q.1 3, q.2.2.1, q.2.2.2.1],
        ![q.2.2.2.2, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
        (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl))
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d,
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

private lemma sum_equiv_term4 {d : ℕ} (F : (Fin 6 → Fin d) → Fin d → Fin d → Fin d → Fin d → R) :
    (∑ c : Fin 6 → Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
        F c b₁ b₂ b₃ b₄) =
      ∑ u : Fin 4 → Fin d, ∑ m : Fin 3 → Fin d, ∑ w : Fin 3 → Fin d,
        F ![u 0, u 1, u 2, m 2, w 1, w 2] (u 3) (m 0) (m 1) (w 0) := by
  let e : (Fin 4 → Fin d) × (Fin 3 → Fin d) × (Fin 3 → Fin d) ≃
      (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d :=
    { toFun := fun p ↦
        (![p.1 0, p.1 1, p.1 2, p.2.1 2, p.2.2 1, p.2.2 2], p.1 3, p.2.1 0, p.2.1 1, p.2.2 0)
      invFun := fun q ↦ (![q.1 0, q.1 1, q.1 2, q.2.1], ![q.2.2.1, q.2.2.2.1, q.1 3],
        ![q.2.2.2.2, q.1 4, q.1 5])
      left_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (Prod.ext
        (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl))
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl }
  trans ∑ q : (Fin 6 → Fin d) × Fin d × Fin d × Fin d × Fin d,
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  · simp only [Fintype.sum_prod_type]
  · rw [← e.sum_comp]; simp only [Fintype.sum_prod_type, Equiv.coe_fn_mk, e]

/-- $GL_d$-covariance of the $(5, 3)$-vertex single-propagator topology (weight `15`). -/
theorem term1_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R5 : (Fin 5 → Fin d) → R) (R3 : (Fin 3 → Fin d) → R)
    (ΔS : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, glTransformTensor J R5 ![v 0, v 1, v 2, v 3, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * ΔS c₁ c₂) *
      glTransformTensor J R3 ![b₂, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          R5 ![c 0, c 1, c 2, c 3, b₁] * ΔS b₁ b₂ * R3 ![b₂, c 4, c 5] := by
  let P : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * ΔS c₁ c₂
  change (∑ b₁, ∑ b₂, glTransformTensor J R5 ![v 0, v 1, v 2, v 3, b₁] * P b₁ b₂ *
    glTransformTensor J R3 ![b₂, v 4, v 5]) = _
  simp_rw [glTransform5_flat, glTransform3_flat, sum_gl_prod2]
  rw [sum_pair_comm]; symm; simp_rw [mul_sum2]; rw [sum_equiv_term1]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ Eq.symm ?_
  trans (J (u 0) (v 0) * J (u 1) (v 1) * J (u 2) (v 2) * J (u 3) (v 3) *
      J (w 1) (v 4) * J (w 2) (v 5)) * (R5 u * R3 w) *
      (∑ b₁, ∑ b₂, J (u 4) b₁ * P b₁ b₂ * J (w 0) b₂)
  · rw [mul_sum2]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) ΔS, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec5_eq u, vec3_eq w]; ring

/-- $GL_d$-covariance of the $(4, 4)$-vertex single-propagator topology (weight `10`). -/
theorem term2_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R4 : (Fin 4 → Fin d) → R) (ΔS : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, glTransformTensor J R4 ![v 0, v 1, v 2, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * ΔS c₁ c₂) *
      glTransformTensor J R4 ![b₂, v 3, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          R4 ![c 0, c 1, c 2, b₁] * ΔS b₁ b₂ * R4 ![b₂, c 3, c 4, c 5] := by
  let P : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * ΔS c₁ c₂
  change (∑ b₁, ∑ b₂, glTransformTensor J R4 ![v 0, v 1, v 2, b₁] * P b₁ b₂ *
    glTransformTensor J R4 ![b₂, v 3, v 4, v 5]) = _
  simp_rw [glTransform4_flat, sum_gl_prod2]
  rw [sum_pair_comm]; symm; simp_rw [mul_sum2]; rw [sum_equiv_term2]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ Eq.symm ?_
  trans (J (u 0) (v 0) * J (u 1) (v 1) * J (u 2) (v 2) * J (w 1) (v 3) *
      J (w 2) (v 4) * J (w 3) (v 5)) * (R4 u * R4 w) *
      (∑ b₁, ∑ b₂, J (u 3) b₁ * P b₁ b₂ * J (w 0) b₂)
  · rw [mul_sum2]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) ΔS, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_eq u, vec4_eq w]; ring

/-- $GL_d$-covariance of the $(3, 4, 3)$-vertex chain topology (weight `45`). -/
theorem term3_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R3 : (Fin 3 → Fin d) → R) (R4 : (Fin 4 → Fin d) → R)
    (Δ₁ Δ₂ : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
      glTransformTensor J R3 ![v 0, v 1, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂) *
      glTransformTensor J R4 ![v 2, v 3, b₂, b₃] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₃ c₁ * (J⁻¹) b₄ c₂ * Δ₂ c₁ c₂) *
      glTransformTensor J R3 ![b₄, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
          R3 ![c 0, c 1, b₁] * Δ₁ b₁ b₂ * R4 ![c 2, c 3, b₂, b₃] * Δ₂ b₃ b₄ *
            R3 ![b₄, c 4, c 5] := by
  let P₁ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂
  let P₂ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₂ c₁ c₂
  change (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, glTransformTensor J R3 ![v 0, v 1, b₁] * P₁ b₁ b₂ *
    glTransformTensor J R4 ![v 2, v 3, b₂, b₃] * P₂ b₃ b₄ *
    glTransformTensor J R3 ![b₄, v 4, v 5]) = _
  simp_rw [glTransform3_flat, glTransform4_flat, sum_gl_prod3]
  rw [sum_swap_4_3]; symm; simp_rw [mul_sum4]; rw [sum_equiv_term3]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun w _ ↦ Eq.symm ?_
  trans (J (u 0) (v 0) * J (u 1) (v 1) * J (m 0) (v 2) * J (m 1) (v 3) *
      J (w 1) (v 4) * J (w 2) (v 5)) * (R3 u * R4 m * R3 w) *
      ((∑ b₁, ∑ b₂, J (u 2) b₁ * P₁ b₁ b₂ * J (m 2) b₂) *
        (∑ b₃, ∑ b₄, J (m 3) b₃ * P₂ b₃ b₄ * J (w 0) b₄))
  · rw [← sum_pair_mul_pair, mul_sum4]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₁,
      contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₂, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec3_eq u, vec4_eq m, vec3_eq w]
    ring

/-- $GL_d$-covariance of the $(4, 3, 3)$-vertex chain topology (weight `60`). -/
theorem term4_gl_covariant {d : ℕ} (J : Matrix.GeneralLinearGroup (Fin d) R)
    (R4 : (Fin 4 → Fin d) → R) (R3 : (Fin 3 → Fin d) → R)
    (Δ₁ Δ₂ : Fin d → Fin d → R) (v : Fin 6 → Fin d) :
    (∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
      glTransformTensor J R4 ![v 0, v 1, v 2, b₁] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂) *
      glTransformTensor J R3 ![b₂, b₃, v 3] *
      (∑ c₁ : Fin d, ∑ c₂ : Fin d, (J⁻¹) b₃ c₁ * (J⁻¹) b₄ c₂ * Δ₂ c₁ c₂) *
      glTransformTensor J R3 ![b₄, v 4, v 5]) =
      ∑ c : Fin 6 → Fin d, (∏ j : Fin 6, J (c j) (v j)) *
        ∑ b₁ : Fin d, ∑ b₂ : Fin d, ∑ b₃ : Fin d, ∑ b₄ : Fin d,
          R4 ![c 0, c 1, c 2, b₁] * Δ₁ b₁ b₂ * R3 ![b₂, b₃, c 3] * Δ₂ b₃ b₄ *
            R3 ![b₄, c 4, c 5] := by
  let P₁ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₁ c₁ c₂
  let P₂ : Fin d → Fin d → R := fun b₁ b₂ ↦ ∑ c₁, ∑ c₂, (J⁻¹) b₁ c₁ * (J⁻¹) b₂ c₂ * Δ₂ c₁ c₂
  change (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, glTransformTensor J R4 ![v 0, v 1, v 2, b₁] * P₁ b₁ b₂ *
    glTransformTensor J R3 ![b₂, b₃, v 3] * P₂ b₃ b₄ *
    glTransformTensor J R3 ![b₄, v 4, v 5]) = _
  simp_rw [glTransform4_flat, glTransform3_flat, sum_gl_prod3]
  rw [sum_swap_4_3]; symm; simp_rw [mul_sum4]; rw [sum_equiv_term4]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun w _ ↦ Eq.symm ?_
  trans (J (u 0) (v 0) * J (u 1) (v 1) * J (u 2) (v 2) * J (m 2) (v 3) *
      J (w 1) (v 4) * J (w 2) (v 5)) * (R4 u * R3 m * R3 w) *
      ((∑ b₁, ∑ b₂, J (u 3) b₁ * P₁ b₁ b₂ * J (m 0) b₂) *
        (∑ b₃, ∑ b₄, J (m 1) b₃ * P₂ b₃ b₄ * J (w 0) b₄))
  · rw [← sum_pair_mul_pair, mul_sum4]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₁,
      contract_prop_mat _ _ (sum_gl_mul_inv J) Δ₂, prod_univ6_gl]
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_eq u, vec3_eq m, vec3_eq w]
    ring

end GLTransforms

end Papers.arxiv_2510_24866
