module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2503_15919.TernaryLieAlgebra

/-!
# Associative Ternary Algebras of Rectangular and Cubic Matrices

This file formalizes Section 4 (`abramov.tex`, lines 406–606, Eqs. (28)–(39), Proposition 1) of
Viktor Abramov's paper *Ternary associator, ternary commutator and ternary Lie algebra at cube roots
of unity* (`arXiv:2503.15919`):

1. **General bimodule / bilinear-form construction (Proposition 1, Eqs. (28)–(31))**:
   - Right-module ternary product `x ⋄ y ⋄ z = x · β(y, z)` (`betaTernaryMul`) and second-kind
     associativity (`Semiheap`) under `β(u · β(z, y), v) = β(y, z · β(u, v)) = β(y, z) * β(u, v)`.
   - Left-module ternary product `x ⊙ y ⊙ z = α(x, y) · z` (`alphaTernaryMul`) and second-kind
     associativity under `α(α(x, y) · z, u) = α(x, α(u, z) · y) = α(x, y) * α(z, u)`.
   - Bimodule coincidence `α(x, y) · z = x · β(y, z)`.
2. **Rectangular matrices `𝔐_{m,n}` and row-vector algebra `𝔐_{1,2}` (Eqs. (32)–(35))**:
   - Rectangular `m × n` matrices with `β(A, B) = Aᵀ * B`, `α(A, B) = A * Bᵀ`, and product
     `A * Bᵀ * C`.
   - Row vectors (`m = 1`): simplified cyclic ternary `ω`-commutator (Eqs. (32)–(33)), structure
     constants (Eq. (34)), and 2D algebra `𝔐_{1,2}` with `[e₁, e₂, e₁] = e₂, [e₂, e₁, e₂] = e₁`
     (Eq. (35)).
3. **Cubic matrices `𝒞_n` and traceless 2nd-order subalgebra `𝔗_2` (Eqs. (36)–(39))**:
   - Right action `(X · A)_{ijl} = ∑_k X_{ijk} A_{kl}` (Eq. (36)), trace-type form `β` and
     Frobenius-type form `γ` (Eq. (37)), slice formulas, and second-kind associativity.
   - Partial traces over pairs of indices, traceless cubic matrices of order `2` (`dim 𝔗_2 = 2`,
     Eq. (38)), generators `F₁ = -(i/(2√2)) E₁`, `F₂ = -(i/(2√2)) E₂` from the cube diagrams,
     commutation relations `[F₁, F₂, F₁] = F₂, [F₂, F₁, F₂] = F₁` (Eq. (39)), and explicit
     ternary `ω`-Lie algebra isomorphism `𝔗_2 ≃ 𝔐_{1,2}`.

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 4 (`abramov.tex`, lines 406–606, Eqs. (28)–(39), Proposition 1):
  `betaTernaryMul`, `BetaSemiheapCond`, `betaTernaryMul_semiheap`, `alphaTernaryMul`,
  `AlphaSemiheapCond`, `alphaTernaryMul_semiheap`, `alphaTernaryMul_eq_betaTernaryMul`,
  `RectMatrix`, `rectBeta`, `rectAlpha`, `rectTernaryMul`, `rectTernaryMul_semiheap`,
  `vecDot`, `vecCyclicBracket`, `vec_ternaryComm_eq`, `vecCyclicBracket_ternaryLieAlgebra`,
  `vecCyclicBracket_structureConstants`, `vecCyclicBracket_two_relations`,
  `CubicMatrix`, `cubicActR`, `cubicBeta`, `cubicGamma`, `cubicBeta_eq_trace`,
  `cubicGamma_eq_frob`, `cubicBetaTernaryMul_semiheap`, `cubicGammaTernaryMul_semiheap`,
  `IsTracelessCubic`, `isTracelessCubic_two_iff`, `tracelessCubicSubmodule`,
  `finrank_tracelessCubicSubmodule`, `cubicF₁`, `cubicF₂`, `cubicF_relations`,
  `tracelessCubicEquivVecTwo`.

## Formalization Notes

None for Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar Matrix

/-! ### 1. General Bilinear-Form Construction (Proposition 1, Eqs. (28)–(31)) -/

section BilinearConstruction

variable {ℳ ℛ ℒ : Type*}
variable [AddCommGroup ℳ] [Module ℂ ℳ]
variable [Ring ℛ] [Algebra ℂ ℛ]
variable [Ring ℒ] [Algebra ℂ ℒ]

/-- Ternary multiplication `x ⋄ y ⋄ z = x · β(y, z)` induced by a right `ℛ`-action `actR` and a
`ℂ`-bilinear form `β : ℳ × ℳ → ℛ` (Eq. (28) of Abramov). -/
def betaTernaryMul (actR : ℳ →ₗ[ℂ] ℛ →ₗ[ℂ] ℳ) (β : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℛ)
    (x y z : ℳ) : ℳ :=
  actR x (β y z)

/-- Sufficient condition (Eq. (30) of Abramov) for `betaTernaryMul actR β` to be associative of
the second kind:
`β(u · β(z, y), v) = β(y, z · β(u, v)) = β(y, z) * β(u, v)`. -/
def BetaSemiheapCond (actR : ℳ →ₗ[ℂ] ℛ →ₗ[ℂ] ℳ) (β : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℛ) : Prop :=
  ∀ u v y z : ℳ,
    β (actR u (β z y)) v = β y (actR z (β u v)) ∧
      β y (actR z (β u v)) = β y z * β u v

/-- `betaTernaryMul actR β` is `ℂ`-trilinear (`TernaryAlgebra`). -/
theorem betaTernaryMul_ternaryAlgebra (actR : ℳ →ₗ[ℂ] ℛ →ₗ[ℂ] ℳ) (β : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℛ) :
    @TernaryAlgebra ℳ _ _ ⟨betaTernaryMul actR β⟩ :=
  @TernaryAlgebra.mk ℳ _ _ ⟨betaTernaryMul actR β⟩
    (fun x₁ x₂ y z ↦ by
      change actR (x₁ + x₂) (β y z) = actR x₁ (β y z) + actR x₂ (β y z)
      rw [map_add, LinearMap.add_apply])
    (fun x y₁ y₂ z ↦ by
      change actR x (β (y₁ + y₂) z) = actR x (β y₁ z) + actR x (β y₂ z)
      rw [map_add, LinearMap.add_apply, map_add])
    (fun x y z₁ z₂ ↦ by
      change actR x (β y (z₁ + z₂)) = actR x (β y z₁) + actR x (β y z₂)
      rw [map_add, map_add])
    (fun c x y z ↦ by
      change actR (c • x) (β y z) = c • actR x (β y z)
      rw [map_smul, LinearMap.smul_apply])
    (fun c x y z ↦ by
      change actR x (β (c • y) z) = c • actR x (β y z)
      rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun c x y z ↦ by
      change actR x (β y (c • z)) = c • actR x (β y z)
      rw [map_smul, map_smul])

/-- **Proposition 1 (Right-module part, Eq. (30))**: if `actR` is a right `ℛ`-module action
(`actR (actR x r₁) r₂ = actR x (r₁ * r₂)`) and `β` satisfies `BetaSemiheapCond actR β`, then
`x ⋄ y ⋄ z = x · β(y, z)` is associative of the second kind (`Semiheap`). -/
@[instance_reducible]
def betaTernaryMul_semiheap (actR : ℳ →ₗ[ℂ] ℛ →ₗ[ℂ] ℳ)
    (hact : ∀ (x : ℳ) (r₁ r₂ : ℛ), actR (actR x r₁) r₂ = actR x (r₁ * r₂))
    (β : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℛ) (hβ : BetaSemiheapCond actR β) :
    Semiheap ℳ where
  br := betaTernaryMul actR β
  br_assoc_left x y z u v := by
    dsimp only [betaTernaryMul]
    rw [hact, ← (hβ u v y z).2, ← (hβ u v y z).1]
  br_assoc_right x y z u v := by
    dsimp only [betaTernaryMul]
    rw [hact, ← (hβ u v y z).2]

/-- Ternary multiplication `x ⊙ y ⊙ z = α(x, y) · z` induced by a left `ℒ`-action `actL` and a
`ℂ`-bilinear form `α : ℳ × ℳ → ℒ` (Eq. (29) of Abramov). -/
def alphaTernaryMul (actL : ℒ →ₗ[ℂ] ℳ →ₗ[ℂ] ℳ) (α : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℒ)
    (x y z : ℳ) : ℳ :=
  actL (α x y) z

/-- Sufficient condition (Eq. (31) of Abramov) for `alphaTernaryMul actL α` to be associative of
the second kind:
`α(α(x, y) · z, u) = α(x, α(u, z) · y) = α(x, y) * α(z, u)`. -/
def AlphaSemiheapCond (actL : ℒ →ₗ[ℂ] ℳ →ₗ[ℂ] ℳ) (α : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℒ) : Prop :=
  ∀ x y z u : ℳ,
    α (actL (α x y) z) u = α x (actL (α u z) y) ∧
      α x (actL (α u z) y) = α x y * α z u

/-- `alphaTernaryMul actL α` is `ℂ`-trilinear (`TernaryAlgebra`). -/
theorem alphaTernaryMul_ternaryAlgebra (actL : ℒ →ₗ[ℂ] ℳ →ₗ[ℂ] ℳ) (α : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℒ) :
    @TernaryAlgebra ℳ _ _ ⟨alphaTernaryMul actL α⟩ :=
  @TernaryAlgebra.mk ℳ _ _ ⟨alphaTernaryMul actL α⟩
    (fun x₁ x₂ y z ↦ by
      change actL (α (x₁ + x₂) y) z = actL (α x₁ y) z + actL (α x₂ y) z
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply])
    (fun x y₁ y₂ z ↦ by
      change actL (α x (y₁ + y₂)) z = actL (α x y₁) z + actL (α x y₂) z
      rw [map_add, map_add, LinearMap.add_apply])
    (fun x y z₁ z₂ ↦ by
      change actL (α x y) (z₁ + z₂) = actL (α x y) z₁ + actL (α x y) z₂
      rw [map_add])
    (fun c x y z ↦ by
      change actL (α (c • x) y) z = c • actL (α x y) z
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply])
    (fun c x y z ↦ by
      change actL (α x (c • y)) z = c • actL (α x y) z
      rw [map_smul, map_smul, LinearMap.smul_apply])
    (fun c x y z ↦ by
      change actL (α x y) (c • z) = c • actL (α x y) z
      rw [map_smul])

/-- **Proposition 1 (Left-module part, Eq. (31))**: if `actL` is a left `ℒ`-module action
(`actL (l₁ * l₂) x = actL l₁ (actL l₂ x)`) and `α` satisfies `AlphaSemiheapCond actL α`, then
`x ⊙ y ⊙ z = α(x, y) · z` is associative of the second kind (`Semiheap`). -/
@[instance_reducible]
def alphaTernaryMul_semiheap (actL : ℒ →ₗ[ℂ] ℳ →ₗ[ℂ] ℳ)
    (hact : ∀ (l₁ l₂ : ℒ) (x : ℳ), actL (l₁ * l₂) x = actL l₁ (actL l₂ x))
    (α : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℒ) (hα : AlphaSemiheapCond actL α) :
    Semiheap ℳ where
  br := alphaTernaryMul actL α
  br_assoc_left x y z u v := by
    dsimp only [alphaTernaryMul]
    rw [(hα x y z u).1]
  br_assoc_right x y z u v := by
    dsimp only [alphaTernaryMul]
    rw [(hα x y z u).1, (hα x y z u).2, hact]

/-- **Bimodule coincidence** (`abramov.tex`, line 447): if `α(x, y) · z = x · β(y, z)` for all
`x, y, z ∈ ℳ`, then `alphaTernaryMul actL α = betaTernaryMul actR β`. -/
theorem alphaTernaryMul_eq_betaTernaryMul (actL : ℒ →ₗ[ℂ] ℳ →ₗ[ℂ] ℳ) (α : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℒ)
    (actR : ℳ →ₗ[ℂ] ℛ →ₗ[ℂ] ℳ) (β : ℳ →ₗ[ℂ] ℳ →ₗ[ℂ] ℛ)
    (hcompat : ∀ x y z : ℳ, actL (α x y) z = actR x (β y z)) :
    alphaTernaryMul actL α = betaTernaryMul actR β := by
  funext x y z
  exact hcompat x y z

end BilinearConstruction

/-! ### 2. Rectangular Matrices $\mathfrak{M}_{m,n}$ and Row Vectors $\mathfrak{M}_{1,2}$ -/

section RectangularMatrices

/-- Rectangular `m × n` complex matrices `𝔐_{m,n}` (`abramov.tex`, line 449). -/
abbrev RectMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- Right action of `n × n` matrices on `m × n` rectangular matrices by right multiplication. -/
def rectActR (m n : ℕ) : RectMatrix m n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] RectMatrix m n where
  toFun A :=
    { toFun := fun R ↦ A * R
      map_add' := fun R₁ R₂ ↦ Matrix.mul_add A R₁ R₂
      map_smul' := fun c R ↦ Matrix.mul_smul A c R }
  map_add' A₁ A₂ := LinearMap.ext fun R ↦ Matrix.add_mul A₁ A₂ R
  map_smul' c A := LinearMap.ext fun R ↦ Matrix.smul_mul c A R

/-- Left action of `m × m` matrices on `m × n` rectangular matrices by left multiplication. -/
def rectActL (m n : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] RectMatrix m n →ₗ[ℂ] RectMatrix m n where
  toFun L :=
    { toFun := fun A ↦ L * A
      map_add' := fun A₁ A₂ ↦ Matrix.mul_add L A₁ A₂
      map_smul' := fun c A ↦ Matrix.mul_smul L c A }
  map_add' L₁ L₂ := LinearMap.ext fun A ↦ Matrix.add_mul L₁ L₂ A
  map_smul' c L := LinearMap.ext fun A ↦ Matrix.smul_mul c L A

/-- Bilinear form `β(A, B) = Aᵀ * B` on `m × n` rectangular matrices (`abramov.tex`, line 449). -/
def rectBeta (m n : ℕ) : RectMatrix m n →ₗ[ℂ] RectMatrix m n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A :=
    { toFun := fun B ↦ Aᵀ * B
      map_add' := fun B₁ B₂ ↦ Matrix.mul_add Aᵀ B₁ B₂
      map_smul' := fun c B ↦ Matrix.mul_smul Aᵀ c B }
  map_add' A₁ A₂ := by
    ext B
    simp [Matrix.transpose_add, Matrix.add_mul]
  map_smul' c A := by
    ext B
    simp [Matrix.transpose_smul, Matrix.smul_mul]

/-- Bilinear form `α(A, B) = A * Bᵀ` on `m × n` rectangular matrices (`abramov.tex`, line 449). -/
def rectAlpha (m n : ℕ) : RectMatrix m n →ₗ[ℂ] RectMatrix m n →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun A :=
    { toFun := fun B ↦ A * Bᵀ
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c B ↦ by simp [Matrix.transpose_smul, Matrix.mul_smul] }
  map_add' A₁ A₂ := by
    ext B
    simp [Matrix.add_mul]
  map_smul' c A := by
    ext B
    simp [Matrix.smul_mul]

/-- `rectBeta` satisfies Eq. (30) (`BetaSemiheapCond`). -/
theorem rectBeta_semiheapCond (m n : ℕ) : BetaSemiheapCond (rectActR m n) (rectBeta m n) := by
  intro U V Y Z
  dsimp only [rectActR, rectBeta, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨?_, ?_⟩ <;> simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `rectAlpha` satisfies Eq. (31) (`AlphaSemiheapCond`). -/
theorem rectAlpha_semiheapCond (m n : ℕ) : AlphaSemiheapCond (rectActL m n) (rectAlpha m n) := by
  intro X Y Z U
  dsimp only [rectActL, rectAlpha, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨?_, ?_⟩ <;> simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Ternary product `A * Bᵀ * C` on `m × n` rectangular matrices (`abramov.tex`, line 449). -/
def rectTernaryMul {m n : ℕ} (A B C : RectMatrix m n) : RectMatrix m n :=
  A * Bᵀ * C

theorem rectTernaryMul_eq_beta {m n : ℕ} :
    (rectTernaryMul : RectMatrix m n → RectMatrix m n → RectMatrix m n → RectMatrix m n) =
      betaTernaryMul (rectActR m n) (rectBeta m n) := by
  funext A B C
  simp [rectTernaryMul, betaTernaryMul, rectActR, rectBeta, Matrix.mul_assoc]

theorem rectTernaryMul_eq_alpha {m n : ℕ} :
    (rectTernaryMul : RectMatrix m n → RectMatrix m n → RectMatrix m n → RectMatrix m n) =
      alphaTernaryMul (rectActL m n) (rectAlpha m n) := by
  funext A B C
  simp [rectTernaryMul, alphaTernaryMul, rectActL, rectAlpha]

/-- Rectangular `m × n` matrices with `A * Bᵀ * C` form a semiheap (`abramov.tex`, line 449). -/
@[instance_reducible]
def rectTernaryMul_semiheap (m n : ℕ) : Semiheap (RectMatrix m n) where
  br := rectTernaryMul
  br_assoc_left A B C D E := by
    rw [rectTernaryMul_eq_beta]
    exact (betaTernaryMul_semiheap (rectActR m n)
      (fun X R₁ R₂ ↦ by simp [rectActR, Matrix.mul_assoc]) (rectBeta m n)
      (rectBeta_semiheapCond m n)).br_assoc_left A B C D E
  br_assoc_right A B C D E := by
    rw [rectTernaryMul_eq_beta]
    exact (betaTernaryMul_semiheap (rectActR m n)
      (fun X R₁ R₂ ↦ by simp [rectActR, Matrix.mul_assoc]) (rectBeta m n)
      (rectBeta_semiheapCond m n)).br_assoc_right A B C D E

/-- Rectangular `m × n` matrices with `A * Bᵀ * C` form a `ℂ`-trilinear ternary algebra. -/
theorem rectTernaryMul_ternaryAlgebra (m n : ℕ) :
    @TernaryAlgebra (RectMatrix m n) _ _ (rectTernaryMul_semiheap m n).toTernar := by
  have h : (rectTernaryMul_semiheap m n).toTernar =
      ⟨betaTernaryMul (rectActR m n) (rectBeta m n)⟩ := by
    ext A B C i j
    exact congrArg (fun M ↦ M i j) (congrFun₃ rectTernaryMul_eq_beta A B C)
  rw [h]
  exact betaTernaryMul_ternaryAlgebra (rectActR m n) (rectBeta m n)

/-- Rectangular `m × n` matrices equipped with the ternary `ω`-commutator of `A * Bᵀ * C` form a
ternary `ω`-Lie algebra `𝔐_{m,n}` (`abramov.tex`, line 449). -/
theorem rectTernaryLieAlgebra (m n : ℕ) {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieAlgebra ω (TernaryCommBracket ω (RectMatrix m n)) _ _
      (@TernaryCommBracket.instTernar ω (RectMatrix m n) _ _
        (rectTernaryMul_semiheap m n).toTernar)
      (@TernaryCommBracket.instTernaryAlgebra ω (RectMatrix m n) _ _
        (rectTernaryMul_semiheap m n).toTernar
        (rectTernaryMul_ternaryAlgebra m n)) := by
  let : Semiheap (RectMatrix m n) := rectTernaryMul_semiheap m n
  let : TernaryAlgebra (RectMatrix m n) := rectTernaryMul_ternaryAlgebra m n
  exact TernaryCommBracket.toTernaryLieAlgebraOfSemiheap hω (RectMatrix m n)

/-! #### Row-vector specialization `m = 1` (`𝔐_{1,n}` and `𝔐_{1,2}`, Eqs. (32)–(35)) -/

/-- Symmetric bilinear dot product `α(x, y) = ∑_i x_i y_i` on `ℂ^n` (`abramov.tex`, line 451). -/
def vecDot {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, x i * y i

theorem vecDot_comm {n : ℕ} (x y : Fin n → ℂ) : vecDot x y = vecDot y x := by
  unfold vecDot
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

theorem vecDot_add_left {n : ℕ} (x₁ x₂ y : Fin n → ℂ) :
    vecDot (x₁ + x₂) y = vecDot x₁ y + vecDot x₂ y := by
  simp [vecDot, add_mul, Finset.sum_add_distrib]

theorem vecDot_add_right {n : ℕ} (x y₁ y₂ : Fin n → ℂ) :
    vecDot x (y₁ + y₂) = vecDot x y₁ + vecDot x y₂ := by
  simp [vecDot, mul_add, Finset.sum_add_distrib]

theorem vecDot_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    vecDot (c • x) y = c * vecDot x y := by
  simp [vecDot, mul_assoc, Finset.mul_sum]

theorem vecDot_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    vecDot x (c • y) = c * vecDot x y := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

/-- Associative ternary product `x * yᵀ * z = (y · z) x` on `ℂ^n` (`m = 1`). -/
def vecTernaryMul {n : ℕ} (x y z : Fin n → ℂ) : Fin n → ℂ :=
  vecDot y z • x

/-- **Eq. (32) of Abramov (`abramov.tex`, line 454)**: for `m = 1`, symmetry of `α(x, y) = x yᵀ`
simplifies the 6-term ternary `ω`-commutator to `-ω` times the 3-term cyclic sum:
`[x, y, z]_{6-term} = -ω (α(x, y) z + ω α(y, z) x + ω̄ α(z, x) y)`. -/
theorem vec_ternaryComm_eq {n : ℕ} {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (x y z : Fin n → ℂ) :
    @ternaryComm (Fin n → ℂ) _ _ ⟨vecTernaryMul⟩ ω x y z =
      -ω • (vecDot x y • z + ω • (vecDot y z • x) + star ω • (vecDot z x • y)) := by
  change vecDot y z • x + ω • (vecDot z x • y) + star ω • (vecDot x y • z) +
      vecDot y x • z + star ω • (vecDot x z • y) + ω • (vecDot z y • x) =
    -ω • (vecDot x y • z + ω • (vecDot y z • x) + star ω • (vecDot z x • y))
  rw [vecDot_comm y x, vecDot_comm z y, vecDot_comm x z]
  have hc1 : 1 + star ω = -ω := by linear_combination hω.one_add_star
  have hc2 : ω + 1 = -ω * ω := by
    calc ω + 1 = -star ω := by linear_combination hω.one_add_add_star
      _ = -ω * ω := by rw [← hω.sq_eq_star]; ring
  have hc3 : star ω + ω = -ω * star ω := by
    calc star ω + ω = -1 := by linear_combination hω.one_add_add_star
      _ = -ω * star ω := by rw [← hω.mul_star]; ring
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc vecDot y z * x i + ω * (vecDot z x * y i) + star ω * (vecDot x y * z i) +
        vecDot x y * z i + star ω * (vecDot z x * y i) + ω * (vecDot y z * x i)
      = (1 + star ω) * (vecDot x y * z i) + (ω + 1) * (vecDot y z * x i) +
          (star ω + ω) * (vecDot z x * y i) := by ring
    _ = -ω * (vecDot x y * z i + ω * (vecDot y z * x i) + star ω * (vecDot z x * y i)) := by
        rw [hc1, hc2, hc3]; ring

/-- Concise cyclic ternary `ω`-commutator on `ℂ^n` (Eq. (33) of Abramov, `abramov.tex`, line 458):
`[x, y, z] = α(z, x) y + ω α(x, y) z + ω̄ α(y, z) x`. -/
def vecCyclicBracket {n : ℕ} (ω : ℂ) (x y z : Fin n → ℂ) : Fin n → ℂ :=
  vecDot z x • y + ω • (vecDot x y • z) + star ω • (vecDot y z • x)

theorem vecCyclicBracket_eq_neg_ternaryComm {n : ℕ} {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    (x y z : Fin n → ℂ) :
    vecCyclicBracket ω x y z =
      -@ternaryComm (Fin n → ℂ) _ _ ⟨vecTernaryMul⟩ ω x y z := by
  rw [vec_ternaryComm_eq hω]
  ext i
  simp only [vecCyclicBracket, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ω * ω = star ω := by rw [← sq, hω.sq_eq_star]
  have h2 : ω * star ω = 1 := hω.mul_star
  calc vecDot z x * y i + ω * (vecDot x y * z i) + star ω * (vecDot y z * x i)
      = ω * (vecDot x y * z i) + (ω * ω) * (vecDot y z * x i) +
          (ω * star ω) * (vecDot z x * y i) := by rw [h1, h2]; ring
    _ = -(-ω * (vecDot x y * z i + ω * (vecDot y z * x i) +
          star ω * (vecDot z x * y i))) := by ring

/-- `vecTernaryMul` on `ℂ^n` is a semiheap (`abramov.tex`, line 451). -/
@[instance_reducible]
def vecTernaryMul_semiheap (n : ℕ) : Semiheap (Fin n → ℂ) where
  br := vecTernaryMul
  br_assoc_left x y z u v := by
    simp only [vecTernaryMul, vecDot_smul_left, smul_smul]
    rw [vecDot_comm z y, mul_comm]
  br_assoc_right x y z u v := by
    simp only [vecTernaryMul, vecDot_smul_right, smul_smul]

/-- `vecTernaryMul` is `ℂ`-trilinear (`TernaryAlgebra`). -/
theorem vecTernaryMul_ternaryAlgebra (n : ℕ) :
    @TernaryAlgebra (Fin n → ℂ) _ _ (vecTernaryMul_semiheap n).toTernar :=
  @TernaryAlgebra.mk (Fin n → ℂ) _ _ (vecTernaryMul_semiheap n).toTernar
    (fun x₁ x₂ y z ↦ smul_add (vecDot y z) x₁ x₂)
    (fun x y₁ y₂ z ↦ by
      change vecDot (y₁ + y₂) z • x = vecDot y₁ z • x + vecDot y₂ z • x
      rw [vecDot_add_left, add_smul])
    (fun x y z₁ z₂ ↦ by
      change vecDot y (z₁ + z₂) • x = vecDot y z₁ • x + vecDot y z₂ • x
      rw [vecDot_add_right, add_smul])
    (fun c x y z ↦ smul_comm (vecDot y z) c x)
    (fun c x y z ↦ by
      change vecDot (c • y) z • x = c • (vecDot y z • x)
      rw [vecDot_smul_left, mul_smul])
    (fun c x y z ↦ by
      change vecDot y (c • z) • x = c • (vecDot y z • x)
      rw [vecDot_smul_right, mul_smul])

/-- `vecCyclicBracket ω` on `ℂ^n` is `ℂ`-trilinear (`TernaryAlgebra`). -/
theorem vecCyclicBracket_ternaryAlgebra (n : ℕ) {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryAlgebra (Fin n → ℂ) _ _ ⟨vecCyclicBracket ω⟩ := by
  let instT : Ternar (Fin n → ℂ) := (vecTernaryMul_semiheap n).toTernar
  let instTA : TernaryAlgebra (Fin n → ℂ) := vecTernaryMul_ternaryAlgebra n
  have hrel : ∀ x y z : Fin n → ℂ,
      vecCyclicBracket ω x y z = -@ternaryComm (Fin n → ℂ) _ _ instT ω x y z :=
    vecCyclicBracket_eq_neg_ternaryComm hω
  exact @TernaryAlgebra.mk (Fin n → ℂ) _ _ ⟨vecCyclicBracket ω⟩
    (fun x₁ x₂ y z ↦ by
      change vecCyclicBracket ω (x₁ + x₂) y z =
        vecCyclicBracket ω x₁ y z + vecCyclicBracket ω x₂ y z
      rw [hrel, hrel, hrel, @add_ternaryComm (Fin n → ℂ) _ _ instT instTA, neg_add])
    (fun x y₁ y₂ z ↦ by
      change vecCyclicBracket ω x (y₁ + y₂) z =
        vecCyclicBracket ω x y₁ z + vecCyclicBracket ω x y₂ z
      rw [hrel, hrel, hrel, @ternaryComm_add_mid (Fin n → ℂ) _ _ instT instTA, neg_add])
    (fun x y z₁ z₂ ↦ by
      change vecCyclicBracket ω x y (z₁ + z₂) =
        vecCyclicBracket ω x y z₁ + vecCyclicBracket ω x y z₂
      rw [hrel, hrel, hrel, @ternaryComm_add (Fin n → ℂ) _ _ instT instTA, neg_add])
    (fun c x y z ↦ by
      change vecCyclicBracket ω (c • x) y z = c • vecCyclicBracket ω x y z
      rw [hrel, hrel, @smul_ternaryComm (Fin n → ℂ) _ _ instT instTA, smul_neg])
    (fun c x y z ↦ by
      change vecCyclicBracket ω x (c • y) z = c • vecCyclicBracket ω x y z
      rw [hrel, hrel, @ternaryComm_smul_mid (Fin n → ℂ) _ _ instT instTA, smul_neg])
    (fun c x y z ↦ by
      change vecCyclicBracket ω x y (c • z) = c • vecCyclicBracket ω x y z
      rw [hrel, hrel, @ternaryComm_smul (Fin n → ℂ) _ _ instT instTA, smul_neg])

/-- `(ℂ^n, vecCyclicBracket ω)` is a ternary `ω`-Lie algebra (`abramov.tex`, line 458). -/
theorem vecCyclicBracket_ternaryLieAlgebra (n : ℕ) {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieAlgebra ω (Fin n → ℂ) _ _ ⟨vecCyclicBracket ω⟩
      (vecCyclicBracket_ternaryAlgebra n hω) := by
  let instS : Semiheap (Fin n → ℂ) := vecTernaryMul_semiheap n
  let instTA : TernaryAlgebra (Fin n → ℂ) := vecTernaryMul_ternaryAlgebra n
  have hrel : ∀ x y z : Fin n → ℂ,
      vecCyclicBracket ω x y z = -@ternaryComm (Fin n → ℂ) _ _ instS.toTernar ω x y z :=
    vecCyclicBracket_eq_neg_ternaryComm hω
  exact @TernaryLieAlgebra.mk ω (Fin n → ℂ) _ _ ⟨vecCyclicBracket ω⟩
    (vecCyclicBracket_ternaryAlgebra n hω)
    (fun x y z ↦ by
      change vecCyclicBracket ω x y z = ω • vecCyclicBracket ω y z x
      rw [hrel, hrel, @ternaryComm_cyclic (Fin n → ℂ) _ _ instS.toTernar ω hω x y z, smul_neg])
    (fun a ↦ by
      have hperm : ∀ ρ : Equiv.Perm (Fin 5),
          permDoubleBr (vecCyclicBracket ω) ρ a =
            permDoubleBr (@ternaryComm (Fin n → ℂ) _ _ instS.toTernar ω) ρ a := by
        intro ρ
        rw [permDoubleBr_def, permDoubleBr_def]
        rw [hrel, hrel,
          ← neg_one_smul ℂ
            (@ternaryComm (Fin n → ℂ) _ _ instS.toTernar ω (a (ρ 0)) (a (ρ 1)) (a (ρ 2))),
          @smul_ternaryComm (Fin n → ℂ) _ _ instS.toTernar instTA ω, neg_one_smul, neg_neg]
      have hsum : @bracketOmegaPoly (Fin n → ℂ) _ ⟨vecCyclicBracket ω⟩ a =
          @omegaPoly (Fin n → ℂ) _ _ instS.toTernar ω a := by
        rw [@bracketOmegaPoly_def (Fin n → ℂ) _ ⟨vecCyclicBracket ω⟩,
          @omegaPoly_def (Fin n → ℂ) _ _ instS.toTernar]
        exact Finset.sum_congr rfl fun ρ _ ↦ hperm ρ
      rw [hsum, @omegaPoly_eq_zero_of_semiheap (Fin n → ℂ) _ _ instS instTA ω hω a])

/-- **Eq. (34) of Abramov (`abramov.tex`, line 464)**: structure constants of `vecCyclicBracket ω`
in the canonical basis `e_i = Pi.single i 1` of `ℂ^n`:
`C^m_{ijk} = δ_{ki} δ^m_j + ω δ_{ij} δ^m_k + ω̄ δ_{jk} δ^m_i`. -/
theorem vecCyclicBracket_structureConstants {n : ℕ} (ω : ℂ) (i j k m : Fin n) :
    @structureConstants (Fin n → ℂ) _ _ ⟨vecCyclicBracket ω⟩ (Fin n)
        (Pi.basisFun ℂ (Fin n)) i j k m =
      (if k = i ∧ m = j then (1 : ℂ) else 0) +
        ω * (if i = j ∧ m = k then 1 else 0) +
        star ω * (if j = k ∧ m = i then 1 else 0) := by
  have hdot : ∀ u v : Fin n,
      vecDot (Pi.single u (1 : ℂ) : Fin n → ℂ) (Pi.single v (1 : ℂ) : Fin n → ℂ) =
        if u = v then 1 else 0 := by
    intro u v
    unfold vecDot
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v <;> simp [huv]
    · intro b _ hbu
      simp [Pi.single_apply, hbu]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _
    split_ifs <;> simp_all
  change (vecCyclicBracket ω (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j)
    (Pi.basisFun ℂ (Fin n) k)) m = _
  simp only [Pi.basisFun_apply, vecCyclicBracket, hdot, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, hite]

/-- **Eq. (35) of Abramov (`abramov.tex`, line 468)**: ternary commutation relations of
`𝔐_{1,2}` (`n = 2`): `[e₀, e₁, e₀] = e₁` and `[e₁, e₀, e₁] = e₀`. -/
theorem vecCyclicBracket_two_relations (ω : ℂ) :
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    let e₁ : Fin 2 → ℂ := Pi.single 1 1
    vecCyclicBracket ω e₀ e₁ e₀ = e₁ ∧ vecCyclicBracket ω e₁ e₀ e₁ = e₀ := by
  dsimp only
  constructor <;>
    (ext i; fin_cases i <;> simp [vecCyclicBracket, vecDot, Fin.sum_univ_two])

end RectangularMatrices

/-! ### 3. Cubic Matrices $\mathcal{C}_n$ and Traceless Subalgebra $\mathfrak{T}_2$ -/

section CubicMatrices

/-- Vector space `𝒞_n` of cubic (three-dimensional) matrices of order `n` (`abramov.tex`, line 473).
-/
abbrev CubicMatrix (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- Right action of `n × n` square matrices on `n`-th order cubic matrices (`abramov.tex`,
line 475, Eq. (36)): `(X · A)_{ijl} = ∑_k X_{ijk} A_{kl}`. -/
def cubicActR (n : ℕ) : CubicMatrix n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CubicMatrix n where
  toFun X :=
    { toFun := fun A i j l ↦ ∑ k : Fin n, X i j k * A k l
      map_add' := fun A₁ A₂ ↦ by
        ext i j l
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext i j l
        simp [mul_left_comm, Finset.mul_sum] }
  map_add' X₁ X₂ := by
    ext A i j l
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext A i j l
    simp [mul_assoc, Finset.mul_sum]

/-- Associativity `(X · A) · B = X · (A * B)` of the right action `cubicActR`. -/
theorem cubicActR_mul {n : ℕ} (X : CubicMatrix n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    cubicActR n (cubicActR n X A) B = cubicActR n X (A * B) := by
  ext i j l
  simp only [cubicActR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Trace-type matrix-valued bilinear form `β(X, Y)_{pk} = ∑_{r,s} X_{rsp} Y_{srk}` on `𝒞_n`
(`abramov.tex`, line 479, Eq. (37)). -/
def cubicBeta (n : ℕ) : CubicMatrix n →ₗ[ℂ] CubicMatrix n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X :=
    { toFun := fun Y ↦ Matrix.of fun p k ↦ ∑ r : Fin n, ∑ s : Fin n, X r s p * Y s r k
      map_add' := fun Y₁ Y₂ ↦ by
        ext p k
        simp [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by
        ext p k
        simp [Matrix.of_apply, mul_left_comm, Finset.mul_sum] }
  map_add' X₁ X₂ := by
    ext Y p k
    simp [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext Y p k
    simp [Matrix.of_apply, mul_assoc, Finset.mul_sum]

/-- Frobenius-type matrix-valued bilinear form `γ(X, Y)_{pk} = ∑_{r,s} X_{rsp} Y_{rsk}` on `𝒞_n`
(`abramov.tex`, line 480, Eq. (37)). -/
def cubicGamma (n : ℕ) : CubicMatrix n →ₗ[ℂ] CubicMatrix n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X :=
    { toFun := fun Y ↦ Matrix.of fun p k ↦ ∑ r : Fin n, ∑ s : Fin n, X r s p * Y r s k
      map_add' := fun Y₁ Y₂ ↦ by
        ext p k
        simp [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by
        ext p k
        simp [Matrix.of_apply, mul_left_comm, Finset.mul_sum] }
  map_add' X₁ X₂ := by
    ext Y p k
    simp [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext Y p k
    simp [Matrix.of_apply, mul_assoc, Finset.mul_sum]

/-- Third-index slice `X_{(p)} = (X_{ijp})` as an `n × n` square matrix (`abramov.tex`, line 495).
-/
def cubicSlice {n : ℕ} (X : CubicMatrix n) (p : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ X i j p

/-- Slice trace formula `β(X, Y)_{pk} = Tr(X_{(p)} Y_{(k)})` (`abramov.tex`, line 497). -/
theorem cubicBeta_eq_trace {n : ℕ} (X Y : CubicMatrix n) (p k : Fin n) :
    cubicBeta n X Y p k = Matrix.trace (cubicSlice X p * cubicSlice Y k) := by
  simp [cubicBeta, cubicSlice, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Slice Frobenius formula `γ(X, Y)_{pk} = ∑_{r,s} (X_{(p)})_{rs} (Y_{(k)})_{rs}`
(`abramov.tex`, line 498). -/
theorem cubicGamma_eq_frob {n : ℕ} (X Y : CubicMatrix n) (p k : Fin n) :
    cubicGamma n X Y p k = ∑ r : Fin n, ∑ s : Fin n, cubicSlice X p r s * cubicSlice Y k r s := by
  simp [cubicGamma, cubicSlice, Matrix.of_apply]

private theorem sum_five_reindex {n : ℕ}
    (f g : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ)
    (e : (((Fin n × Fin n) × Fin n) × Fin n) × Fin n ≃
      (((Fin n × Fin n) × Fin n) × Fin n) × Fin n)
    (he : ∀ t, g t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2 =
      f (e t).1.1.1.1 (e t).1.1.1.2 (e t).1.1.2 (e t).1.2 (e t).2) :
    (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n, f r s m i j) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ k : Fin n, g a b c d k := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  symm
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  exact (Finset.sum_congr rfl fun t _ ↦ he t).trans
    (Equiv.sum_comp e fun t ↦ f t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2)

private theorem sum_five_perm {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n, f r s m i j) =
      ∑ j : Fin n, ∑ i : Fin n, ∑ m : Fin n, ∑ r : Fin n, ∑ s : Fin n, f r s m i j :=
  sum_five_reindex f (fun j i m r s ↦ f r s m i j)
    { toFun := fun t ↦ ((((t.1.2, t.2), t.1.1.2), t.1.1.1.2), t.1.1.1.1)
      invFun := fun t ↦ ((((t.2, t.1.2), t.1.1.2), t.1.1.1.1), t.1.1.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ rfl)

private theorem sum_five_cyc3 {n : ℕ} (g : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n, g m i j r s) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g a b c d e :=
  sum_five_reindex (fun r s m i j ↦ g m i j r s) g
    { toFun := fun u ↦ ((((u.1.2, u.2), u.1.1.1.1), u.1.1.1.2), u.1.1.2)
      invFun := fun t ↦ ((((t.1.1.2, t.1.2), t.2), t.1.1.1.1), t.1.1.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ rfl)

private theorem sum_five_swap2 {n : ℕ} (g : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n, g i j m r s) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ e : Fin n, g a b c d e :=
  sum_five_reindex (fun r s m i j ↦ g i j m r s) g
    { toFun := fun t ↦ ((((t.1.2, t.2), t.1.1.2), t.1.1.1.1), t.1.1.1.2)
      invFun := fun t ↦ ((((t.1.2, t.2), t.1.1.2), t.1.1.1.1), t.1.1.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ rfl)

/-- `cubicBeta` satisfies Eq. (30) (`BetaSemiheapCond`, `abramov.tex`, lines 484–491). -/
theorem cubicBeta_semiheapCond (n : ℕ) : BetaSemiheapCond (cubicActR n) (cubicBeta n) := by
  intro U V Y Z
  refine ⟨?_, ?_⟩ <;> ext p k
  · dsimp only [cubicBeta, cubicActR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hL :
        (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          U r s m * (Z i j m * Y j i p) * V s r k) =
        ∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          Y j i p * (Z i j m * (U r s m * V s r k)) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL]
    exact sum_five_perm (fun r s m i j ↦ Y j i p * (Z i j m * (U r s m * V s r k)))
  · dsimp only [cubicBeta, cubicActR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← sum_five_cyc3 (fun a b c d e ↦ Y d e p * Z e d a * (U b c a * V c b k))]
    simp only [mul_assoc]

/-- `cubicGamma` satisfies Eq. (30) (`BetaSemiheapCond`, `abramov.tex`, line 482). -/
theorem cubicGamma_semiheapCond (n : ℕ) : BetaSemiheapCond (cubicActR n) (cubicGamma n) := by
  intro U V Y Z
  refine ⟨?_, ?_⟩ <;> ext p k
  · dsimp only [cubicGamma, cubicActR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hL :
        (∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          U r s m * (Z i j m * Y i j p) * V r s k) =
        ∑ r : Fin n, ∑ s : Fin n, ∑ m : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          Y i j p * (Z i j m * (U r s m * V r s k)) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL]
    exact sum_five_swap2 (fun a b c d e ↦ Y a b p * (Z a b c * (U d e c * V d e k)))
  · dsimp only [cubicGamma, cubicActR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← sum_five_cyc3 (fun a b c d e ↦ Y d e p * Z d e a * (U b c a * V b c k))]
    simp only [mul_assoc]

/-- Second-kind associative ternary algebra `(𝒞_n, β)` (`abramov.tex`, line 493). -/
@[instance_reducible]
def cubicBetaTernaryMul_semiheap (n : ℕ) : Semiheap (CubicMatrix n) :=
  betaTernaryMul_semiheap (cubicActR n) cubicActR_mul (cubicBeta n) (cubicBeta_semiheapCond n)

/-- Second-kind associative ternary algebra `(𝒞_n, γ)` (`abramov.tex`, line 493). -/
@[instance_reducible]
def cubicGammaTernaryMul_semiheap (n : ℕ) : Semiheap (CubicMatrix n) :=
  betaTernaryMul_semiheap (cubicActR n) cubicActR_mul (cubicGamma n) (cubicGamma_semiheapCond n)

/-- Ternary `ω`-Lie algebra `(𝒞_n, β)` (`abramov.tex`, line 502). -/
theorem cubicBetaTernaryLie (n : ℕ) {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieAlgebra ω (TernaryCommBracket ω (CubicMatrix n)) _ _
      (@TernaryCommBracket.instTernar ω (CubicMatrix n) _ _
        (cubicBetaTernaryMul_semiheap n).toTernar)
      (@TernaryCommBracket.instTernaryAlgebra ω (CubicMatrix n) _ _
        (cubicBetaTernaryMul_semiheap n).toTernar
        (betaTernaryMul_ternaryAlgebra (cubicActR n) (cubicBeta n))) := by
  let : Semiheap (CubicMatrix n) := cubicBetaTernaryMul_semiheap n
  let : TernaryAlgebra (CubicMatrix n) :=
    betaTernaryMul_ternaryAlgebra (cubicActR n) (cubicBeta n)
  exact TernaryCommBracket.toTernaryLieAlgebraOfSemiheap hω (CubicMatrix n)

/-- Ternary `ω`-Lie algebra `(𝒞_n, γ)` (`abramov.tex`, line 502). -/
theorem cubicGammaTernaryLie (n : ℕ) {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieAlgebra ω (TernaryCommBracket ω (CubicMatrix n)) _ _
      (@TernaryCommBracket.instTernar ω (CubicMatrix n) _ _
        (cubicGammaTernaryMul_semiheap n).toTernar)
      (@TernaryCommBracket.instTernaryAlgebra ω (CubicMatrix n) _ _
        (cubicGammaTernaryMul_semiheap n).toTernar
        (betaTernaryMul_ternaryAlgebra (cubicActR n) (cubicGamma n))) := by
  let : Semiheap (CubicMatrix n) := cubicGammaTernaryMul_semiheap n
  let : TernaryAlgebra (CubicMatrix n) :=
    betaTernaryMul_ternaryAlgebra (cubicActR n) (cubicGamma n)
  exact TernaryCommBracket.toTernaryLieAlgebraOfSemiheap hω (CubicMatrix n)

/-! #### Partial traces and the 2-dimensional subalgebra $\mathfrak{T}_2$ (`abramov.tex`,
lines 506–606) -/

/-- Partial trace over the first two indices: `∑_i X_{iij}` (`abramov.tex`, line 506). -/
def cubicTrace₁₂ {n : ℕ} (X : CubicMatrix n) (j : Fin n) : ℂ :=
  ∑ i : Fin n, X i i j

/-- Partial trace over the first and third indices: `∑_i X_{iji}` (`abramov.tex`, line 506). -/
def cubicTrace₁₃ {n : ℕ} (X : CubicMatrix n) (j : Fin n) : ℂ :=
  ∑ i : Fin n, X i j i

/-- Partial trace over the last two indices: `∑_i X_{jii}` (`abramov.tex`, line 506). -/
def cubicTrace₂₃ {n : ℕ} (X : CubicMatrix n) (j : Fin n) : ℂ :=
  ∑ i : Fin n, X j i i

/-- A cubic matrix is traceless if all three partial traces vanish (`abramov.tex`, line 508). -/
def IsTracelessCubic {n : ℕ} (X : CubicMatrix n) : Prop :=
  (∀ j : Fin n, cubicTrace₁₂ X j = 0) ∧
    (∀ j : Fin n, cubicTrace₁₃ X j = 0) ∧
    (∀ j : Fin n, cubicTrace₂₃ X j = 0)

/-- **Eq. (38) of Abramov (`abramov.tex`, line 512)**: a cubic matrix `X` of order `2` is traceless
iff `X_{110} = X_{101} = X_{011} = -X_{000}` and `X_{001} = X_{010} = X_{100} = -X_{111}` (0-based).
-/
theorem isTracelessCubic_two_iff (X : CubicMatrix 2) :
    IsTracelessCubic X ↔
      X 1 1 0 = -X 0 0 0 ∧ X 1 0 1 = -X 0 0 0 ∧ X 0 1 1 = -X 0 0 0 ∧
        X 0 0 1 = -X 1 1 1 ∧ X 0 1 0 = -X 1 1 1 ∧ X 1 0 0 = -X 1 1 1 := by
  constructor
  · rintro ⟨h12, h13, h23⟩
    have t12_0 : X 0 0 0 + X 1 1 0 = 0 := by simpa [cubicTrace₁₂, Fin.sum_univ_two] using h12 0
    have t12_1 : X 0 0 1 + X 1 1 1 = 0 := by simpa [cubicTrace₁₂, Fin.sum_univ_two] using h12 1
    have t13_0 : X 0 0 0 + X 1 0 1 = 0 := by simpa [cubicTrace₁₃, Fin.sum_univ_two] using h13 0
    have t13_1 : X 0 1 0 + X 1 1 1 = 0 := by simpa [cubicTrace₁₃, Fin.sum_univ_two] using h13 1
    have t23_0 : X 0 0 0 + X 0 1 1 = 0 := by simpa [cubicTrace₂₃, Fin.sum_univ_two] using h23 0
    have t23_1 : X 1 0 0 + X 1 1 1 = 0 := by simpa [cubicTrace₂₃, Fin.sum_univ_two] using h23 1
    exact ⟨eq_neg_of_add_eq_zero_right t12_0, eq_neg_of_add_eq_zero_right t13_0,
      eq_neg_of_add_eq_zero_right t23_0, eq_neg_of_add_eq_zero_left t12_1,
      eq_neg_of_add_eq_zero_left t13_1, eq_neg_of_add_eq_zero_left t23_1⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;>
      simp [cubicTrace₁₂, cubicTrace₁₃, cubicTrace₂₃, Fin.sum_univ_two, h1, h2, h3, h4, h5, h6]

/-- Subspace `𝔗_2` of traceless cubic matrices of order `2` (`abramov.tex`, line 508). -/
def tracelessCubicSubmodule : Submodule ℂ (CubicMatrix 2) where
  carrier := {X | IsTracelessCubic X}
  zero_mem' := ⟨fun _ ↦ by simp [cubicTrace₁₂], fun _ ↦ by simp [cubicTrace₁₃],
    fun _ ↦ by simp [cubicTrace₂₃]⟩
  add_mem' {X Y} hX hY := by
    have hX' : IsTracelessCubic X := hX
    have hY' : IsTracelessCubic Y := hY
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hX'.1 j; have h2 := hY'.1 j; unfold cubicTrace₁₂ at h1 h2
      simp only [cubicTrace₁₂, Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
    · have h1 := hX'.2.1 j; have h2 := hY'.2.1 j; unfold cubicTrace₁₃ at h1 h2
      simp only [cubicTrace₁₃, Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
    · have h1 := hX'.2.2 j; have h2 := hY'.2.2 j; unfold cubicTrace₂₃ at h1 h2
      simp only [cubicTrace₂₃, Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  smul_mem' c {X} hX := by
    have hX' : IsTracelessCubic X := hX
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hX'.1 j; unfold cubicTrace₁₂ at h1
      simp only [cubicTrace₁₂, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
    · have h1 := hX'.2.1 j; unfold cubicTrace₁₃ at h1
      simp only [cubicTrace₁₃, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
    · have h1 := hX'.2.2 j; unfold cubicTrace₂₃ at h1
      simp only [cubicTrace₂₃, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]

/-- First cube-diagram generator `E₁` (`abramov.tex`, lines 543–566):
`E₁(0,0,0) = 1`, `E₁(1,1,0) = E₁(1,0,1) = E₁(0,1,1) = -1`, and `0` elsewhere. -/
def cubicE₁ : CubicMatrix 2 := fun i j k ↦
  if (i, j, k) = (0, 0, 0) then 1
  else if (i, j, k) = (1, 1, 0) ∨ (i, j, k) = (1, 0, 1) ∨ (i, j, k) = (0, 1, 1) then -1
  else 0

/-- Second cube-diagram generator `E₂` (`abramov.tex`, lines 569–591):
`E₂(1,1,1) = 1`, `E₂(0,0,1) = E₂(0,1,0) = E₂(1,0,0) = -1`, and `0` elsewhere. -/
def cubicE₂ : CubicMatrix 2 := fun i j k ↦
  if (i, j, k) = (1, 1, 1) then 1
  else if (i, j, k) = (0, 0, 1) ∨ (i, j, k) = (0, 1, 0) ∨ (i, j, k) = (1, 0, 0) then -1
  else 0

/-- Normalized generator `F₁ = -(i / (2√2)) E₁` of `𝔗_2` (`abramov.tex`, line 542). -/
noncomputable def cubicF₁ : CubicMatrix 2 :=
  -(Complex.I / (2 * (Real.sqrt 2 : ℂ))) • cubicE₁

/-- Normalized generator `F₂ = -(i / (2√2)) E₂` of `𝔗_2` (`abramov.tex`, line 542). -/
noncomputable def cubicF₂ : CubicMatrix 2 :=
  -(Complex.I / (2 * (Real.sqrt 2 : ℂ))) • cubicE₂

theorem cubicE₁_mem_traceless : cubicE₁ ∈ tracelessCubicSubmodule := by
  change IsTracelessCubic cubicE₁
  rw [isTracelessCubic_two_iff]
  simp [cubicE₁]

theorem cubicE₂_mem_traceless : cubicE₂ ∈ tracelessCubicSubmodule := by
  change IsTracelessCubic cubicE₂
  rw [isTracelessCubic_two_iff]
  simp [cubicE₂]

theorem cubicF₁_mem_traceless : cubicF₁ ∈ tracelessCubicSubmodule :=
  tracelessCubicSubmodule.smul_mem _ cubicE₁_mem_traceless

theorem cubicF₂_mem_traceless : cubicF₂ ∈ tracelessCubicSubmodule :=
  tracelessCubicSubmodule.smul_mem _ cubicE₂_mem_traceless

private theorem normFactor_ne_zero :
    -(Complex.I / (2 * (Real.sqrt 2 : ℂ))) ≠ 0 := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  simp [Complex.I_ne_zero, hsqrt]

/-- Explicit 2-element basis `(F₁, F₂)` of `𝔗_2` (`abramov.tex`, line 542). -/
noncomputable def tracelessCubicBasis : Module.Basis (Fin 2) ℂ tracelessCubicSubmodule :=
  Module.Basis.mk
    (v := ![⟨cubicF₁, cubicF₁_mem_traceless⟩, ⟨cubicF₂, cubicF₂_mem_traceless⟩])
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h000 := congrFun₃ (congrArg Subtype.val hc) 0 0 0
      have h111 := congrFun₃ (congrArg Subtype.val hc) 1 1 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cubicF₁, cubicF₂, cubicE₁, cubicE₂] at h000 h111
      norm_num at h000 h111
      fin_cases i <;> assumption)
    (by
      rintro ⟨X, hX⟩ _
      rcases (isTracelessCubic_two_iff X).mp hX with ⟨h1, h2, h3, h4, h5, h6⟩
      let α : ℂ := -(Complex.I / (2 * (Real.sqrt 2 : ℂ)))
      have hα : α ≠ 0 := normFactor_ne_zero
      have hdecomp : (⟨X, hX⟩ : tracelessCubicSubmodule) =
          (X 0 0 0 * α⁻¹) • ⟨cubicF₁, cubicF₁_mem_traceless⟩ +
            (X 1 1 1 * α⁻¹) • ⟨cubicF₂, cubicF₂_mem_traceless⟩ := by
        ext i j k
        simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cubicF₁, cubicF₂]
        change X i j k = (X 0 0 0 * α⁻¹) * (α * cubicE₁ i j k) +
          (X 1 1 1 * α⁻¹) * (α * cubicE₂ i j k)
        have hcancel : ∀ z : ℂ, z * α⁻¹ * α = z := fun z ↦ by
          rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [cubicE₁, cubicE₂, h1, h2, h3, h4, h5, h6, hcancel]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩)

/-- **Dimension of `𝔗_2`** (`abramov.tex`, line 508): `dim_ℂ 𝔗_2 = 2`. -/
theorem finrank_tracelessCubicSubmodule : Module.finrank ℂ tracelessCubicSubmodule = 2 := by
  rw [Module.finrank_eq_card_basis tracelessCubicBasis, Fintype.card_fin]

/-- Explicit entrywise formula for the ternary `ω`-commutator on `(𝒞_2, β)` (`abramov.tex`,
lines 596–599). -/
theorem cubicBeta_ternaryComm_apply (ω : ℂ) (X Y Z : CubicMatrix 2) (i j k : Fin 2) :
    @ternaryComm (CubicMatrix 2) _ _ (cubicBetaTernaryMul_semiheap 2).toTernar ω X Y Z i j k =
      ∑ l : Fin 2, ∑ n : Fin 2, ∑ m : Fin 2,
        (X i j l * Y n m l * Z m n k + ω * (Y i j l * Z n m l * X m n k) +
          star ω * (Z i j l * X n m l * Y m n k) +
          Z i j l * Y n m l * X m n k + star ω * (Y i j l * X n m l * Z m n k) +
          ω * (X i j l * Z n m l * Y m n k)) := by
  rw [@ternaryComm_def (CubicMatrix 2) _ _ (cubicBetaTernaryMul_semiheap 2).toTernar]
  dsimp only [Ternar.br, Semiheap.toTernar, cubicBetaTernaryMul_semiheap,
    betaTernaryMul_semiheap, betaTernaryMul, cubicBeta, cubicActR,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Closure of `𝔗_2` (`abramov.tex`, line 508)**: the ternary `ω`-commutator in `(𝒞_2, β)` of
three traceless cubic matrices of order `2` is again traceless. -/
theorem ternaryComm_cubicBeta_mem_traceless (ω : ℂ) {X Y Z : CubicMatrix 2}
    (hX : X ∈ tracelessCubicSubmodule) (hY : Y ∈ tracelessCubicSubmodule)
    (hZ : Z ∈ tracelessCubicSubmodule) :
    @ternaryComm (CubicMatrix 2) _ _ (cubicBetaTernaryMul_semiheap 2).toTernar ω X Y Z ∈
      tracelessCubicSubmodule := by
  rcases (isTracelessCubic_two_iff X).mp hX with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rcases (isTracelessCubic_two_iff Y).mp hY with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  rcases (isTracelessCubic_two_iff Z).mp hZ with ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩
  change IsTracelessCubic _
  rw [isTracelessCubic_two_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [cubicBeta_ternaryComm_apply, Fin.sum_univ_two,
      hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, hz1, hz2, hz3, hz4, hz5, hz6];
     ring)

/-- `ℂ`-trilinearity (`TernaryAlgebra`) of the induced bracket on `𝔗_2`. -/
theorem tracelessCubicTernaryAlgebra (ω : ℂ) :
    @TernaryAlgebra tracelessCubicSubmodule _ _
      ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _
          (cubicBetaTernaryMul_semiheap 2).toTernar ω X.1 Y.1 Z.1,
        ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩ := by
  let instT : Ternar (CubicMatrix 2) := (cubicBetaTernaryMul_semiheap 2).toTernar
  let instTA : TernaryAlgebra (CubicMatrix 2) :=
    betaTernaryMul_ternaryAlgebra (cubicActR 2) (cubicBeta 2)
  exact @TernaryAlgebra.mk tracelessCubicSubmodule _ _
    ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _ instT ω X.1 Y.1 Z.1,
      ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩
    (fun X₁ X₂ Y Z ↦
      Subtype.ext (@add_ternaryComm (CubicMatrix 2) _ _ instT instTA ω X₁.1 X₂.1 Y.1 Z.1))
    (fun X Y₁ Y₂ Z ↦
      Subtype.ext (@ternaryComm_add_mid (CubicMatrix 2) _ _ instT instTA ω X.1 Y₁.1 Y₂.1 Z.1))
    (fun X Y Z₁ Z₂ ↦
      Subtype.ext (@ternaryComm_add (CubicMatrix 2) _ _ instT instTA ω X.1 Y.1 Z₁.1 Z₂.1))
    (fun c X Y Z ↦
      Subtype.ext (@smul_ternaryComm (CubicMatrix 2) _ _ instT instTA ω c X.1 Y.1 Z.1))
    (fun c X Y Z ↦
      Subtype.ext (@ternaryComm_smul_mid (CubicMatrix 2) _ _ instT instTA ω c X.1 Y.1 Z.1))
    (fun c X Y Z ↦
      Subtype.ext (@ternaryComm_smul (CubicMatrix 2) _ _ instT instTA ω c X.1 Y.1 Z.1))

/-- Induced ternary `ω`-Lie algebra structure on the 2D subspace `𝔗_2` (`abramov.tex`, line 508).
-/
theorem tracelessCubicTernaryLie {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieAlgebra ω tracelessCubicSubmodule _ _
      ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _
          (cubicBetaTernaryMul_semiheap 2).toTernar ω X.1 Y.1 Z.1,
        ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩
      (tracelessCubicTernaryAlgebra ω) := by
  have L := cubicBetaTernaryLie 2 hω
  let instT : Ternar (CubicMatrix 2) := (cubicBetaTernaryMul_semiheap 2).toTernar
  let instTC : Ternar (TernaryCommBracket ω (CubicMatrix 2)) :=
    @TernaryCommBracket.instTernar ω (CubicMatrix 2) _ _ instT
  let instTCA : TernaryAlgebra (TernaryCommBracket ω (CubicMatrix 2)) :=
    @TernaryCommBracket.instTernaryAlgebra ω (CubicMatrix 2) _ _ instT
      (betaTernaryMul_ternaryAlgebra (cubicActR 2) (cubicBeta 2))
  let instSub : Ternar tracelessCubicSubmodule :=
    ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _ instT ω X.1 Y.1 Z.1,
      ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩
  exact @TernaryLieAlgebra.mk ω tracelessCubicSubmodule _ _ instSub
    (tracelessCubicTernaryAlgebra ω)
    (fun X Y Z ↦
      Subtype.ext (congrArg TernaryCommBracket.val
        (@TernaryLieAlgebra.br_cyclic ω (TernaryCommBracket ω (CubicMatrix 2)) _ _
          instTC instTCA L ⟨X.1⟩ ⟨Y.1⟩ ⟨Z.1⟩)))
    (fun a ↦ by
      have hval : (@bracketOmegaPoly tracelessCubicSubmodule _ instSub a).1 =
          (@bracketOmegaPoly (TernaryCommBracket ω (CubicMatrix 2)) _ instTC
            (fun i ↦ (⟨(a i).1⟩ : TernaryCommBracket ω (CubicMatrix 2)))).val := by
        rw [bracketOmegaPoly_def, bracketOmegaPoly_def]
        have hsum : ∀ s : Finset ga15Subgroup,
            (∑ ρ ∈ s, permDoubleBr instSub.br ρ.1 a).1 =
              (∑ ρ ∈ s, permDoubleBr instTC.br ρ.1
                (fun i ↦ (⟨(a i).1⟩ : TernaryCommBracket ω (CubicMatrix 2)))).val := by
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            exact congrArg₂ (· + ·) rfl ih
        exact hsum Finset.univ
      have h0 := congrArg TernaryCommBracket.val
        (@TernaryLieAlgebra.ga15_id ω (TernaryCommBracket ω (CubicMatrix 2)) _ _
          instTC instTCA L (fun i ↦ (⟨(a i).1⟩ : TernaryCommBracket ω (CubicMatrix 2))))
      exact Subtype.ext (hval.trans h0))

/-- **Eq. (39) of Abramov (`abramov.tex`, line 603)**: the generators `F₁, F₂` of `𝔗_2` satisfy
`[F₁, F₂, F₁] = F₂` and `[F₂, F₁, F₂] = F₁`. -/
theorem cubicF_relations {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    let br := @ternaryComm (CubicMatrix 2) _ _ (cubicBetaTernaryMul_semiheap 2).toTernar ω
    br cubicF₁ cubicF₂ cubicF₁ = cubicF₂ ∧ br cubicF₂ cubicF₁ cubicF₂ = cubicF₁ := by
  dsimp only
  let α : ℂ := -(Complex.I / (2 * (Real.sqrt 2 : ℂ)))
  have hα3 : (-8 : ℂ) * α ^ 3 = α := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    calc (-8 : ℂ) * α ^ 3
        = 8 * Complex.I ^ 3 / (8 * (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) := by
            dsimp only [α]; ring
      _ = -(Complex.I / (2 * (Real.sqrt 2 : ℂ))) := by
            rw [hI3, hsq]; ring
  have homega_sum : ω + star ω = -1 := hω.add_star
  let instT : Ternar (CubicMatrix 2) := (cubicBetaTernaryMul_semiheap 2).toTernar
  let instTA : TernaryAlgebra (CubicMatrix 2) :=
    betaTernaryMul_ternaryAlgebra (cubicActR 2) (cubicBeta 2)
  have hE121 : @ternaryComm (CubicMatrix 2) _ _ instT ω cubicE₁ cubicE₂ cubicE₁ =
      (-8 : ℂ) • cubicE₂ := by
    ext i j k
    simp only [cubicBeta_ternaryComm_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      cubicE₁, cubicE₂]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;>
      simp only [starRingEnd_apply] <;>
      first | linear_combination (4 : ℂ) * homega_sum |
        linear_combination (-4 : ℂ) * homega_sum
  have hE212 : @ternaryComm (CubicMatrix 2) _ _ instT ω cubicE₂ cubicE₁ cubicE₂ =
      (-8 : ℂ) • cubicE₁ := by
    ext i j k
    simp only [cubicBeta_ternaryComm_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      cubicE₁, cubicE₂]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;>
      simp only [starRingEnd_apply] <;>
      first | linear_combination (4 : ℂ) * homega_sum |
        linear_combination (-4 : ℂ) * homega_sum
  constructor
  · calc @ternaryComm (CubicMatrix 2) _ _ instT ω cubicF₁ cubicF₂ cubicF₁
        = @ternaryComm (CubicMatrix 2) _ _ instT ω (α • cubicE₁) (α • cubicE₂) (α • cubicE₁) :=
            rfl
      _ = (α * α * α) • @ternaryComm (CubicMatrix 2) _ _ instT ω cubicE₁ cubicE₂ cubicE₁ := by
          rw [@smul_ternaryComm (CubicMatrix 2) _ _ instT instTA,
            @ternaryComm_smul_mid (CubicMatrix 2) _ _ instT instTA,
            @ternaryComm_smul (CubicMatrix 2) _ _ instT instTA, smul_smul, smul_smul]
      _ = ((-8 : ℂ) * α ^ 3) • cubicE₂ := by
          rw [hE121, smul_smul]; congr 1; ring
      _ = cubicF₂ := by rw [hα3]; rfl
  · calc @ternaryComm (CubicMatrix 2) _ _ instT ω cubicF₂ cubicF₁ cubicF₂
        = @ternaryComm (CubicMatrix 2) _ _ instT ω (α • cubicE₂) (α • cubicE₁) (α • cubicE₂) :=
            rfl
      _ = (α * α * α) • @ternaryComm (CubicMatrix 2) _ _ instT ω cubicE₂ cubicE₁ cubicE₂ := by
          rw [@smul_ternaryComm (CubicMatrix 2) _ _ instT instTA,
            @ternaryComm_smul_mid (CubicMatrix 2) _ _ instT instTA,
            @ternaryComm_smul (CubicMatrix 2) _ _ instT instTA, smul_smul, smul_smul]
      _ = ((-8 : ℂ) * α ^ 3) • cubicE₁ := by
          rw [hE212, smul_smul]; congr 1; ring
      _ = cubicF₁ := by rw [hα3]; rfl

/-- Isomorphism builder between two 2-dimensional ternary `ω`-Lie algebras spanned by bases
satisfying the canonical `𝔐_{1,2}` relations `⁅e₀, e₁, e₀⁆ = e₁`, `⁅e₁, e₀, e₁⁆ = e₀`. -/
noncomputable def twoGenTernaryLieEquiv {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {T₁ T₂ : Type*} [AddCommGroup T₁] [Module ℂ T₁] [Ternar T₁] [TernaryAlgebra T₁]
    [TernaryLieAlgebra ω T₁] [AddCommGroup T₂] [Module ℂ T₂] [Ternar T₂] [TernaryAlgebra T₂]
    [TernaryLieAlgebra ω T₂]
    (b₁ : Module.Basis (Fin 2) ℂ T₁) (b₂ : Module.Basis (Fin 2) ℂ T₂)
    (hrel₁ : ⁅b₁ 0, b₁ 1, b₁ 0⁆ = b₁ 1 ∧ ⁅b₁ 1, b₁ 0, b₁ 1⁆ = b₁ 0)
    (hrel₂ : ⁅b₂ 0, b₂ 1, b₂ 0⁆ = b₂ 1 ∧ ⁅b₂ 1, b₂ 0, b₂ 1⁆ = b₂ 0) :
    TernaryLieEquiv ω T₁ T₂ := by
  let eLin : T₁ ≃ₗ[ℂ] T₂ := b₁.repr.trans b₂.repr.symm
  have hb0 : eLin (b₁ 0) = b₂ 0 := by simp [eLin]
  have hb1 : eLin (b₁ 1) = b₂ 1 := by simp [eLin]
  have hbasis_br : ∀ i j k : Fin 2,
      eLin ⁅b₁ i, b₁ j, b₁ k⁆ = ⁅eLin (b₁ i), eLin (b₁ j), eLin (b₁ k)⁆ := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simp only [Fin.zero_eta, hb0, TernaryLieAlgebra.br_self (ω := ω) hω, map_zero]
    · have hL : ⁅b₁ 0, b₁ 0, b₁ 1⁆ = ω • b₁ 1 := by
        calc ⁅b₁ 0, b₁ 0, b₁ 1⁆ = ω • ⁅b₁ 0, b₁ 1, b₁ 0⁆ :=
              TernaryLieAlgebra.cyclic (ω := ω) (b₁ 0) (b₁ 0) (b₁ 1)
          _ = ω • b₁ 1 := by rw [hrel₁.1]
      have hR : ⁅b₂ 0, b₂ 0, b₂ 1⁆ = ω • b₂ 1 := by
        calc ⁅b₂ 0, b₂ 0, b₂ 1⁆ = ω • ⁅b₂ 0, b₂ 1, b₂ 0⁆ :=
              TernaryLieAlgebra.cyclic (ω := ω) (b₂ 0) (b₂ 0) (b₂ 1)
          _ = ω • b₂ 1 := by rw [hrel₂.1]
      simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hL, hR, map_smul]
    · simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hrel₁.1, hrel₂.1]
    · have hL : ⁅b₁ 0, b₁ 1, b₁ 1⁆ = star ω • b₁ 0 := by
        calc ⁅b₁ 0, b₁ 1, b₁ 1⁆ = star ω • ⁅b₁ 1, b₁ 0, b₁ 1⁆ :=
              TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b₁ 0) (b₁ 1) (b₁ 1)
          _ = star ω • b₁ 0 := by rw [hrel₁.2]
      have hR : ⁅b₂ 0, b₂ 1, b₂ 1⁆ = star ω • b₂ 0 := by
        calc ⁅b₂ 0, b₂ 1, b₂ 1⁆ = star ω • ⁅b₂ 1, b₂ 0, b₂ 1⁆ :=
              TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b₂ 0) (b₂ 1) (b₂ 1)
          _ = star ω • b₂ 0 := by rw [hrel₂.2]
      simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hL, hR, map_smul]
    · have hL : ⁅b₁ 1, b₁ 0, b₁ 0⁆ = star ω • b₁ 1 := by
        calc ⁅b₁ 1, b₁ 0, b₁ 0⁆ = star ω • ⁅b₁ 0, b₁ 1, b₁ 0⁆ :=
              TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b₁ 1) (b₁ 0) (b₁ 0)
          _ = star ω • b₁ 1 := by rw [hrel₁.1]
      have hR : ⁅b₂ 1, b₂ 0, b₂ 0⁆ = star ω • b₂ 1 := by
        calc ⁅b₂ 1, b₂ 0, b₂ 0⁆ = star ω • ⁅b₂ 0, b₂ 1, b₂ 0⁆ :=
              TernaryLieAlgebra.cyclic_twice (ω := ω) hω (b₂ 1) (b₂ 0) (b₂ 0)
          _ = star ω • b₂ 1 := by rw [hrel₂.1]
      simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hL, hR, map_smul]
    · simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hrel₁.2, hrel₂.2]
    · have hL : ⁅b₁ 1, b₁ 1, b₁ 0⁆ = ω • b₁ 0 := by
        calc ⁅b₁ 1, b₁ 1, b₁ 0⁆ = ω • ⁅b₁ 1, b₁ 0, b₁ 1⁆ :=
              TernaryLieAlgebra.cyclic (ω := ω) (b₁ 1) (b₁ 1) (b₁ 0)
          _ = ω • b₁ 0 := by rw [hrel₁.2]
      have hR : ⁅b₂ 1, b₂ 1, b₂ 0⁆ = ω • b₂ 0 := by
        calc ⁅b₂ 1, b₂ 1, b₂ 0⁆ = ω • ⁅b₂ 1, b₂ 0, b₂ 1⁆ :=
              TernaryLieAlgebra.cyclic (ω := ω) (b₂ 1) (b₂ 1) (b₂ 0)
          _ = ω • b₂ 0 := by rw [hrel₂.2]
      simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hL, hR, map_smul]
    · simp only [Fin.mk_one, hb1, TernaryLieAlgebra.br_self (ω := ω) hω, map_zero]
  refine TernaryLieEquiv.ofLinearEquiv eLin fun X Y Z ↦ ?_
  have hX : X = ∑ i : Fin 2, b₁.repr X i • b₁ i := (b₁.sum_repr X).symm
  have hY : Y = ∑ j : Fin 2, b₁.repr Y j • b₁ j := (b₁.sum_repr Y).symm
  have hZ : Z = ∑ k : Fin 2, b₁.repr Z k • b₁ k := (b₁.sum_repr Z).symm
  rw [hX, hY, hZ]
  simp only [sum_br, br_sum_mid, br_sum, smul_br, br_smul_mid, br_smul,
    map_sum, map_smul, hbasis_br]

/-- **Isomorphism `𝔗_2 ≃ 𝔐_{1,2}` (`abramov.tex`, line 606)**: the 2-dimensional ternary `ω`-Lie
algebra `𝔗_2` of traceless second-order cubic matrices is isomorphic to the 2-dimensional
row-vector ternary `ω`-Lie algebra `𝔐_{1,2}` via `F₁ ↦ e₀, F₂ ↦ e₁`. -/
noncomputable def tracelessCubicEquivVecTwo {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @TernaryLieEquiv ω tracelessCubicSubmodule (Fin 2 → ℂ) _ _
      ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _
          (cubicBetaTernaryMul_semiheap 2).toTernar ω X.1 Y.1 Z.1,
        ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩
      _ _ ⟨vecCyclicBracket ω⟩ :=
  @twoGenTernaryLieEquiv ω hω tracelessCubicSubmodule (Fin 2 → ℂ) _ _
    ⟨fun X Y Z ↦ ⟨@ternaryComm (CubicMatrix 2) _ _
        (cubicBetaTernaryMul_semiheap 2).toTernar ω X.1 Y.1 Z.1,
      ternaryComm_cubicBeta_mem_traceless ω X.2 Y.2 Z.2⟩⟩
    (tracelessCubicTernaryAlgebra ω)
    (tracelessCubicTernaryLie hω)
    _ _ ⟨vecCyclicBracket ω⟩
    (vecCyclicBracket_ternaryAlgebra 2 hω)
    (vecCyclicBracket_ternaryLieAlgebra 2 hω)
    tracelessCubicBasis (Pi.basisFun ℂ (Fin 2))
    ⟨by
      have hb0 : tracelessCubicBasis 0 = ⟨cubicF₁, cubicF₁_mem_traceless⟩ := by
        simp [tracelessCubicBasis]
      have hb1 : tracelessCubicBasis 1 = ⟨cubicF₂, cubicF₂_mem_traceless⟩ := by
        simp [tracelessCubicBasis]
      rw [hb0, hb1]
      exact Subtype.ext (cubicF_relations hω).1,
     by
      have hb0 : tracelessCubicBasis 0 = ⟨cubicF₁, cubicF₁_mem_traceless⟩ := by
        simp [tracelessCubicBasis]
      have hb1 : tracelessCubicBasis 1 = ⟨cubicF₂, cubicF₂_mem_traceless⟩ := by
        simp [tracelessCubicBasis]
      rw [hb0, hb1]
      exact Subtype.ext (cubicF_relations hω).2⟩
    ⟨by simp [Pi.basisFun_apply, (vecCyclicBracket_two_relations ω).1],
     by simp [Pi.basisFun_apply, (vecCyclicBracket_two_relations ω).2]⟩

end CubicMatrices

end Papers.arxiv_2503_15919
