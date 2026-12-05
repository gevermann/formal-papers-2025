module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.DegenerationDefs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Classification of Two-Dimensional Complex Evolution Algebras

Complete isomorphism classification of 2-dimensional complex evolution algebras (`[CLOR_14,
Theorem 4.1]`), providing the canonical isomorphism classes underlying Section 4.1 (Theorem 4.5,
Table 2) and Appendix A of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`) under standard Lean
axioms:

- **2-by-2 structure matrix and coordinate API**: `mat2`, `mat2_ext`, `coord2`, `coord2_mul`,
  `coord2_stdBasis`, `stdBasis_repr_eq_coord2`, `vec2`, `coord2_vec2_zero`, `coord2_vec2_one`,
  `ofMatrix2_ext`, and `squareSubmodule_ofMatrix_mu2_1`.
- **Abelian characterization and Table 2 refutation**: `twoDim_abelian_iff_iso_mu2_1` ($A^2 = 0$
  iff $A$ is isomorphic to `OfMatrix (mu2_1 K)`) and `not_iso_table2_nonabelian_mu2_1` showing
  `OfMatrix (mu2_1 ℂ)` is a 2-dimensional complex evolution algebra not isomorphic to any of the
  six non-abelian Table 2 classes.
- **Complete 2-dimensional complex classification**: `twoDim_complex_matrix_classification` and
  `twoDim_complex_classification` partitioning all 2-dimensional complex evolution algebras into
  `mu2_1 ℂ` ($A^2 = 0$) and the six non-abelian Table 2 families `matE1 ℂ`–`matE6 a₄` (with
  $1 - a_2 a_3 \ne 0$ for `matE5 a₂ a₃`).

## Main declarations

- `Papers.arxiv_2512_07002.mat2`, `Papers.arxiv_2512_07002.mat2_ext`
- `Papers.arxiv_2512_07002.coord2`, `Papers.arxiv_2512_07002.coord2_mul`,
  `Papers.arxiv_2512_07002.coord2_stdBasis`, `Papers.arxiv_2512_07002.stdBasis_repr_eq_coord2`,
  `Papers.arxiv_2512_07002.vec2`, `Papers.arxiv_2512_07002.coord2_vec2_zero`,
  `Papers.arxiv_2512_07002.coord2_vec2_one`, `Papers.arxiv_2512_07002.ofMatrix2_ext`
- `Papers.arxiv_2512_07002.squareSubmodule_ofMatrix_mu2_1`,
  `Papers.arxiv_2512_07002.twoDim_abelian_iff_iso_mu2_1`,
  `Papers.arxiv_2512_07002.not_iso_table2_nonabelian_mu2_1`
- `Papers.arxiv_2512_07002.twoDim_complex_matrix_classification`,
  `Papers.arxiv_2512_07002.twoDim_complex_classification`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Section 4.1 opening (`\cite[Theorem~4.1]{CLOR_14}`, line 520) and Table 2
    (`\label{table:inf_def}`, lines 528–603): `twoDim_abelian_iff_iso_mu2_1`,
    `not_iso_table2_nonabelian_mu2_1`, `twoDim_complex_matrix_classification`,
    `twoDim_complex_classification`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-- Explicit $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ on `Fin 2`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] theorem mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by simp [mat2]
@[simp] theorem mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by simp [mat2]
@[simp] theorem mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by simp [mat2]
@[simp] theorem mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by simp [mat2]

/-- Entrywise extensionality for $2 \times 2$ matrices on `Fin 2`. -/
theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- The `i`-th coordinate linear functional `OfMatrix ω →ₗ[R] R` on a $2 \times 2$ matrix
evolution algebra `OfMatrix ω`. -/
def coord2 {R : Type*} [Semiring R] (ω : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    OfMatrix ω →ₗ[R] R :=
  (LinearMap.proj i).comp (ofMatrixEquiv ω).toLinearMap

@[simp] theorem coord2_mul {R : Type*} [CommSemiring R] (ω : Matrix (Fin 2) (Fin 2) R)
    (x y : OfMatrix ω) (j : Fin 2) :
    coord2 ω j (x * y) =
      ω 0 j * (coord2 ω 0 x * coord2 ω 0 y) + ω 1 j * (coord2 ω 1 x * coord2 ω 1 y) := by
  change (x * y) j = _; rw [ofMatrix_mul_apply, Fin.sum_univ_two]; rfl

@[simp] theorem coord2_stdBasis {R : Type*} [CommRing R]
    (ω : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    coord2 ω j (stdBasis ω i) = if j = i then 1 else 0 :=
  stdBasis_apply ω i j

/-- Coordinates in `stdBasis ω` coincide with `coord2 ω`. -/
theorem stdBasis_repr_eq_coord2 {R : Type*} [CommRing R]
    (ω : Matrix (Fin 2) (Fin 2) R) (x : OfMatrix ω) (j : Fin 2) :
    (stdBasis ω).repr x j = coord2 ω j x :=
  stdBasis_repr_apply ω x j

/-- Element of `OfMatrix ω` with first coordinate `a` and second coordinate `b`. -/
def vec2 {R : Type*} [Semiring R] (ω : Matrix (Fin 2) (Fin 2) R) (a b : R) : OfMatrix ω :=
  (ofMatrixEquiv ω).symm fun i ↦ if i = 0 then a else b

@[simp] theorem coord2_vec2_zero {R : Type*} [Semiring R] (ω : Matrix (Fin 2) (Fin 2) R)
    (a b : R) : coord2 ω 0 (vec2 ω a b) = a := by
  change (if (0 : Fin 2) = 0 then a else b) = a; simp

@[simp] theorem coord2_vec2_one {R : Type*} [Semiring R] (ω : Matrix (Fin 2) (Fin 2) R)
    (a b : R) : coord2 ω 1 (vec2 ω a b) = b := by
  change (if (1 : Fin 2) = 0 then a else b) = b; simp

/-- Coordinate extensionality on 2-dimensional matrix evolution algebras `OfMatrix ω`. -/
theorem ofMatrix2_ext {R : Type*} [Semiring R] {ω : Matrix (Fin 2) (Fin 2) R}
    {x y : OfMatrix ω} (h0 : coord2 ω 0 x = coord2 ω 0 y) (h1 : coord2 ω 1 x = coord2 ω 1 y) :
    x = y :=
  (ofMatrixEquiv ω).injective <| funext fun i ↦ by fin_cases i <;> assumption

private theorem ofMatrix2_iso_of_coords {K : Type*} [Field K]
    (ω M : Matrix (Fin 2) (Fin 2) K) {u v w z m₀₀ m₀₁ m₁₀ m₁₁ : K}
    (hω : ω = mat2 u v w z) (hM : M = mat2 m₀₀ m₀₁ m₁₀ m₁₁)
    (a₀ b₀ a₁ b₁ : K) (hdet : a₀ * b₁ - b₀ * a₁ ≠ 0)
    (ho0 : u * (a₀ * a₁) + w * (b₀ * b₁) = 0) (ho1 : v * (a₀ * a₁) + z * (b₀ * b₁) = 0)
    (hs00 : u * (a₀ * a₀) + w * (b₀ * b₀) = m₀₀ * a₀ + m₀₁ * a₁)
    (hs01 : v * (a₀ * a₀) + z * (b₀ * b₀) = m₀₀ * b₀ + m₀₁ * b₁)
    (hs10 : u * (a₁ * a₁) + w * (b₁ * b₁) = m₁₀ * a₀ + m₁₁ * a₁)
    (hs11 : v * (a₁ * a₁) + z * (b₁ * b₁) = m₁₀ * b₀ + m₁₁ * b₁) :
    Nonempty (OfMatrix ω ≃ₙₐ[K] OfMatrix M) := by
  let f₀ := vec2 ω a₀ b₀; let f₁ := vec2 ω a₁ b₁; let d := a₀ * b₁ - b₀ * a₁
  refine ⟨({
    toFun := fun y ↦ coord2 M 0 y • f₀ + coord2 M 1 y • f₁
    invFun := fun x ↦ vec2 M (d⁻¹ * (b₁ * coord2 ω 0 x - a₁ * coord2 ω 1 x))
      (d⁻¹ * (-b₀ * coord2 ω 0 x + a₀ * coord2 ω 1 x))
    left_inv := fun y ↦ ofMatrix2_ext (by simp [f₀, f₁]; field_simp [d, hdet]; ring)
      (by simp [f₀, f₁]; field_simp [d, hdet]; ring)
    right_inv := fun x ↦ ofMatrix2_ext (by simp [f₀, f₁]; field_simp [d, hdet]; ring)
      (by simp [f₀, f₁]; field_simp [d, hdet]; ring)
    map_add' := fun _ _ ↦ ofMatrix2_ext (by simp; ring) (by simp; ring)
    map_smul' := fun _ _ ↦ ofMatrix2_ext (by simp; ring) (by simp; ring)
    map_mul' := fun y₁ y₂ ↦ ofMatrix2_ext
      (by simp only [f₀, f₁, hω, hM, map_add, map_smul, smul_eq_mul, coord2_mul, coord2_vec2_zero,
            coord2_vec2_one, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
          linear_combination -(coord2 M 0 y₁ * coord2 M 0 y₂) * hs00 -
            (coord2 M 0 y₁ * coord2 M 1 y₂ + coord2 M 1 y₁ * coord2 M 0 y₂) * ho0 -
            (coord2 M 1 y₁ * coord2 M 1 y₂) * hs10)
      (by simp only [f₀, f₁, hω, hM, map_add, map_smul, smul_eq_mul, coord2_mul, coord2_vec2_zero,
            coord2_vec2_one, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
          linear_combination -(coord2 M 0 y₁ * coord2 M 0 y₂) * hs01 -
            (coord2 M 0 y₁ * coord2 M 1 y₂ + coord2 M 1 y₁ * coord2 M 0 y₂) * ho1 -
            (coord2 M 1 y₁ * coord2 M 1 y₂) * hs11)
  } : OfMatrix M ≃ₙₐ[K] OfMatrix ω).symm⟩

private theorem exists_pow_eq_complex {n : ℕ} (hn : n ≠ 0) (c : ℂ) : ∃ z : ℂ, z ^ n = c := by
  have hdeg : (Polynomial.X ^ n - Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)]; exact mod_cast hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C c) hdeg
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

private theorem exists_naturalBasis_fin2 {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (hA : IsEvolutionAlgebra K A) (hfd : FiniteDimensional K A)
    (hdim : Module.finrank K A = 2) : ∃ b : Module.Basis (Fin 2) K A, IsNaturalBasis b := by
  obtain ⟨s, b₀, hb₀⟩ := hA; let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b₀
  let es : s ≃ Fin 2 := Fintype.equivFinOfCardEq (by have := Module.finrank_eq_card_basis b₀; omega)
  exact ⟨b₀.reindex es, fun i j hij ↦ by
    simpa [Module.Basis.reindex_apply] using hb₀ _ _ fun heq ↦ hij (es.symm.injective heq)⟩

/-- `OfMatrix (mu2_1 R)` has trivial square submodule (`e₁² = e₂² = 0`). -/
theorem squareSubmodule_ofMatrix_mu2_1 (R : Type*) [CommRing R] :
    NonAssocAlgebra.squareSubmodule R (OfMatrix (mu2_1 R)) = ⊥ := by
  rw [squareSubmodule_eq_span_mul_self (stdBasis (mu2_1 R)) (isNaturalBasis_stdBasis _),
    Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩; fin_cases i <;> exact ofMatrix2_ext (by simp) (by simp)

private theorem squareSubmodule_ofMatrix2_eq_bot_iff {R : Type*} [CommRing R]
    (ω : Matrix (Fin 2) (Fin 2) R) :
    NonAssocAlgebra.squareSubmodule R (OfMatrix ω) = ⊥ ↔ ω = mu2_1 R := by
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ squareSubmodule_ofMatrix_mu2_1 R⟩
  ext i j
  have hmem := NonAssocAlgebra.mul_mem_squareSubmodule (R := R) (stdBasis ω i) (stdBasis ω i)
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [stdBasis_mul_self, ofMatrix_zero_apply] using congrArg (fun x ↦ ofMatrixEquiv ω x j) hmem

/-- A 2-dimensional evolution algebra over a field $K$ is abelian ($A^2 = 0$) if and only if it is
isomorphic to `OfMatrix (mu2_1 K)`. -/
theorem twoDim_abelian_iff_iso_mu2_1 {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : IsEvolutionAlgebra K A) (hfd : FiniteDimensional K A) (hdim : Module.finrank K A = 2) :
    NonAssocAlgebra.squareSubmodule K A = ⊥ ↔ Nonempty (A ≃ₙₐ[K] OfMatrix (mu2_1 K)) := by
  refine ⟨fun hbot ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := exists_naturalBasis_fin2 hA hfd hdim; let e := equivOfMatrix b hb
    have hmap := NonAssocAlgebra.squareSubmodule_map e; rw [hbot, Submodule.map_bot] at hmap
    exact ⟨((squareSubmodule_ofMatrix2_eq_bot_iff (structureMatrix b)).mp hmap.symm) ▸ e⟩
  · rw [← Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv e),
      NonAssocAlgebra.squareSubmodule_map, squareSubmodule_ofMatrix_mu2_1]

private theorem iso_matE6_of_zero_diag {p q r : ℂ} (hpq : p * q ≠ 0) :
    ∃ a₄ : ℂ, Nonempty (OfMatrix (mat2 0 p q r) ≃ₙₐ[ℂ] OfMatrix (matE6 a₄)) := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq; have hq : q ≠ 0 := right_ne_zero_of_mul hpq
  obtain ⟨c₁, hc₁⟩ := exists_pow_eq_complex (n := 3) (by decide) (p ^ 2 * q)⁻¹
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hp) hq) (by rw [← hc₁, h0, zero_pow (by decide)])
  let c₂ := c₁ ^ 2 * p; have hc₂0 : c₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁0) hp
  have hc₂_sq : q * (c₂ * c₂) = c₁ := by
    calc q * (c₂ * c₂) = c₁ * (c₁ ^ 3 * (p ^ 2 * q)) := by dsimp [c₂]; ring
      _ = c₁ := by rw [hc₁, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp) hq), mul_one]
  have hE6 : matE6 (c₂ * r) = mat2 0 1 1 (c₂ * r) :=
    mat2_ext (by simp) (by simp) (by simp) (by simp)
  exact ⟨c₂ * r, ofMatrix2_iso_of_coords _ _ rfl hE6 c₁ 0 0 c₂ (by simp [hc₁0, hc₂0])
    (by ring) (by ring) (by ring) (by dsimp [c₂]; ring) (by simp [hc₂_sq]) (by ring)⟩

/-- Matrix-level isomorphism classification of 2-dimensional complex evolution algebras
(`[CLOR_14, Theorem 4.1]`, Section 4.1): every $2 \times 2$ complex evolution algebra `OfMatrix ω`
is either `mu2_1 ℂ` or isomorphic to one of `matE1 ℂ`, `matE2 ℂ`, `matE3 ℂ`, `matE4 ℂ`,
`matE5 a₂ a₃` ($1 - a_2 a_3 \ne 0$), or `matE6 a₄`. -/
theorem twoDim_complex_matrix_classification (ω : Matrix (Fin 2) (Fin 2) ℂ) :
    ω = mu2_1 ℂ ∨ Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE1 ℂ)) ∨
    Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE2 ℂ)) ∨
    Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE3 ℂ)) ∨
    Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE4 ℂ)) ∨
    (∃ a₂ a₃ : ℂ, 1 - a₂ * a₃ ≠ 0 ∧ Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE5 a₂ a₃))) ∨
    (∃ a₄ : ℂ, Nonempty (OfMatrix ω ≃ₙₐ[ℂ] OfMatrix (matE6 a₄))) := by
  let u := ω 0 0; let v := ω 0 1; let w := ω 1 0; let z := ω 1 1
  have hω : ω = mat2 u v w z := mat2_ext rfl rfl rfl rfl
  have hE1 : matE1 ℂ = mat2 1 0 0 0 := mat2_ext (by simp) (by simp) (by simp) (by simp)
  have hE2 : matE2 ℂ = mat2 1 0 1 0 := mat2_ext (by simp) (by simp) (by simp) (by simp)
  have hE3 : matE3 ℂ = mat2 1 1 (-1) (-1) := mat2_ext (by simp) (by simp) (by simp) (by simp)
  have hE4 : matE4 ℂ = mat2 0 1 0 0 := mat2_ext (by simp) (by simp) (by simp) (by simp)
  by_cases hdet : u * z - v * w = 0
  · by_cases hr0 : u = 0 ∧ v = 0
    · by_cases hr1 : w = 0 ∧ z = 0
      · exact Or.inl (mat2_ext (by simp [u, hr0.1]) (by simp [v, hr0.2])
          (by simp [w, hr1.1]) (by simp [z, hr1.2]))
      · by_cases hz : z ≠ 0
        · exact Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE1 (z⁻¹ ^ 2 * w) z⁻¹ 1 0
            (by simp [hz]) (by simp [hr0.1]) (by simp [hr0.2]) (by simp [hr0.1]; field_simp [hz])
            (by simp [hr0.2]; field_simp [hz]) (by simp [hr0.1]) (by simp [hr0.2])))
        · push Not at hz; have hw : w ≠ 0 := fun hw0 ↦ hr1 ⟨hw0, hz⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE4
            0 1 w 0 (by simp [hw]) (by ring) (by ring) (by ring) (by simp [hz])
            (by simp [hr0.1]) (by simp [hr0.2]))))))
    · by_cases hr1 : w = 0 ∧ z = 0
      · by_cases hu : u ≠ 0
        · exact Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE1 u⁻¹ (u⁻¹ ^ 2 * v) 0 1
            (by simp [hu]) (by simp [hr1.1]) (by simp [hr1.2]) (by simp [hr1.1]; field_simp [hu])
            (by simp [hr1.2]; field_simp [hu]) (by simp [hr1.1]) (by simp [hr1.2])))
        · push Not at hu; have hv : v ≠ 0 := fun hv0 ↦ hr0 ⟨hu, hv0⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE4
            1 0 0 v (by simp [hv]) (by ring) (by ring) (by simp [hu]) (by ring)
            (by simp [hr1.1]) (by simp [hr1.2]))))))
      · have hprop : ∃ c : ℂ, c ≠ 0 ∧ w = c * u ∧ z = c * v := by
          by_cases hu : u ≠ 0
          · refine ⟨w * u⁻¹, fun hc ↦ ?_, by field_simp [hu],
              mul_left_cancel₀ hu (by rw [sub_eq_zero.mp hdet]; field_simp [hu])⟩
            have hw0 : w = 0 := by simpa [hu] using congrArg (· * u) hc
            exact hr1 ⟨hw0,
              (mul_eq_zero.mp (by rw [sub_eq_zero.mp hdet, hw0, mul_zero])).resolve_left hu⟩
          · push Not at hu; have hv : v ≠ 0 := fun hv0 ↦ hr0 ⟨hu, hv0⟩
            have hw0 : w = 0 :=
              (mul_eq_zero.mp (by rw [← sub_eq_zero.mp hdet, hu, zero_mul])).resolve_left hv
            exact ⟨z * v⁻¹, mul_ne_zero (fun hz0 ↦ hr1 ⟨hw0, hz0⟩) (inv_ne_zero hv),
              by simp [hu, hw0], by field_simp [hv]⟩
        obtain ⟨c, hc, hw, hz⟩ := hprop
        by_cases hsum : u ^ 2 + c * v ^ 2 ≠ 0
        · obtain ⟨γ, hγ⟩ := exists_pow_eq_complex (n := 2) (by decide) c
          have hγ0 : γ ≠ 0 := fun h0 ↦ hc (by rw [← hγ, h0, sq, zero_mul])
          have hs0 : u ^ 2 + γ ^ 2 * v ^ 2 ≠ 0 := by rwa [hγ]
          let r := (u ^ 2 + γ ^ 2 * v ^ 2)⁻¹; let γi := γ⁻¹
          have hr : r * (u ^ 2 + γ ^ 2 * v ^ 2) = 1 := inv_mul_cancel₀ hs0
          have hγi : γ * γi = 1 := mul_inv_cancel₀ hγ0
          exact Or.inr (Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE2
            (r * u) (r * v) (-r * (γ * v)) (r * u * γi)
            (by have hd : r * u * (r * u * γi) - r * v * (-r * (γ * v)) = r * γi := by
                  linear_combination r * γi * hr - r ^ 2 * γ * v ^ 2 * hγi
                rw [hd]; exact mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hγ0))
            (by rw [hw, ← hγ]; linear_combination r ^ 2 * u ^ 2 * v * γ * hγi)
            (by rw [hz, ← hγ]; linear_combination r ^ 2 * u * v ^ 2 * γ * hγi)
            (by rw [hw, ← hγ]; linear_combination r * u * hr)
            (by rw [hz, ← hγ]; linear_combination r * v * hr)
            (by rw [hw, ← hγ]; linear_combination r * u * hr + r ^ 2 * u ^ 3 * (γ * γi + 1) * hγi)
            (by rw [hz, ← hγ]
                linear_combination r * v * hr + r ^ 2 * u ^ 2 * v * (γ * γi + 1) * hγi))))
        · push Not at hsum
          have hu : u ≠ 0 := fun hu0 ↦ hr0 ⟨hu0, sq_eq_zero_iff.mp
            ((mul_eq_zero.mp (by simpa [hu0] using hsum)).resolve_left hc)⟩
          have hv : v ≠ 0 := fun hv0 ↦ hu (sq_eq_zero_iff.mp (by simpa [hv0] using hsum))
          have hcv : c * v ^ 2 = -u ^ 2 := eq_neg_of_add_eq_zero_right hsum
          exact Or.inr (Or.inr (Or.inr (Or.inl (ofMatrix2_iso_of_coords ω _ hω hE3
            u⁻¹ 0 0 (v * u⁻¹ ^ 2) (by simp [hu, hv]) (by ring) (by ring)
            (by field_simp [hu]; ring) (by ring)
            (by rw [hw]; calc u * (0 * 0) + c * u * (v * u⁻¹ ^ 2 * (v * u⁻¹ ^ 2))
                  = (-u ^ 2) * (u * u⁻¹ ^ 4) := by rw [← hcv]; ring
                _ = -1 * u⁻¹ + -1 * 0 := by field_simp [hu]; ring)
            (by rw [hz]; calc v * (0 * 0) + c * v * (v * u⁻¹ ^ 2 * (v * u⁻¹ ^ 2))
                  = (-u ^ 2) * (v * u⁻¹ ^ 4) := by rw [← hcv]; ring
                _ = -1 * 0 + -1 * (v * u⁻¹ ^ 2) := by field_simp [hu]; ring)))))
  · by_cases hu : u ≠ 0
    · by_cases hz : z ≠ 0
      · let a₂ := v * z * u⁻¹ ^ 2; let a₃ := w * u * z⁻¹ ^ 2
        have hE5 : matE5 a₂ a₃ = mat2 1 a₂ a₃ 1 :=
          mat2_ext (by simp) (by simp) (by simp) (by simp)
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₂, a₃, fun h1 ↦ hdet ?_,
          ofMatrix2_iso_of_coords ω _ hω hE5
            u⁻¹ 0 0 z⁻¹ (by simp [hu, hz]) (by ring) (by ring) (by field_simp [hu]; ring)
            (by dsimp [a₂]; field_simp [hz]; ring) (by dsimp [a₃]; field_simp [hu]; ring)
            (by field_simp [hz]; ring)⟩)))))
        have hcalc : (1 - a₂ * a₃) * (u * z) = u * z - v * w := by
          dsimp [a₂, a₃]; field_simp [hu, hz]
        rw [h1, zero_mul] at hcalc; exact hcalc.symm
      · push Not at hz
        have hvw : w * v ≠ 0 := fun h0 ↦ hdet (by rw [hz, mul_zero, mul_comm v w, h0, sub_zero])
        obtain ⟨a₄, ⟨e⟩⟩ := iso_matE6_of_zero_diag (r := u) hvw
        obtain ⟨eswap⟩ := ofMatrix2_iso_of_coords ω (mat2 0 w v u) hω rfl 0 1 1 0 (by norm_num)
          (by ring) (by ring) (by ring) (by simp [hz]) (by ring) (by ring)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₄, ⟨eswap.trans e⟩⟩)))))
    · push Not at hu
      have hvw : v * w ≠ 0 := fun h0 ↦ hdet (by rw [hu, zero_mul, h0, sub_zero])
      obtain ⟨a₄, ⟨e⟩⟩ := iso_matE6_of_zero_diag (r := z) hvw
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₄, ⟨by rwa [hω, hu]⟩⟩)))))

/-- Complete isomorphism classification of 2-dimensional complex evolution algebras
(`[CLOR_14, Theorem 4.1]`, Section 4.1): every 2-dimensional complex evolution algebra $A$ is
either abelian ($A^2 = 0$) and isomorphic to `OfMatrix (mu2_1 ℂ)`, or non-abelian ($A^2 \ne 0$) and
isomorphic to one of `matE1 ℂ`, `matE2 ℂ`, `matE3 ℂ`, `matE4 ℂ`, `matE5 a₂ a₃`
($1 - a_2 a_3 \ne 0$), or `matE6 a₄`. -/
theorem twoDim_complex_classification {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : IsEvolutionAlgebra ℂ A) (hfd : FiniteDimensional ℂ A) (hdim : Module.finrank ℂ A = 2) :
    (NonAssocAlgebra.squareSubmodule ℂ A = ⊥ ∧ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_1 ℂ))) ∨
    (NonAssocAlgebra.squareSubmodule ℂ A ≠ ⊥ ∧
      (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE1 ℂ)) ∨ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE2 ℂ)) ∨
       Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE3 ℂ)) ∨ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE4 ℂ)) ∨
       (∃ a₂ a₃ : ℂ, 1 - a₂ * a₃ ≠ 0 ∧ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE5 a₂ a₃))) ∨
       (∃ a₄ : ℂ, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE6 a₄))))) := by
  obtain ⟨b, hb⟩ := exists_naturalBasis_fin2 hA hfd hdim; let e₀ := equivOfMatrix b hb
  have hne : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2), M i j ≠ 0 →
      (A ≃ₙₐ[ℂ] OfMatrix M) → NonAssocAlgebra.squareSubmodule ℂ A ≠ ⊥ := by
    intro M i j hij e hbot
    have hm : NonAssocAlgebra.squareSubmodule ℂ (OfMatrix M) = ⊥ := by
      rw [← NonAssocAlgebra.squareSubmodule_map e, hbot, Submodule.map_bot]
    exact hij (by rw [(squareSubmodule_ofMatrix2_eq_bot_iff M).mp hm]; simp)
  rcases twoDim_complex_matrix_classification (structureMatrix b) with
    h0 | h1 | h2 | h3 | h4 | ⟨a₂, a₃, ha, ⟨e⟩⟩ | ⟨a₄, ⟨e⟩⟩
  · exact Or.inl ⟨(twoDim_abelian_iff_iso_mu2_1 hA hfd hdim).mpr ⟨h0 ▸ e₀⟩, ⟨h0 ▸ e₀⟩⟩
  · obtain ⟨e⟩ := h1; exact Or.inr ⟨hne 0 0 (by simp) (e₀.trans e), Or.inl ⟨e₀.trans e⟩⟩
  · obtain ⟨e⟩ := h2; exact Or.inr ⟨hne 0 0 (by simp) (e₀.trans e), Or.inr (Or.inl ⟨e₀.trans e⟩)⟩
  · obtain ⟨e⟩ := h3
    exact Or.inr ⟨hne 0 0 (by simp) (e₀.trans e), Or.inr (Or.inr (Or.inl ⟨e₀.trans e⟩))⟩
  · obtain ⟨e⟩ := h4
    exact Or.inr ⟨hne 0 1 (by simp) (e₀.trans e), Or.inr (Or.inr (Or.inr (Or.inl ⟨e₀.trans e⟩)))⟩
  · exact Or.inr ⟨hne 0 0 (by simp) (e₀.trans e),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₂, a₃, ha, ⟨e₀.trans e⟩⟩))))⟩
  · exact Or.inr ⟨hne 0 1 (by simp) (e₀.trans e),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₄, ⟨e₀.trans e⟩⟩))))⟩

private theorem not_iso_mu2_1_of_entry_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (i j : Fin 2) (hij : M i j ≠ 0) :
    ¬ Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix M) := by
  rintro ⟨e⟩
  have hm : NonAssocAlgebra.squareSubmodule ℂ (OfMatrix M) = ⊥ := by
    rw [← NonAssocAlgebra.squareSubmodule_map e, squareSubmodule_ofMatrix_mu2_1, Submodule.map_bot]
  exact hij (by rw [(squareSubmodule_ofMatrix2_eq_bot_iff M).mp hm]; simp)

/-- The 2-dimensional abelian complex evolution algebra `OfMatrix (mu2_1 ℂ)` ($e_1^2 = e_2^2 = 0$)
is a 2-dimensional complex evolution algebra not isomorphic to any of the six non-abelian complex
classes `matE1 ℂ` through `matE6 a₄`. -/
theorem not_iso_table2_nonabelian_mu2_1 :
    IsEvolutionAlgebra ℂ (OfMatrix (mu2_1 ℂ)) ∧
    FiniteDimensional ℂ (OfMatrix (mu2_1 ℂ)) ∧
    Module.finrank ℂ (OfMatrix (mu2_1 ℂ)) = 2 ∧
    ¬ (Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE1 ℂ)) ∨
       Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE2 ℂ)) ∨
       Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE3 ℂ)) ∨
       Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE4 ℂ)) ∨
       (∃ a₂ a₃ : ℂ, Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE5 a₂ a₃))) ∨
       (∃ a₄ : ℂ, Nonempty (OfMatrix (mu2_1 ℂ) ≃ₙₐ[ℂ] OfMatrix (matE6 a₄)))) := by
  refine ⟨isEvolutionAlgebra_ofMatrix (mu2_1 ℂ), Module.Finite.of_basis (stdBasis (mu2_1 ℂ)),
    by simpa using finrank_ofMatrix (R := ℂ) (mu2_1 ℂ), ?_⟩
  rintro (h1 | h2 | h3 | h4 | ⟨a₂, a₃, h5⟩ | ⟨a₄, h6⟩)
  · exact not_iso_mu2_1_of_entry_ne_zero 0 0 (by simp) h1
  · exact not_iso_mu2_1_of_entry_ne_zero 0 0 (by simp) h2
  · exact not_iso_mu2_1_of_entry_ne_zero 0 0 (by simp) h3
  · exact not_iso_mu2_1_of_entry_ne_zero 0 1 (by simp) h4
  · exact not_iso_mu2_1_of_entry_ne_zero 0 0 (by simp) h5
  · exact not_iso_mu2_1_of_entry_ne_zero 0 1 (by simp) h6

end Papers.arxiv_2512_07002
