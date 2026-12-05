module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Michael Günther, Daniel
   Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems",
   arXiv:2511.20150v1, https://arxiv.org/abs/2511.20150. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20150.Decoupling

import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# Poroelastic Network Model and Maxwell's Equations (Section 4, Examples 2–3)

Formalizes Examples 2 and 3 of Section 4 (`\label{section-decoupling1}`) of Ehrhardt, Günther, and
Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems"
(`arXiv:2511.20150v1`), under standard Lean axioms.

## Main declarations

- **Two-block `Sigma` helpers**: `Papers.«arxiv-2511.20150».fin2Fn`,
  `Papers.«arxiv-2511.20150».sigmaBlock2`, `Papers.«arxiv-2511.20150».sigmaCol2`.
- **Example 2 (Poroelastic network model)**: `Papers.«arxiv-2511.20150».poroIdx`,
  `Papers.«arxiv-2511.20150».poroE`, `Papers.«arxiv-2511.20150».poroJ`,
  `Papers.«arxiv-2511.20150».poroR`, `Papers.«arxiv-2511.20150».poroB`,
  `Papers.«arxiv-2511.20150».poroH`, `Papers.«arxiv-2511.20150».poroH_nonneg`,
  `Papers.«arxiv-2511.20150».poro_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».poro_subsystems_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».poro_output_eq`,
  `Papers.«arxiv-2511.20150».poroCHatRep`, `Papers.«arxiv-2511.20150».poro_offDiag_compat`,
  `Papers.«arxiv-2511.20150».poro_decouple_trajectory_iff`,
  `Papers.«arxiv-2511.20150».poro_literal_coupling_sign_erratum`.
- **Example 3 (Discretized full Maxwell's equations)**: `Papers.«arxiv-2511.20150».maxwellIdx`,
  `Papers.«arxiv-2511.20150».maxwellE`, `Papers.«arxiv-2511.20150».maxwellJ`,
  `Papers.«arxiv-2511.20150».maxwellR`, `Papers.«arxiv-2511.20150».maxwellB`,
  `Papers.«arxiv-2511.20150».maxwellHRep`, `Papers.«arxiv-2511.20150».maxwellHRep_nonneg`,
  `Papers.«arxiv-2511.20150».maxwellHLit`,
  `Papers.«arxiv-2511.20150».maxwellH₁Lit_def`, `Papers.«arxiv-2511.20150».maxwellH₂`,
  `Papers.«arxiv-2511.20150».maxwellH₂_def`, `Papers.«arxiv-2511.20150».maxwellH₁Lit_eq_rep_add`,
  `Papers.«arxiv-2511.20150».maxwellBHat₁`, `Papers.«arxiv-2511.20150».maxwellBHat₁_def`,
  `Papers.«arxiv-2511.20150».maxwellB₁_transpose_mulVec`,
  `Papers.«arxiv-2511.20150».maxwellBHat₁_transpose_mulVec`,
  `Papers.«arxiv-2511.20150».maxwell_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».maxwell_subsystems_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».maxwell_output_eq`,
  `Papers.«arxiv-2511.20150».maxwell_hamiltonian_erratum`,
  `Papers.«arxiv-2511.20150».maxwell_subsystem1_sign_erratum`,
  `Papers.«arxiv-2511.20150».maxwellCHat`, `Papers.«arxiv-2511.20150».maxwell_offDiag_compat`,
  `Papers.«arxiv-2511.20150».maxwell_decouple_trajectory_iff`.

## Source correspondence

From `arXiv_preprint.tex` (Section `\label{section-decoupling1}`):
- Example 2 (Poroelastic network model, lines 984–1068): `poroE`, `poroJ`, `poroR`, `poroB`,
  `poroH`, `poroH_nonneg`, `poro_isSpecialPHSystem`, `poro_subsystems_isSpecialPHSystem`,
  `poro_output_eq`, `poro_decouple_trajectory_iff`, `poro_literal_coupling_sign_erratum`.
- Example 3 (Discretized full set of Maxwell's equations, lines 1070–1224): `maxwellE`,
  `maxwellJ`, `maxwellR`, `maxwellB`, `maxwellHRep`, `maxwellHRep_nonneg`,
  `maxwellB₁_transpose_mulVec`, `maxwellBHat₁_transpose_mulVec`, `maxwell_isSpecialPHSystem`,
  `maxwell_subsystems_isSpecialPHSystem`, `maxwell_output_eq`, `maxwell_hamiltonian_erratum`,
  `maxwell_subsystem1_sign_erratum`, `maxwell_decouple_trajectory_iff`.

## Formalization notes

- At `arXiv_preprint.tex:1055-1065`, the literal poroelastic coupling matrix
  `[[0, I], [-I, 0]]` with `BHat_1 = [α Dᵀ; 0]` and `BHat_2 = I` yields `-(BHat_1 CHat_{12}
  BHat_2ᵀ) = -[α Dᵀ; 0]`, opposite in sign to `J_{12} = [α Dᵀ; 0]`
  (`poro_literal_coupling_sign_erratum`); replacing `CHat` by `[[0, -I], [I, 0]]` restores exact
  trajectory equivalence (`poro_decouple_trajectory_iff`). At line 1032, `\dot{u}(t)` stands for
  `\dot{v}(t)`, and lines 1027–1053 omit the external port terms `B_f f` and `B_g g` in the split
  subsystem equations.
- At `arXiv_preprint.tex:1133, 1150`, `H` and `H_1` omit the factor `1/2` on the quadratic term
  `d_t aᵀ M_ε d_t a`, causing `∇H` to differ from `E_Maxwellᵀ x` by `M_ε d_t a`
  (`maxwell_hamiltonian_erratum`).
- At `arXiv_preprint.tex:1166-1169`, the split Subsystem 1 equation writes `+ R_1 [d_t a; φ]`
  instead of `- R_1 [d_t a; φ]` (`maxwell_subsystem1_sign_erratum`). See
  `Papers/arxiv-2511.20150/README.md`.
-/

public section

namespace Papers.arxiv_2511_20150

open Matrix
open scoped Matrix

universe u

/-! ### 1. Two-block `Sigma` matrix helpers -/

section SigmaBlock2Helpers

/-- Dependent `Fin 2` family eliminator taking values `a₀ : P 0` and `a₁ : P 1`. -/
def fin2Fn {P : Fin 2 → Sort*} (a₀ : P 0) (a₁ : P 1) : ∀ i : Fin 2, P i :=
  Fin.cases (motive := P) a₀ (fun k ↦ Fin.eq_zero k ▸ a₁)

theorem fin2Fn_def {P : Fin 2 → Sort*} (a₀ : P 0) (a₁ : P 1) :
    fin2Fn a₀ a₁ = Fin.cases (motive := P) a₀ (fun k ↦ Fin.eq_zero k ▸ a₁) := by rfl

@[simp, grind =]
theorem fin2Fn_zero {P : Fin 2 → Sort*} (a₀ : P 0) (a₁ : P 1) : fin2Fn a₀ a₁ 0 = a₀ := by
  rw [fin2Fn_def]; rfl

@[simp, grind =]
theorem fin2Fn_one {P : Fin 2 → Sort*} (a₀ : P 0) (a₁ : P 1) : fin2Fn a₀ a₁ 1 = a₁ := by
  rw [fin2Fn_def]; rfl

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Construct a `2 × 2` block matrix on `(Σ i : Fin 2, n i) × (Σ j : Fin 2, m j)`. -/
def sigmaBlock2 {n m : Fin 2 → Type*}
    (A₀₀ : Matrix (n 0) (m 0) ℝ) (A₀₁ : Matrix (n 0) (m 1) ℝ)
    (A₁₀ : Matrix (n 1) (m 0) ℝ) (A₁₁ : Matrix (n 1) (m 1) ℝ) :
    Matrix (Σ i : Fin 2, n i) (Σ j : Fin 2, m j) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    Fin.cases (motive := fun k ↦ n k → ℝ)
      (fun a₀ ↦ Fin.cases (motive := fun l ↦ m l → ℝ) (A₀₀ a₀)
        (fun l ↦ Fin.eq_zero l ▸ A₀₁ a₀) j b)
      (fun k ↦ Fin.eq_zero k ▸ fun a₁ ↦
        Fin.cases (motive := fun l ↦ m l → ℝ) (A₁₀ a₁)
          (fun l ↦ Fin.eq_zero l ▸ A₁₁ a₁) j b)
      i a

theorem sigmaBlock2_def {n m : Fin 2 → Type*}
    (A₀₀ : Matrix (n 0) (m 0) ℝ) (A₀₁ : Matrix (n 0) (m 1) ℝ)
    (A₁₀ : Matrix (n 1) (m 0) ℝ) (A₁₁ : Matrix (n 1) (m 1) ℝ) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        Fin.cases (motive := fun k ↦ n k → ℝ)
          (fun a₀ ↦ Fin.cases (motive := fun l ↦ m l → ℝ) (A₀₀ a₀)
            (fun l ↦ Fin.eq_zero l ▸ A₀₁ a₀) j b)
          (fun k ↦ Fin.eq_zero k ▸ fun a₁ ↦
            Fin.cases (motive := fun l ↦ m l → ℝ) (A₁₀ a₁)
              (fun l ↦ Fin.eq_zero l ▸ A₁₁ a₁) j b)
          i a := by rfl

section SigmaBlock2API

variable {n m : Fin 2 → Type*}
  (A₀₀ : Matrix (n 0) (m 0) ℝ) (A₀₁ : Matrix (n 0) (m 1) ℝ)
  (A₁₀ : Matrix (n 1) (m 0) ℝ) (A₁₁ : Matrix (n 1) (m 1) ℝ)

@[simp, grind =] theorem sigmaBlock2_submatrix_zero_zero :
    (sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁).submatrix (Sigma.mk 0) (Sigma.mk 0) = A₀₀ := by
  rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_submatrix_zero_one :
    (sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁).submatrix (Sigma.mk 0) (Sigma.mk 1) = A₀₁ := by
  rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_submatrix_one_zero :
    (sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁).submatrix (Sigma.mk 1) (Sigma.mk 0) = A₁₀ := by
  rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_submatrix_one_one :
    (sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁).submatrix (Sigma.mk 1) (Sigma.mk 1) = A₁₁ := by
  rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_apply_zero_zero (a : n 0) (b : m 0) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ ⟨0, a⟩ ⟨0, b⟩ = A₀₀ a b := by rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_apply_zero_one (a : n 0) (b : m 1) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ ⟨0, a⟩ ⟨1, b⟩ = A₀₁ a b := by rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_apply_one_zero (a : n 1) (b : m 0) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ ⟨1, a⟩ ⟨0, b⟩ = A₁₀ a b := by rw [sigmaBlock2_def]; rfl

@[simp, grind =] theorem sigmaBlock2_apply_one_one (a : n 1) (b : m 1) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ ⟨1, a⟩ ⟨1, b⟩ = A₁₁ a b := by rw [sigmaBlock2_def]; rfl

/-- Transpose of a `2 × 2` block matrix on `Fin 2`. -/
theorem sigmaBlock2_transpose :
    (sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁)ᵀ = sigmaBlock2 A₀₀ᵀ A₁₀ᵀ A₀₁ᵀ A₁₁ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp

/-- Negation of a `2 × 2` block matrix on `Fin 2`. -/
theorem sigmaBlock2_neg :
    -sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ = sigmaBlock2 (-A₀₀) (-A₀₁) (-A₁₀) (-A₁₁) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp

end SigmaBlock2API

theorem sigmaBlock2_congr {n m : Fin 2 → Type*}
    {A₀₀ B₀₀ : Matrix (n 0) (m 0) ℝ} {A₀₁ B₀₁ : Matrix (n 0) (m 1) ℝ}
    {A₁₀ B₁₀ : Matrix (n 1) (m 0) ℝ} {A₁₁ B₁₁ : Matrix (n 1) (m 1) ℝ}
    (h₀₀ : A₀₀ = B₀₀) (h₀₁ : A₀₁ = B₀₁) (h₁₀ : A₁₀ = B₁₀) (h₁₁ : A₁₁ = B₁₁) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ = sigmaBlock2 B₀₀ B₀₁ B₁₀ B₁₁ := by
  subst h₀₀ h₀₁ h₁₀ h₁₁; rfl

/-- Construct a `2`-row block matrix on `(Σ i : Fin 2, n i) × m` from blocks `B₀, B₁`. -/
def sigmaCol2 {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) : Matrix (Σ i : Fin 2, n i) m ℝ :=
  Matrix.of fun ⟨i, a⟩ k ↦
    Fin.cases (motive := fun l ↦ n l → ℝ)
      (fun a₀ ↦ B₀ a₀ k) (fun l ↦ Fin.eq_zero l ▸ fun a₁ ↦ B₁ a₁ k) i a

theorem sigmaCol2_def {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) :
    sigmaCol2 B₀ B₁ =
      Matrix.of fun ⟨i, a⟩ k ↦
        Fin.cases (motive := fun l ↦ n l → ℝ)
          (fun a₀ ↦ B₀ a₀ k) (fun l ↦ Fin.eq_zero l ▸ fun a₁ ↦ B₁ a₁ k) i a := by rfl

@[simp, grind =] theorem sigmaCol2_submatrix_zero {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) :
    (sigmaCol2 B₀ B₁).submatrix (Sigma.mk 0) id = B₀ := by rw [sigmaCol2_def]; rfl

@[simp, grind =] theorem sigmaCol2_submatrix_one {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) :
    (sigmaCol2 B₀ B₁).submatrix (Sigma.mk 1) id = B₁ := by rw [sigmaCol2_def]; rfl

@[simp, grind =] theorem sigmaCol2_apply_zero {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) (a : n 0) (k : m) :
    sigmaCol2 B₀ B₁ ⟨0, a⟩ k = B₀ a k := by rw [sigmaCol2_def]; rfl

@[simp, grind =] theorem sigmaCol2_apply_one {n : Fin 2 → Type*} {m : Type*}
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) (a : n 1) (k : m) :
    sigmaCol2 B₀ B₁ ⟨1, a⟩ k = B₁ a k := by rw [sigmaCol2_def]; rfl

/-- Transpose action of a `2`-row block matrix on a stacked vector `x : (Σ i, n i) → ℝ`. -/
theorem sigmaCol2_transpose_mulVec {n : Fin 2 → Type*} {m : Type*} [∀ i, Fintype (n i)]
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) (x : (Σ i : Fin 2, n i) → ℝ) :
    (sigmaCol2 B₀ B₁)ᵀ *ᵥ x = B₀ᵀ *ᵥ sigmaSlice x 0 + B₁ᵀ *ᵥ sigmaSlice x 1 := by
  ext k
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, sigmaSlice_apply]

theorem sigmaBlock2_mulVec_sigmaConcat {n m : Fin 2 → Type*} [∀ i, Fintype (m i)]
    (A₀₀ : Matrix (n 0) (m 0) ℝ) (A₀₁ : Matrix (n 0) (m 1) ℝ)
    (A₁₀ : Matrix (n 1) (m 0) ℝ) (A₁₁ : Matrix (n 1) (m 1) ℝ) (v : ∀ i, m i → ℝ) :
    sigmaBlock2 A₀₀ A₀₁ A₁₀ A₁₁ *ᵥ sigmaConcat v =
      sigmaConcat (fin2Fn (P := fun k ↦ n k → ℝ)
        (A₀₀ *ᵥ v 0 + A₀₁ *ᵥ v 1) (A₁₀ *ᵥ v 0 + A₁₁ *ᵥ v 1)) := by
  ext ⟨i, a⟩
  rcases fin2_eq i with rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]

theorem sigmaCol2_mulVec {n : Fin 2 → Type*} {m : Type*} [Fintype m]
    (B₀ : Matrix (n 0) m ℝ) (B₁ : Matrix (n 1) m ℝ) (u : m → ℝ) :
    sigmaCol2 B₀ B₁ *ᵥ u =
      sigmaConcat (fin2Fn (P := fun k ↦ n k → ℝ) (B₀ *ᵥ u) (B₁ *ᵥ u)) := by
  ext ⟨i, a⟩; rcases fin2_eq i with rfl | rfl <;> simp [Matrix.mulVec, dotProduct]

private lemma blockDiagonal'_fin2_submatrix_diag {n : Fin 2 → Type*}
    (D : ∀ i : Fin 2, Matrix (n i) (n i) ℝ) (i : Fin 2) :
    (Matrix.blockDiagonal' D).submatrix (Sigma.mk i) (Sigma.mk i) = D i := by
  ext a b; simp [Matrix.blockDiagonal'_apply]

private lemma blockDiagonal'_fin2_submatrix_ne {n : Fin 2 → Type*}
    (D : ∀ i : Fin 2, Matrix (n i) (n i) ℝ) {i j : Fin 2} (hij : i ≠ j) :
    (Matrix.blockDiagonal' D).submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
  ext a b; simp [Matrix.blockDiagonal'_apply, hij]

private lemma submatrix_sub_apply {l m n o : Type*} (A B : Matrix m n ℝ) (f : l → m) (g : o → n) :
    (A - B).submatrix f g = A.submatrix f g - B.submatrix f g := rfl

end SigmaBlock2Helpers

/-! ### 2. Example 2: Poroelastic network model (`arXiv_preprint.tex:984–1068`) -/

section PoroelasticExample

/-- State index family `(nu ⊕ nu, np)` partitioning `(w, v, p)` into `(w, v)` and `p`. -/
@[reducible, expose] def poroIdx (nu np : Type u) : Fin 2 → Type u :=
  fun i ↦ if i.1 = 0 then (nu ⊕ nu) else np

instance instFintypePoroIdx (nu np : Type u) [Fintype nu] [Fintype np] (i : Fin 2) :
    Fintype (poroIdx nu np i) :=
  Fin.cases (motive := fun j ↦ Fintype (poroIdx nu np j))
    (inferInstance : Fintype (nu ⊕ nu)) (fun _ ↦ (inferInstance : Fintype np)) i

instance instFinitePoroIdx (nu np : Type u) [Finite nu] [Finite np] (i : Fin 2) :
    Finite (poroIdx nu np i) :=
  Fin.cases (motive := fun j ↦ Finite (poroIdx nu np j))
    (inferInstance : Finite (nu ⊕ nu)) (fun _ ↦ (inferInstance : Finite np)) i

section PoroMatrices

variable {nu np nf ng : Type u}

/-- Subsystem 1 flow matrix `E₁ = diag(ρ M_u, K_u)` on `nu ⊕ nu`. -/
def poroE₁ (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) : Matrix (nu ⊕ nu) (nu ⊕ nu) ℝ :=
  Matrix.fromBlocks (ρ • M_u) 0 0 K_u

theorem poroE₁_def (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) :
    poroE₁ ρ M_u K_u = Matrix.fromBlocks (ρ • M_u) 0 0 K_u := by rfl

/-- Subsystem 2 flow matrix `E₂ = (1 / M) • M_p` on `np`. -/
noncomputable def poroE₂ (M : ℝ) (M_p : Matrix np np ℝ) : Matrix np np ℝ := (1 / M) • M_p

theorem poroE₂_def (M : ℝ) (M_p : Matrix np np ℝ) : poroE₂ M M_p = (1 / M) • M_p := by rfl

/-- Monolithic poroelastic flow matrix `E = diag(ρ M_u, K_u, (1 / M) M_p)`. -/
noncomputable def poroE (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) (M : ℝ) (M_p : Matrix np np ℝ) :
    Matrix (Σ i : Fin 2, poroIdx nu np i) (Σ i : Fin 2, poroIdx nu np i) ℝ :=
  Matrix.blockDiagonal' (fin2Fn (poroE₁ ρ M_u K_u) (poroE₂ M M_p))

theorem poroE_def (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) (M : ℝ) (M_p : Matrix np np ℝ) :
    poroE ρ M_u K_u M M_p =
      Matrix.blockDiagonal' (fin2Fn (poroE₁ ρ M_u K_u) (poroE₂ M M_p)) := by rfl

/-- Subsystem 1 skew-symmetric interconnection block `J₁ = [[0, -K_u], [K_uᵀ, 0]]`. -/
def poroJ₁ (K_u : Matrix nu nu ℝ) : Matrix (nu ⊕ nu) (nu ⊕ nu) ℝ :=
  Matrix.fromBlocks 0 (-K_u) K_uᵀ 0

theorem poroJ₁_def (K_u : Matrix nu nu ℝ) :
    poroJ₁ K_u = Matrix.fromBlocks 0 (-K_u) K_uᵀ 0 := by rfl

/-- Fluid-solid coupling block `J₁₂ = [α Dᵀ; 0]` on `(nu ⊕ nu) × np`. -/
def poroJ₁₂ (α : ℝ) (D : Matrix np nu ℝ) : Matrix (nu ⊕ nu) np ℝ := Matrix.fromRows (α • Dᵀ) 0

theorem poroJ₁₂_def (α : ℝ) (D : Matrix np nu ℝ) :
    poroJ₁₂ α D = Matrix.fromRows (α • Dᵀ) 0 := by rfl

/-- Monolithic poroelastic interconnection matrix `J`. -/
def poroJ (K_u : Matrix nu nu ℝ) (α : ℝ) (D : Matrix np nu ℝ) :
    Matrix (Σ i : Fin 2, poroIdx nu np i) (Σ i : Fin 2, poroIdx nu np i) ℝ :=
  sigmaBlock2 (poroJ₁ K_u) (poroJ₁₂ α D) (-(poroJ₁₂ α D)ᵀ) 0

theorem poroJ_def (K_u : Matrix nu nu ℝ) (α : ℝ) (D : Matrix np nu ℝ) :
    poroJ K_u α D = sigmaBlock2 (poroJ₁ K_u) (poroJ₁₂ α D) (-(poroJ₁₂ α D)ᵀ) 0 := by rfl

@[simp, grind =] theorem poroJ_submatrix_zero_zero (K_u : Matrix nu nu ℝ) (α : ℝ)
    (D : Matrix np nu ℝ) : (poroJ K_u α D).submatrix (Sigma.mk 0) (Sigma.mk 0) = poroJ₁ K_u := by
  rw [poroJ_def, sigmaBlock2_submatrix_zero_zero]

@[simp, grind =] theorem poroJ_submatrix_zero_one (K_u : Matrix nu nu ℝ) (α : ℝ)
    (D : Matrix np nu ℝ) :
    (poroJ K_u α D).submatrix (Sigma.mk 0) (Sigma.mk 1) = poroJ₁₂ α D := by
  rw [poroJ_def, sigmaBlock2_submatrix_zero_one]

@[simp, grind =] theorem poroJ_submatrix_one_zero (K_u : Matrix nu nu ℝ) (α : ℝ)
    (D : Matrix np nu ℝ) :
    (poroJ K_u α D).submatrix (Sigma.mk 1) (Sigma.mk 0) = -(poroJ₁₂ α D)ᵀ := by
  rw [poroJ_def, sigmaBlock2_submatrix_one_zero]

@[simp, grind =] theorem poroJ_submatrix_one_one (K_u : Matrix nu nu ℝ) (α : ℝ)
    (D : Matrix np nu ℝ) : (poroJ K_u α D).submatrix (Sigma.mk 1) (Sigma.mk 1) = 0 := by
  rw [poroJ_def, sigmaBlock2_submatrix_one_one]

/-- Explicit `fromCols` expression `[-α D, 0]` for the `(1, 0)` block of `poroJ`. -/
theorem poroJ_submatrix_one_zero_eq_fromCols (K_u : Matrix nu nu ℝ) (α : ℝ) (D : Matrix np nu ℝ) :
    (poroJ K_u α D).submatrix (Sigma.mk 1) (Sigma.mk 0) =
      Matrix.fromCols (-(α • D)) (0 : Matrix np nu ℝ) := by
  rw [poroJ_submatrix_one_zero, poroJ₁₂_def]
  ext p (w | v) <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- Subsystem 2 dissipation block `R₂ = (κ / ν) • K_p` on `np`. -/
noncomputable def poroR₂ (κ ν : ℝ) (K_p : Matrix np np ℝ) : Matrix np np ℝ := (κ / ν) • K_p

theorem poroR₂_def (κ ν : ℝ) (K_p : Matrix np np ℝ) : poroR₂ κ ν K_p = (κ / ν) • K_p := by rfl

/-- Monolithic poroelastic dissipation matrix `R = diag(0, 0, (κ / ν) K_p)`. -/
noncomputable def poroR (κ ν : ℝ) (K_p : Matrix np np ℝ) :
    Matrix (Σ i : Fin 2, poroIdx nu np i) (Σ i : Fin 2, poroIdx nu np i) ℝ :=
  Matrix.blockDiagonal' (fin2Fn 0 (poroR₂ κ ν K_p))

theorem poroR_def (κ ν : ℝ) (K_p : Matrix np np ℝ) :
    poroR (nu := nu) κ ν K_p = Matrix.blockDiagonal' (fin2Fn 0 (poroR₂ κ ν K_p)) := by rfl

/-- External port matrix `B₁ = [[B_f, 0], [0, 0]]` for Subsystem 1. -/
def poroB₁ (B_f : Matrix nu nf ℝ) : Matrix (nu ⊕ nu) (nf ⊕ ng) ℝ :=
  Matrix.fromBlocks B_f 0 0 0

theorem poroB₁_def (B_f : Matrix nu nf ℝ) :
    poroB₁ (ng := ng) B_f = Matrix.fromBlocks B_f 0 0 0 := by rfl

/-- External port matrix `B₂ = [0, B_g]` for Subsystem 2. -/
def poroB₂ (B_g : Matrix np ng ℝ) : Matrix np (nf ⊕ ng) ℝ := Matrix.fromCols 0 B_g

theorem poroB₂_def (B_g : Matrix np ng ℝ) :
    poroB₂ (nf := nf) B_g = Matrix.fromCols 0 B_g := by rfl

/-- Monolithic external port matrix `B` mapping `(f, g)` into `(w, v, p)`. -/
def poroB (B_f : Matrix nu nf ℝ) (B_g : Matrix np ng ℝ) :
    Matrix (Σ i : Fin 2, poroIdx nu np i) (nf ⊕ ng) ℝ :=
  sigmaCol2 (poroB₁ B_f) (poroB₂ B_g)

theorem poroB_def (B_f : Matrix nu nf ℝ) (B_g : Matrix np ng ℝ) :
    poroB B_f B_g = sigmaCol2 (poroB₁ B_f) (poroB₂ B_g) := by rfl

/-- Subsystem 1 quadratic Hamiltonian `H₁(w, v) = (1 / 2) * ([w; v]ᵀ E₁ [w; v])`. -/
noncomputable def poroH₁ [Fintype nu] (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ)
    (x₁ : nu ⊕ nu → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x₁ ⬝ᵥ poroE₁ ρ M_u K_u *ᵥ x₁)

theorem poroH₁_def [Fintype nu] (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) (x₁ : nu ⊕ nu → ℝ) :
    poroH₁ ρ M_u K_u x₁ = (1 / 2 : ℝ) * (x₁ ⬝ᵥ poroE₁ ρ M_u K_u *ᵥ x₁) := by rfl

/-- Subsystem 2 quadratic Hamiltonian `H₂(p) = (1 / 2) * (pᵀ E₂ p)`. -/
noncomputable def poroH₂ [Fintype np] (M : ℝ) (M_p : Matrix np np ℝ) (x₂ : np → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x₂ ⬝ᵥ poroE₂ M M_p *ᵥ x₂)

theorem poroH₂_def [Fintype np] (M : ℝ) (M_p : Matrix np np ℝ) (x₂ : np → ℝ) :
    poroH₂ M M_p x₂ = (1 / 2 : ℝ) * (x₂ ⬝ᵥ poroE₂ M M_p *ᵥ x₂) := by rfl

/-- Total poroelastic Hamiltonian `H(x) = (1 / 2) * (xᵀ E x)`. -/
noncomputable def poroH [Fintype nu] [Fintype np] (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ)
    (M : ℝ) (M_p : Matrix np np ℝ) (x : (Σ i : Fin 2, poroIdx nu np i) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ poroE ρ M_u K_u M M_p *ᵥ x)

theorem poroH_def [Fintype nu] [Fintype np] (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ)
    (M : ℝ) (M_p : Matrix np np ℝ) (x : (Σ i : Fin 2, poroIdx nu np i) → ℝ) :
    poroH ρ M_u K_u M M_p x = (1 / 2 : ℝ) * (x ⬝ᵥ poroE ρ M_u K_u M M_p *ᵥ x) := by rfl

/-- `poroJ` is unconditionally skew-symmetric (`Jᵀ = -J`). -/
theorem poroJ_transpose_eq_neg (K_u : Matrix nu nu ℝ) (α : ℝ) (D : Matrix np nu ℝ) :
    (poroJ K_u α D)ᵀ = -poroJ K_u α D := by
  rw [poroJ_def, sigmaBlock2_transpose, sigmaBlock2_neg]
  refine sigmaBlock2_congr ?_ (by rw [transpose_neg, transpose_transpose]) (neg_neg _).symm
    (by rw [transpose_zero, neg_zero])
  rw [poroJ₁_def, fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_neg,
    transpose_transpose, neg_zero, neg_neg]

/-- Symmetry of `poroE` when `M_u, K_u, M_p` are symmetric. -/
theorem poroE_isSymm (ρ : ℝ) {M_u K_u : Matrix nu nu ℝ} (M : ℝ) {M_p : Matrix np np ℝ}
    (hMu : M_uᵀ = M_u) (hKu : K_uᵀ = K_u) (hMp : M_pᵀ = M_p) :
    (poroE ρ M_u K_u M M_p)ᵀ = poroE ρ M_u K_u M M_p := by
  rw [poroE_def, Matrix.blockDiagonal'_transpose]; congr 1; ext i a b
  rcases fin2_eq i with rfl | rfl
  · change (poroE₁ ρ M_u K_u)ᵀ a b = poroE₁ ρ M_u K_u a b
    rw [poroE₁_def, fromBlocks_transpose, transpose_smul, transpose_zero, hMu, hKu]
  · change (poroE₂ M M_p)ᵀ a b = poroE₂ M M_p a b; rw [poroE₂_def, transpose_smul, hMp]

/-- Positive semidefiniteness of `poroR` when `0 ≤ κ / ν` and `K_p.PosSemidef`. -/
theorem poroR_posSemidef [Finite nu] [Finite np] {κ ν : ℝ} {K_p : Matrix np np ℝ}
    (hkn : 0 ≤ κ / ν) (hKp : K_p.PosSemidef) : (poroR (nu := nu) κ ν K_p).PosSemidef := by
  rw [poroR_def, posSemidef_blockDiagonal'_iff]; intro i
  rcases fin2_eq i with rfl | rfl
  · simpa only [fin2Fn_zero] using (Matrix.PosSemidef.zero :
      Matrix.PosSemidef (0 : Matrix (nu ⊕ nu) (nu ⊕ nu) ℝ))
  · simpa only [fin2Fn_one, poroR₂_def] using hKp.smul hkn

/-- Positive semidefiniteness of `poroE` under symmetric PSD material matrices. -/
theorem poroE_posSemidef [Finite nu] [Finite np] {ρ M : ℝ}
    {M_u K_u : Matrix nu nu ℝ} {M_p : Matrix np np ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ 1 / M)
    (hMu : M_u.PosSemidef) (hKu : K_u.PosSemidef) (hMp : M_p.PosSemidef) :
    (poroE ρ M_u K_u M M_p).PosSemidef := by
  rw [poroE_def, posSemidef_blockDiagonal'_iff]; intro i
  rcases fin2_eq i with rfl | rfl
  · rw [fin2Fn_zero, poroE₁_def]
    exact Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hMu.smul hρ, hKu⟩
  · simpa only [fin2Fn_one, poroE₂_def] using hMp.smul hM

/-- Non-negativity of `poroH` under non-negative scalar weights and PSD material matrices. -/
theorem poroH_nonneg [Fintype nu] [Fintype np] {ρ M : ℝ}
    {M_u K_u : Matrix nu nu ℝ} {M_p : Matrix np np ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 ≤ 1 / M) (hMu : M_u.PosSemidef) (hKu : K_u.PosSemidef)
    (hMp : M_p.PosSemidef) (x : (Σ i : Fin 2, poroIdx nu np i) → ℝ) :
    0 ≤ poroH ρ M_u K_u M M_p x := by
  rw [poroH_def]
  exact mul_nonneg (by norm_num)
    ((poroE_posSemidef hρ hM hMu hKu hMp).dotProduct_mulVec_nonneg x)

/-- Separability of the poroelastic Hamiltonian: `coupledH (fin2Fn H₁ H₂) = poroH`. -/
theorem poroH_eq_coupledH [Fintype nu] [Fintype np] (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ)
    (M : ℝ) (M_p : Matrix np np ℝ) :
    coupledH (fin2Fn (P := fun k ↦ (poroIdx nu np k → ℝ) → ℝ)
      (poroH₁ ρ M_u K_u) (poroH₂ M M_p)) = poroH ρ M_u K_u M M_p := by
  ext x; rw [coupledH_def, Fin.sum_univ_two, fin2Fn_zero, fin2Fn_one, poroH₁_def, poroH₂_def,
    poroH_def, poroE_def]
  conv_rhs =>
    rw [show x = sigmaConcat (sigmaSlice x) from rfl, blockDiagonal'_mulVec_sigmaConcat,
      dotProduct_sigmaConcat, Fin.sum_univ_two]
  simp only [fin2Fn_zero, fin2Fn_one, mul_add]; congr 1

/-- Fréchet derivative of `poroH` equals `x ↦ poroE *ᵥ x` for symmetric material matrices. -/
theorem poroH_hasFDerivAt [Fintype nu] [Fintype np] (ρ : ℝ)
    {M_u K_u : Matrix nu nu ℝ} (M : ℝ) {M_p : Matrix np np ℝ}
    (hMu : M_uᵀ = M_u) (hKu : K_uᵀ = K_u) (hMp : M_pᵀ = M_p)
    (x : (Σ i : Fin 2, poroIdx nu np i) → ℝ) :
    HasFDerivAt (poroH ρ M_u K_u M M_p)
      (Dynamics.dotProductCLM (poroE ρ M_u K_u M M_p *ᵥ x)) x := by
  rw [show poroH ρ M_u K_u M M_p = fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ poroE ρ M_u K_u M M_p *ᵥ y) from
    funext (poroH_def ρ M_u K_u M M_p)]
  exact Dynamics.hasFDerivAt_quadraticForm (poroE_isSymm ρ M hMu hKu hMp) x

/-- The monolithic poroelastic model is a special pHODE system on `Set.univ`. -/
theorem poro_isSpecialPHSystem [Fintype nu] [Fintype np]
    (ρ : ℝ) {M_u K_u : Matrix nu nu ℝ} (α κ ν M : ℝ)
    {M_p K_p : Matrix np np ℝ} (D : Matrix np nu ℝ)
    (hMu : M_uᵀ = M_u) (hKu : K_uᵀ = K_u) (hMp : M_pᵀ = M_p)
    (hkn : 0 ≤ κ / ν) (hKp : K_p.PosSemidef) :
    IsSpecialPHSystem Set.univ
      (fun _ ↦ poroE ρ M_u K_u M M_p) (fun _ ↦ poroJ K_u α D) (fun _ ↦ poroR κ ν K_p)
      (poroH ρ M_u K_u M M_p) id (fun x ↦ poroE ρ M_u K_u M M_p *ᵥ x) := by
  refine isSpecialPHSystem_iff.mpr ⟨fun _ _ ↦ poroJ_transpose_eq_neg K_u α D,
    fun _ _ ↦ poroR_posSemidef hkn hKp,
    fun x _ ↦ poroH_hasFDerivAt ρ M hMu hKu hMp x, fun x _ ↦ ?_⟩
  rw [poroE_isSymm ρ M hMu hKu hMp, id_eq]

/-- Both decoupled poroelastic subsystems are special pHODE systems via
`decoupled_subsystem_isSpecialPHSystem`, with Subsystem 1 undamped (`R₁ = 0`) and Subsystem 2
without skew-symmetric part (`J₂ = 0`). -/
theorem poro_subsystems_isSpecialPHSystem [Fintype nu] [Fintype np]
    (ρ : ℝ) {M_u K_u : Matrix nu nu ℝ} (α κ ν M : ℝ)
    {M_p K_p : Matrix np np ℝ} (D : Matrix np nu ℝ)
    (hMu : M_uᵀ = M_u) (hKu : K_uᵀ = K_u) (hMp : M_pᵀ = M_p)
    (hkn : 0 ≤ κ / ν) (hKp : K_p.PosSemidef) :
    IsSpecialPHSystem Set.univ
        (fun _ ↦ poroE₁ ρ M_u K_u) (fun _ ↦ poroJ₁ K_u) (fun _ ↦ 0)
        (poroH₁ ρ M_u K_u) id (fun v ↦ poroE₁ ρ M_u K_u *ᵥ v) ∧
      IsSpecialPHSystem Set.univ
        (fun _ ↦ poroE₂ M M_p) (fun _ ↦ 0) (fun _ ↦ poroR₂ κ ν K_p)
        (poroH₂ M M_p) id (fun v ↦ poroE₂ M M_p *ᵥ v) := by
  let gradSub : ∀ i : Fin 2, (poroIdx nu np i → ℝ) → (poroIdx nu np i → ℝ) :=
    fun i v ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
      (poroE₁ ρ M_u K_u) (poroE₂ M M_p) i *ᵥ v
  have hdom : coupledDomain (fun _ : Fin 2 ↦ Set.univ) =
      (Set.univ : Set ((Σ i : Fin 2, poroIdx nu np i) → ℝ)) := by ext x; simp
  have hgrad : coupledGradH gradSub = fun x ↦ poroE ρ M_u K_u M M_p *ᵥ x := by
    ext x ⟨i, a⟩; rw [coupledGradH_def, poroE_def]
    conv_rhs => rw [show x = sigmaConcat (sigmaSlice x) from rfl, blockDiagonal'_mulVec_sigmaConcat]
  have hCoupled : IsSpecialPHSystem (coupledDomain (fun _ : Fin 2 ↦ Set.univ))
      (fun _ ↦ poroE ρ M_u K_u M M_p) (fun _ ↦ poroJ K_u α D) (fun _ ↦ poroR κ ν K_p)
      (coupledH (fin2Fn (P := fun k ↦ (poroIdx nu np k → ℝ) → ℝ)
        (poroH₁ ρ M_u K_u) (poroH₂ M M_p)))
      id (coupledGradH gradSub) := by
    rw [hdom, poroH_eq_coupledH, hgrad]
    exact poro_isSpecialPHSystem ρ α κ ν M D hMu hKu hMp hkn hKp
  have hBoth := decoupled_subsystem_isSpecialPHSystem hCoupled
    (ESub := fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
      (poroE₁ ρ M_u K_u) (poroE₂ M M_p) i)
    (JSub := fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
      (poroJ₁ K_u) 0 i)
    (RSub := fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
      0 (poroR₂ κ ν K_p) i)
    (zSub := fun _ ↦ id) (fun _ ↦ Set.univ_nonempty) (fun _ _ ↦ poroE_def _ _ _ _ _)
    (fun i _ _ ↦ by rcases fin2_eq i with rfl | rfl <;> simp)
    (fun i _ _ ↦ by rw [poroR_def, blockDiagonal'_fin2_submatrix_diag]) (fun _ _ _ ↦ rfl)
  have h0 := hBoth 0; have h1 := hBoth 1
  simp only [gradSub, fin2Fn_zero, fin2Fn_one] at h0 h1
  exact ⟨by convert h0; rfl, by convert h1; rfl⟩

/-- External port output equation `y = Bᵀ x = [B_fᵀ w; B_gᵀ p]`. -/
theorem poro_output_eq [Fintype nu] [Fintype np]
    (B_f : Matrix nu nf ℝ) (B_g : Matrix np ng ℝ)
    (x : (Σ i : Fin 2, poroIdx nu np i) → ℝ) :
    (poroB B_f B_g)ᵀ *ᵥ x =
      Sum.elim (B_fᵀ *ᵥ (sigmaSlice x 0 ∘ Sum.inl)) (B_gᵀ *ᵥ sigmaSlice x 1) := by
  rw [poroB_def, sigmaCol2_transpose_mulVec]
  have hs0 : ∀ h : (nu ⊕ nu) → ℝ, (∑ i : poroIdx nu np 0, h i) =
      ∑ a, h (Sum.inl a) + ∑ b, h (Sum.inr b) := fun h ↦ by
    convert Fintype.sum_sum_type h; rfl
  ext (f | g)
  · simp [Matrix.mulVec, dotProduct, poroB₁_def, poroB₂_def, hs0, Matrix.fromCols_apply_inl]
  · simp only [Pi.add_apply, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      poroB₁_def, poroB₂_def, hs0, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.fromCols_apply_inr,
      zero_add]
    congr 1

/-- Internal coupling port matrix `BHat₁ = [α Dᵀ; 0]` for Subsystem 1. -/
def poroBHat₁ (α : ℝ) (D : Matrix np nu ℝ) : Matrix (nu ⊕ nu) np ℝ := poroJ₁₂ α D

theorem poroBHat₁_def (α : ℝ) (D : Matrix np nu ℝ) : poroBHat₁ α D = poroJ₁₂ α D := by rfl

/-- Subsystem 1 internal port output `y₁ = BHat₁ᵀ [w; v] = α D w` (`arXiv_preprint.tex:1048`). -/
theorem poroBHat₁_transpose_mulVec [Fintype nu] (α : ℝ) (D : Matrix np nu ℝ)
    (x₁ : nu ⊕ nu → ℝ) :
    (poroBHat₁ α D)ᵀ *ᵥ x₁ = α • (D *ᵥ (x₁ ∘ Sum.inl)) := by
  rw [poroBHat₁_def, poroJ₁₂_def]; ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- Literal paper coupling matrix `CHat_lit = [[0, I], [-I, 0]]` (`arXiv_preprint.tex:1059-1061`).
-/
def poroCHatLit [DecidableEq np] : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ :=
  sigmaBlock2 0 1 (-1) 0

theorem poroCHatLit_def [DecidableEq np] :
    (poroCHatLit : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ) =
      sigmaBlock2 0 1 (-1) 0 := by rfl

@[simp, grind =] theorem poroCHatLit_submatrix_zero_one [DecidableEq np] :
    (poroCHatLit : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ).submatrix
      (Sigma.mk 0) (Sigma.mk 1) = 1 := by
  rw [poroCHatLit_def, sigmaBlock2_submatrix_zero_one]

/-- Repaired skew-symmetric coupling matrix `CHat_rep = [[0, -I], [I, 0]]` for the poroelastic
decoupling. -/
def poroCHatRep [DecidableEq np] : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ :=
  sigmaBlock2 0 (-1) 1 0

theorem poroCHatRep_def [DecidableEq np] :
    (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ) =
      sigmaBlock2 0 (-1) 1 0 := by rfl

@[simp, grind =] theorem poroCHatRep_submatrix_zero_one [DecidableEq np] :
    (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ).submatrix
      (Sigma.mk 0) (Sigma.mk 1) = -1 := by
  rw [poroCHatRep_def, sigmaBlock2_submatrix_zero_one]

@[simp, grind =] theorem poroCHatRep_submatrix_one_zero [DecidableEq np] :
    (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ).submatrix
      (Sigma.mk 1) (Sigma.mk 0) = 1 := by
  rw [poroCHatRep_def, sigmaBlock2_submatrix_one_zero]

/-- Skew-symmetry of `poroCHatRep`. -/
theorem poroCHatRep_transpose_eq_neg [DecidableEq np] :
    (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ)ᵀ = -poroCHatRep := by
  rw [poroCHatRep_def, sigmaBlock2_transpose, sigmaBlock2_neg]
  simp only [transpose_zero, transpose_neg, transpose_one, neg_zero, neg_neg]

/-- Diagonal blocks of `poroCHatRep` vanish. -/
theorem poroCHatRep_diag_zero [DecidableEq np] (i : Fin 2) :
    (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ).submatrix
      (Sigma.mk i) (Sigma.mk i) = 0 := by
  rw [poroCHatRep_def]; rcases fin2_eq i with rfl | rfl
  · exact sigmaBlock2_submatrix_zero_zero _ _ _ _
  · exact sigmaBlock2_submatrix_one_one _ _ _ _

/-- Off-diagonal Case 3 compatibility for the repaired poroelastic coupling matrix:
`(poroJ - poroR)_{ij} = -(BHat_i * poroCHatRep_{ij} * BHat_jᵀ)` for `i ≠ j`. -/
theorem poro_offDiag_compat [Fintype np] [DecidableEq np]
    (K_u : Matrix nu nu ℝ) (α κ ν : ℝ) (K_p : Matrix np np ℝ) (D : Matrix np nu ℝ)
    {i j : Fin 2} (hij : i ≠ j) :
    let BHat : ∀ k : Fin 2, Matrix (poroIdx nu np k) np ℝ :=
      fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) np ℝ) (poroBHat₁ α D) (1 : Matrix np np ℝ)
    (poroJ K_u α D - poroR (nu := nu) κ ν K_p).submatrix (Sigma.mk i) (Sigma.mk j) =
      -(BHat i *
        (poroCHatRep : Matrix (Σ _ : Fin 2, np) (Σ _ : Fin 2, np) ℝ).submatrix
          (Sigma.mk i) (Sigma.mk j) *
        (BHat j)ᵀ) := by
  dsimp only; rw [poroR_def]
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
  · exact absurd rfl hij
  · rw [submatrix_sub_apply, poroJ_submatrix_zero_one,
      blockDiagonal'_fin2_submatrix_ne _ (by decide), sub_zero, fin2Fn_zero, fin2Fn_one,
      poroCHatRep_submatrix_zero_one, poroBHat₁_def, transpose_one, Matrix.mul_neg,
      Matrix.mul_one, Matrix.mul_one, neg_neg]
  · rw [submatrix_sub_apply, poroJ_submatrix_one_zero,
      blockDiagonal'_fin2_submatrix_ne _ (by decide), sub_zero, fin2Fn_one, fin2Fn_zero,
      poroCHatRep_submatrix_one_zero, poroBHat₁_def, Matrix.one_mul, Matrix.one_mul]
  · exact absurd rfl hij

/-- Full trajectory equivalence between the monolithic poroelastic pHODE and its 2-subsystem
decoupled formulation with repaired coupling matrix `poroCHatRep = [[0, -I], [I, 0]]` and
external port blocks `poroB₁, poroB₂`. -/
theorem poro_decouple_trajectory_iff [Fintype nu] [Fintype np] [DecidableEq np]
    [Fintype nf] [Fintype ng]
    {I : Set ℝ} (ρ : ℝ) (M_u K_u : Matrix nu nu ℝ) (α κ ν M : ℝ)
    (M_p K_p : Matrix np np ℝ) (D : Matrix np nu ℝ)
    (B_f : Matrix nu nf ℝ) (B_g : Matrix np ng ℝ)
    {x : ℝ → (Σ i : Fin 2, poroIdx nu np i) → ℝ} {u y : ℝ → nf ⊕ ng → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ
        (fun _ ↦ poroE ρ M_u K_u M M_p) (fun _ ↦ poroJ K_u α D)
        (fun _ ↦ poroR κ ν K_p) (fun _ ↦ poroB B_f B_g) id x u y ↔
      ∃ (uHat yHat : ℝ → (Σ _ : Fin 2, np) → ℝ) (yBar : ℝ → Fin 2 → nf ⊕ ng → ℝ),
        IsDecoupledTrajectoryOn I (fun _ ↦ Set.univ)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
            (poroE₁ ρ M_u K_u) (poroE₂ M M_p) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
            (poroJ₁ K_u) 0 i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (poroIdx nu np k) ℝ)
            0 (poroR₂ κ ν K_p) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) np ℝ)
            (poroBHat₁ α D) (1 : Matrix np np ℝ) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) (nf ⊕ ng) ℝ)
            (poroB₁ B_f) (poroB₂ B_g) i)
          poroCHatRep (fun _ ↦ id) (fun i t ↦ sigmaSlice (x t) i) uHat yHat u yBar y := by
  have hdom : coupledDomain (fun _ : Fin 2 ↦ Set.univ) =
      (Set.univ : Set ((Σ i : Fin 2, poroIdx nu np i) → ℝ)) := by ext v; simp
  rw [← hdom]
  exact decouple_case3_trajectory_iff
    (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx nu np k) np ℝ)
      (poroBHat₁ α D) (1 : Matrix np np ℝ) i)
    (fun _ _ ↦ poroE_def _ _ _ _ _) (fun i _ _ ↦ by rcases fin2_eq i with rfl | rfl <;> simp)
    (fun i _ _ ↦ by rw [poroR_def, blockDiagonal'_fin2_submatrix_diag])
    (fun i _ _ ↦ by rw [poroB_def]; rcases fin2_eq i with rfl | rfl <;> simp)
    (fun _ _ _ ↦ rfl) poroCHatRep_diag_zero
    (fun _ _ _ _ hij ↦ poro_offDiag_compat K_u α κ ν K_p D hij)

/-- Coupling-sign erratum (`arXiv_preprint.tex:1041-1065`): on `Fin 1` with unit material
matrices, the system satisfies `IsSpecialPHSystem`, yet the literal `poroCHatLit = [[0, I],
[-I, 0]]` produces the negated off-diagonal block `-(BHat₁ * CHat_lit₀₁ * BHat₂ᵀ) ≠ (J - R)₀₁`
and refutes a genuine constant monolithic trajectory `w = 0, v = 0, p = 1, f = -1, g = 1`. -/
theorem poro_literal_coupling_sign_erratum :
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : (Σ i : Fin 2, poroIdx (Fin 1) (Fin 1) i) → ℝ :=
      sigmaConcat (fin2Fn (P := fun k ↦ poroIdx (Fin 1) (Fin 1) k → ℝ)
        (Sum.elim 0 0) (fun _ ↦ 1))
    let u₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (-1) 1
    let y₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 0 1
    IsSpecialPHSystem Set.univ
        (fun _ ↦ poroE 1 M₁ M₁ 1 M₁) (fun _ ↦ poroJ M₁ 1 M₁)
        (fun _ ↦ poroR 1 1 M₁) (poroH 1 M₁ M₁ 1 M₁) id (fun x ↦ poroE 1 M₁ M₁ 1 M₁ *ᵥ x) ∧
      (poroJ M₁ 1 M₁ - poroR (nu := Fin 1) 1 1 M₁).submatrix (Sigma.mk 0) (Sigma.mk 1) ≠
        -(poroBHat₁ 1 M₁ *
          (poroCHatLit : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ).submatrix
            (Sigma.mk 0) (Sigma.mk 1) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) ∧
      IsSpecialPHTrajectoryOn Set.univ Set.univ
        (fun _ ↦ poroE 1 M₁ M₁ 1 M₁) (fun _ ↦ poroJ M₁ 1 M₁)
        (fun _ ↦ poroR 1 1 M₁) (fun _ ↦ poroB M₁ M₁)
        id (fun _ ↦ x₀) (fun _ ↦ u₀) (fun _ ↦ y₀) ∧
      ¬ ∃ (uHat yHat : ℝ → (Σ _ : Fin 2, Fin 1) → ℝ) (yBar : ℝ → Fin 2 → Fin 1 ⊕ Fin 1 → ℝ),
        IsDecoupledTrajectoryOn Set.univ (fun _ ↦ Set.univ)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx (Fin 1) (Fin 1) k)
            (poroIdx (Fin 1) (Fin 1) k) ℝ) (poroE₁ 1 M₁ M₁) (poroE₂ 1 M₁) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx (Fin 1) (Fin 1) k)
            (poroIdx (Fin 1) (Fin 1) k) ℝ) (poroJ₁ M₁) 0 i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx (Fin 1) (Fin 1) k)
            (poroIdx (Fin 1) (Fin 1) k) ℝ) 0 (poroR₂ 1 1 M₁) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx (Fin 1) (Fin 1) k) (Fin 1) ℝ)
            (poroBHat₁ 1 M₁) (1 : Matrix (Fin 1) (Fin 1) ℝ) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (poroIdx (Fin 1) (Fin 1) k)
            (Fin 1 ⊕ Fin 1) ℝ) (poroB₁ M₁) (poroB₂ M₁) i)
          poroCHatLit (fun _ ↦ id) (fun i _ ↦ sigmaSlice x₀ i)
          uHat yHat (fun _ ↦ u₀) yBar (fun _ ↦ y₀) := by
  dsimp only
  let x₀ : (Σ i : Fin 2, poroIdx (Fin 1) (Fin 1) i) → ℝ :=
    sigmaConcat (fin2Fn (P := fun k ↦ poroIdx (Fin 1) (Fin 1) k → ℝ)
      (Sum.elim 0 0) (fun _ ↦ 1))
  refine ⟨poro_isSpecialPHSystem 1 1 1 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      transpose_one transpose_one transpose_one (by norm_num) Matrix.PosSemidef.one, ?_, ?_, ?_⟩
  · intro h
    rw [submatrix_sub_apply, poroJ_submatrix_zero_one, poroR_def,
      blockDiagonal'_fin2_submatrix_ne _ (by decide), sub_zero, poroCHatLit_submatrix_zero_one,
      poroBHat₁_def, transpose_one, Matrix.mul_one, Matrix.mul_one] at h
    have h00 := congrArg (fun A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ ↦ A (Sum.inl 0) 0) h
    simp only [poroJ₁₂_def, Matrix.fromRows_apply_inl, one_smul, transpose_one,
      Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  · refine isSpecialPHTrajectoryOn_iff.mpr
      ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [deriv_const', mulVec_zero, id_eq, sub_mulVec, poroJ_def, poroR_def, poroB_def,
        sigmaBlock2_mulVec_sigmaConcat, blockDiagonal'_mulVec_sigmaConcat, sigmaCol2_mulVec]
      have hs1 : ∀ f : Fin 1 → ℝ, (∑ x : poroIdx (Fin 1) (Fin 1) 1, f x) = f 0 := fun f ↦ by
        convert Fin.sum_univ_one f; rfl
      ext ⟨i, a⟩; rcases fin2_eq i with rfl | rfl
      · rcases a with a | a <;> fin_cases a <;>
          simp [poroJ₁_def, poroJ₁₂_def, poroB₁_def, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, hs1]
      · have ha := Fin.eq_zero a; subst ha
        simp [poroJ₁₂_def, poroR₂_def, poroB₂_def, Matrix.mulVec, dotProduct, hs1]
    · rw [poro_output_eq]; ext (k | k) <;> fin_cases k <;>
        simp [transpose_one, one_mulVec, sigmaSlice_sigmaConcat]
  · rintro ⟨uHat, yHat, yBar, hDec⟩
    rcases isDecoupledTrajectoryOn_iff.mp hDec with ⟨_, _, hOde, hyHat, _, hCoup, _⟩
    have hy1 : sigmaSlice (yHat 0) 1 0 = 1 := by
      simpa [x₀, transpose_one, one_mulVec, sigmaSlice_sigmaConcat] using
        congrFun (hyHat 1 0 (Set.mem_univ 0)) 0
    have hc0 := congrFun (hCoup 0 (Set.mem_univ 0)) ⟨0, 0⟩
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      poroCHatLit_def, sigmaBlock2_apply_zero_zero, sigmaBlock2_apply_zero_one,
      Matrix.zero_apply, zero_mul, Matrix.one_apply_eq, one_mul, zero_add] at hc0
    have hu0 : sigmaSlice (uHat 0) 0 0 = -1 := by
      have : uHat 0 ⟨0, 0⟩ + sigmaSlice (yHat 0) 1 0 = 0 := hc0
      rw [hy1] at this; change uHat 0 ⟨0, 0⟩ = -1; linarith
    have hOde0w := congrFun (hOde 0 0 (Set.mem_univ 0)) (Sum.inl 0)
    have hz : (Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)) = 0 := by ext (x | x) <;> rfl
    rw [deriv_const 0 _, mulVec_zero] at hOde0w
    simp only [fin2Fn_zero, poroJ₁_def, poroBHat₁_def, poroJ₁₂_def, poroB₁_def,
      sigmaSlice_sigmaConcat, sub_zero, id_eq, Pi.add_apply, Pi.zero_apply, hz, mulVec_zero,
      zero_add] at hOde0w
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.one_apply,
      zero_mul, add_zero, one_mul] at hOde0w
    linarith

end PoroMatrices

end PoroelasticExample

/-! ### 3. Example 3: Discretized Maxwell's equations (`arXiv_preprint.tex:1070–1224`) -/

section MaxwellExample

/-- State index family `(na ⊕ nφ, nh)` partitioning `[d_t a; φ; h]` into `(d_t a, φ)` and `h`. -/
@[reducible, expose] def maxwellIdx (na nφ nh : Type u) : Fin 2 → Type u :=
  fun i ↦ if i.1 = 0 then (na ⊕ nφ) else nh

instance instFintypeMaxwellIdx (na nφ nh : Type u) [Fintype na] [Fintype nφ] [Fintype nh]
    (i : Fin 2) : Fintype (maxwellIdx na nφ nh i) :=
  Fin.cases (motive := fun j ↦ Fintype (maxwellIdx na nφ nh j))
    (inferInstance : Fintype (na ⊕ nφ)) (fun _ ↦ (inferInstance : Fintype nh)) i

instance instFiniteMaxwellIdx (na nφ nh : Type u) [Finite na] [Finite nφ] [Finite nh]
    (i : Fin 2) : Finite (maxwellIdx na nφ nh i) :=
  Fin.cases (motive := fun j ↦ Finite (maxwellIdx na nφ nh j))
    (inferInstance : Finite (na ⊕ nφ)) (fun _ ↦ (inferInstance : Finite nh)) i

section MaxwellMatrices

variable {na nφ nh : Type u}

private lemma fromBlocks_congruence_eq [Fintype na] [DecidableEq na]
    (M : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    (Matrix.fromCols (1 : Matrix na na ℝ) G)ᵀ * M * Matrix.fromCols (1 : Matrix na na ℝ) G =
      Matrix.fromBlocks M (M * G) (Gᵀ * M) (Gᵀ * M * G) := by
  ext (i | j) (k | l) <;>
    simp [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]

/-- Subsystem 1 Maxwell flow matrix `E₁ = [Mε, Mε G; Gᵀ Mε, Gᵀ Mε G]`. -/
def maxwellE₁ [Fintype na] (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    Matrix (na ⊕ nφ) (na ⊕ nφ) ℝ :=
  Matrix.fromBlocks Mε (Mε * G) (Gᵀ * Mε) (Gᵀ * Mε * G)

theorem maxwellE₁_def [Fintype na] (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    maxwellE₁ Mε G = Matrix.fromBlocks Mε (Mε * G) (Gᵀ * Mε) (Gᵀ * Mε * G) := by rfl

/-- Monolithic Maxwell flow matrix `E_Maxwell = diag(E₁, Mμ)`. -/
def maxwellE [Fintype na] (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ) :
    Matrix (Σ i : Fin 2, maxwellIdx na nφ nh i) (Σ i : Fin 2, maxwellIdx na nφ nh i) ℝ :=
  Matrix.blockDiagonal' (fin2Fn (maxwellE₁ Mε G) Mμ)

theorem maxwellE_def [Fintype na] (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ)
    (Mμ : Matrix nh nh ℝ) :
    maxwellE Mε G Mμ = Matrix.blockDiagonal' (fin2Fn (maxwellE₁ Mε G) Mμ) := by rfl

/-- Monolithic Maxwell interconnection matrix `J` with blocks `J₁₂ = [-Cᵀ; 0]`, `J₂₁ = [C, 0]`. -/
def maxwellJ (C : Matrix nh na ℝ) :
    Matrix (Σ i : Fin 2, maxwellIdx na nφ nh i) (Σ i : Fin 2, maxwellIdx na nφ nh i) ℝ :=
  sigmaBlock2 0 (Matrix.fromRows (-Cᵀ) 0) (Matrix.fromCols C 0) 0

theorem maxwellJ_def (C : Matrix nh na ℝ) :
    maxwellJ (nφ := nφ) C =
      sigmaBlock2 0 (Matrix.fromRows (-Cᵀ) 0) (Matrix.fromCols C 0) 0 := by rfl

@[simp, grind =] theorem maxwellJ_submatrix_zero_one (C : Matrix nh na ℝ) :
    (maxwellJ (nφ := nφ) C).submatrix (Sigma.mk 0) (Sigma.mk 1) = Matrix.fromRows (-Cᵀ) 0 := by
  rw [maxwellJ_def, sigmaBlock2_submatrix_zero_one]

@[simp, grind =] theorem maxwellJ_submatrix_one_zero (C : Matrix nh na ℝ) :
    (maxwellJ (nφ := nφ) C).submatrix (Sigma.mk 1) (Sigma.mk 0) = Matrix.fromCols C 0 := by
  rw [maxwellJ_def, sigmaBlock2_submatrix_one_zero]

/-- Subsystem 1 Maxwell dissipation matrix `R₁ = [Mκ, Mκ G; Gᵀ Mκ, Gᵀ Mκ G]`. -/
def maxwellR₁ [Fintype na] (Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    Matrix (na ⊕ nφ) (na ⊕ nφ) ℝ :=
  Matrix.fromBlocks Mκ (Mκ * G) (Gᵀ * Mκ) (Gᵀ * Mκ * G)

theorem maxwellR₁_def [Fintype na] (Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    maxwellR₁ Mκ G = Matrix.fromBlocks Mκ (Mκ * G) (Gᵀ * Mκ) (Gᵀ * Mκ * G) := by rfl

/-- Monolithic Maxwell dissipation matrix `R = diag(R₁, 0)`. -/
def maxwellR [Fintype na] (Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    Matrix (Σ i : Fin 2, maxwellIdx na nφ nh i) (Σ i : Fin 2, maxwellIdx na nφ nh i) ℝ :=
  Matrix.blockDiagonal' (fin2Fn (maxwellR₁ Mκ G) 0)

theorem maxwellR_def [Fintype na] (Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) :
    maxwellR (nh := nh) Mκ G = Matrix.blockDiagonal' (fin2Fn (maxwellR₁ Mκ G) 0) := by rfl

/-- Subsystem 1 external port matrix `B₁ = [I; Gᵀ]`. -/
def maxwellB₁ [DecidableEq na] (G : Matrix na nφ ℝ) : Matrix (na ⊕ nφ) na ℝ :=
  Matrix.fromRows 1 Gᵀ

theorem maxwellB₁_def [DecidableEq na] (G : Matrix na nφ ℝ) :
    maxwellB₁ G = Matrix.fromRows 1 Gᵀ := by rfl

/-- Monolithic Maxwell external port matrix `B = [I; Gᵀ; 0]`. -/
def maxwellB [DecidableEq na] (G : Matrix na nφ ℝ) :
    Matrix (Σ i : Fin 2, maxwellIdx na nφ nh i) na ℝ :=
  sigmaCol2 (maxwellB₁ G) (0 : Matrix nh na ℝ)

theorem maxwellB_def [DecidableEq na] (G : Matrix na nφ ℝ) :
    maxwellB (nh := nh) G = sigmaCol2 (maxwellB₁ G) (0 : Matrix nh na ℝ) := by rfl

/-- `maxwellJ` is unconditionally skew-symmetric (`Jᵀ = -J`). -/
theorem maxwellJ_transpose_eq_neg (C : Matrix nh na ℝ) :
    (maxwellJ (nφ := nφ) C)ᵀ = -maxwellJ (nφ := nφ) C := by
  rw [maxwellJ_def, sigmaBlock2_transpose, sigmaBlock2_neg]
  refine sigmaBlock2_congr (by rw [transpose_zero, neg_zero]) ?_ ?_
    (by rw [transpose_zero, neg_zero])
  · ext (a | φ) h <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  · ext h (a | φ) <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

/-- Symmetry of `maxwellE₁` when `Mεᵀ = Mε`. -/
theorem maxwellE₁_isSymm [Fintype na] {Mε : Matrix na na ℝ} (G : Matrix na nφ ℝ)
    (hMε : Mεᵀ = Mε) : (maxwellE₁ Mε G)ᵀ = maxwellE₁ Mε G := by
  classical
  rw [maxwellE₁_def, ← fromBlocks_congruence_eq, transpose_mul, transpose_mul,
    transpose_transpose, hMε, Matrix.mul_assoc]

/-- Symmetry of `maxwellE` when `Mεᵀ = Mε` and `Mμᵀ = Mμ`. -/
theorem maxwellE_isSymm [Fintype na] {Mε : Matrix na na ℝ} (G : Matrix na nφ ℝ)
    {Mμ : Matrix nh nh ℝ} (hMε : Mεᵀ = Mε) (hMμ : Mμᵀ = Mμ) :
    (maxwellE Mε G Mμ)ᵀ = maxwellE Mε G Mμ := by
  rw [maxwellE_def, Matrix.blockDiagonal'_transpose]; congr 1; ext i a b
  rcases fin2_eq i with rfl | rfl
  · change (maxwellE₁ Mε G)ᵀ a b = maxwellE₁ Mε G a b; rw [maxwellE₁_isSymm G hMε]
  · change Mμᵀ a b = Mμ a b; rw [hMμ]

/-- Positive semidefiniteness of `maxwellR₁` via `Vᵀ * Mκ * V` (`Dynamics.congruence_posSemidef`).
-/
theorem maxwellR₁_posSemidef [Fintype na] [Finite nφ] {Mκ : Matrix na na ℝ}
    (G : Matrix na nφ ℝ) (hMκ : Mκ.PosSemidef) : (maxwellR₁ Mκ G).PosSemidef := by
  classical
  have := Fintype.ofFinite nφ
  rw [maxwellR₁_def, ← fromBlocks_congruence_eq]
  exact Dynamics.congruence_posSemidef hMκ (Matrix.fromCols 1 G)

/-- Positive semidefiniteness of `maxwellR` when `Mκ.PosSemidef`. -/
theorem maxwellR_posSemidef [Fintype na] [Finite nφ] [Finite nh] {Mκ : Matrix na na ℝ}
    (G : Matrix na nφ ℝ) (hMκ : Mκ.PosSemidef) : (maxwellR (nh := nh) Mκ G).PosSemidef := by
  rw [maxwellR_def, posSemidef_blockDiagonal'_iff]; intro i
  rcases fin2_eq i with rfl | rfl
  · simpa only [fin2Fn_zero] using maxwellR₁_posSemidef G hMκ
  · simpa only [fin2Fn_one] using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix nh nh ℝ))

/-- Block-matrix positive semidefiniteness of `fromBlocks (maxwellR₁ Mκ G) 0 0 0`. -/
theorem maxwellR_fromBlocks_posSemidef [Fintype na] [Finite nφ] [Finite nh]
    {Mκ : Matrix na na ℝ} (G : Matrix na nφ ℝ) (hMκ : Mκ.PosSemidef) :
    (Matrix.fromBlocks (maxwellR₁ Mκ G) (0 : Matrix (na ⊕ nφ) nh ℝ) 0 0).PosSemidef :=
  Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨maxwellR₁_posSemidef G hMκ, Matrix.PosSemidef.zero⟩

/-- Positive semidefiniteness of `maxwellE` when `Mε.PosSemidef` and `Mμ.PosSemidef`. -/
theorem maxwellE_posSemidef [Fintype na] [Finite nφ] [Finite nh] {Mε : Matrix na na ℝ}
    (G : Matrix na nφ ℝ) {Mμ : Matrix nh nh ℝ} (hMε : Mε.PosSemidef) (hMμ : Mμ.PosSemidef) :
    (maxwellE Mε G Mμ).PosSemidef := by
  classical
  have := Fintype.ofFinite nφ
  rw [maxwellE_def, posSemidef_blockDiagonal'_iff]; intro i
  rcases fin2_eq i with rfl | rfl
  · rw [fin2Fn_zero, maxwellE₁_def, ← fromBlocks_congruence_eq]
    exact Dynamics.congruence_posSemidef hMε (Matrix.fromCols 1 G)
  · simpa only [fin2Fn_one] using hMμ

/-- Maxwell port output equation `y = Bᵀ x = d_t a + G φ` (`arXiv_preprint.tex:1126`). -/
theorem maxwell_output_eq [Fintype na] [Fintype nφ] [Fintype nh] [DecidableEq na]
    (G : Matrix na nφ ℝ) (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    (maxwellB (nh := nh) G)ᵀ *ᵥ x =
      sigmaSlice x 0 ∘ Sum.inl + G *ᵥ (sigmaSlice x 0 ∘ Sum.inr) := by
  rw [maxwellB_def, sigmaCol2_transpose_mulVec, transpose_zero, zero_mulVec, add_zero]
  have hs : ∀ h : (na ⊕ nφ) → ℝ, (∑ i : maxwellIdx na nφ nh 0, h i) =
      ∑ a, h (Sum.inl a) + ∑ b, h (Sum.inr b) := fun h ↦ by
    convert Fintype.sum_sum_type h; rfl
  ext k; simp [maxwellB₁_def, Matrix.mulVec, dotProduct, hs, Matrix.one_apply]

/-- Subsystem 1 external port output `y_tilde_1 = B₁ᵀ [v; φ] = v + G φ`
(`arXiv_preprint.tex:1188-1196`). -/
theorem maxwellB₁_transpose_mulVec [Fintype na] [Fintype nφ] [DecidableEq na]
    (G : Matrix na nφ ℝ) (x₁ : na ⊕ nφ → ℝ) :
    (maxwellB₁ G)ᵀ *ᵥ x₁ = x₁ ∘ Sum.inl + G *ᵥ (x₁ ∘ Sum.inr) := by
  ext k
  simp [maxwellB₁_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Literal paper Subsystem 1 Hamiltonian `H₁_lit` (`arXiv_preprint.tex:1147-1150`), omitting
the factor `1/2` on `d_t aᵀ Mε d_t a`. -/
noncomputable def maxwellH₁Lit [Fintype na] [Fintype nφ]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (x₁ : na ⊕ nφ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε * G) *ᵥ (x₁ ∘ Sum.inr)) +
    (x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε) *ᵥ (x₁ ∘ Sum.inl) +
    (x₁ ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (x₁ ∘ Sum.inl)

theorem maxwellH₁Lit_def [Fintype na] [Fintype nφ]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (x₁ : na ⊕ nφ → ℝ) :
    maxwellH₁Lit Mε G x₁ =
      (1 / 2 : ℝ) * ((x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε * G) *ᵥ (x₁ ∘ Sum.inr)) +
        (x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε) *ᵥ (x₁ ∘ Sum.inl) +
        (x₁ ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (x₁ ∘ Sum.inl) := by rfl

/-- Literal paper Maxwell Hamiltonian `H_lit` (`\eqref{eq:Hamiltonian_Maxwell}`,
`arXiv_preprint.tex:1129-1133`), omitting the factor `1/2` on `d_t aᵀ Mε d_t a`. -/
noncomputable def maxwellHLit [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((sigmaSlice x 0 ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε * G) *ᵥ (sigmaSlice x 0 ∘ Sum.inr) +
    sigmaSlice x 1 ⬝ᵥ Mμ *ᵥ sigmaSlice x 1) +
    (sigmaSlice x 0 ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε) *ᵥ (sigmaSlice x 0 ∘ Sum.inl) +
    (sigmaSlice x 0 ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl)

theorem maxwellHLit_def [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    maxwellHLit Mε G Mμ x =
      (1 / 2 : ℝ) * ((sigmaSlice x 0 ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε * G) *ᵥ (sigmaSlice x 0 ∘ Sum.inr) +
        sigmaSlice x 1 ⬝ᵥ Mμ *ᵥ sigmaSlice x 1) +
        (sigmaSlice x 0 ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε) *ᵥ (sigmaSlice x 0 ∘ Sum.inl) +
        (sigmaSlice x 0 ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl) := by rfl

/-- Repaired Subsystem 1 Maxwell Hamiltonian `H₁_rep = (1 / 2) * ([v; φ]ᵀ E₁ [v; φ])`. -/
noncomputable def maxwellH₁Rep [Fintype na] [Fintype nφ]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (x₁ : na ⊕ nφ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x₁ ⬝ᵥ maxwellE₁ Mε G *ᵥ x₁)

theorem maxwellH₁Rep_def [Fintype na] [Fintype nφ]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (x₁ : na ⊕ nφ → ℝ) :
    maxwellH₁Rep Mε G x₁ = (1 / 2 : ℝ) * (x₁ ⬝ᵥ maxwellE₁ Mε G *ᵥ x₁) := by rfl

/-- Expanded quadratic form of `maxwellH₁Rep` when `Mεᵀ = Mε`, restoring `1/2` on `vᵀ Mε v`. -/
theorem maxwellH₁Rep_eq_expanded [Fintype na] [Fintype nφ]
    {Mε : Matrix na na ℝ} (G : Matrix na nφ ℝ) (hMε : Mεᵀ = Mε) (x₁ : na ⊕ nφ → ℝ) :
    maxwellH₁Rep Mε G x₁ =
      (1 / 2 : ℝ) * ((x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε * G) *ᵥ (x₁ ∘ Sum.inr)) +
        (x₁ ∘ Sum.inr) ⬝ᵥ (Gᵀ * Mε) *ᵥ (x₁ ∘ Sum.inl) +
        (1 / 2 : ℝ) * ((x₁ ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (x₁ ∘ Sum.inl)) := by
  let v := x₁ ∘ Sum.inl; let φ := x₁ ∘ Sum.inr
  have hx : x₁ = Sum.elim v φ := by ext (a | b) <;> rfl
  have hdot : ∀ (a₁ a₂ : na → ℝ) (b₁ b₂ : nφ → ℝ),
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := fun a₁ a₂ b₁ b₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hcross : v ⬝ᵥ (Mε * G) *ᵥ φ = φ ⬝ᵥ (Gᵀ * Mε) *ᵥ v := by
    calc v ⬝ᵥ (Mε * G) *ᵥ φ = (v ᵥ* (Mε * G)) ⬝ᵥ φ := dotProduct_mulVec _ _ _
      _ = ((Mε * G)ᵀ *ᵥ v) ⬝ᵥ φ := by rw [← mulVec_transpose]
      _ = ((Gᵀ * Mε) *ᵥ v) ⬝ᵥ φ := by rw [transpose_mul, hMε]
      _ = φ ⬝ᵥ (Gᵀ * Mε) *ᵥ v := dotProduct_comm _ _
  rw [maxwellH₁Rep_def, maxwellE₁_def]
  conv_lhs => rw [hx, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot, dotProduct_add, dotProduct_add, hcross]; ring

/-- Subsystem 2 Maxwell Hamiltonian `H₂ = (1 / 2) * (hᵀ Mμ h)`. -/
noncomputable def maxwellH₂ [Fintype nh] (Mμ : Matrix nh nh ℝ) (x₂ : nh → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x₂ ⬝ᵥ Mμ *ᵥ x₂)

theorem maxwellH₂_def [Fintype nh] (Mμ : Matrix nh nh ℝ) (x₂ : nh → ℝ) :
    maxwellH₂ Mμ x₂ = (1 / 2 : ℝ) * (x₂ ⬝ᵥ Mμ *ᵥ x₂) := by rfl

/-- Repaired total Maxwell Hamiltonian `H_rep(x) = (1 / 2) * (xᵀ E_Maxwell x)`. -/
noncomputable def maxwellHRep [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ maxwellE Mε G Mμ *ᵥ x)

theorem maxwellHRep_def [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    maxwellHRep Mε G Mμ x = (1 / 2 : ℝ) * (x ⬝ᵥ maxwellE Mε G Mμ *ᵥ x) := by rfl

/-- Non-negativity of `maxwellHRep` when `Mε.PosSemidef` and `Mμ.PosSemidef`. -/
theorem maxwellHRep_nonneg [Fintype na] [Fintype nφ] [Fintype nh] {Mε : Matrix na na ℝ}
    (G : Matrix na nφ ℝ) {Mμ : Matrix nh nh ℝ} (hMε : Mε.PosSemidef) (hMμ : Mμ.PosSemidef)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    0 ≤ maxwellHRep Mε G Mμ x := by
  rw [maxwellHRep_def]
  exact mul_nonneg (by norm_num)
    ((maxwellE_posSemidef G hMε hMμ).dotProduct_mulVec_nonneg x)

/-- Additivity of the repaired Maxwell Hamiltonian: `H₁_rep + H₂ = H_rep`. -/
theorem maxwellHRep_eq_sum [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    maxwellH₁Rep Mε G (sigmaSlice x 0) + maxwellH₂ Mμ (sigmaSlice x 1) =
      maxwellHRep Mε G Mμ x := by
  rw [maxwellH₁Rep_def, maxwellH₂_def, maxwellHRep_def, maxwellE_def]
  conv_rhs =>
    rw [show x = sigmaConcat (sigmaSlice x) from rfl, blockDiagonal'_mulVec_sigmaConcat,
      dotProduct_sigmaConcat, Fin.sum_univ_two]
  simp only [fin2Fn_zero, fin2Fn_one, mul_add]; congr 1

/-- Separability of `maxwellHRep`: `coupledH (fin2Fn H₁_rep H₂) = maxwellHRep`. -/
theorem maxwellHRep_eq_coupledH [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ) :
    coupledH (fin2Fn (P := fun k ↦ (maxwellIdx na nφ nh k → ℝ) → ℝ)
      (maxwellH₁Rep Mε G) (maxwellH₂ Mμ)) = maxwellHRep Mε G Mμ := by
  ext x; rw [coupledH_def, Fin.sum_univ_two, fin2Fn_zero, fin2Fn_one]
  exact maxwellHRep_eq_sum Mε G Mμ x

/-- Fréchet derivative of `maxwellHRep` equals `E_Maxwell *ᵥ x` when `Mεᵀ = Mε, Mμᵀ = Mμ`. -/
theorem maxwellHRep_hasFDerivAt [Fintype na] [Fintype nφ] [Fintype nh]
    {Mε : Matrix na na ℝ} (G : Matrix na nφ ℝ) {Mμ : Matrix nh nh ℝ}
    (hMε : Mεᵀ = Mε) (hMμ : Mμᵀ = Mμ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) :
    HasFDerivAt (maxwellHRep Mε G Mμ)
      (Dynamics.dotProductCLM (maxwellE Mε G Mμ *ᵥ x)) x := by
  rw [show maxwellHRep Mε G Mμ = fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ maxwellE Mε G Mμ *ᵥ y) from
    funext (maxwellHRep_def Mε G Mμ)]
  exact Dynamics.hasFDerivAt_quadraticForm (maxwellE_isSymm G hMε hMμ) x

/-- The monolithic Maxwell system (with repaired `maxwellHRep`) is a special pHODE on `univ`. -/
theorem maxwell_isSpecialPHSystem [Fintype na] [Fintype nφ] [Fintype nh]
    {Mε Mκ : Matrix na na ℝ} (G : Matrix na nφ ℝ) {Mμ : Matrix nh nh ℝ} (C : Matrix nh na ℝ)
    (hMε : Mεᵀ = Mε) (hMμ : Mμᵀ = Mμ) (hMκ : Mκ.PosSemidef) :
    IsSpecialPHSystem Set.univ
      (fun _ ↦ maxwellE Mε G Mμ) (fun _ ↦ maxwellJ C) (fun _ ↦ maxwellR Mκ G)
      (maxwellHRep Mε G Mμ) id (fun x ↦ maxwellE Mε G Mμ *ᵥ x) := by
  refine isSpecialPHSystem_iff.mpr ⟨fun _ _ ↦ maxwellJ_transpose_eq_neg C,
    fun _ _ ↦ maxwellR_posSemidef G hMκ,
    fun x _ ↦ maxwellHRep_hasFDerivAt G hMε hMμ x, fun x _ ↦ ?_⟩
  rw [maxwellE_isSymm G hMε hMμ, id_eq]

/-- Both decoupled Maxwell subsystems are special pHODE systems via
`decoupled_subsystem_isSpecialPHSystem`, with `J₁ = 0`, `J₂ = 0`, and `R₂ = 0`. -/
theorem maxwell_subsystems_isSpecialPHSystem [Fintype na] [Fintype nφ] [Fintype nh]
    {Mε Mκ : Matrix na na ℝ} (G : Matrix na nφ ℝ) {Mμ : Matrix nh nh ℝ} (C : Matrix nh na ℝ)
    (hMε : Mεᵀ = Mε) (hMμ : Mμᵀ = Mμ) (hMκ : Mκ.PosSemidef) :
    IsSpecialPHSystem Set.univ
        (fun _ ↦ maxwellE₁ Mε G) (fun _ ↦ 0) (fun _ ↦ maxwellR₁ Mκ G)
        (maxwellH₁Rep Mε G) id (fun v ↦ maxwellE₁ Mε G *ᵥ v) ∧
      IsSpecialPHSystem Set.univ
        (fun _ ↦ Mμ) (fun _ ↦ 0) (fun _ ↦ 0)
        (maxwellH₂ Mμ) id (fun v ↦ Mμ *ᵥ v) := by
  let gradSub : ∀ i : Fin 2, (maxwellIdx na nφ nh i → ℝ) → (maxwellIdx na nφ nh i → ℝ) :=
    fun i v ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k)
      (maxwellIdx na nφ nh k) ℝ) (maxwellE₁ Mε G) Mμ i *ᵥ v
  have hdom : coupledDomain (fun _ : Fin 2 ↦ Set.univ) =
      (Set.univ : Set ((Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ)) := by ext x; simp
  have hgrad : coupledGradH gradSub = fun x ↦ maxwellE Mε G Mμ *ᵥ x := by
    ext x ⟨i, a⟩; rw [coupledGradH_def, maxwellE_def]
    conv_rhs => rw [show x = sigmaConcat (sigmaSlice x) from rfl, blockDiagonal'_mulVec_sigmaConcat]
  have hCoupled : IsSpecialPHSystem (coupledDomain (fun _ : Fin 2 ↦ Set.univ))
      (fun _ ↦ maxwellE Mε G Mμ) (fun _ ↦ maxwellJ C) (fun _ ↦ maxwellR Mκ G)
      (coupledH (fin2Fn (P := fun k ↦ (maxwellIdx na nφ nh k → ℝ) → ℝ)
        (maxwellH₁Rep Mε G) (maxwellH₂ Mμ)))
      id (coupledGradH gradSub) := by
    rw [hdom, maxwellHRep_eq_coupledH, hgrad]
    exact maxwell_isSpecialPHSystem G C hMε hMμ hMκ
  have hBoth := decoupled_subsystem_isSpecialPHSystem hCoupled
    (ESub := fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k)
      (maxwellIdx na nφ nh k) ℝ) (maxwellE₁ Mε G) Mμ i)
    (JSub := fun _ _ ↦ 0)
    (RSub := fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k)
      (maxwellIdx na nφ nh k) ℝ) (maxwellR₁ Mκ G) 0 i)
    (zSub := fun _ ↦ id) (fun _ ↦ Set.univ_nonempty) (fun _ _ ↦ maxwellE_def _ _ _)
    (fun i _ _ ↦ by rw [maxwellJ_def]; rcases fin2_eq i with rfl | rfl <;> simp)
    (fun i _ _ ↦ by rw [maxwellR_def, blockDiagonal'_fin2_submatrix_diag]) (fun _ _ _ ↦ rfl)
  have h0 := hBoth 0; have h1 := hBoth 1
  simp only [gradSub, fin2Fn_zero, fin2Fn_one] at h0 h1
  exact ⟨by convert h0; rfl, by convert h1; rfl⟩

/-- Difference between the literal Subsystem 1 Maxwell Hamiltonian `H₁_lit` and `H₁_rep`. -/
theorem maxwellH₁Lit_eq_rep_add [Fintype na] [Fintype nφ]
    {Mε : Matrix na na ℝ} (G : Matrix na nφ ℝ) (hMε : Mεᵀ = Mε) (x₁ : na ⊕ nφ → ℝ) :
    maxwellH₁Lit Mε G x₁ =
      maxwellH₁Rep Mε G x₁ + (1 / 2 : ℝ) * ((x₁ ∘ Sum.inl) ⬝ᵥ Mε *ᵥ (x₁ ∘ Sum.inl)) := by
  rw [maxwellH₁Lit_def, maxwellH₁Rep_eq_expanded G hMε x₁]; ring

/-- Universe-polymorphic form of the Maxwell Hamiltonian `1/2` erratum: `maxwellHLit` fails
`HasFDerivAt (maxwellHLit ...) (dotProductCLM ((maxwellE ...)ᵀ *ᵥ x)) x` whenever
`Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl) ≠ 0`. -/
theorem maxwell_hamiltonian_erratum_general [Fintype na] [Fintype nφ] [Fintype nh]
    (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ)
    (hMε : Mεᵀ = Mε) (hMμ : Mμᵀ = Mμ) (hv : Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl) ≠ 0) :
    ¬ HasFDerivAt (maxwellHLit Mε G Mμ)
      (Dynamics.dotProductCLM ((maxwellE Mε G Mμ)ᵀ *ᵥ x)) x := by
  intro hLit
  let projV : ((Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) →L[ℝ] (na → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ sigmaSlice y 0 ∘ Sum.inl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
  have hDiff : ∀ y, maxwellHLit Mε G Mμ y =
      maxwellHRep Mε G Mμ y + (1 / 2 : ℝ) * (projV y ⬝ᵥ Mε *ᵥ projV y) := fun y ↦ by
    have hsplit : maxwellHLit Mε G Mμ y =
        maxwellH₁Lit Mε G (sigmaSlice y 0) + maxwellH₂ Mμ (sigmaSlice y 1) := by
      rw [maxwellHLit_def, maxwellH₁Lit_def, maxwellH₂_def, mul_add]; ac_rfl
    rw [hsplit, maxwellH₁Lit_eq_rep_add G hMε, ← maxwellHRep_eq_sum]
    change maxwellH₁Rep Mε G (sigmaSlice y 0) +
        (1 / 2 : ℝ) * (projV y ⬝ᵥ Mε *ᵥ projV y) + maxwellH₂ Mμ (sigmaSlice y 1) = _
    ring
  have hQuad := (Dynamics.hasFDerivAt_quadraticForm hMε (projV x)).comp x projV.hasFDerivAt
  have hRep := maxwellHRep_hasFDerivAt G hMε hMμ x
  rw [← maxwellE_isSymm G hMε hMμ] at hRep
  have hEq := hLit.unique
    ((hRep.add hQuad).congr_of_eventuallyEq (Filter.Eventually.of_forall hDiff))
  apply hv; ext a; classical
  let e : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ :=
    sigmaConcat (fin2Fn (P := fun k ↦ maxwellIdx na nφ nh k → ℝ)
      (Sum.elim (Pi.single a (1 : ℝ)) 0) 0)
  have hval := congrArg (fun f : ((Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ) →L[ℝ] ℝ ↦ f e) hEq
  simp only [add_apply, ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply] at hval
  have hev : projV e = Pi.single a (1 : ℝ) := by
    ext b; change (sigmaSlice e 0 ∘ Sum.inl) b = _; simp [e, Pi.single_apply]
  have hzero : Mε *ᵥ projV x ⬝ᵥ Pi.single a (1 : ℝ) = 0 := by rw [← hev]; linarith
  change (Mε *ᵥ projV x) a = 0; simpa only [dotProduct_single, mul_one] using hzero

/-- Hamiltonian `1/2` erratum (`arXiv_preprint.tex:1133, 1150`): `maxwellHLit` fails
`HasFDerivAt (maxwellHLit ...) (dotProductCLM ((maxwellE ...)ᵀ *ᵥ x)) x` whenever
`Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl) ≠ 0`, exhibited explicitly on `Fin 1`. -/
theorem maxwell_hamiltonian_erratum :
    (∀ {na nφ nh : Type u} [Fintype na] [Fintype nφ] [Fintype nh]
        (Mε : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
        (x : (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ),
        Mεᵀ = Mε → Mμᵀ = Mμ → Mε *ᵥ (sigmaSlice x 0 ∘ Sum.inl) ≠ 0 →
        ¬ HasFDerivAt (maxwellHLit Mε G Mμ)
          (Dynamics.dotProductCLM ((maxwellE Mε G Mμ)ᵀ *ᵥ x)) x) ∧
      (let M₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
       let G₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
       let x₀ : (Σ i : Fin 2, maxwellIdx (Fin 1) (Fin 1) (Fin 1) i) → ℝ :=
         sigmaConcat (fin2Fn (P := fun k ↦ maxwellIdx (Fin 1) (Fin 1) (Fin 1) k → ℝ)
           (Sum.elim 1 0) (fun _ ↦ 0))
       M₁ᵀ = M₁ ∧ M₁.PosSemidef ∧
         ¬ HasFDerivAt (maxwellHLit M₁ G₀ M₁)
           (Dynamics.dotProductCLM ((maxwellE M₁ G₀ M₁)ᵀ *ᵥ x₀)) x₀) := by
  refine ⟨fun Mε G Mμ x hMε hMμ hv ↦
      maxwell_hamiltonian_erratum_general.{u} Mε G Mμ x hMε hMμ hv, ?_⟩
  dsimp only
  let x₀ : (Σ i : Fin 2, maxwellIdx (Fin 1) (Fin 1) (Fin 1) i) → ℝ :=
    sigmaConcat (fin2Fn (P := fun k ↦ maxwellIdx (Fin 1) (Fin 1) (Fin 1) k → ℝ)
      (Sum.elim 1 0) (fun _ ↦ 0))
  refine ⟨transpose_one, Matrix.PosSemidef.one,
    maxwell_hamiltonian_erratum_general.{0} 1 0 1 x₀ transpose_one transpose_one ?_⟩
  intro h; have h0 := congrFun h 0; simp [x₀, sigmaSlice_sigmaConcat] at h0

/-- Universe-polymorphic Subsystem 1 `+R₁` non-negation lemma: when `Mκ = 1` and
`(z₁ ∘ Sum.inl) + G *ᵥ (z₁ ∘ Sum.inr) ≠ 0`, `maxwellR₁ 1 G *ᵥ z₁ ≠ -(maxwellR₁ 1 G *ᵥ z₁)`. -/
theorem maxwell_subsystem1_sign_erratum_general [Fintype na] [Fintype nφ] [DecidableEq na]
    (G : Matrix na nφ ℝ) (z₁ : na ⊕ nφ → ℝ)
    (hnz : z₁ ∘ Sum.inl + G *ᵥ (z₁ ∘ Sum.inr) ≠ 0) :
    maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁ ≠ -(maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) := by
  intro heq
  have hrow : (maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) ∘ Sum.inl =
      z₁ ∘ Sum.inl + G *ᵥ (z₁ ∘ Sum.inr) := by
    ext a
    simp only [Function.comp_apply, maxwellR₁_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.mul_one, Matrix.one_mul,
      Pi.add_apply]
    congr 1; simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.one_mulVec (z₁ ∘ Sum.inl)) a
  apply hnz; ext a
  have ha := congrFun heq (Sum.inl a)
  change (maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) (Sum.inl a) =
    -((maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) (Sum.inl a)) at ha
  have hzero : ((maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) ∘ Sum.inl) a = 0 := by
    change (maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁) (Sum.inl a) = 0; linarith
  rwa [hrow] at hzero

/-- Subsystem 1 `+R₁` dissipation-sign erratum (`arXiv_preprint.tex:1166-1169`):
when `Mκ = 1` and `(z₁ ∘ Sum.inl) + G *ᵥ (z₁ ∘ Sum.inr) ≠ 0`, `maxwellR₁ 1 G *ᵥ z₁ ≠
-(maxwellR₁ 1 G *ᵥ z₁)`; and on `Fin 1`, a genuine constant monolithic trajectory fails the
literal `+R₁` Subsystem 1 equation. -/
theorem maxwell_subsystem1_sign_erratum :
    (∀ {na nφ : Type u} [Fintype na] [Fintype nφ] [DecidableEq na]
        (G : Matrix na nφ ℝ) (z₁ : na ⊕ nφ → ℝ),
        z₁ ∘ Sum.inl + G *ᵥ (z₁ ∘ Sum.inr) ≠ 0 →
        maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁ ≠
          -(maxwellR₁ (1 : Matrix na na ℝ) G *ᵥ z₁)) ∧
      (let M₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
       let G₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
       let C₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
       let x₀ : (Σ i : Fin 2, maxwellIdx (Fin 1) (Fin 1) (Fin 1) i) → ℝ :=
         sigmaConcat (fin2Fn (P := fun k ↦ maxwellIdx (Fin 1) (Fin 1) (Fin 1) k → ℝ)
           (Sum.elim 1 0) (fun _ ↦ 0))
       let u₀ : Fin 1 → ℝ := fun _ ↦ 1
       IsSpecialPHTrajectoryOn Set.univ Set.univ
           (fun _ ↦ maxwellE M₁ G₀ M₁) (fun _ ↦ maxwellJ C₀)
           (fun _ ↦ maxwellR M₁ G₀) (fun _ ↦ maxwellB G₀)
           id (fun _ ↦ x₀) (fun _ ↦ u₀) (fun _ ↦ u₀) ∧
         maxwellE₁ M₁ G₀ *ᵥ deriv (fun _ : ℝ ↦ sigmaSlice x₀ 0) 0 ≠
           maxwellR₁ M₁ G₀ *ᵥ sigmaSlice x₀ 0 + maxwellB₁ G₀ *ᵥ u₀ +
             Matrix.fromRows C₀ᵀ (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (0 : Fin 1 → ℝ)) := by
  refine ⟨fun G z₁ hnz ↦ maxwell_subsystem1_sign_erratum_general.{u} G z₁ hnz, ?_⟩
  dsimp only
  let x₀ : (Σ i : Fin 2, maxwellIdx (Fin 1) (Fin 1) (Fin 1) i) → ℝ :=
    sigmaConcat (fin2Fn (P := fun k ↦ maxwellIdx (Fin 1) (Fin 1) (Fin 1) k → ℝ)
      (Sum.elim 1 0) (fun _ ↦ 0))
  refine ⟨isSpecialPHTrajectoryOn_iff.mpr
      ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩,
    ?_⟩
  · rw [deriv_const', mulVec_zero, id_eq, sub_mulVec, maxwellJ_def, maxwellR_def, maxwellB_def,
      sigmaBlock2_mulVec_sigmaConcat, blockDiagonal'_mulVec_sigmaConcat, sigmaCol2_mulVec]
    have hs0 : ∀ f : (Fin 1 ⊕ Fin 1) → ℝ,
        (∑ x : maxwellIdx (Fin 1) (Fin 1) (Fin 1) 0, f x) =
          ∑ a, f (Sum.inl a) + ∑ b, f (Sum.inr b) := fun f ↦ by
      convert Fintype.sum_sum_type f; rfl
    ext ⟨i, a⟩
    rcases fin2_eq i with rfl | rfl
    · rcases a with a | a <;> fin_cases a <;>
        simp [maxwellR₁_def, maxwellB₁_def, Matrix.mulVec, dotProduct, hs0]
    · simp [Matrix.mulVec, dotProduct]
  · rw [maxwell_output_eq]; ext a; fin_cases a; simp [sigmaSlice_sigmaConcat]
  · intro h; have h0 := congrFun h (Sum.inl 0)
    simp only [deriv_const', Pi.zero_apply, mulVec_zero] at h0
    simp [maxwellR₁_def, maxwellB₁_def, Matrix.mulVec, dotProduct, sigmaSlice_sigmaConcat] at h0
    norm_num at h0

/-- Internal coupling port matrix `BHat₁ = [Cᵀ; 0]` for Maxwell Subsystem 1. -/
def maxwellBHat₁ (C : Matrix nh na ℝ) : Matrix (na ⊕ nφ) nh ℝ := Matrix.fromRows Cᵀ 0

theorem maxwellBHat₁_def (C : Matrix nh na ℝ) :
    maxwellBHat₁ (nφ := nφ) C = Matrix.fromRows Cᵀ 0 := by rfl

/-- Subsystem 1 internal port output `y₁ = BHat₁ᵀ [v; φ] = C v`
(`arXiv_preprint.tex:1198-1206`). -/
theorem maxwellBHat₁_transpose_mulVec [Fintype na] [Fintype nφ]
    (C : Matrix nh na ℝ) (x₁ : na ⊕ nφ → ℝ) :
    (maxwellBHat₁ (nφ := nφ) C)ᵀ *ᵥ x₁ = C *ᵥ (x₁ ∘ Sum.inl) := by
  ext k
  simp [maxwellBHat₁_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Skew-symmetric coupling matrix `CHat = [[0, I], [-I, 0]]` for Maxwell decoupling
(`arXiv_preprint.tex:1213-1223`). -/
def maxwellCHat [DecidableEq nh] : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ :=
  sigmaBlock2 0 1 (-1) 0

theorem maxwellCHat_def [DecidableEq nh] :
    (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ) =
      sigmaBlock2 0 1 (-1) 0 := by rfl

@[simp, grind =] theorem maxwellCHat_submatrix_zero_one [DecidableEq nh] :
    (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ).submatrix
      (Sigma.mk 0) (Sigma.mk 1) = 1 := by
  rw [maxwellCHat_def, sigmaBlock2_submatrix_zero_one]

@[simp, grind =] theorem maxwellCHat_submatrix_one_zero [DecidableEq nh] :
    (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ).submatrix
      (Sigma.mk 1) (Sigma.mk 0) = -1 := by
  rw [maxwellCHat_def, sigmaBlock2_submatrix_one_zero]

/-- Skew-symmetry of `maxwellCHat`. -/
theorem maxwellCHat_transpose_eq_neg [DecidableEq nh] :
    (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ)ᵀ = -maxwellCHat := by
  rw [maxwellCHat_def, sigmaBlock2_transpose, sigmaBlock2_neg]
  simp only [transpose_zero, transpose_neg, transpose_one, neg_zero, neg_neg]

/-- Diagonal blocks of `maxwellCHat` vanish. -/
theorem maxwellCHat_diag_zero [DecidableEq nh] (i : Fin 2) :
    (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ).submatrix
      (Sigma.mk i) (Sigma.mk i) = 0 := by
  rw [maxwellCHat_def]; rcases fin2_eq i with rfl | rfl
  · exact sigmaBlock2_submatrix_zero_zero _ _ _ _
  · exact sigmaBlock2_submatrix_one_one _ _ _ _

/-- Off-diagonal Case 3 compatibility for Maxwell decoupling:
`(maxwellJ C - maxwellR Mκ G)_{ij} = -(BHat_i * maxwellCHat_{ij} * BHat_jᵀ)` for `i ≠ j`. -/
theorem maxwell_offDiag_compat [Fintype na] [Fintype nh] [DecidableEq nh]
    (Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) (C : Matrix nh na ℝ)
    {i j : Fin 2} (hij : i ≠ j) :
    let BHat : ∀ k : Fin 2, Matrix (maxwellIdx na nφ nh k) nh ℝ :=
      fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k) nh ℝ)
        (maxwellBHat₁ C) (1 : Matrix nh nh ℝ)
    (maxwellJ (nφ := nφ) C - maxwellR (nh := nh) Mκ G).submatrix (Sigma.mk i) (Sigma.mk j) =
      -(BHat i *
        (maxwellCHat : Matrix (Σ _ : Fin 2, nh) (Σ _ : Fin 2, nh) ℝ).submatrix
          (Sigma.mk i) (Sigma.mk j) *
        (BHat j)ᵀ) := by
  dsimp only; rw [maxwellR_def]
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
  · exact absurd rfl hij
  · rw [submatrix_sub_apply, maxwellJ_submatrix_zero_one,
      blockDiagonal'_fin2_submatrix_ne _ (by decide), sub_zero, fin2Fn_zero, fin2Fn_one,
      maxwellCHat_submatrix_zero_one, maxwellBHat₁_def, transpose_one, Matrix.mul_one,
      Matrix.mul_one]
    ext (a | φ) h <;> simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  · rw [submatrix_sub_apply, maxwellJ_submatrix_one_zero,
      blockDiagonal'_fin2_submatrix_ne _ (by decide), sub_zero, fin2Fn_one, fin2Fn_zero,
      maxwellCHat_submatrix_one_zero, maxwellBHat₁_def, Matrix.one_mul, Matrix.neg_mul,
      Matrix.one_mul, neg_neg]
    ext h (a | φ) <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  · exact absurd rfl hij

/-- Full trajectory equivalence between the monolithic Maxwell pHDAE `\eqref{eq:FullMaxwell-pHDAE}`
and the repaired 2-subsystem decoupled formulation (with `-R₁` in Subsystem 1, `BHat₁ = [Cᵀ; 0]`,
`BHat₂ = I`, external ports `BBar₁ = [I; Gᵀ]`, `BBar₂ = 0`, and `CHat = [[0, I], [-I, 0]]`). -/
theorem maxwell_decouple_trajectory_iff [Fintype na] [Fintype nφ] [Fintype nh]
    [DecidableEq na] [DecidableEq nh]
    {I : Set ℝ} (Mε Mκ : Matrix na na ℝ) (G : Matrix na nφ ℝ) (Mμ : Matrix nh nh ℝ)
    (C : Matrix nh na ℝ)
    {x : ℝ → (Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ} {u y : ℝ → na → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ
        (fun _ ↦ maxwellE Mε G Mμ) (fun _ ↦ maxwellJ C)
        (fun _ ↦ maxwellR Mκ G) (fun _ ↦ maxwellB G) id x u y ↔
      ∃ (uHat yHat : ℝ → (Σ _ : Fin 2, nh) → ℝ) (yBar : ℝ → Fin 2 → na → ℝ),
        IsDecoupledTrajectoryOn I (fun _ ↦ Set.univ)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k)
            (maxwellIdx na nφ nh k) ℝ) (maxwellE₁ Mε G) Mμ i)
          (fun _ _ ↦ 0)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k)
            (maxwellIdx na nφ nh k) ℝ) (maxwellR₁ Mκ G) 0 i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k) nh ℝ)
            (maxwellBHat₁ C) (1 : Matrix nh nh ℝ) i)
          (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k) na ℝ)
            (maxwellB₁ G) (0 : Matrix nh na ℝ) i)
          maxwellCHat (fun _ ↦ id) (fun i t ↦ sigmaSlice (x t) i) uHat yHat u yBar y := by
  have hdom : coupledDomain (fun _ : Fin 2 ↦ Set.univ) =
      (Set.univ : Set ((Σ i : Fin 2, maxwellIdx na nφ nh i) → ℝ)) := by ext v; simp
  rw [← hdom]
  exact decouple_case3_trajectory_iff
    (fun i _ ↦ fin2Fn (P := fun k ↦ Matrix (maxwellIdx na nφ nh k) nh ℝ)
      (maxwellBHat₁ C) (1 : Matrix nh nh ℝ) i)
    (fun _ _ ↦ maxwellE_def _ _ _)
    (fun i _ _ ↦ by rw [maxwellJ_def]; rcases fin2_eq i with rfl | rfl <;> simp)
    (fun i _ _ ↦ by rw [maxwellR_def, blockDiagonal'_fin2_submatrix_diag])
    (fun i _ _ ↦ by rw [maxwellB_def]; rcases fin2_eq i with rfl | rfl <;> simp)
    (fun _ _ _ ↦ rfl) maxwellCHat_diag_zero (fun _ _ _ _ hij ↦ maxwell_offDiag_compat Mκ G C hij)

end MaxwellMatrices

end MaxwellExample

end Papers.arxiv_2511_20150
