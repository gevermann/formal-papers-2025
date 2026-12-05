module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2504_14083.Defs

import Mathlib.Analysis.Matrix.PosDef

/-!
# Scattering QCQP Reformulations, Direct Structural Inference, and Subset Sum Embedding

Formalization of the local scattering QCQP reformulation, direct structural inference relation,
non-local scattering transformation, and Subset Sum SCQP embedding from `arXiv:2504.14083`
(*Inferring Structure via Duality for Photonic Inverse Design*).

For finite matrices, Maxwell's outgoing Green-function condition is formalized via
`G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp`, scatterer support restriction is expressed via a Hermitian
projection `I_X` (`I_X *ᵥ x.ofLp = x.ofLp` and `I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i +
e_s).ofLp`), and the componentwise operators `Matrix.inferredScattering` /
`Matrix.inferredScatteringInv` default to `0` at vanishing coordinates, guarded explicitly in the
inversion and recast lemmas.

## Main declarations

- **Direct structural inference (`Matrix`)**:
  - `Matrix.inferredScattering`, `Matrix.inferredScattering_def`,
    `Matrix.inferredScattering_apply`, `Matrix.inferredScattering_mulVec_add`:
    diagonal inferred scattering operator $\bm{X}_{\bm{x}}$ from an arbitrary field $\bm{x}$.
  - `Matrix.inferredScatteringInv`, `Matrix.inferredScatteringInv_def`,
    `Matrix.inferredScatteringInv_apply`, `Matrix.inferredScatteringInv_mulVec`,
    `Matrix.inferredScatteringInv_mulVec_of_ne_zero`,
    `Matrix.inferredScattering_mul_inferredScatteringInv`,
    `Matrix.inferredScatteringInv_mul_inferredScattering`, `Matrix.inferredScatteringInv_eq_inv`:
    diagonal inverse operator $\bm{X}_{\bm{x}}^{-1}$ and its multiplication/inversion laws.
  - `Matrix.exists_witness_of_imageSeparable`:
    existence of nontrivial witness operators for image-separable non-local designs.
- **Local scattering and inference recast (`Optimization`)**:
  - `Optimization.integral_eq_of_maxwell`, `Optimization.support_mulVec_inv_eq`,
    `Optimization.scattering_constraint_eq_of_integral`, `Optimization.scattering_constraint_eq`,
    `Optimization.scattering_re_eq_zero`, `Optimization.scattering_quad_eq_zero`:
    derivation of the scattering constraint $\bm{x}^\dagger \bm{Q} \bm{e}_i -
    \bm{x}^\dagger \bm{Q} (\bm{X}_\bullet^{-1} - \bm{G}_\circ)\bm{x} = 0$ and its Hermitian
    `ComplexQuad.ofScattering` evaluation.
  - `Optimization.inferredScattering_recast`, `Optimization.inferredScattering_quad_recast`:
    recasting of the scattering residual as
    $-\Re[\bm{x}^\dagger [\bm{Q}(\bm{X}_\bullet^{-1} - \bm{X}_{\bm{x}}^{-1})]^{\mathsf{s}}
    \bm{x}]$.
- **Non-local scattering transformation (`Optimization`)**:
  - `Optimization.nonlocal_scattering_mulVec_eq_zero`, `Optimization.nonlocal_scattering_eq`,
    `Optimization.nonlocal_scattering_quad_eq_zero`:
    binary-parameter witness transformation for $(\bm{I} - \bm{X}\bm{G}_\circ)\bm{j}_s =
    \bm{X}\bm{G}_\circ\bm{j}_i$.
- **Subset Sum SCQP embedding (`Optimization`)**:
  - `Optimization.SubsetSumIdx`, `Optimization.subsetSumSCQP`,
    `Optimization.isScatteringProgram_subsetSumSCQP`,
    `Optimization.mem_feasibleSet_subsetSumSCQP_iff`,
    `Optimization.primalVal_subsetSumSCQP_eq_iff`:
    embedding of integer Subset Sum into `CompactQCQP`, characterization of its binary feasible
    set, and equivalence between attaining primal value $t$ and existence of a nonempty subset
    summing to $t$.
- **Concrete non-degenerate witnesses (`Optimization`)**:
  - `Optimization.localScattering_fin2_witness`, `Optimization.nonlocalScattering_fin2_witness`,
    `Optimization.subsetSum_fin3_primalVal_eq`, `Optimization.subsetSum_fin3_primalVal_ne`.

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`):
  - Section `\S QCQPs in Photonic Device Design` (eq. `\label{sctCnt}`, lines 101–116):
    `Optimization.integral_eq_of_maxwell`, `Optimization.support_mulVec_inv_eq`,
    `Optimization.scattering_constraint_eq`, `Optimization.scattering_re_eq_zero`,
    `Optimization.scattering_quad_eq_zero`.
  - Section `\S Inference` (eqs. `\label{dirInfer}`, lines 135–146):
    `Matrix.inferredScattering`, `Matrix.inferredScatteringInv`,
    `Matrix.inferredScatteringInv_mulVec`, `Optimization.inferredScattering_recast`,
    `Optimization.inferredScattering_quad_recast`.
  - Section `\S Definitions and Background` (eq. `\label{subSum}`, lines 208–228):
    `Optimization.SubsetSumIdx`, `Optimization.subsetSumSCQP`,
    `Optimization.isScatteringProgram_subsetSumSCQP`,
    `Optimization.mem_feasibleSet_subsetSumSCQP_iff`,
    `Optimization.primalVal_subsetSumSCQP_eq_iff`.
  - Appendix `\S QCQP Transformation for Non-Local Scattering` (eqs. `\label{sctCon}`, lines
    731–747):
    `Optimization.nonlocal_scattering_mulVec_eq_zero`, `Optimization.nonlocal_scattering_eq`,
    `Optimization.nonlocal_scattering_quad_eq_zero`, `Matrix.exists_witness_of_imageSeparable`.

## Formalization Notes

- **Eq. `\label{matCns}` (line 142)**: The linear term is written $\Re[\bm{x}^\dagger \bm{Q}_j
  \bm{e}_i]$ without a factor of $2$, whereas the symmetrization $[\bm{A}]^{\mathsf{s}} =
  \bm{A} + \bm{A}^\dagger$ satisfies $\bm{x}^\dagger [\bm{A}]^{\mathsf{s}} \bm{x} =
  2\Re[\bm{x}^\dagger \bm{A} \bm{x}]$ (`Matrix.re_star_dotProduct_hermSymm_mulVec`). Thus
  the exact recasting matches $2\Re[\bm{x}^\dagger \bm{Q}_j \bm{e}_i] - \bm{x}^\dagger
  [\bm{Q}_j(\bm{X}_\bullet^{-1} - \bm{G}_\circ)]^{\mathsf{s}} \bm{x} = -\bm{x}^\dagger
  [\bm{Q}_j \bm{X}_\Delta^{-1}]^{\mathsf{s}} \bm{x}$ (`Optimization.inferredScattering_recast`).
- **Linear term orientation in eqs. `\label{sctCnt}` / `\label{matCns}` vs line 190**:
  Eqs. `\label{sctCnt}` and `\label{matCns}` write $\bm{x}^\dagger \bmm{Q}_j \bm{e}_i$,
  whereas line 190 (`ComplexQuad.ofScattering`) writes $2\Re[\bm{s}^\dagger \bmm{Q}_j \bm{x}]$.
  Since $\Re[\bm{x}^\dagger \bmm{Q}_j \bm{e}_i] = \Re[\bm{e}_i^\dagger \bmm{Q}_j^\dagger \bm{x}]$,
  `ComplexQuad.ofScattering e_i Q U 0` agrees with the real part of `\label{sctCnt}` when
  $\bmm{Q}$ is Hermitian (`Q.IsHermitian`).
- **Subset Sum feasibility (line 228)**: Subset Sum feasibility holds whenever some nonempty
  subset sums to at most $t$ (including equality $= t$, not strictly $< t$).
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open scoped ComplexOrder _root_.Matrix

noncomputable section

namespace Matrix

/-! ### Direct structural inference -/

section DirectInference

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inferred diagonal scattering operator $\bm{X}_{\bm{x}}$ from a field $\bm{x}$ and initial
field $\bm{e}_i$ via $\bm{X}_{\bm{x},lk} = \bm{x}_k / ((\bm{G}_\circ \bm{x})_k + \bm{e}_{i,k})
\, \delta_{lk}$ (defaulting to $0$ where the denominator vanishes). -/
def inferredScattering (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.diagonal fun k ↦
    if (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0 then 0
    else x.ofLp k / ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k)

/-- Definitional unfolding of `Matrix.inferredScattering`. -/
lemma inferredScattering_def (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) :
    inferredScattering G₀ e_i x =
      Matrix.diagonal fun k ↦
        if (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0 then 0
        else x.ofLp k / ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k) :=
  rfl

@[simp, grind =]
lemma inferredScattering_apply (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) (l k : n) :
    inferredScattering G₀ e_i x l k =
      if l = k then
        (if (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0 then 0
        else x.ofLp k / ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k))
      else 0 := by
  by_cases h : l = k
  · subst h; simp [inferredScattering_def]
  · simp [inferredScattering_def, h]

/-- Inferred inverse diagonal scattering operator $\bm{X}_{\bm{x}}^{-1}$ from a field $\bm{x}$
and initial field $\bm{e}_i$ via $\bm{X}_{\bm{x},kk}^{-1} = ((\bm{G}_\circ \bm{x})_k +
\bm{e}_{i,k}) / \bm{x}_k$ (defaulting to $0$ where $\bm{x}_k = 0$). -/
def inferredScatteringInv (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.diagonal fun k ↦
    if x.ofLp k = 0 then 0 else ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k) / x.ofLp k

/-- Definitional unfolding of `Matrix.inferredScatteringInv`. -/
lemma inferredScatteringInv_def (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) :
    inferredScatteringInv G₀ e_i x =
      Matrix.diagonal fun k ↦
        if x.ofLp k = 0 then 0 else ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k) / x.ofLp k :=
  rfl

@[simp, grind =]
lemma inferredScatteringInv_apply (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n) (l k : n) :
    inferredScatteringInv G₀ e_i x l k =
      if l = k then
        (if x.ofLp k = 0 then 0 else ((G₀ *ᵥ x.ofLp) k + e_i.ofLp k) / x.ofLp k)
      else 0 := by
  by_cases h : l = k
  · subst h; simp [inferredScatteringInv_def]
  · simp [inferredScatteringInv_def, h]

/-- When vanishing coordinates of `x` force `(G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0`, the inferred
inverse scattering operator maps `x.ofLp` to `G₀ *ᵥ x.ofLp + e_i.ofLp`. -/
theorem inferredScatteringInv_mulVec (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hx : ∀ k, x.ofLp k = 0 → (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0) :
    inferredScatteringInv G₀ e_i x *ᵥ x.ofLp = G₀ *ᵥ x.ofLp + e_i.ofLp := by
  ext k
  rw [inferredScatteringInv_def, Matrix.mulVec_diagonal]
  simp only [Pi.add_apply]
  split_ifs with hk
  · simp [hk, hx k hk]
  · exact div_mul_cancel₀ _ hk

/-- When every entry of `x` is nonzero, `inferredScatteringInv G₀ e_i x *ᵥ x.ofLp` equals
`G₀ *ᵥ x.ofLp + e_i.ofLp`. -/
theorem inferredScatteringInv_mulVec_of_ne_zero (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hx : ∀ k, x.ofLp k ≠ 0) :
    inferredScatteringInv G₀ e_i x *ᵥ x.ofLp = G₀ *ᵥ x.ofLp + e_i.ofLp :=
  inferredScatteringInv_mulVec G₀ e_i x fun k h ↦ absurd h (hx k)

/-- Under the support compatibility `((G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0 → x.ofLp k = 0)`,
the inferred scattering operator `inferredScattering G₀ e_i x` reproduces `x` as the polarization
current generated by `e_i`. -/
theorem inferredScattering_mulVec_add (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hden : ∀ k, (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0 → x.ofLp k = 0) :
    inferredScattering G₀ e_i x *ᵥ (G₀ *ᵥ x.ofLp + e_i.ofLp) = x.ofLp := by
  ext k
  rw [inferredScattering_def, Matrix.mulVec_diagonal]
  simp only [Pi.add_apply]
  split_ifs with hd
  · simp [hden k hd]
  · exact div_mul_cancel₀ _ hd

/-- Right inverse identity between `inferredScattering` and `inferredScatteringInv` when all
entries of `x` and `G₀ *ᵥ x + e_i` are nonzero. -/
theorem inferredScattering_mul_inferredScatteringInv (G₀ : Matrix n n ℂ)
    (e_i x : EuclideanSpace ℂ n) (hx : ∀ k, x.ofLp k ≠ 0)
    (hden : ∀ k, (G₀ *ᵥ x.ofLp) k + e_i.ofLp k ≠ 0) :
    inferredScattering G₀ e_i x * inferredScatteringInv G₀ e_i x = 1 := by
  rw [inferredScattering_def, inferredScatteringInv_def, Matrix.diagonal_mul_diagonal]
  ext l k
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte, hden l, hx l]
    field_simp [hden l, hx l]
  · simp [hlk]

/-- Left inverse identity between `inferredScatteringInv` and `inferredScattering` when all
entries of `x` and `G₀ *ᵥ x + e_i` are nonzero. -/
theorem inferredScatteringInv_mul_inferredScattering (G₀ : Matrix n n ℂ)
    (e_i x : EuclideanSpace ℂ n) (hx : ∀ k, x.ofLp k ≠ 0)
    (hden : ∀ k, (G₀ *ᵥ x.ofLp) k + e_i.ofLp k ≠ 0) :
    inferredScatteringInv G₀ e_i x * inferredScattering G₀ e_i x = 1 := by
  rw [inferredScatteringInv_def, inferredScattering_def, Matrix.diagonal_mul_diagonal]
  ext l k
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte, hx l, hden l]
    field_simp [hden l, hx l]
  · simp [hlk]

/-- When all entries of `x` and `G₀ *ᵥ x + e_i` are nonzero, the matrix inverse of
`inferredScattering G₀ e_i x` equals `inferredScatteringInv G₀ e_i x`. -/
theorem inferredScatteringInv_eq_inv (G₀ : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hx : ∀ k, x.ofLp k ≠ 0) (hden : ∀ k, (G₀ *ᵥ x.ofLp) k + e_i.ofLp k ≠ 0) :
    (inferredScattering G₀ e_i x)⁻¹ = inferredScatteringInv G₀ e_i x :=
  Matrix.inv_eq_right_inv (inferredScattering_mul_inferredScatteringInv G₀ e_i x hx hden)

end DirectInference

section ImageSeparable

/-- Existence of nontrivial witness matrices for an image-separable family `D : J → Matrix n n ℂ`
of non-local design basis operators: each `Q j` annihilates `X_of θ` when `θ j = false` and
matches `Q j * X_of (fun _ ↦ true)` when `θ j = true`. -/
theorem exists_witness_of_imageSeparable {J n : Type*} [Fintype J] [Fintype n]
    (D : J → Matrix n n ℂ)
    (hsep : ∀ j, ∃ l : n → ℂ, l ᵥ* D j ≠ 0 ∧ ∀ k ≠ j, l ᵥ* D k = 0) :
    ∃ Q : J → Matrix n n ℂ, ∀ j, Q j ≠ 0 ∧
      ∀ θ : J → Bool,
        let X_of : (J → Bool) → Matrix n n ℂ := fun θ ↦ ∑ k, if θ k then D k else 0
        (θ j = false → Q j * X_of θ = 0) ∧
        (θ j = true → Q j * X_of θ = Q j * X_of (fun _ ↦ true)) := by
  classical
  choose l hl_ne hl_zero using hsep
  let Q : J → Matrix n n ℂ := fun j ↦ Matrix.of fun _ c ↦ l j c
  refine ⟨Q, fun j ↦ ⟨?_, fun θ ↦ ?_⟩⟩
  · intro hQ
    apply hl_ne j
    ext c
    have hmul : (Q j * D j) c c = 0 := by
      rw [hQ, Matrix.zero_mul, Matrix.zero_apply]
    simpa [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hmul
  · have hmul_k : ∀ k : J, k ≠ j → Q j * D k = 0 := by
      intro k hkj
      ext r c
      have hk := congrFun (hl_zero j k hkj) c
      simpa [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hk
    have hsum : ∀ ψ : J → Bool,
        Q j * (∑ k, if ψ k then D k else 0) = if ψ j then Q j * D j else 0 := by
      intro ψ
      rw [Matrix.mul_sum]
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro k _ hkj
        split_ifs
        · exact hmul_k k hkj
        · exact Matrix.mul_zero _
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · split_ifs <;> simp
    refine ⟨fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
    · rw [hsum θ, hfalse]
      rfl
    · rw [hsum θ, hsum (fun _ ↦ true), htrue]

end ImageSeparable

end Matrix

namespace Optimization

/-! ### Local scattering QCQP reformulation -/

section LocalScattering

/-- Derives the integral scattering equation `(1 - G₀ * X) *ᵥ (e_i + e_s).ofLp = e_i.ofLp`
from Maxwell's equations `(M₀ - X) *ᵥ (e_i + e_s).ofLp = 0`, `M₀ *ᵥ e_i.ofLp = 0`, and the
outgoing-field Green inversion `G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp`. -/
theorem integral_eq_of_maxwell {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ G₀ X : Matrix n n ℂ) (e_i e_s : EuclideanSpace ℂ n)
    (hMax : (M₀ - X) *ᵥ (e_i + e_s).ofLp = 0)
    (hInc : M₀ *ᵥ e_i.ofLp = 0)
    (hOut : G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp) :
    (1 - G₀ * X) *ᵥ (e_i + e_s).ofLp = e_i.ofLp := by
  have hMs : M₀ *ᵥ e_s.ofLp = X *ᵥ (e_i + e_s).ofLp := by
    have hsub : M₀ *ᵥ (e_i + e_s).ofLp - X *ᵥ (e_i + e_s).ofLp = 0 := by
      simpa [Matrix.sub_mulVec] using hMax
    have hadd : M₀ *ᵥ e_i.ofLp + M₀ *ᵥ e_s.ofLp = X *ᵥ (e_i + e_s).ofLp := by
      rw [← Matrix.mulVec_add, ← WithLp.ofLp_add]
      exact sub_eq_zero.mp hsub
    rwa [hInc, zero_add] at hadd
  have hGs : G₀ *ᵥ (X *ᵥ (e_i + e_s).ofLp) = e_s.ofLp := by
    rw [← hMs]
    exact hOut
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hGs, WithLp.ofLp_add]
  abel

/-- Support identities for a scatterer `X = I_X * X_full` restricted to a commuting projection
`I_X` when `X_full` is a unit. -/
theorem support_mulVec_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    (X X_full I_X : Matrix n n ℂ) (e_i e_s x : EuclideanSpace ℂ n)
    (hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp)
    (hIdem : I_X * I_X = I_X) (hComm : I_X * X_full = X_full * I_X)
    (hSupp : X = I_X * X_full) (hUnit : IsUnit X_full) :
    I_X *ᵥ x.ofLp = x.ofLp ∧ I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp := by
  have hDet : IsUnit X_full.det := (Matrix.isUnit_iff_isUnit_det X_full).mp hUnit
  have hInv : X_full⁻¹ * X_full = 1 := Matrix.nonsing_inv_mul X_full hDet
  refine ⟨?_, ?_⟩
  · rw [hx, hSupp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hIdem]
  · rw [hx, hSupp, hComm]
    calc
      I_X *ᵥ (X_full⁻¹ *ᵥ ((X_full * I_X) *ᵥ (e_i + e_s).ofLp))
        = (I_X * (X_full⁻¹ * X_full) * I_X) *ᵥ (e_i + e_s).ofLp := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = I_X *ᵥ (e_i + e_s).ofLp := by rw [hInv, Matrix.mul_one, hIdem]

private lemma star_vecMul_herm_eq {n : Type*} [Fintype n] (I_X : Matrix n n ℂ)
    (x : n → ℂ) (hIherm : I_X.IsHermitian) (hIx : I_X *ᵥ x = x) :
    star x ᵥ* I_X = star x := by
  have h := congrArg star hIx
  rw [Matrix.star_mulVec, hIherm.eq] at h
  exact h

/-- Complex local scattering constraint equation derived from the integral scattering equation
`(1 - G₀ * X) *ᵥ (e_i + e_s).ofLp = e_i.ofLp`. -/
theorem scattering_constraint_eq_of_integral {n : Type*} [Fintype n] [DecidableEq n]
    (G₀ X X_full I_X Q : Matrix n n ℂ) (e_i e_s x : EuclideanSpace ℂ n)
    (hInt : (1 - G₀ * X) *ᵥ (e_i + e_s).ofLp = e_i.ofLp)
    (hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp)
    (hIherm : I_X.IsHermitian) (hIx : I_X *ᵥ x.ofLp = x.ofLp)
    (hSupp : I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp)
    (hComm : Q * I_X = I_X * Q) :
    star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp - star x.ofLp ⬝ᵥ (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp = 0 := by
  have hGs : G₀ *ᵥ x.ofLp = e_s.ofLp := by
    have h1 : e_i.ofLp + e_s.ofLp - G₀ *ᵥ x.ofLp = e_i.ofLp := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hx, WithLp.ofLp_add]
        using hInt
    have h2 : G₀ *ᵥ x.ofLp - e_s.ofLp = 0 := by
      calc
        G₀ *ᵥ x.ofLp - e_s.ofLp = e_i.ofLp - (e_i.ofLp + e_s.ofLp - G₀ *ᵥ x.ofLp) := by abel
        _ = e_i.ofLp - e_i.ofLp := by rw [h1]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp h2
  have hDiff : I_X *ᵥ ((X_full⁻¹ - G₀) *ᵥ x.ofLp) = I_X *ᵥ e_i.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hSupp, hGs, WithLp.ofLp_add, Matrix.mulVec_add,
      add_sub_cancel_right]
  have hQDiff : I_X *ᵥ ((Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp) = I_X *ᵥ (Q *ᵥ e_i.ofLp) := by
    calc
      I_X *ᵥ ((Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp)
        = (I_X * Q) *ᵥ ((X_full⁻¹ - G₀) *ᵥ x.ofLp) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (Q * I_X) *ᵥ ((X_full⁻¹ - G₀) *ᵥ x.ofLp) := by rw [hComm]
      _ = Q *ᵥ (I_X *ᵥ ((X_full⁻¹ - G₀) *ᵥ x.ofLp)) := by rw [← Matrix.mulVec_mulVec]
      _ = Q *ᵥ (I_X *ᵥ e_i.ofLp) := by rw [hDiff]
      _ = (Q * I_X) *ᵥ e_i.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = (I_X * Q) *ᵥ e_i.ofLp := by rw [hComm]
      _ = I_X *ᵥ (Q *ᵥ e_i.ofLp) := by rw [← Matrix.mulVec_mulVec]
  have hxStar : star x.ofLp ᵥ* I_X = star x.ofLp :=
    star_vecMul_herm_eq I_X x.ofLp hIherm hIx
  have hDot : star x.ofLp ⬝ᵥ ((Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp) =
      star x.ofLp ⬝ᵥ (Q *ᵥ e_i.ofLp) := by
    simpa only [Matrix.dotProduct_mulVec (star x.ofLp) I_X, hxStar] using
      congrArg (star x.ofLp ⬝ᵥ ·) hQDiff
  exact sub_eq_zero.mpr hDot.symm

/-- Complex local scattering constraint equation from Maxwell's equations and outgoing-field
Green inversion. -/
theorem scattering_constraint_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ G₀ X X_full I_X Q : Matrix n n ℂ) (e_i e_s x : EuclideanSpace ℂ n)
    (hMax : (M₀ - X) *ᵥ (e_i + e_s).ofLp = 0)
    (hInc : M₀ *ᵥ e_i.ofLp = 0)
    (hOut : G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp)
    (hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp)
    (hIherm : I_X.IsHermitian) (hIx : I_X *ᵥ x.ofLp = x.ofLp)
    (hSupp : I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp)
    (hComm : Q * I_X = I_X * Q) :
    star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp - star x.ofLp ⬝ᵥ (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp = 0 :=
  scattering_constraint_eq_of_integral G₀ X X_full I_X Q e_i e_s x
    (integral_eq_of_maxwell M₀ G₀ X e_i e_s hMax hInc hOut) hx hIherm hIx hSupp hComm

/-- Symmetrized real-part form of the local scattering constraint equation for arbitrary `Q`. -/
theorem scattering_re_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ G₀ X X_full I_X Q : Matrix n n ℂ) (e_i e_s x : EuclideanSpace ℂ n)
    (hMax : (M₀ - X) *ᵥ (e_i + e_s).ofLp = 0)
    (hInc : M₀ *ᵥ e_i.ofLp = 0)
    (hOut : G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp)
    (hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp)
    (hIherm : I_X.IsHermitian) (hIx : I_X *ᵥ x.ofLp = x.ofLp)
    (hSupp : I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp)
    (hComm : Q * I_X = I_X * Q) :
    2 * (star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp).re -
        (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp).re = 0 := by
  have hc := scattering_constraint_eq M₀ G₀ X X_full I_X Q e_i e_s x
    hMax hInc hOut hx hIherm hIx hSupp hComm
  have hre := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.zero_re] at hre
  rw [Matrix.re_star_dotProduct_hermSymm_mulVec]
  linarith

private lemma re_star_dotProduct_mulVec_herm {n : Type*} [Fintype n] (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (u v : n → ℂ) :
    (star u ⬝ᵥ Q *ᵥ v).re = (star v ⬝ᵥ Q *ᵥ u).re := by
  have hconj : star (star u ⬝ᵥ Q *ᵥ v) = star v ⬝ᵥ Q *ᵥ u := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : star (Q i j) = Q j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.eq j) i
    rw [hji]
    ring
  simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hconj

/-- Quadratic-form vanishing `(ComplexQuad.ofScattering e_i Q (X_full⁻¹ - G₀) 0).eval x = 0`
for a Hermitian witness `Q` satisfying the local scattering hypotheses. -/
theorem scattering_quad_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ G₀ X X_full I_X Q : Matrix n n ℂ) (e_i e_s x : EuclideanSpace ℂ n)
    (hQ : Q.IsHermitian)
    (hMax : (M₀ - X) *ᵥ (e_i + e_s).ofLp = 0)
    (hInc : M₀ *ᵥ e_i.ofLp = 0)
    (hOut : G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp)
    (hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp)
    (hIherm : I_X.IsHermitian) (hIx : I_X *ᵥ x.ofLp = x.ofLp)
    (hSupp : I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp)
    (hComm : Q * I_X = I_X * Q) :
    (ComplexQuad.ofScattering e_i Q (X_full⁻¹ - G₀) 0).eval x = 0 := by
  rw [ComplexQuad.eval_ofScattering, add_zero,
    re_star_dotProduct_mulVec_herm Q hQ e_i.ofLp x.ofLp]
  exact scattering_re_eq_zero M₀ G₀ X X_full I_X Q e_i e_s x
    hMax hInc hOut hx hIherm hIx hSupp hComm

end LocalScattering

/-! ### Direct structural inference recast -/

section InferenceRecast

/-- Recasts the symmetrized scattering residual in terms of `X_full⁻¹ - inferredScatteringInv`
for an arbitrary field `x` satisfying the support compatibility hypothesis. -/
theorem inferredScattering_recast {n : Type*} [Fintype n] [DecidableEq n]
    (G₀ X_full Q : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hx : ∀ k, x.ofLp k = 0 → (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0) :
    2 * (star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp).re -
        (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp).re =
      - (star x.ofLp ⬝ᵥ Matrix.hermSymm
          (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp).re := by
  have hinv := Matrix.inferredScatteringInv_mulVec G₀ e_i x hx
  have hvec : (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp =
      (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp - Q *ᵥ e_i.ofLp := by
    calc
      (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp
        = Q *ᵥ (X_full⁻¹ *ᵥ x.ofLp - Matrix.inferredScatteringInv G₀ e_i x *ᵥ x.ofLp) := by
            rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
      _ = Q *ᵥ (X_full⁻¹ *ᵥ x.ofLp - (G₀ *ᵥ x.ofLp + e_i.ofLp)) := by rw [hinv]
      _ = Q *ᵥ ((X_full⁻¹ - G₀) *ᵥ x.ofLp - e_i.ofLp) := by
            rw [Matrix.sub_mulVec, sub_add_eq_sub_sub]
      _ = (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp - Q *ᵥ e_i.ofLp := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hdot : (star x.ofLp ⬝ᵥ
        (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp).re =
      (star x.ofLp ⬝ᵥ (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp).re -
        (star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp).re := by
    rw [hvec, dotProduct_sub, Complex.sub_re]
  rw [Matrix.re_star_dotProduct_hermSymm_mulVec, Matrix.re_star_dotProduct_hermSymm_mulVec, hdot]
  ring

/-- `ComplexQuad.ofScattering` evaluation form of `inferredScattering_recast` for a Hermitian
witness `Q`. -/
theorem inferredScattering_quad_recast {n : Type*} [Fintype n] [DecidableEq n]
    (G₀ X_full Q : Matrix n n ℂ) (e_i x : EuclideanSpace ℂ n)
    (hQ : Q.IsHermitian)
    (hx : ∀ k, x.ofLp k = 0 → (G₀ *ᵥ x.ofLp) k + e_i.ofLp k = 0) :
    (ComplexQuad.ofScattering e_i Q (X_full⁻¹ - G₀) 0).eval x =
      - (star x.ofLp ⬝ᵥ Matrix.hermSymm
          (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp).re := by
  rw [ComplexQuad.eval_ofScattering, add_zero,
    re_star_dotProduct_mulVec_herm Q hQ e_i.ofLp x.ofLp]
  exact inferredScattering_recast G₀ X_full Q e_i x hx

end InferenceRecast

/-! ### Non-local scattering transformation -/

section NonLocalScattering

/-- When a witness `Q` satisfies `Q * X = 0`, the non-local scattering equation
`(1 - X * G₀) *ᵥ j_s.ofLp = (X * G₀) *ᵥ j_i.ofLp` implies `Q *ᵥ j_s.ofLp = 0`. -/
theorem nonlocal_scattering_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (X G₀ Q : Matrix n n ℂ) (j_s j_i : EuclideanSpace ℂ n)
    (hSct : (1 - X * G₀) *ᵥ j_s.ofLp = (X * G₀) *ᵥ j_i.ofLp)
    (hOff : Q * X = 0) :
    Q *ᵥ j_s.ofLp = 0 := by
  have hQ := congrArg (Q *ᵥ ·) hSct
  rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hOff,
    Matrix.zero_mul, sub_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hOff,
    Matrix.zero_mul, Matrix.zero_mulVec] at hQ
  exact hQ

/-- Non-local scattering witness transformation for a binary parameter `θ : Bool`:
for `θ = false` (`Q * X = 0`), `Q *ᵥ j_s.ofLp = 0` and both sides of the transformed constraint
vanish; for `θ = true` (`Q * X = Q * X_full`), the dependence on `X` transfers to `X_full`. -/
theorem nonlocal_scattering_eq {n : Type*} [Fintype n] [DecidableEq n]
    (X X_full G₀ Q P : Matrix n n ℂ) (j_s j_i : EuclideanSpace ℂ n) (θ : Bool)
    (hSct : (1 - X * G₀) *ᵥ j_s.ofLp = (X * G₀) *ᵥ j_i.ofLp)
    (hOff : θ = false → Q * X = 0)
    (hOn : θ = true → Q * X = Q * X_full) :
    (θ = false → Q *ᵥ j_s.ofLp = 0) ∧
      star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp =
        star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * X_full * G₀) *ᵥ j_i.ofLp := by
  cases θ
  · have hQjs : Q *ᵥ j_s.ofLp = 0 :=
      nonlocal_scattering_mulVec_eq_zero X G₀ Q j_s j_i hSct (hOff rfl)
    have hstar : star j_s.ofLp ᵥ* Qᴴ = 0 := by
      rw [← Matrix.star_mulVec, hQjs, star_zero]
    refine ⟨fun _ ↦ hQjs, ?_⟩
    have hlhs : star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp = 0 := by
      calc
        star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp
          = star j_s.ofLp ⬝ᵥ (Qᴴ *ᵥ ((P * Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp)) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star j_s.ofLp ᵥ* Qᴴ) ⬝ᵥ ((P * Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp) := by
              rw [Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hstar, zero_dotProduct]
    have hrhs : star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * X_full * G₀) *ᵥ j_i.ofLp = 0 := by
      calc
        star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * X_full * G₀) *ᵥ j_i.ofLp
          = star j_s.ofLp ⬝ᵥ (Qᴴ *ᵥ ((P * Q * X_full * G₀) *ᵥ j_i.ofLp)) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star j_s.ofLp ᵥ* Qᴴ) ⬝ᵥ ((P * Q * X_full * G₀) *ᵥ j_i.ofLp) := by
              rw [Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hstar, zero_dotProduct]
    exact hlhs.trans hrhs.symm
  · refine ⟨fun h ↦ Bool.noConfusion h, ?_⟩
    have hQX := hOn rfl
    have hQ : Q *ᵥ ((1 - X_full * G₀) *ᵥ j_s.ofLp) = Q *ᵥ ((X_full * G₀) *ᵥ j_i.ofLp) := by
      calc
        Q *ᵥ ((1 - X_full * G₀) *ᵥ j_s.ofLp)
          = (Q * (1 - X_full * G₀)) *ᵥ j_s.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = (Q - Q * X_full * G₀) *ᵥ j_s.ofLp := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = (Q - Q * X * G₀) *ᵥ j_s.ofLp := by rw [hQX]
        _ = (Q * (1 - X * G₀)) *ᵥ j_s.ofLp := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = Q *ᵥ ((1 - X * G₀) *ᵥ j_s.ofLp) := by rw [← Matrix.mulVec_mulVec]
        _ = Q *ᵥ ((X * G₀) *ᵥ j_i.ofLp) := by rw [hSct]
        _ = (Q * X * G₀) *ᵥ j_i.ofLp := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Q * X_full * G₀) *ᵥ j_i.ofLp := by rw [hQX]
        _ = Q *ᵥ ((X_full * G₀) *ᵥ j_i.ofLp) := by
            rw [Matrix.mul_assoc Q X_full G₀, Matrix.mulVec_mulVec]
    have hPQ := congrArg (fun v ↦ star j_s.ofLp ⬝ᵥ (Qᴴ * P) *ᵥ v) hQ
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hPQ

/-- Scattering-quadratic evaluation form of `nonlocal_scattering_eq` for Hermitian `P`. -/
theorem nonlocal_scattering_quad_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (X X_full G₀ Q P : Matrix n n ℂ) (j_s j_i : EuclideanSpace ℂ n) (θ : Bool)
    (hP : P.IsHermitian)
    (hSct : (1 - X * G₀) *ᵥ j_s.ofLp = (X * G₀) *ᵥ j_i.ofLp)
    (hOff : θ = false → Q * X = 0)
    (hOn : θ = true → Q * X = Q * X_full) :
    (ComplexQuad.ofScattering (WithLp.toLp 2 ((X_full * G₀) *ᵥ j_i.ofLp))
      (Qᴴ * P * Q) (1 - X_full * G₀) 0).eval j_s = 0 := by
  have hQPQ : (Qᴴ * P * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]
  have heq := (nonlocal_scattering_eq X X_full G₀ Q P j_s j_i θ hSct hOff hOn).2
  have hlin : (star (WithLp.toLp 2 ((X_full * G₀) *ᵥ j_i.ofLp)).ofLp ⬝ᵥ
        (Qᴴ * P * Q) *ᵥ j_s.ofLp).re =
      (star j_s.ofLp ⬝ᵥ (Qᴴ * P * Q * X_full * G₀) *ᵥ j_i.ofLp).re := by
    rw [WithLp.ofLp_toLp, re_star_dotProduct_mulVec_herm (Qᴴ * P * Q) hQPQ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [ComplexQuad.eval_ofScattering, add_zero, hlin,
    Matrix.re_star_dotProduct_hermSymm_mulVec, heq, sub_self]

end NonLocalScattering

/-! ### Subset Sum SCQP embedding -/

section SubsetSum

/-- Index type for the constraints of the Subset Sum SCQP:
two copies of `Fin n` for `2 Re(x_k) - 2 |x_k|^2 = 0`, two copies of `Fin n` for `Im(x_k) = 0`,
and `Bool` for the two linear inequality constraints `Re(1† x) ≥ 1` and `Re(z† x) ≤ t`. -/
abbrev SubsetSumIdx (n : ℕ) : Type := (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Bool

private lemma re_star_smul_dotProduct {n : Type*} [Fintype n] (r : ℝ) (u v : n → ℂ) :
    (star (r • u) ⬝ᵥ v).re = r * (star u ⬝ᵥ v).re := by
  have hsm : star (r • u) = (r : ℂ) • star u := by
    ext i; simp [Complex.real_smul]
  rw [hsm, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul]

private lemma re_star_intVec_dotProduct {n : Type*} [Fintype n] (z : n → ℤ) (v : n → ℂ) :
    (star (fun k ↦ (z k : ℂ)) ⬝ᵥ v).re = ∑ k, (z k : ℝ) * (v k).re := by
  simp only [dotProduct, Pi.star_apply, star_intCast, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : (z k : ℂ) = ((z k : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.re_ofReal_mul]

private lemma re_star_oneVec_dotProduct {n : Type*} [Fintype n] (v : n → ℂ) :
    (star (fun _ : n ↦ (1 : ℂ)) ⬝ᵥ v).re = ∑ k, (v k).re := by
  simp [dotProduct, Complex.re_sum]

private lemma single_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n]
    (k : n) (a : ℂ) (v : n → ℂ) (i : n) :
    (Matrix.single k k a *ᵥ v) i = if i = k then a * v k else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
  by_cases hi : i = k
  · subst hi; simp
  · have hki : k ≠ i := Ne.symm hi
    simp [hi, hki]

private lemma dotProduct_single_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (k : n) (a : ℂ) (u v : n → ℂ) :
    u ⬝ᵥ (Matrix.single k k a *ᵥ v) = u k * (a * v k) := by
  simp [dotProduct, single_mulVec_apply]

private lemma eval_single_one {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
        (Matrix.single k k (1 : ℂ)) 1 0).eval x =
      2 * (x.ofLp k).re - 2 * ((x.ofLp k).re ^ 2 + (x.ofLp k).im ^ 2) := by
  rw [ComplexQuad.eval_ofScattering, Matrix.mul_one, Matrix.re_star_dotProduct_hermSymm_mulVec]
  have hlin : (star (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ))).ofLp ⬝ᵥ
        Matrix.single k k (1 : ℂ) *ᵥ x.ofLp).re = (x.ofLp k).re := by
    rw [WithLp.ofLp_toLp, dotProduct_single_mulVec]
    simp
  have hquad : (star x.ofLp ⬝ᵥ Matrix.single k k (1 : ℂ) *ᵥ x.ofLp).re =
      (x.ofLp k).re ^ 2 + (x.ofLp k).im ^ 2 := by
    rw [dotProduct_single_mulVec]
    simp only [Pi.star_apply, one_mul, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hlin, hquad, add_zero]

private lemma eval_single_neg_one {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
        (-Matrix.single k k (1 : ℂ)) 1 0).eval x =
      -(2 * (x.ofLp k).re - 2 * ((x.ofLp k).re ^ 2 + (x.ofLp k).im ^ 2)) := by
  rw [ComplexQuad.eval_ofScattering, Matrix.neg_mul, Matrix.hermSymm_neg, Matrix.neg_mulVec,
    dotProduct_neg, Complex.neg_re, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, add_zero]
  have h := eval_single_one k x
  rw [ComplexQuad.eval_ofScattering, add_zero] at h
  linarith

private lemma eval_single_I {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
        (Matrix.single k k Complex.I) 1 0).eval x =
      -2 * (x.ofLp k).im := by
  rw [ComplexQuad.eval_ofScattering, Matrix.mul_one, Matrix.re_star_dotProduct_hermSymm_mulVec]
  have hlin : (star (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ))).ofLp ⬝ᵥ
        Matrix.single k k Complex.I *ᵥ x.ofLp).re = -(x.ofLp k).im := by
    rw [WithLp.ofLp_toLp, dotProduct_single_mulVec]
    simp
  have hquad : (star x.ofLp ⬝ᵥ Matrix.single k k Complex.I *ᵥ x.ofLp).re = 0 := by
    rw [dotProduct_single_mulVec]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlin, hquad, add_zero]
  ring

private lemma eval_single_neg_I {n : ℕ} (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
        (-Matrix.single k k Complex.I) 1 0).eval x =
      2 * (x.ofLp k).im := by
  rw [ComplexQuad.eval_ofScattering, Matrix.neg_mul, Matrix.hermSymm_neg, Matrix.neg_mulVec,
    dotProduct_neg, Complex.neg_re, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, add_zero]
  have h := eval_single_I k x
  rw [ComplexQuad.eval_ofScattering, add_zero] at h
  linarith

private lemma eval_linear_zVec {n : ℕ} (r : ℝ) (z : Fin n → ℤ) (c : ℝ)
    (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.mk (r • WithLp.toLp 2 (fun k ↦ (z k : ℂ)))
        0 Matrix.isHermitian_zero c).eval x =
      (2 * r) * (∑ k, (z k : ℝ) * (x.ofLp k).re) + c := by
  rw [ComplexQuad.eval_def]
  simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, sub_zero, WithLp.ofLp_smul,
    re_star_smul_dotProduct, re_star_intVec_dotProduct]
  ring

private lemma eval_linear_oneVec {n : ℕ} (r c : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (ComplexQuad.mk (r • WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
        0 Matrix.isHermitian_zero c).eval x =
      (2 * r) * (∑ k, (x.ofLp k).re) + c := by
  rw [ComplexQuad.eval_def]
  simp only [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, sub_zero, WithLp.ofLp_smul,
    re_star_smul_dotProduct, re_star_oneVec_dotProduct]
  ring

private lemma sum_z_indicator {n : ℕ} (z : Fin n → ℤ) (B : Finset (Fin n)) :
    (∑ k : Fin n, (z k : ℝ) * (if k ∈ B then (1 : ℂ) else 0).re) =
      ((∑ k ∈ B, z k : ℤ) : ℝ) := by
  have hterm : ∀ k : Fin n,
      (z k : ℝ) * (if k ∈ B then (1 : ℂ) else 0).re = if k ∈ B then (z k : ℝ) else 0 :=
    fun k ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const_zero, add_zero, Int.cast_sum]

/-- Compactly-regularized scattering-constrained QCQP encoding the integer Subset Sum instance
`(z, t)` whenever some nonempty subset of `Fin n` sums to at most `t`. -/
def subsetSumSCQP {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t) :
    CompactQCQP (SubsetSumIdx n) (Fin n) where
  obj :=
    { s := (1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ (z k : ℂ))
      A := 0
      isHermitian := Matrix.isHermitian_zero
      c := 0 }
  con
    | Sum.inl (Sum.inl k) =>
        ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (Matrix.single k k (1 : ℂ)) 1 0
    | Sum.inl (Sum.inr k) =>
        ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
          (-Matrix.single k k (1 : ℂ)) 1 0
    | Sum.inr (Sum.inl (Sum.inl k)) =>
        ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ))) (Matrix.single k k Complex.I) 1 0
    | Sum.inr (Sum.inl (Sum.inr k)) =>
        ComplexQuad.ofScattering (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
          (-Matrix.single k k Complex.I) 1 0
    | Sum.inr (Sum.inr false) =>
        { s := (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
          A := 0
          isHermitian := Matrix.isHermitian_zero
          c := -1 }
    | Sum.inr (Sum.inr true) =>
        { s := (-1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ (z k : ℂ))
          A := 0
          isHermitian := Matrix.isHermitian_zero
          c := (t : ℝ) }
  κ
    | Sum.inl (Sum.inl _) => 1
    | _ => 0
  κ_nonneg j := by
    rcases j with (k | k) | ((k | k) | b) <;> norm_num
  feasible_nonempty := by
    obtain ⟨B, hBne, hBsum⟩ := hfeas
    refine ⟨WithLp.toLp 2 (fun k ↦ if k ∈ B then (1 : ℂ) else 0), ?_⟩
    rw [Set.mem_iInter]
    intro j
    rw [ComplexQuad.mem_feasibleSet_iff]
    rcases j with (k | k) | ((k | k) | b)
    · rw [eval_single_one]
      by_cases hk : k ∈ B <;> simp [hk]
    · rw [eval_single_neg_one]
      by_cases hk : k ∈ B <;> simp [hk]
    · rw [eval_single_I]
      by_cases hk : k ∈ B <;> simp [hk]
    · rw [eval_single_neg_I]
      by_cases hk : k ∈ B <;> simp [hk]
    · cases b
      · rw [eval_linear_oneVec]
        obtain ⟨k₀, hk₀⟩ := hBne
        have hnonneg : ∀ k ∈ Finset.univ,
            (0 : ℝ) ≤ ((if k ∈ B then (1 : ℂ) else 0)).re := by
          intro k _; split_ifs <;> norm_num
        have hsingle : (1 : ℝ) ≤ ((if k₀ ∈ B then (1 : ℂ) else 0)).re := by simp [hk₀]
        have hsum_ge := hsingle.trans (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))
        linarith
      · rw [eval_linear_zVec]
        simp only [sum_z_indicator]
        have hle : ((∑ k ∈ B, z k : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hBsum
        linarith
  compact_kappa := by
    refine ComplexQuad.isCompact_feasibleSet_of_posDef ?_
    convert Matrix.PosDef.smul (Matrix.PosDef.one (R := ℂ) (n := Fin n))
      (by norm_num : (0 : ℂ) < 2)
    rw [ComplexQuad.A_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [zero_smul, one_smul, ComplexQuad.A_zero, ComplexQuad.A_ofScattering,
      Matrix.mul_one, Finset.sum_const_zero, add_zero]
    ext i j
    simp only [Matrix.sum_apply, Matrix.hermSymm_apply, Matrix.single_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, and_self]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
      norm_num
    · simp only [hij, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : ¬(k = i ∧ k = j) := fun ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
      have h2 : ¬(k = j ∧ k = i) := fun ⟨hj, hi⟩ ↦ hij (hi.symm.trans hj)
      simp [h1, h2]

@[simp, grind =]
lemma eval_obj_subsetSumSCQP {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (x : EuclideanSpace ℂ (Fin n)) :
    (subsetSumSCQP z t hfeas).obj.eval x = ∑ k, (z k : ℝ) * (x.ofLp k).re := by
  change (ComplexQuad.mk ((1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ (z k : ℂ)))
      0 Matrix.isHermitian_zero 0).eval x = _
  rw [eval_linear_zVec]
  ring

@[simp, grind =]
lemma eval_con_subsetSumSCQP_inl_inl {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inl (Sum.inl k))).eval x =
      2 * (x.ofLp k).re - 2 * ((x.ofLp k).re ^ 2 + (x.ofLp k).im ^ 2) :=
  eval_single_one k x

@[simp, grind =]
lemma eval_con_subsetSumSCQP_inl_inr {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inl (Sum.inr k))).eval x =
      -(2 * (x.ofLp k).re - 2 * ((x.ofLp k).re ^ 2 + (x.ofLp k).im ^ 2)) :=
  eval_single_neg_one k x

@[simp, grind =]
lemma eval_con_subsetSumSCQP_inr_inl_inl {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inr (Sum.inl (Sum.inl k)))).eval x =
      -2 * (x.ofLp k).im :=
  eval_single_I k x

@[simp, grind =]
lemma eval_con_subsetSumSCQP_inr_inl_inr {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inr (Sum.inl (Sum.inr k)))).eval x =
      2 * (x.ofLp k).im :=
  eval_single_neg_I k x

@[simp, grind =]
lemma eval_con_subsetSumSCQP_false {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inr (Sum.inr false))).eval x =
      (∑ k, (x.ofLp k).re) - 1 := by
  change (ComplexQuad.mk ((1 / 2 : ℝ) • WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))
      0 Matrix.isHermitian_zero (-1)).eval x = _
  rw [eval_linear_oneVec]
  ring

@[simp, grind =]
lemma eval_con_subsetSumSCQP_true {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (x : EuclideanSpace ℂ (Fin n)) :
    ((subsetSumSCQP z t hfeas).con (Sum.inr (Sum.inr true))).eval x =
      (t : ℝ) - ∑ k, (z k : ℝ) * (x.ofLp k).re := by
  change (ComplexQuad.mk ((-1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ (z k : ℂ)))
      0 Matrix.isHermitian_zero (t : ℝ)).eval x = _
  rw [eval_linear_zVec]
  ring

/-- Every constraint of `subsetSumSCQP z t hfeas` is a scattering constraint for the constant-1
source vector and identity matrix `1`. -/
theorem isScatteringProgram_subsetSumSCQP {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t) :
    (subsetSumSCQP z t hfeas).IsScatteringProgram
      (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ))) 1 := by
  rw [CompactQCQP.isScatteringProgram_iff]
  intro j
  rw [ComplexQuad.isScatteringConstraint_iff]
  rcases j with (k | k) | ((k | k) | b)
  · exact Or.inr ⟨Matrix.single k k 1, rfl⟩
  · exact Or.inr ⟨-Matrix.single k k 1, rfl⟩
  · exact Or.inr ⟨Matrix.single k k Complex.I, rfl⟩
  · exact Or.inr ⟨-Matrix.single k k Complex.I, rfl⟩
  · cases b <;> exact Or.inl (by simp [ComplexQuad.isLinear_iff, subsetSumSCQP])

/-- Exact characterization of the feasible set of `subsetSumSCQP z t hfeas`:
`x` is feasible iff every coordinate is `0` or `1`, at least one coordinate is `1`, and the
weighted sum is at most `t`. -/
theorem mem_feasibleSet_subsetSumSCQP_iff {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t)
    (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ (subsetSumSCQP z t hfeas).feasibleSet ↔
      (∀ k, x.ofLp k = 0 ∨ x.ofLp k = 1) ∧ (∃ k, x.ofLp k = 1) ∧
        ∑ k, (z k : ℝ) * (x.ofLp k).re ≤ (t : ℝ) := by
  rw [CompactQCQP.mem_feasibleSet_iff]
  constructor
  · intro hx
    have him : ∀ k, (x.ofLp k).im = 0 := by
      intro k
      have h1 := hx (Sum.inr (Sum.inl (Sum.inl k)))
      have h2 := hx (Sum.inr (Sum.inl (Sum.inr k)))
      rw [eval_con_subsetSumSCQP_inr_inl_inl] at h1
      rw [eval_con_subsetSumSCQP_inr_inl_inr] at h2
      linarith
    have hbin : ∀ k, x.ofLp k = 0 ∨ x.ofLp k = 1 := by
      intro k
      have h1 := hx (Sum.inl (Sum.inl k))
      have h2 := hx (Sum.inl (Sum.inr k))
      rw [eval_con_subsetSumSCQP_inl_inl] at h1
      rw [eval_con_subsetSumSCQP_inl_inr] at h2
      have hre : (x.ofLp k).re ^ 2 = (x.ofLp k).re := by
        have hk := him k
        nlinarith
      have h01 : (x.ofLp k).re = 0 ∨ (x.ofLp k).re = 1 := by
        have hfac : (x.ofLp k).re * ((x.ofLp k).re - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with h0 | h1
      · exact Or.inl (Complex.ext h0 (him k))
      · exact Or.inr (Complex.ext h1 (him k))
    have hne : ∃ k, x.ofLp k = 1 := by
      have hfalse := hx (Sum.inr (Sum.inr false))
      rw [eval_con_subsetSumSCQP_false] at hfalse
      by_contra! hnone
      have hzero : ∀ k, (x.ofLp k).re = 0 := fun k ↦ by
        rcases hbin k with hk0 | hk1
        · simp [hk0]
        · exact absurd hk1 (hnone k)
      simp [hzero] at hfalse
      linarith
    have hle : ∑ k, (z k : ℝ) * (x.ofLp k).re ≤ (t : ℝ) := by
      have htrue := hx (Sum.inr (Sum.inr true))
      rw [eval_con_subsetSumSCQP_true] at htrue
      linarith
    exact ⟨hbin, hne, hle⟩
  · rintro ⟨hbin, ⟨k₀, hk₀⟩, hle⟩ j
    rcases j with (k | k) | ((k | k) | b)
    · rw [eval_con_subsetSumSCQP_inl_inl]
      rcases hbin k with h | h <;> simp [h]
    · rw [eval_con_subsetSumSCQP_inl_inr]
      rcases hbin k with h | h <;> simp [h]
    · rw [eval_con_subsetSumSCQP_inr_inl_inl]
      rcases hbin k with h | h <;> simp [h]
    · rw [eval_con_subsetSumSCQP_inr_inl_inr]
      rcases hbin k with h | h <;> simp [h]
    · cases b
      · rw [eval_con_subsetSumSCQP_false]
        have hnonneg : ∀ k ∈ Finset.univ, (0 : ℝ) ≤ (x.ofLp k).re := fun k _ ↦ by
          rcases hbin k with h | h <;> simp [h]
        have hk₀_re : (1 : ℝ) ≤ (x.ofLp k₀).re := by simp [hk₀]
        linarith [hk₀_re.trans (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))]
      · rw [eval_con_subsetSumSCQP_true]
        linarith

/-- The Subset Sum SCQP attains primal value `t` if and only if some nonempty subset of `Fin n`
has `z`-sum equal to `t`. -/
theorem primalVal_subsetSumSCQP_eq_iff {n : ℕ} (z : Fin n → ℤ) (t : ℤ)
    (hfeas : ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k ≤ t) :
    (subsetSumSCQP z t hfeas).primalVal = ((t : ℝ) : EReal) ↔
      ∃ B : Finset (Fin n), B.Nonempty ∧ ∑ k ∈ B, z k = t := by
  constructor
  · intro hval
    by_contra! hno
    have hupper : ∀ x ∈ (subsetSumSCQP z t hfeas).feasibleSet,
        ((subsetSumSCQP z t hfeas).obj.eval x : EReal) ≤ (((t - 1 : ℤ) : ℝ) : EReal) := by
      intro x hx
      rw [mem_feasibleSet_subsetSumSCQP_iff] at hx
      rcases hx with ⟨hbin, ⟨k₀, hk₀⟩, hle⟩
      let B : Finset (Fin n) := Finset.univ.filter fun k ↦ x.ofLp k = 1
      have hBne : B.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
      have hsum_eq : ∑ k, (z k : ℝ) * (x.ofLp k).re = ((∑ k ∈ B, z k : ℤ) : ℝ) := by
        have hterm : ∀ k : Fin n,
            (z k : ℝ) * (x.ofLp k).re = if k ∈ B then (z k : ℝ) else 0 := by
          intro k
          rcases hbin k with hk0 | hk1
          · have hnot : k ∉ B := by simp [B, hk0]
            simp [hk0, hnot]
          · have hmem : k ∈ B := by simp [B, hk1]
            simp [hk1, hmem]
        simp_rw [hterm, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const_zero, add_zero, Int.cast_sum]
      have hle_int : ∑ k ∈ B, z k ≤ t := by
        rw [hsum_eq] at hle
        exact_mod_cast hle
      have hne_int : ∑ k ∈ B, z k ≠ t := hno B hBne
      have hlt_int : ∑ k ∈ B, z k ≤ t - 1 := Int.le_sub_one_of_lt (lt_of_le_of_ne hle_int hne_int)
      rw [EReal.coe_le_coe_iff, eval_obj_subsetSumSCQP, hsum_eq]
      exact_mod_cast hlt_int
    have hle_primal : (subsetSumSCQP z t hfeas).primalVal ≤ (((t - 1 : ℤ) : ℝ) : EReal) := by
      rw [CompactQCQP.primalVal_def]
      exact iSup₂_le hupper
    rw [hval, EReal.coe_le_coe_iff] at hle_primal
    have hbad : t ≤ t - 1 := by exact_mod_cast hle_primal
    omega
  · rintro ⟨B, hBne, hBsum⟩
    refine le_antisymm ?_ ?_
    · rw [CompactQCQP.primalVal_def]
      refine iSup₂_le fun x hx ↦ ?_
      rw [mem_feasibleSet_subsetSumSCQP_iff] at hx
      rw [EReal.coe_le_coe_iff, eval_obj_subsetSumSCQP]
      exact hx.2.2
    · let xB : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k ↦ if k ∈ B then (1 : ℂ) else 0)
      have hxB_mem : xB ∈ (subsetSumSCQP z t hfeas).feasibleSet := by
        rw [mem_feasibleSet_subsetSumSCQP_iff]
        refine ⟨fun k ↦ by by_cases hk : k ∈ B <;> simp [xB, hk], ?_, ?_⟩
        · obtain ⟨k₀, hk₀⟩ := hBne
          exact ⟨k₀, by simp [xB, hk₀]⟩
        · simp only [xB, sum_z_indicator, hBsum, le_refl]
      have hxB_obj : (subsetSumSCQP z t hfeas).obj.eval xB = (t : ℝ) := by
        rw [eval_obj_subsetSumSCQP]
        simp only [xB, sum_z_indicator, hBsum]
      rw [CompactQCQP.primalVal_def, ← hxB_obj]
      exact le_iSup₂_of_le xB hxB_mem le_rfl

end SubsetSum

/-! ### Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- Concrete nontrivial `Fin 2` witness satisfying all local scattering QCQP reformulation
hypotheses (`e_i ≠ 0`, `e_s ≠ 0`, `x ≠ 0`, `X ≠ X_full`, `I_X ≠ 0`, `I_X ≠ 1`, `Q.IsHermitian`).
-/
theorem localScattering_fin2_witness :
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = 1 then (if j = 0 then 1 else -1) else 0
    let G₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if j = 1 then (if i = 0 then (7 : ℂ) / 6 else (1 : ℂ) / 6) else 0
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 3]
    let X_full : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
    let I_X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![5, 2]
    let e_i : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e_s : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![7, 1]
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 6]
    M₀ ≠ 0 ∧ X ≠ X_full ∧ I_X ≠ 0 ∧ I_X ≠ 1 ∧ e_i ≠ 0 ∧ e_s ≠ 0 ∧ x ≠ 0 ∧ Q.IsHermitian ∧
      star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp - star x.ofLp ⬝ᵥ (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp = 0 ∧
      (ComplexQuad.ofScattering e_i Q (X_full⁻¹ - G₀) 0).eval x = 0 := by
  intro M₀ G₀ X X_full I_X Q e_i e_s x
  have hM₀_ne : M₀ ≠ 0 := by
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp [M₀] at h10
  have hX_ne : X ≠ X_full := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [X, X_full] at h00
  have hIX_ne0 : I_X ≠ 0 := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    simp [I_X] at h11
  have hIX_ne1 : I_X ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [I_X] at h00
  have hei_ne : e_i ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [e_i] at h0
  have hes_ne : e_s ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [e_s] at h0
  have hx_ne : x ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h
    simp [x] at h1
  have hQ : Q.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hMax : (M₀ - X) *ᵥ (e_i + e_s).ofLp = 0 := by
    ext i
    fin_cases i
    · simp [M₀, X, e_i, e_s, Matrix.mulVec, dotProduct]
    · simp [M₀, X, e_i, e_s, Matrix.mulVec, dotProduct]; norm_num
  have hInc : M₀ *ᵥ e_i.ofLp = 0 := by
    ext i
    fin_cases i <;> simp [M₀, e_i, Matrix.mulVec, dotProduct]
  have hOut : G₀ *ᵥ (M₀ *ᵥ e_s.ofLp) = e_s.ofLp := by
    ext i
    fin_cases i <;> (simp [G₀, M₀, e_s, Matrix.mulVec, dotProduct]; norm_num)
  have hx : x.ofLp = X *ᵥ (e_i + e_s).ofLp := by
    ext i
    fin_cases i
    · simp [X, e_i, e_s, x, Matrix.mulVec, dotProduct]
    · simp [X, e_i, e_s, x, Matrix.mulVec, dotProduct]; norm_num
  have hIherm : I_X.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I_X]
  have hIx : I_X *ᵥ x.ofLp = x.ofLp := by
    ext i
    fin_cases i <;> simp [I_X, x, Matrix.mulVec, dotProduct]
  have hXfull_inv : X_full⁻¹ = Matrix.diagonal ![(2 : ℂ)⁻¹, (3 : ℂ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X_full, Matrix.mul_apply]
  have hSupp : I_X *ᵥ (X_full⁻¹ *ᵥ x.ofLp) = I_X *ᵥ (e_i + e_s).ofLp := by
    rw [hXfull_inv]
    ext i
    fin_cases i
    · simp [I_X, e_i, e_s, x, Matrix.mulVec, dotProduct]
    · simp [I_X, e_i, e_s, x, Matrix.mulVec, dotProduct]; norm_num
  have hComm : Q * I_X = I_X * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, I_X, Matrix.mul_apply]
  exact ⟨hM₀_ne, hX_ne, hIX_ne0, hIX_ne1, hei_ne, hes_ne, hx_ne, hQ,
    scattering_constraint_eq M₀ G₀ X X_full I_X Q e_i e_s x
      hMax hInc hOut hx hIherm hIx hSupp hComm,
    scattering_quad_eq_zero M₀ G₀ X X_full I_X Q e_i e_s x
      hQ hMax hInc hOut hx hIherm hIx hSupp hComm⟩

/-- Concrete nontrivial `Fin 2` witness for image-separable non-local scattering with two
non-diagonal basis operators `D 0`, `D 1` and active design `θ = ![false, true]`. -/
theorem nonlocalScattering_fin2_witness :
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
      if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 1 else 0
      else Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    ∃ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∀ j, Q j ≠ 0 ∧
      ∀ θ : Fin 2 → Bool,
        let X_of : (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℂ :=
          fun θ ↦ ∑ k, if θ k then D k else 0
        (θ j = false → Q j * X_of θ = 0) ∧
        (θ j = true → Q j * X_of θ = Q j * X_of (fun _ ↦ true)) := by
  intro D
  refine Matrix.exists_witness_of_imageSeparable D fun j ↦ ?_
  fin_cases j
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp [D, Matrix.vecMul, dotProduct] at h0
    · intro k hk
      fin_cases k
      · exact absurd rfl hk
      · ext c
        fin_cases c <;> simp [D, Matrix.vecMul, dotProduct]
  · refine ⟨![0, 1], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp [D, Matrix.vecMul, dotProduct] at h0
    · intro k hk
      fin_cases k
      · ext c
        fin_cases c <;> simp [D, Matrix.vecMul, dotProduct]
      · exact absurd rfl hk

/-- Concrete `Fin 3` positive witness for `subsetSumSCQP`: for `z = ![2, 3, 5]` and `t = 5`,
the subset `{0, 1}` sums to `5`, so `primalVal` equals `5`. -/
theorem subsetSum_fin3_primalVal_eq :
    let z : Fin 3 → ℤ := ![2, 3, 5]
    let hfeas : ∃ B : Finset (Fin 3), B.Nonempty ∧ ∑ k ∈ B, z k ≤ 5 :=
      ⟨{0}, Finset.singleton_nonempty 0, by simp [z]⟩
    (subsetSumSCQP z 5 hfeas).primalVal = ((5 : ℝ) : EReal) := by
  intro z hfeas
  have h5 : (5 : ℝ) = ((5 : ℤ) : ℝ) := by norm_num
  rw [h5, primalVal_subsetSumSCQP_eq_iff]
  exact ⟨{0, 1}, ⟨0, by simp⟩, by simp [z]⟩

/-- Concrete `Fin 3` negative witness for `subsetSumSCQP`: for `z = ![2, 3, 5]` and `t = 4`,
the QCQP is feasible (via `{0}` with sum `2 ≤ 4`) while no nonempty subset sums to `4`, so
`primalVal` does not equal `4`. -/
theorem subsetSum_fin3_primalVal_ne :
    let z : Fin 3 → ℤ := ![2, 3, 5]
    let hfeas : ∃ B : Finset (Fin 3), B.Nonempty ∧ ∑ k ∈ B, z k ≤ 4 :=
      ⟨{0}, Finset.singleton_nonempty 0, by simp [z]⟩
    (subsetSumSCQP z 4 hfeas).primalVal ≠ ((4 : ℝ) : EReal) := by
  intro z hfeas hval
  have h4 : (4 : ℝ) = ((4 : ℤ) : ℝ) := by norm_num
  rw [h4, primalVal_subsetSumSCQP_eq_iff] at hval
  have hdec : ¬ ∃ B : Finset (Fin 3), B.Nonempty ∧ ∑ k ∈ B, z k = 4 := by decide
  exact hdec hval

end ConcreteWitnesses

end Optimization

end

end Papers.arxiv_2504_14083
